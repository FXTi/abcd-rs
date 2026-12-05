//! Precise dynamic property-key classification (`classify_dyn_prop_key_precise`)
//! and whole-module write/sealing pre-index (`DynKeyWriteIndex`; `#98`).

use std::cell::RefCell;
use std::collections::{HashMap, HashSet, VecDeque};

use erek_analysis::callgraph::ClosedDispatchOracle;
use erek_analysis::dataflow::classify_dyn_prop_key;
use erek_analysis::dataflow::heap::FieldKey;
use erek_analysis::dataflow::ifds::CallGraphOracle;
use erek_ir::op::SuperKey;
use erek_ir::query::const_string_sym;
use erek_ir::ty::{DynPrim, StaticTy, Ty};
use erek_ir::{
    BinOp, BlockId, CallKind, ClassId, Const, ConstId, FuncId, InstId, LexEnvKind, LitMethodKind,
    Module, Op, Sym, UnOp, ValueDef, ValueId,
};

use crate::names::{callee_name_candidates_indexed_with_rules, resolve_namespace_classes_cached};
use crate::oracle::Oracle;
use crate::reactive::RenderClosureKind;

use super::indexes::is_global_object;
use super::{DetHashMap, DetHashSet, ParamBinding, SiteClass, TaintProblem, param_binding};

const MAX_TRACKED_WRITES: usize = 64;

/// Whole-module write/mutation pre-index over all non-harness functions (`#98`).
pub(super) struct DynKeyWriteIndex {
    lex_writes_by_site: HashMap<(InstId, u16, LexEnvKind), Vec<ValueId>>,
    unmapped_lex_writes: HashSet<(Option<ClassId>, u16, LexEnvKind)>,
    module_var_writes: HashMap<(ClassId, u32), Vec<ValueId>>,
    mutated_ns_classes: HashSet<ClassId>,
    site_prop_writes: HashMap<(InstId, Sym), Vec<ValueId>>,
    non_numeric_site_props: HashSet<(InstId, Sym)>,
    numeric_lit_inited_site_props: HashSet<(InstId, Sym)>,
    unk_non_numeric_props: HashSet<Sym>,
    deleted_props: HashSet<Sym>,
    getter_or_dyn_accessor_props: HashSet<Sym>,
    has_any_dyn_accessor: bool,
    dyn_mutated_sites: HashSet<InstId>,
    unsealed_numeric_builtins: HashSet<Sym>,
    ctor_inits_memo: RefCell<DetHashMap<(FuncId, Sym), bool>>,
}

#[inline]
fn is_num_const_id(module: &Module, cid: ConstId) -> bool {
    matches!(
        module.consts.get(cid),
        Some(
            Const::Int8(_)
                | Const::Int32(_)
                | Const::Float32(_)
                | Const::Number(_)
                | Const::Int64(_)
                | Const::UInt64(_)
                | Const::BigInt(_)
        )
    )
}

fn push_write_slot(list: &mut Vec<ValueId>, val: ValueId) {
    if list.len() <= MAX_TRACKED_WRITES {
        list.push(val);
    }
}

fn record_const_accessors(module: &Module, root_cid: ConstId, out: &mut HashSet<Sym>) {
    let mut stack = vec![root_cid];
    let mut seen: Vec<ConstId> = Vec::new();
    while let Some(cid) = stack.pop() {
        if seen.contains(&cid) || seen.len() >= 64 {
            continue;
        }
        seen.push(cid);
        match module.consts.get(cid) {
            Some(Const::ArrayLiteral(items)) => {
                let mut pending_str: Option<Sym> = None;
                for &ic in items {
                    match module.consts.get(ic) {
                        Some(Const::String(s)) => pending_str = Some(*s),
                        Some(Const::MethodRef {
                            kind: LitMethodKind::Getter | LitMethodKind::Setter,
                            ..
                        }) => {
                            if let Some(s) = pending_str {
                                out.insert(s);
                            }
                            pending_str = None;
                        }
                        Some(Const::MethodRef { .. }) => pending_str = None,
                        Some(Const::ArrayLiteral(_) | Const::ObjectLiteral { .. }) => {
                            stack.push(ic);
                        }
                        _ => {}
                    }
                }
            }
            Some(Const::ObjectLiteral { keys, values }) => {
                for (&kc, &vc) in keys.iter().zip(values.iter()) {
                    if let (
                        Some(Const::String(s)),
                        Some(Const::MethodRef {
                            kind: LitMethodKind::Getter | LitMethodKind::Setter,
                            ..
                        }),
                    ) = (module.consts.get(kc), module.consts.get(vc))
                    {
                        out.insert(*s);
                    }
                    stack.push(vc);
                }
            }
            Some(Const::LiteralBufferRef(inner)) => stack.push(*inner),
            _ => {}
        }
    }
}

pub(super) fn is_induction_step_of(module: &Module, arm_val: ValueId, phi_val: ValueId) -> bool {
    let step = crate::names::peel_movs_fast(module, arm_val);
    let Some(ValueDef::Inst(step_iid)) = module.value(step).map(|v| v.def) else {
        return false;
    };
    let Some(Op::UnaryOp {
        op: UnOp::Inc | UnOp::Dec,
        operand,
    }) = module.inst(step_iid).map(|i| &i.op)
    else {
        return false;
    };
    let mut cur = crate::names::peel_movs_fast(module, *operand);
    for _ in 0..4 {
        if cur == phi_val {
            return true;
        }
        let Some(ValueDef::Inst(iid)) = module.value(cur).map(|v| v.def) else {
            break;
        };
        let Some(Op::UnaryOp {
            op: UnOp::ToNumeric | UnOp::ToNumber,
            operand: inner,
        }) = module.inst(iid).map(|i| &i.op)
        else {
            break;
        };
        cur = crate::names::peel_movs_fast(module, *inner);
    }
    cur == phi_val
}

fn is_pure_numeric_builtin_name(cand: &str, argc: usize) -> bool {
    if cand == "Date.now" {
        return argc == 0;
    }
    if matches!(cand, "Number.parseInt" | "Number.parseFloat") {
        return true;
    }
    cand.strip_prefix("Math.").is_some_and(|m| {
        matches!(
            m,
            "abs"
                | "acos"
                | "acosh"
                | "asin"
                | "asinh"
                | "atan"
                | "atan2"
                | "atanh"
                | "cbrt"
                | "ceil"
                | "clz32"
                | "cos"
                | "cosh"
                | "exp"
                | "expm1"
                | "floor"
                | "fround"
                | "hypot"
                | "imul"
                | "log"
                | "log1p"
                | "log2"
                | "log10"
                | "max"
                | "min"
                | "pow"
                | "random"
                | "round"
                | "sign"
                | "sin"
                | "sinh"
                | "sqrt"
                | "tan"
                | "tanh"
                | "trunc"
        )
    })
}

fn has_tdz_hole_guard_in_block(module: &Module, def_iid: InstId, target_val: ValueId) -> bool {
    let Some(inst) = module.inst(def_iid) else {
        return false;
    };
    let Some(bb) = module.block(inst.block) else {
        return false;
    };
    let Some(pos) = bb.insts.iter().position(|&x| x == def_iid) else {
        return false;
    };
    let root = crate::names::peel_movs_fast(module, target_val);
    for &niid in &bb.insts[pos + 1..] {
        let Some(ninst) = module.inst(niid) else {
            continue;
        };
        match &ninst.op {
            Op::ThrowUndefinedIfHole { value, .. }
            | Op::ThrowUndefinedIfHoleWithName { value, .. }
                if crate::names::peel_movs_fast(module, *value) == root =>
            {
                return true;
            }
            Op::LoadPropDyn { .. }
            | Op::StorePropDyn { .. }
            | Op::StoreOwnPropDyn { .. }
            | Op::Call { .. }
            | Op::SuspendGenerator { .. }
            | Op::ResumeGenerator { .. } => return false,
            _ => {}
        }
    }
    false
}

impl<'m> TaintProblem<'m> {
    pub(super) fn ensure_dyn_key_writes(&self) {
        if self.dyn_key_writes.borrow().is_some() {
            return;
        }
        let module = self.module;
        let is_rung2 = matches!(*self.oracle.borrow(), Oracle::Rung2(..));
        let mut lex_writes_by_site: HashMap<(InstId, u16, LexEnvKind), Vec<ValueId>> =
            HashMap::new();
        let mut unmapped_lex_writes: HashSet<(Option<ClassId>, u16, LexEnvKind)> = HashSet::new();
        let mut module_var_writes: HashMap<(ClassId, u32), Vec<ValueId>> = HashMap::new();
        let mut mutated_ns_classes: HashSet<ClassId> = HashSet::new();
        let mut site_prop_writes: HashMap<(InstId, Sym), Vec<ValueId>> = HashMap::new();
        let mut non_numeric_site_props: HashSet<(InstId, Sym)> = HashSet::new();
        let mut numeric_lit_inited_site_props: HashSet<(InstId, Sym)> = HashSet::new();
        let mut unk_non_numeric_props: HashSet<Sym> = HashSet::new();
        let mut deleted_props: HashSet<Sym> = HashSet::new();
        let mut getter_or_dyn_accessor_props: HashSet<Sym> = HashSet::new();
        let mut has_any_dyn_accessor = false;
        let mut dyn_mutated_sites = self.collect_non_plain_data_sites();
        let mut unsealed_numeric_builtins: HashSet<Sym> = HashSet::new();

        let mut tracked_builtin_syms: HashSet<Sym> = HashSet::new();
        for idx in 0..module.sym.len() {
            let sym = Sym::new(idx as u32);
            if matches!(module.sym.resolve(sym), Some("Math" | "Date" | "Number")) {
                tracked_builtin_syms.insert(sym);
                if self.global_stores.contains_key(&sym) {
                    unsealed_numeric_builtins.insert(sym);
                }
            }
        }

        let mark_dst_mutated = |fid: FuncId,
                                dst: ValueId,
                                at: InstId,
                                sites: &mut HashSet<InstId>,
                                ns: &mut HashSet<ClassId>| {
            {
                let oracle = self.oracle.borrow();
                for s in oracle.known_sites_at(dst, at).iter() {
                    sites.insert(s);
                }
                for s in oracle.site_info_at(dst, at).sites.iter() {
                    sites.insert(s);
                }
            }
            for &nc in resolve_namespace_classes_cached(
                module,
                &self.links,
                Some(&self.prop_stores),
                fid,
                dst,
            )
            .iter()
            {
                ns.insert(nc);
            }
        };

        for (fi, f) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == self.harness.fid || f.blocks.is_empty() {
                continue;
            }
            let f_cid_opt = self.links.func_class(fid);
            let f_cid = f_cid_opt.unwrap_or(f.class_id);

            let mut fn_builtin_vals: HashMap<ValueId, Sym> = HashMap::new();
            for &b in &f.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    if let Some(rv) = inst.result {
                        match &inst.op {
                            Op::TryGetGlobal { name, .. }
                                if tracked_builtin_syms.contains(name) =>
                            {
                                fn_builtin_vals.insert(rv, *name);
                            }
                            Op::LoadProp { object, name }
                                if tracked_builtin_syms.contains(name)
                                    && is_global_object(module, *object) =>
                            {
                                fn_builtin_vals.insert(rv, *name);
                            }
                            Op::Mov { src } => {
                                if let Some(&bsym) = fn_builtin_vals.get(src) {
                                    fn_builtin_vals.insert(rv, bsym);
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            if !fn_builtin_vals.is_empty() {
                let mut changed = true;
                while changed {
                    changed = false;
                    for &b in &f.blocks {
                        let Some(bb) = module.block(b) else { continue };
                        for &iid in &bb.insts {
                            if let Some(inst) = module.inst(iid)
                                && let Op::Mov { src } = &inst.op
                                && let Some(rv) = inst.result
                                && let Some(&bsym) = fn_builtin_vals.get(src)
                            {
                                changed |= fn_builtin_vals.insert(rv, bsym).is_none();
                            }
                        }
                    }
                }
            }

            for &b in &f.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    if !fn_builtin_vals.is_empty() {
                        inst.op.for_each_operand(|ov| {
                            let Some(&bsym) = fn_builtin_vals.get(&ov) else {
                                return;
                            };
                            let benign = match &inst.op {
                                Op::Mov { .. } => true,
                                Op::LoadProp { object, .. } => *object == ov,
                                Op::Call {
                                    callee, this, args, ..
                                } => {
                                    *this == Some(ov)
                                        && *callee != ov
                                        && !args.contains(&ov)
                                        && !self.call_has_body_callee(iid)
                                }
                                _ => false,
                            };
                            if !benign {
                                unsealed_numeric_builtins.insert(bsym);
                            }
                        });
                    }
                    match &inst.op {
                        Op::PutLexVar {
                            env,
                            level,
                            slot,
                            value,
                            kind,
                        } => {
                            if self.explicit_lex_env.has_explicit_ssa() || env.as_value().is_some()
                            {
                                let resolved = self.resolve_lex_env_sites(iid, *env, *level);
                                if resolved.has_unknown || resolved.sites.is_empty() {
                                    unmapped_lex_writes.insert((f_cid_opt, *slot, *kind));
                                } else {
                                    for es in resolved.sites.iter() {
                                        push_write_slot(
                                            lex_writes_by_site
                                                .entry((es, *slot, *kind))
                                                .or_default(),
                                            *value,
                                        );
                                    }
                                }
                            } else {
                                let es_list = self.static_lex_env.explicit_sites_at(iid);
                                if es_list.is_empty() {
                                    unmapped_lex_writes.insert((f_cid_opt, *slot, *kind));
                                } else {
                                    for &es in es_list {
                                        push_write_slot(
                                            lex_writes_by_site
                                                .entry((es, *slot, *kind))
                                                .or_default(),
                                            *value,
                                        );
                                    }
                                }
                            }
                        }
                        Op::StoreModuleVar { index, value } => {
                            push_write_slot(
                                module_var_writes.entry((f_cid, *index)).or_default(),
                                *value,
                            );
                        }
                        Op::StoreProp {
                            object,
                            name,
                            value,
                        }
                        | Op::StoreOwnPropName {
                            object,
                            name,
                            value,
                            ..
                        } => {
                            if is_rung2 {
                                self.record_site_prop_write(
                                    *object,
                                    *name,
                                    *value,
                                    iid,
                                    &mut site_prop_writes,
                                    &mut unk_non_numeric_props,
                                );
                            }
                            for &nc in resolve_namespace_classes_cached(
                                module,
                                &self.links,
                                Some(&self.prop_stores),
                                fid,
                                *object,
                            )
                            .iter()
                            {
                                mutated_ns_classes.insert(nc);
                            }
                        }
                        Op::StoreSuper {
                            key: SuperKey::Name(name),
                            this_value,
                            value,
                        } => {
                            if is_rung2 {
                                self.record_site_prop_write(
                                    *this_value,
                                    *name,
                                    *value,
                                    iid,
                                    &mut site_prop_writes,
                                    &mut unk_non_numeric_props,
                                );
                            }
                        }
                        Op::StoreSuper {
                            key: SuperKey::Dynamic(_),
                            this_value,
                            ..
                        } => {
                            mark_dst_mutated(
                                fid,
                                *this_value,
                                iid,
                                &mut dyn_mutated_sites,
                                &mut mutated_ns_classes,
                            );
                        }
                        Op::StorePropDyn { object, key, value }
                        | Op::StoreOwnPropDyn {
                            object, key, value, ..
                        } => {
                            if let Some(name) = const_string_sym(module, *key) {
                                if is_rung2 {
                                    self.record_site_prop_write(
                                        *object,
                                        name,
                                        *value,
                                        iid,
                                        &mut site_prop_writes,
                                        &mut unk_non_numeric_props,
                                    );
                                }
                                for &nc in resolve_namespace_classes_cached(
                                    module,
                                    &self.links,
                                    Some(&self.prop_stores),
                                    fid,
                                    *object,
                                )
                                .iter()
                                {
                                    mutated_ns_classes.insert(nc);
                                }
                            } else {
                                mark_dst_mutated(
                                    fid,
                                    *object,
                                    iid,
                                    &mut dyn_mutated_sites,
                                    &mut mutated_ns_classes,
                                );
                            }
                        }
                        Op::StorePropIdx { object, .. } | Op::StoreOwnPropIdx { object, .. } => {
                            for &nc in resolve_namespace_classes_cached(
                                module,
                                &self.links,
                                Some(&self.prop_stores),
                                fid,
                                *object,
                            )
                            .iter()
                            {
                                mutated_ns_classes.insert(nc);
                            }
                        }
                        Op::CopyDataProps { dst, .. } => {
                            mark_dst_mutated(
                                fid,
                                *dst,
                                iid,
                                &mut dyn_mutated_sites,
                                &mut mutated_ns_classes,
                            );
                        }
                        Op::DeleteProp { object: dst, key } => {
                            if let Some(ksym) = const_string_sym(module, *key) {
                                deleted_props.insert(ksym);
                            }
                            mark_dst_mutated(
                                fid,
                                *dst,
                                iid,
                                &mut dyn_mutated_sites,
                                &mut mutated_ns_classes,
                            );
                        }
                        Op::DefineGetterSetterByValue { obj, key, .. } => {
                            mark_dst_mutated(
                                fid,
                                *obj,
                                iid,
                                &mut dyn_mutated_sites,
                                &mut mutated_ns_classes,
                            );
                            if let Some(name) = const_string_sym(module, *key) {
                                getter_or_dyn_accessor_props.insert(name);
                            } else {
                                has_any_dyn_accessor = true;
                            }
                        }
                        Op::DefineClass(cls) | Op::DefineSendableClass(cls) => {
                            record_const_accessors(
                                module,
                                cls.members,
                                &mut getter_or_dyn_accessor_props,
                            );
                        }
                        Op::AllocObject { shape } => {
                            record_const_accessors(
                                module,
                                *shape,
                                &mut getter_or_dyn_accessor_props,
                            );
                            let mut lstack = vec![*shape];
                            let mut lseen = Vec::new();
                            while let Some(lcid) = lstack.pop() {
                                if lseen.contains(&lcid) || lseen.len() >= 16 {
                                    continue;
                                }
                                lseen.push(lcid);
                                match module.consts.get(lcid) {
                                    Some(Const::ObjectLiteral { keys, values }) => {
                                        for (&kc, &vc) in keys.iter().zip(values.iter()) {
                                            if let Some(Const::String(s)) = module.consts.get(kc)
                                                && !matches!(
                                                    module.consts.get(vc),
                                                    Some(Const::MethodRef {
                                                        kind: LitMethodKind::Getter
                                                            | LitMethodKind::Setter,
                                                        ..
                                                    })
                                                )
                                            {
                                                if is_num_const_id(module, vc) {
                                                    numeric_lit_inited_site_props.insert((iid, *s));
                                                } else {
                                                    non_numeric_site_props.insert((iid, *s));
                                                }
                                            }
                                        }
                                    }
                                    Some(Const::ArrayLiteral(items)) => {
                                        let mut pending_prop: Option<Sym> = None;
                                        for &ic in items {
                                            match module.consts.get(ic) {
                                                Some(Const::String(s))
                                                    if pending_prop.is_none() =>
                                                {
                                                    pending_prop = Some(*s);
                                                }
                                                Some(Const::MethodRef {
                                                    kind:
                                                        LitMethodKind::Getter | LitMethodKind::Setter,
                                                    ..
                                                }) => {
                                                    pending_prop = None;
                                                }
                                                _ => {
                                                    if let Some(ps) = pending_prop.take() {
                                                        if is_num_const_id(module, ic) {
                                                            numeric_lit_inited_site_props
                                                                .insert((iid, ps));
                                                        } else {
                                                            non_numeric_site_props
                                                                .insert((iid, ps));
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    Some(Const::LiteralBufferRef(inner)) => lstack.push(*inner),
                                    _ => {}
                                }
                            }
                        }
                        Op::Call { args, .. } => {
                            if let Some(ps) = self.reactive.param_sync_call(iid) {
                                match ps.key {
                                    FieldKey::Named(sname) => {
                                        if is_rung2 {
                                            self.record_site_prop_write(
                                                ps.recv_this,
                                                sname,
                                                ps.val,
                                                iid,
                                                &mut site_prop_writes,
                                                &mut unk_non_numeric_props,
                                            );
                                        }
                                    }
                                    FieldKey::AnyDynamic | FieldKey::AnyIndex => {
                                        mark_dst_mutated(
                                            fid,
                                            ps.recv_this,
                                            iid,
                                            &mut dyn_mutated_sites,
                                            &mut mutated_ns_classes,
                                        );
                                    }
                                }
                            }
                            if let SiteClass::Summary { name, .. } = self.compute_class(iid, true).0
                                && name.as_ref() == "Object.assign"
                                && args.len() >= 2
                            {
                                mark_dst_mutated(
                                    fid,
                                    args[0],
                                    iid,
                                    &mut dyn_mutated_sites,
                                    &mut mutated_ns_classes,
                                );
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        *self.dyn_key_writes.borrow_mut() = Some(DynKeyWriteIndex {
            lex_writes_by_site,
            unmapped_lex_writes,
            module_var_writes,
            mutated_ns_classes,
            site_prop_writes,
            non_numeric_site_props,
            numeric_lit_inited_site_props,
            unk_non_numeric_props,
            deleted_props,
            getter_or_dyn_accessor_props,
            has_any_dyn_accessor,
            dyn_mutated_sites,
            unsealed_numeric_builtins,
            ctor_inits_memo: RefCell::new(DetHashMap::default()),
        });
    }

    fn record_site_prop_write(
        &self,
        sobj: ValueId,
        sname: Sym,
        sval: ValueId,
        siid: InstId,
        site_prop_writes: &mut HashMap<(InstId, Sym), Vec<ValueId>>,
        unk_non_numeric_props: &mut HashSet<Sym>,
    ) {
        let p_obj = crate::names::peel_movs_fast(self.module, sobj);
        if let Some(ValueDef::Inst(diid)) = self.module.value(p_obj).map(|v| v.def)
            && matches!(
                self.module.inst(diid).map(|i| &i.op),
                Some(Op::AllocObject { .. } | Op::AllocArray { .. })
            )
        {
            push_write_slot(site_prop_writes.entry((diid, sname)).or_default(), sval);
            return;
        }
        let (eff_sites, has_unk) = {
            let oracle = self.oracle.borrow();
            let s_info = oracle.site_info_at(sobj, siid);
            let sites = if !s_info.sites.is_empty() {
                s_info.sites.clone()
            } else {
                ClosedDispatchOracle::known_sites_ignoring_unknown(&*oracle, sobj, siid)
                    .unwrap_or_default()
            };
            (sites, s_info.has_unknown)
        };
        for s in eff_sites.iter() {
            push_write_slot(site_prop_writes.entry((s, sname)).or_default(), sval);
        }
        let is_extra_numeric = {
            let pv = crate::names::peel_movs_fast(self.module, sval);
            matches!(
                self.module.value(pv).map(|v| v.def),
                Some(ValueDef::Inst(viid))
                    if matches!(
                        self.module.inst(viid).map(|i| &i.op),
                        Some(Op::GetResumeMode { .. })
                    ) || self.is_immutable_builtin_numeric_load(viid)
            )
        };
        if (has_unk || eff_sites.is_empty())
            && !is_extra_numeric
            && classify_dyn_prop_key(self.module, sval) != FieldKey::AnyIndex
        {
            unk_non_numeric_props.insert(sname);
        }
    }

    fn alloc_obj_unconditionally_inits_prop(
        &self,
        alloc_iid: InstId,
        prop: Sym,
        dw: &DynKeyWriteIndex,
    ) -> bool {
        if dw
            .numeric_lit_inited_site_props
            .contains(&(alloc_iid, prop))
        {
            return true;
        }
        let Some(alloc_inst) = self.module.inst(alloc_iid) else {
            return false;
        };
        let Some(alloc_res) = alloc_inst.result else {
            return false;
        };
        let Some(bb) = self.module.block(alloc_inst.block) else {
            return false;
        };
        let Some(pos) = bb.insts.iter().position(|&x| x == alloc_iid) else {
            return false;
        };
        for &niid in &bb.insts[pos + 1..] {
            let Some(ninst) = self.module.inst(niid) else {
                continue;
            };
            match &ninst.op {
                Op::StoreProp { object, name, .. } | Op::StoreOwnPropName { object, name, .. }
                    if *name == prop
                        && crate::names::peel_movs_fast(self.module, *object) == alloc_res =>
                {
                    return true;
                }
                Op::Call { .. }
                | Op::RequireModule { .. }
                | Op::Return { .. }
                | Op::Throw { .. }
                | Op::Branch { .. }
                | Op::CondBranch { .. }
                | Op::Switch(_)
                | Op::SuspendGenerator { .. } => return false,
                _ => {}
            }
        }
        false
    }

    fn callees_never_read_prop(&self, root_call: InstId, prop: Sym) -> bool {
        if self.call_resolution_incomplete(root_call) {
            return false;
        }
        let mut queue: VecDeque<FuncId> = VecDeque::new();
        let mut visited: Vec<FuncId> = Vec::new();
        let enqueue = |f: FuncId, q: &mut VecDeque<FuncId>, vis: &mut Vec<FuncId>| -> bool {
            if vis.contains(&f) {
                return true;
            }
            if vis.len() >= 8 {
                return false;
            }
            vis.push(f);
            q.push_back(f);
            true
        };

        for &f in self.callgraph.callees_of_call_at(root_call) {
            if !enqueue(f, &mut queue, &mut visited) {
                return false;
            }
        }
        if let Some(gs) = self.gap_edges.get(&root_call) {
            for &f in gs {
                if !enqueue(f, &mut queue, &mut visited) {
                    return false;
                }
            }
        }
        if visited.is_empty() {
            return false;
        }

        while let Some(cf) = queue.pop_front() {
            let Some(cfd) = self.module.func(cf) else {
                return false;
            };
            if cfd.is_external || cfd.blocks.is_empty() {
                return false;
            }
            for &b in &cfd.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    let Some(inst) = self.module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::LoadProp { name, .. } if *name == prop => return false,
                        Op::LoadPropDyn { key, .. } => {
                            if const_string_sym(self.module, *key).is_none_or(|s| s == prop) {
                                return false;
                            }
                        }
                        Op::LoadSuper {
                            key: SuperKey::Name(name),
                            ..
                        } if *name == prop => return false,
                        Op::LoadSuper {
                            key: SuperKey::Dynamic(_),
                            ..
                        }
                        | Op::CopyDataProps { .. }
                        | Op::CreateObjectWithExcludedKeys { .. } => return false,
                        Op::Call { .. } => {
                            let has_body = self.call_has_body_callee(iid);
                            let has_gap = self.gap_edges.contains_key(&iid);
                            if has_body || has_gap {
                                if self.call_resolution_incomplete(iid) {
                                    return false;
                                }
                                for &sub in self.callgraph.callees_of_call_at(iid) {
                                    if !enqueue(sub, &mut queue, &mut visited) {
                                        return false;
                                    }
                                }
                                if let Some(gs) = self.gap_edges.get(&iid) {
                                    for &sub in gs {
                                        if !enqueue(sub, &mut queue, &mut visited) {
                                            return false;
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        true
    }

    fn ctor_pre_prefix_safe(
        &self,
        ctor_fid: FuncId,
        entry_b: BlockId,
        stop: (BlockId, usize),
        this_aliases: &HashSet<ValueId>,
        prop: Sym,
    ) -> bool {
        let module = self.module;
        let Some(ctor_fd) = module.func(ctor_fid) else {
            return false;
        };
        let (stop_b, stop_pos) = stop;
        let is_this = |v: ValueId| -> bool {
            this_aliases.contains(&v)
                || this_aliases.contains(&crate::names::peel_movs_fast(module, v))
        };

        let mut reachable_pre: Vec<BlockId> = vec![entry_b];
        let mut bfs: VecDeque<BlockId> = VecDeque::from([entry_b]);
        while let Some(u) = bfs.pop_front() {
            if u == stop_b {
                continue;
            }
            for s in erek_ir::cfg::augmented_succs(module, ctor_fid, u) {
                if !reachable_pre.contains(&s) {
                    reachable_pre.push(s);
                    bfs.push_back(s);
                }
            }
        }
        // Keep `ctor_fd.blocks` declaration/RPO order so early flags (`this_passed_or_captured`)
        // conservatively cover every pre-stop instruction.
        let mut this_passed_or_captured = false;
        let mut check_calls: Vec<(InstId, bool, bool)> = Vec::new();
        for &b in &ctor_fd.blocks {
            if !reachable_pre.contains(&b) {
                continue;
            }
            let Some(bb) = module.block(b) else { continue };
            let slice = if b == stop_b {
                &bb.insts[..stop_pos.min(bb.insts.len())]
            } else {
                bb.insts.as_slice()
            };
            for &iid in slice {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::LoadProp { object, name } if *name == prop && is_this(*object) => {
                        return false;
                    }
                    Op::LoadPropDyn { object, key }
                        if is_this(*object)
                            && const_string_sym(module, *key).is_none_or(|s| s == prop) =>
                    {
                        return false;
                    }
                    Op::LoadSuper {
                        key: SuperKey::Name(name),
                        this_value,
                    } if *name == prop && is_this(*this_value) => {
                        return false;
                    }
                    Op::LoadSuper {
                        key: SuperKey::Dynamic(_),
                        this_value,
                    } if is_this(*this_value) => {
                        return false;
                    }
                    Op::CopyDataProps { dst, src } => {
                        if is_this(*src) || is_this(*dst) {
                            return false;
                        }
                    }
                    Op::CreateObjectWithExcludedKeys { obj, .. } if is_this(*obj) => {
                        return false;
                    }
                    Op::StoreProp { value, .. }
                    | Op::StoreOwnPropName { value, .. }
                    | Op::StorePropDyn { value, .. }
                    | Op::StoreOwnPropDyn { value, .. }
                    | Op::StorePropIdx { value, .. }
                    | Op::StoreOwnPropIdx { value, .. }
                    | Op::StorePrivate { value, .. }
                    | Op::DefinePrivate { value, .. }
                    | Op::StoreSuper { value, .. }
                    | Op::StoreGlobal { value, .. }
                    | Op::StoreGlobalRecord { value, .. }
                    | Op::TryStoreGlobal { value, .. }
                    | Op::StoreModuleVar { value, .. }
                    | Op::Throw { value } => {
                        if is_this(*value) {
                            return false;
                        }
                    }
                    Op::PutLexVar { value, .. } => {
                        if is_this(*value) {
                            this_passed_or_captured = true;
                        }
                    }
                    Op::Call { kind, .. } => {
                        let mut op_has_this = false;
                        inst.op.for_each_operand(|ov| {
                            if is_this(ov) {
                                op_has_this = true;
                            }
                        });
                        let is_super = matches!(
                            kind,
                            CallKind::Super | CallKind::SuperForwardAllArgs | CallKind::SuperSpread
                        );
                        if op_has_this && !is_super {
                            this_passed_or_captured = true;
                        }
                        check_calls.push((iid, op_has_this, is_super));
                    }
                    Op::SuspendGenerator { .. } | Op::ResumeGenerator { .. } => return false,
                    _ => {}
                }
            }
        }

        for (call_iid, op_has_this, is_super) in check_calls {
            if is_super {
                if self.call_resolution_incomplete(call_iid) {
                    return false;
                }
                if !self.callgraph.callees_of_call_at(call_iid).is_empty()
                    && !self.callees_never_read_prop(call_iid, prop)
                {
                    return false;
                }
                continue;
            }
            let has_internal =
                self.call_has_body_callee(call_iid) || self.gap_edges.contains_key(&call_iid);
            if (op_has_this || (this_passed_or_captured && has_internal))
                && !self.callees_never_read_prop(call_iid, prop)
            {
                return false;
            }
        }
        true
    }

    fn ctor_unconditionally_inits_prop(
        &self,
        root_ctor: FuncId,
        prop: Sym,
        dw: &DynKeyWriteIndex,
    ) -> bool {
        if let Some(&hit) = dw.ctor_inits_memo.borrow().get(&(root_ctor, prop)) {
            return hit;
        }
        let ans = self.ctor_unconditionally_inits_prop_uncached(root_ctor, prop);
        dw.ctor_inits_memo
            .borrow_mut()
            .insert((root_ctor, prop), ans);
        ans
    }

    fn ctor_unconditionally_inits_prop_uncached(&self, root_ctor: FuncId, prop: Sym) -> bool {
        let module = self.module;
        let mut work: Vec<(FuncId, u8)> = vec![(root_ctor, 0)];
        let mut seen: Vec<FuncId> = Vec::new();
        while let Some((ctor_fid, depth)) = work.pop() {
            if seen.contains(&ctor_fid) {
                return false;
            }
            seen.push(ctor_fid);
            let Some(ctor_fd) = module.func(ctor_fid) else {
                return false;
            };
            let Some(entry_b) = ctor_fd.entry() else {
                return false;
            };
            let ParamBinding::Precise {
                this_slot: Some(ts),
                ..
            } = param_binding(module, ctor_fid)
            else {
                return false;
            };
            let Some(&this_param) = ctor_fd.params.get(ts) else {
                return false;
            };
            let Some(dom) = erek_ir::cfg::DomTree::compute_augmented(module, ctor_fid) else {
                return false;
            };

            let mut ret_blocks: Vec<BlockId> = Vec::new();
            for &b in &ctor_fd.blocks {
                if !dom.is_reachable(b) {
                    continue;
                }
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    if let Some(inst) = module.inst(iid) {
                        match &inst.op {
                            Op::Return { .. } => {
                                if !ret_blocks.contains(&b) {
                                    ret_blocks.push(b);
                                }
                            }
                            Op::SuspendGenerator { .. } | Op::ResumeGenerator { .. } => {
                                return false;
                            }
                            _ => {}
                        }
                    }
                }
            }
            if ret_blocks.is_empty() {
                return false;
            }

            let inevitable_blocks: Vec<BlockId> = dom
                .rpo()
                .iter()
                .copied()
                .filter(|&b| {
                    !ctor_fd.try_regions.iter().any(|r| r.protected.contains(&b))
                        && ret_blocks.iter().all(|&rb| dom.dominates(b, rb))
                })
                .collect();
            if inevitable_blocks.is_empty() {
                return false;
            }

            let mut this_aliases: HashSet<ValueId> = HashSet::from([this_param]);
            let mut delegated_supers: Option<(BlockId, usize, Vec<FuncId>)> = None;
            let mut saw_super = false;

            for &b in &inevitable_blocks {
                let Some(bb) = module.block(b) else { continue };
                for (pos, &iid) in bb.insts.iter().enumerate() {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    if !saw_super
                        && let Op::Call { kind, .. } = &inst.op
                        && matches!(
                            kind,
                            CallKind::Super | CallKind::SuperForwardAllArgs | CallKind::SuperSpread
                        )
                    {
                        if self.call_resolution_incomplete(iid) {
                            return false;
                        }
                        saw_super = true;
                        if let Some(sr) = inst.result {
                            this_aliases.insert(sr);
                        }
                        let scs = self.callgraph.callees_of_call_at(iid);
                        if !scs.is_empty() {
                            delegated_supers = Some((b, pos, scs.to_vec()));
                        }
                    }
                }
            }

            let mut this_lex_slots: HashSet<(u32, u16)> = HashSet::new();
            let mut non_this_lex_slots: HashSet<(u32, u16)> = HashSet::new();
            let mut unknown_non_this_slots: HashSet<u16> = HashSet::new();
            for _ in 0..2 {
                for &b in dom.rpo() {
                    let Some(bb) = module.block(b) else { continue };
                    for &iid in &bb.insts {
                        let Some(inst) = module.inst(iid) else {
                            continue;
                        };
                        match &inst.op {
                            Op::Mov { src } => {
                                if this_aliases.contains(src)
                                    && let Some(r) = inst.result
                                {
                                    this_aliases.insert(r);
                                }
                            }
                            Op::Phi { entries } => {
                                if let Some(r) = inst.result
                                    && !entries.is_empty()
                                    && entries
                                        .iter()
                                        .all(|(_, inc)| *inc == r || this_aliases.contains(inc))
                                    && entries.iter().any(|(_, inc)| *inc != r)
                                {
                                    this_aliases.insert(r);
                                }
                            }
                            Op::PutLexVar {
                                slot, value, kind, ..
                            } if *kind != LexEnvKind::Patch => {
                                let pv = crate::names::peel_movs_fast(module, *value);
                                let is_t =
                                    this_aliases.contains(value) || this_aliases.contains(&pv);
                                let eids = self.lex_env_ids_at(iid);
                                if eids.is_empty() {
                                    if !is_t {
                                        unknown_non_this_slots.insert(*slot);
                                    }
                                } else {
                                    for &eid in eids {
                                        if is_t {
                                            this_lex_slots.insert((eid, *slot));
                                        } else {
                                            non_this_lex_slots.insert((eid, *slot));
                                        }
                                    }
                                }
                            }
                            Op::GetLexVar { slot, kind, .. } if *kind != LexEnvKind::Patch => {
                                if let Some(r) = inst.result {
                                    let eids = self.lex_env_ids_at(iid);
                                    if !eids.is_empty()
                                        && !unknown_non_this_slots.contains(slot)
                                        && eids.iter().all(|&eid| {
                                            this_lex_slots.contains(&(eid, *slot))
                                                && !non_this_lex_slots.contains(&(eid, *slot))
                                        })
                                    {
                                        this_aliases.insert(r);
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }

            // Reject constructors explicitly returning a non-`this` object (`return otherObj`).
            for &rb in &ret_blocks {
                let Some(rbb) = module.block(rb) else {
                    continue;
                };
                for &iid in &rbb.insts {
                    if let Some(Op::Return { value: Some(rv) }) = module.inst(iid).map(|i| &i.op) {
                        let prv = crate::names::peel_movs_fast(module, *rv);
                        let is_undef = match module.value(prv).map(|v| v.def) {
                            Some(ValueDef::Const(cid)) => {
                                matches!(module.consts.get(cid), Some(Const::Undefined))
                            }
                            Some(ValueDef::Inst(ciid)) => matches!(
                                module.inst(ciid).map(|i| &i.op),
                                Some(Op::LoadConst(cid))
                                    if matches!(module.consts.get(*cid), Some(Const::Undefined))
                            ),
                            _ => false,
                        };
                        if !is_undef && !this_aliases.contains(rv) && !this_aliases.contains(&prv) {
                            return false;
                        }
                    }
                }
            }

            let mut init_loc: Option<(BlockId, usize)> = None;
            'find_init: for &b in &inevitable_blocks {
                let Some(bb) = module.block(b) else { continue };
                for (pos, &iid) in bb.insts.iter().enumerate() {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    let matched_store = match &inst.op {
                        Op::StoreProp { object, name, .. }
                        | Op::StoreOwnPropName { object, name, .. }
                            if *name == prop =>
                        {
                            Some(*object)
                        }
                        Op::StorePropDyn { object, key, .. }
                        | Op::StoreOwnPropDyn { object, key, .. }
                            if const_string_sym(module, *key) == Some(prop) =>
                        {
                            Some(*object)
                        }
                        _ => None,
                    };
                    if let Some(obj) = matched_store {
                        let root = crate::names::peel_movs_fast(module, obj);
                        if this_aliases.contains(&obj) || this_aliases.contains(&root) {
                            init_loc = Some((b, pos));
                            break 'find_init;
                        }
                    }
                }
            }

            if let Some(init_stop) = init_loc {
                if !self.ctor_pre_prefix_safe(ctor_fid, entry_b, init_stop, &this_aliases, prop) {
                    return false;
                }
                continue;
            }

            let Some((sup_b, sup_pos, scs)) = delegated_supers else {
                return false;
            };
            if depth >= 4
                || !self.ctor_pre_prefix_safe(
                    ctor_fid,
                    entry_b,
                    (sup_b, sup_pos),
                    &this_aliases,
                    prop,
                )
            {
                return false;
            }
            for sc in scs {
                work.push((sc, depth + 1));
            }
        }
        true
    }

    /// Closed-caller, TDZ-const, and host-sealed-field-aware dynamic property-key
    /// classifier (`#98`).
    pub(super) fn classify_dyn_prop_key_precise(&self, key: ValueId) -> FieldKey {
        if let Some(hit) = self.dyn_key_memo.borrow().get(&key).copied() {
            return hit;
        }
        if self.in_path_replay {
            return classify_dyn_prop_key(self.module, key);
        }
        if let Some(sym) = const_string_sym(self.module, key) {
            let fk = FieldKey::Named(sym);
            self.dyn_key_memo.borrow_mut().insert(key, fk);
            return fk;
        }
        let module = self.module;
        let is_num_const = |cid: ConstId| -> bool {
            matches!(
                module.consts.get(cid),
                Some(
                    Const::Int8(_)
                        | Const::Int32(_)
                        | Const::Float32(_)
                        | Const::Number(_)
                        | Const::Int64(_)
                        | Const::UInt64(_)
                        | Const::BigInt(_)
                )
            )
        };
        let is_num_ty = |ty: &Ty| -> bool {
            matches!(
                ty,
                Ty::DynPrim(DynPrim::Number | DynPrim::BigInt)
                    | Ty::Static(
                        StaticTy::I8
                            | StaticTy::U8
                            | StaticTy::I16
                            | StaticTy::U16
                            | StaticTy::I32
                            | StaticTy::U32
                            | StaticTy::I64
                            | StaticTy::U64
                            | StaticTy::F32
                            | StaticTy::F64
                    )
            )
        };

        let mut stack: Vec<(ValueId, u8)> = vec![(key, 0u8)];
        let mut visited: DetHashSet<ValueId> = DetHashSet::default();
        let mut all_numeric = true;

        while let Some((raw_v, param_depth)) = stack.pop() {
            let v = crate::names::peel_movs_fast(module, raw_v);
            if visited.contains(&v) {
                continue;
            }
            if visited.len() >= 512 {
                all_numeric = false;
                break;
            }
            visited.insert(v);
            let Some(val) = module.value(v) else {
                all_numeric = false;
                break;
            };
            if is_num_ty(&val.ty) {
                continue;
            }
            match val.def {
                ValueDef::Const(cid) => {
                    if !is_num_const(cid) {
                        all_numeric = false;
                        break;
                    }
                }
                ValueDef::Inst(iid) => {
                    let Some(inst) = module.inst(iid) else {
                        all_numeric = false;
                        break;
                    };
                    match &inst.op {
                        Op::LoadConst(cid) => {
                            if !is_num_const(*cid) {
                                all_numeric = false;
                                break;
                            }
                        }
                        Op::GetResumeMode { .. }
                        | Op::UnaryOp {
                            op:
                                UnOp::Minus
                                | UnOp::BitNot
                                | UnOp::Inc
                                | UnOp::Dec
                                | UnOp::ToNumber
                                | UnOp::ToNumeric,
                            ..
                        } => {}
                        Op::BinaryOp { op, lhs, rhs } => match op {
                            BinOp::Add => {
                                stack.push((*lhs, param_depth));
                                stack.push((*rhs, param_depth));
                            }
                            BinOp::Sub
                            | BinOp::Mul
                            | BinOp::Div
                            | BinOp::Mod
                            | BinOp::Exp
                            | BinOp::Shl
                            | BinOp::Shr
                            | BinOp::Ashr
                            | BinOp::BitAnd
                            | BinOp::BitOr
                            | BinOp::BitXor => {}
                        },
                        Op::Phi { entries } => {
                            if entries.is_empty() {
                                all_numeric = false;
                                break;
                            }
                            let mut any_base_arm = false;
                            for (_, inc) in entries {
                                if is_induction_step_of(module, *inc, v) {
                                    continue;
                                }
                                any_base_arm = true;
                                stack.push((*inc, param_depth));
                            }
                            if !any_base_arm {
                                all_numeric = false;
                                break;
                            }
                        }
                        Op::GetLexVar {
                            env,
                            level,
                            slot,
                            kind,
                        } => {
                            if *kind == LexEnvKind::Patch
                                || !has_tdz_hole_guard_in_block(module, iid, v)
                            {
                                all_numeric = false;
                                break;
                            }
                            let es_vec: Vec<InstId> = if self.explicit_lex_env.has_explicit_ssa()
                                || env.as_value().is_some()
                            {
                                let resolved = self.resolve_lex_env_sites(iid, *env, *level);
                                if resolved.has_unknown {
                                    Vec::new()
                                } else {
                                    resolved.sites.iter().collect()
                                }
                            } else {
                                self.static_lex_env.explicit_sites_at(iid).to_vec()
                            };
                            let es_list = es_vec.as_slice();
                            if es_list.is_empty() || es_list.len() > 4 {
                                all_numeric = false;
                                break;
                            }
                            self.ensure_closed_dispatch();
                            self.ensure_dyn_key_writes();
                            let unsealed_env =
                                self.closed_dispatch.borrow().as_ref().is_none_or(|cd| {
                                    es_list.iter().any(|es| {
                                        cd.unsealed_lex_env_sites().contains(es)
                                            || self.explicit_lex_env.is_site_non_lex_escaped(*es)
                                    })
                                });
                            if unsealed_env {
                                all_numeric = false;
                                break;
                            }
                            let owner_cid = self
                                .links
                                .inst_func(module, iid)
                                .and_then(|f| self.links.func_class(f));
                            let writes_opt: Option<Vec<ValueId>> = {
                                let dw_borrow = self.dyn_key_writes.borrow();
                                match dw_borrow.as_ref() {
                                    None => None,
                                    Some(dw) => {
                                        if dw
                                            .unmapped_lex_writes
                                            .contains(&(owner_cid, *slot, *kind))
                                        {
                                            None
                                        } else {
                                            let mut acc = Vec::new();
                                            let mut over = false;
                                            for &es in es_list {
                                                if let Some(ws) =
                                                    dw.lex_writes_by_site.get(&(es, *slot, *kind))
                                                {
                                                    acc.extend_from_slice(ws);
                                                    if acc.len() > MAX_TRACKED_WRITES {
                                                        over = true;
                                                        break;
                                                    }
                                                }
                                            }
                                            if over || acc.is_empty() {
                                                None
                                            } else {
                                                Some(acc)
                                            }
                                        }
                                    }
                                }
                            };
                            let Some(writes) = writes_opt else {
                                all_numeric = false;
                                break;
                            };
                            if visited.len() == 1 && stack.is_empty() {
                                let first_sym = const_string_sym(module, writes[0]);
                                if let Some(s0) = first_sym
                                    && writes[1..]
                                        .iter()
                                        .all(|&wv| const_string_sym(module, wv) == Some(s0))
                                {
                                    let fk = FieldKey::Named(s0);
                                    self.dyn_key_memo.borrow_mut().insert(key, fk);
                                    return fk;
                                }
                            }
                            for wv in writes {
                                stack.push((wv, param_depth));
                            }
                        }
                        Op::LoadModuleVar { index, kind } => {
                            if !has_tdz_hole_guard_in_block(module, iid, v) {
                                all_numeric = false;
                                break;
                            }
                            let Some(f_cid) = self.links.inst_class(module, iid) else {
                                all_numeric = false;
                                break;
                            };
                            let mut target_slots: Vec<(ClassId, u32)> = Vec::new();
                            if kind.is_local() {
                                target_slots.push((f_cid, *index));
                            } else if let Some(ext) = self.links.external_load(f_cid, *index) {
                                for sr in &ext.slots {
                                    target_slots.push((sr.class_id, sr.slot));
                                }
                                if !ext.external_imports.is_empty() {
                                    target_slots.clear();
                                }
                            }
                            if target_slots.is_empty() || target_slots.len() > 4 {
                                all_numeric = false;
                                break;
                            }
                            self.ensure_dyn_key_writes();
                            let writes_opt: Option<Vec<ValueId>> = {
                                let dw_borrow = self.dyn_key_writes.borrow();
                                match dw_borrow.as_ref() {
                                    None => None,
                                    Some(dw) => {
                                        if target_slots
                                            .iter()
                                            .any(|(c, _)| dw.mutated_ns_classes.contains(c))
                                        {
                                            None
                                        } else {
                                            let mut acc = Vec::new();
                                            let mut over = false;
                                            for ts in &target_slots {
                                                if let Some(ws) = dw.module_var_writes.get(ts) {
                                                    acc.extend_from_slice(ws);
                                                    if acc.len() > MAX_TRACKED_WRITES {
                                                        over = true;
                                                        break;
                                                    }
                                                }
                                            }
                                            if over || acc.is_empty() {
                                                None
                                            } else {
                                                Some(acc)
                                            }
                                        }
                                    }
                                }
                            };
                            let Some(writes) = writes_opt else {
                                all_numeric = false;
                                break;
                            };
                            if visited.len() == 1 && stack.is_empty() {
                                let first_sym = const_string_sym(module, writes[0]);
                                if let Some(s0) = first_sym
                                    && writes[1..]
                                        .iter()
                                        .all(|&wv| const_string_sym(module, wv) == Some(s0))
                                {
                                    let fk = FieldKey::Named(s0);
                                    self.dyn_key_memo.borrow_mut().insert(key, fk);
                                    return fk;
                                }
                            }
                            for wv in writes {
                                stack.push((wv, param_depth));
                            }
                        }
                        Op::LoadProp { object, name } => {
                            if self.is_immutable_builtin_numeric_load(iid) {
                                continue;
                            }
                            if !matches!(*self.oracle.borrow(), Oracle::Rung2(..)) {
                                all_numeric = false;
                                break;
                            }
                            let info = self.oracle.borrow().site_info_at(*object, iid);
                            if info.has_unknown || info.sites.is_empty() || info.sites.len() > 128 {
                                all_numeric = false;
                                break;
                            }
                            self.ensure_dyn_key_writes();
                            let sites_host_sealed = {
                                let oracle_ref = self.oracle.borrow();
                                info.sites.iter().all(|s| {
                                    ClosedDispatchOracle::site_may_escape_to_host(&*oracle_ref, s)
                                        == Some(false)
                                })
                            };
                            if !sites_host_sealed {
                                all_numeric = false;
                                break;
                            }
                            let writes_opt: Option<Vec<ValueId>> = {
                                let dw_borrow = self.dyn_key_writes.borrow();
                                match dw_borrow.as_ref() {
                                    None => None,
                                    Some(dw) => {
                                        if dw.has_any_dyn_accessor
                                            || dw.deleted_props.contains(name)
                                            || dw.getter_or_dyn_accessor_props.contains(name)
                                            || dw.unk_non_numeric_props.contains(name)
                                            || info.sites.iter().any(|s| {
                                                dw.dyn_mutated_sites.contains(&s)
                                                    || dw
                                                        .non_numeric_site_props
                                                        .contains(&(s, *name))
                                            })
                                        {
                                            None
                                        } else {
                                            let all_inited = info.sites.iter().all(|s| {
                                                match module.inst(s).map(|i| &i.op) {
                                                    Some(Op::Call {
                                                        kind: CallKind::New,
                                                        ..
                                                    }) => {
                                                        !self.call_resolution_incomplete(s) && {
                                                            let cals =
                                                                self.callgraph.callees_of_call_at(s);
                                                            !cals.is_empty()
                                                                && cals.iter().all(|&cf| {
                                                                    self.ctor_unconditionally_inits_prop(
                                                                        cf, *name, dw,
                                                                    )
                                                                })
                                                        }
                                                    }
                                                    Some(Op::AllocObject { .. }) => {
                                                        self.alloc_obj_unconditionally_inits_prop(
                                                            s, *name, dw,
                                                        )
                                                    }
                                                    _ => false,
                                                }
                                            });
                                            if !all_inited {
                                                None
                                            } else {
                                                let mut acc = Vec::new();
                                                let mut over = false;
                                                for s in info.sites.iter() {
                                                    if let Some(ws) =
                                                        dw.site_prop_writes.get(&(s, *name))
                                                    {
                                                        for &wv in ws {
                                                            if !acc.contains(&wv) {
                                                                acc.push(wv);
                                                                if acc.len() > MAX_TRACKED_WRITES {
                                                                    over = true;
                                                                    break;
                                                                }
                                                            }
                                                        }
                                                        if over {
                                                            break;
                                                        }
                                                    }
                                                }
                                                let all_lit_num = info.sites.iter().all(|s| {
                                                    dw.numeric_lit_inited_site_props
                                                        .contains(&(s, *name))
                                                });
                                                if over || (acc.is_empty() && !all_lit_num) {
                                                    None
                                                } else {
                                                    Some(acc)
                                                }
                                            }
                                        }
                                    }
                                }
                            };
                            let Some(writes) = writes_opt else {
                                all_numeric = false;
                                break;
                            };
                            for wv in writes {
                                stack.push((wv, param_depth));
                            }
                        }
                        Op::Call {
                            callee, args, kind, ..
                        } if !matches!(kind, CallKind::New | CallKind::NewSpread) => {
                            if self.call_has_body_callee(iid) {
                                all_numeric = false;
                                break;
                            }
                            let p_cal = crate::names::peel_movs_fast(module, *callee);
                            let root_sym_opt = match module.value(p_cal).map(|v| v.def) {
                                Some(ValueDef::Inst(liid)) => {
                                    match module.inst(liid).map(|i| &i.op) {
                                        Some(Op::LoadProp { object: b_obj, .. }) => {
                                            let pb = crate::names::peel_movs_fast(module, *b_obj);
                                            match module.value(pb).map(|v| v.def) {
                                                Some(ValueDef::Inst(biid)) => {
                                                    match module.inst(biid).map(|i| &i.op) {
                                                        Some(Op::TryGetGlobal { name, .. }) => {
                                                            Some(*name)
                                                        }
                                                        Some(Op::LoadProp { object: go, name })
                                                            if is_global_object(module, *go) =>
                                                        {
                                                            Some(*name)
                                                        }
                                                        _ => None,
                                                    }
                                                }
                                                _ => None,
                                            }
                                        }
                                        _ => None,
                                    }
                                }
                                _ => None,
                            };
                            let Some(root_sym) = root_sym_opt else {
                                all_numeric = false;
                                break;
                            };
                            if !matches!(
                                module.sym.resolve(root_sym),
                                Some("Math" | "Date" | "Number")
                            ) {
                                all_numeric = false;
                                break;
                            }
                            self.ensure_dyn_key_writes();
                            let unsealed =
                                self.dyn_key_writes.borrow().as_ref().is_none_or(|dw| {
                                    dw.unsealed_numeric_builtins.contains(&root_sym)
                                });
                            if unsealed {
                                all_numeric = false;
                                break;
                            }
                            let Some(caller_fid) = self.links.inst_func(module, iid) else {
                                all_numeric = false;
                                break;
                            };
                            let cands = callee_name_candidates_indexed_with_rules(
                                module,
                                &self.links,
                                Some(&self.prop_stores),
                                self.name_rules(),
                                caller_fid,
                                *callee,
                            );
                            if cands.is_empty()
                                || !cands
                                    .iter()
                                    .all(|c| is_pure_numeric_builtin_name(c, args.len()))
                            {
                                all_numeric = false;
                                break;
                            }
                        }
                        _ => {
                            all_numeric = false;
                            break;
                        }
                    }
                }
                ValueDef::Param(_) => {
                    if param_depth >= 6 {
                        all_numeric = false;
                        break;
                    }
                    self.ensure_param_owner();
                    let owner_opt = self
                        .param_owner
                        .borrow()
                        .as_ref()
                        .and_then(|m| m.get(&v).copied());
                    let Some((fid, slot)) = owner_opt else {
                        all_numeric = false;
                        break;
                    };
                    if self.oracle.borrow().is_func_externally_invocable(fid)
                        || Some(fid) == self.harness.fid
                        || self.param_seeds.iter().any(|(sf, _)| *sf == fid)
                    {
                        all_numeric = false;
                        break;
                    }
                    let ParamBinding::Precise {
                        this_slot,
                        formal_base,
                    } = param_binding(module, fid)
                    else {
                        all_numeric = false;
                        break;
                    };
                    if this_slot == Some(slot) || slot < formal_base {
                        all_numeric = false;
                        break;
                    }
                    let base_callers = self.callgraph.callers_of(fid);
                    let gap_callers = self
                        .rev_gap_call_insts
                        .get(&fid)
                        .map_or(&[][..], Vec::as_slice);
                    if (base_callers.is_empty() && gap_callers.is_empty())
                        || base_callers.len().saturating_add(gap_callers.len()) > 256
                    {
                        all_numeric = false;
                        break;
                    }
                    let arg_idx = slot - formal_base;
                    let mut any_non_self_caller = false;
                    let mut seen_callers: Vec<InstId> =
                        Vec::with_capacity(base_callers.len() + gap_callers.len());
                    for &call_iid in base_callers.iter().chain(gap_callers.iter()) {
                        if seen_callers.contains(&call_iid) {
                            continue;
                        }
                        seen_callers.push(call_iid);
                        if let Some(lf) = self.reactive.lazy_create_at(call_iid) {
                            let is_gd_idx = lf.get_data_funcs.contains(&fid) && arg_idx == 0;
                            let is_gen_idx = arg_idx == 1
                                && (lf.unpaired_gen_funcs.contains(&fid)
                                    || lf
                                        .paired_pop
                                        .and_then(|pi| self.reactive.lazy_pop_at(pi))
                                        .is_some_and(|p| p.gen_funcs.contains(&fid)));
                            if is_gd_idx || is_gen_idx {
                                any_non_self_caller = true;
                                continue;
                            }
                            all_numeric = false;
                            break;
                        }
                        if let Some(lp) = self.reactive.lazy_pop_at(call_iid) {
                            if lp.gen_funcs.contains(&fid) && arg_idx == 1 {
                                any_non_self_caller = true;
                                continue;
                            }
                            all_numeric = false;
                            break;
                        }
                        if let Some(fe) = self.reactive.foreach_update_at(call_iid) {
                            if fe.gen_funcs.contains(&fid) && arg_idx == 1 {
                                any_non_self_caller = true;
                                continue;
                            }
                            all_numeric = false;
                            break;
                        }
                        if let Some(rc) = self.reactive.render_closure_at(call_iid) {
                            if rc.kind == RenderClosureKind::ObserveComponent
                                && rc.cb_funcs.contains(&fid)
                                && arg_idx == 0
                            {
                                any_non_self_caller = true;
                                continue;
                            }
                            all_numeric = false;
                            break;
                        }
                        if self.reactive.declare_watch_at(call_iid).is_some()
                            || self.gap_edges.contains_key(&call_iid)
                            || self.reactive.is_animate_to_call(call_iid)
                        {
                            all_numeric = false;
                            break;
                        }
                        let Some(Op::Call {
                            args,
                            kind:
                                CallKind::Direct
                                | CallKind::Dynamic
                                | CallKind::New
                                | CallKind::Super
                                | CallKind::SuperArrow
                                | CallKind::ClassInit,
                            ..
                        }) = module.inst(call_iid).map(|i| &i.op)
                        else {
                            all_numeric = false;
                            break;
                        };
                        let Some(&av) = args.get(arg_idx) else {
                            all_numeric = false;
                            break;
                        };
                        if crate::names::peel_movs_fast(module, av) != v {
                            any_non_self_caller = true;
                        }
                        stack.push((av, param_depth + 1));
                    }
                    if !all_numeric || !any_non_self_caller {
                        all_numeric = false;
                        break;
                    }
                }
                ValueDef::ExceptionParam(_) => {
                    all_numeric = false;
                    break;
                }
            }
        }

        let fk = if all_numeric && !visited.is_empty() {
            FieldKey::AnyIndex
        } else {
            FieldKey::AnyDynamic
        };
        self.dyn_key_memo.borrow_mut().insert(key, fk);
        fk
    }
}
