//! Carrier propagation, prototype/accessor attachment, mutator-cone instance
//! sealing, and callable/wrapper escape classification (Passes 2–4; `#97`).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use erek_ir::op::SuperKey;
use erek_ir::{
    CallKind, ClassId, FuncId, FunctionKind, InstId, LexEnvKind, Module, Op, Sym, ValueDef, ValueId,
};

use super::ClosedDispatchOracle;
use super::eval::{
    ClosedClassInfo, ClosedObjLitInfo, MAX_CLOSED_PROV, edge_is_pruned_exceptional,
    is_definitely_primitive_val, is_fresh_plain_alloc_val, is_nullish_const_val,
    is_object_or_reflect_global, peel_closure_func_val, peel_method_or_closure_func,
};
use super::harvest::{AccessorAttachCand, ApplyCallSite, ClosedHarvest, MemberAttachCand};
use super::pta_sealing::{compute_pta_mutated_sites, is_proxy_callee};
use super::reactive_sealing::{
    caller_escapes_call_result, func_escaped_as_val_for_ret, is_bound_declare_watch_cb_operand,
    is_non_mutating_clean_builtin_call, is_non_mutating_reactive_call,
    is_safe_view_render_class_arg,
};
use crate::callgraph::CallGraph;
use crate::callgraph::reactive::ReactiveModelIndex;
use crate::control::CoroutineIndex;
use crate::dataflow::callable::{
    FuncBitSet, ParamBinding, classify_dyn_prop_key, definitely_not_callable, param_binding,
};
use crate::dataflow::heap::{FieldKey, peel_movs};
use crate::dataflow::ifds::CallGraphOracle;
use crate::dataflow::lex_env::StaticLexEnvIndex;
use crate::module_link::{ModuleLinkTable, ModuleSlotRef};

#[expect(
    clippy::too_many_arguments,
    reason = "internal pipeline stage taking owned Pass-1 tables and returning ClosedHarvest"
)]
pub(super) fn seal_carriers_and_instances(
    module: &Module,
    links: &ModuleLinkTable,
    static_lex_env: &StaticLexEnvIndex,
    _coroutines: &CoroutineIndex,
    reactive: &ReactiveModelIndex,
    callgraph: &CallGraph,
    oracle: &dyn ClosedDispatchOracle,
    harness_fid: Option<FuncId>,
    has_dyn_global_store: bool,
    func_entry_inst: Vec<Option<InstId>>,
    this_param_of: Vec<Option<ValueId>>,
    mut classes: Vec<ClosedClassInfo>,
    class_by_inst: Vec<Option<u32>>,
    mut method_owner: Vec<Option<(u32, bool)>>,
    mut method_sym_of: Vec<Option<Sym>>,
    ctor_owner: Vec<Option<u32>>,
    mut obj_lits: BTreeMap<InstId, ClosedObjLitInfo>,
    lex_stores: BTreeMap<(u32, u16), Vec<(FuncId, ValueId)>>,
    lex_explicit_readers: HashMap<(InstId, u16), Vec<(FuncId, ValueId)>>,
    unsealed_lex_env_sites: HashSet<InstId>,
    unmapped_lex_put_classes: HashSet<ClassId>,
    mod_slot_keys: BTreeSet<ModuleSlotRef>,
    global_written_syms: HashSet<Sym>,
    mut open_callable_written_base: HashSet<Sym>,
    mut all_named_stores: Vec<(FuncId, ValueId, Sym, ValueId)>,
    proto_loads_cand: Vec<(FuncId, InstId, ValueId, ValueId)>,
    mut member_attach_cands: Vec<MemberAttachCand>,
    mut accessor_attach_cands: Vec<AccessorAttachCand>,
    mut attached_accessor_funcs: Vec<FuncId>,
    func_sync_returns: Vec<Vec<ValueId>>,
    func_ret_nullish_only: Vec<bool>,
    func_is_async_or_gen: Vec<bool>,
    func_has_variadic: Vec<bool>,
    apply_calls: Vec<ApplyCallSite>,
) -> ClosedHarvest {
    let n_funcs = module.functions.len();
    let n_classes = classes.len();

    let mut sealed_proto_loads: HashMap<InstId, u32> = HashMap::new();
    let mut class_attach_insts: HashSet<InstId> = HashSet::new();
    let mut static_written: Vec<HashSet<Sym>> = vec![HashSet::new(); n_classes];
    let mut ctor_new_calls: Vec<Vec<InstId>> = vec![Vec::new(); n_classes];
    let mut val_cls: HashMap<ValueId, Vec<u32>> = HashMap::new();

    if n_classes > 0 || !obj_lits.is_empty() {
        let mut lex_cls: HashMap<(u32, u16), Vec<u32>> = HashMap::new();
        let mut mod_cls: HashMap<ModuleSlotRef, Vec<u32>> = HashMap::new();
        let mut val_lit: HashMap<ValueId, Vec<InstId>> = HashMap::new();
        let mut lex_lit: HashMap<(u32, u16), Vec<InstId>> = HashMap::new();
        let mut mod_lit: HashMap<ModuleSlotRef, Vec<InstId>> = HashMap::new();
        let mut lit_forwarded_call_args: HashSet<(InstId, usize)> = HashSet::new();
        let mut overflow_cls: HashSet<u32> = HashSet::new();
        let mut overflow_lit: HashSet<InstId> = HashSet::new();

        for (fi, owner_opt) in method_owner.iter().enumerate() {
            if let Some((cidx, true)) = *owner_opt
                && let Some(tp) = this_param_of.get(fi).copied().flatten()
            {
                val_cls.entry(tp).or_default().push(cidx);
            }
        }
        for (iid_idx, c_opt) in class_by_inst.iter().enumerate() {
            if let Some(cidx) = *c_opt
                && let Some(res) = module
                    .inst(InstId::new(iid_idx as u32))
                    .and_then(|i| i.result)
            {
                val_cls.entry(res).or_default().push(cidx);
            }
        }
        for &lit_iid in obj_lits.keys() {
            if let Some(res) = module.inst(lit_iid).and_then(|i| i.result) {
                val_lit.entry(res).or_default().push(lit_iid);
            }
        }

        let push_cls = |dst: &mut Vec<u32>, c: u32, ovf: &mut HashSet<u32>, changed: &mut bool| {
            if !dst.contains(&c) {
                if dst.len() < MAX_CLOSED_PROV {
                    dst.push(c);
                    *changed = true;
                } else if ovf.insert(c) {
                    *changed = true;
                }
            }
        };
        let push_lit =
            |dst: &mut Vec<InstId>, l: InstId, ovf: &mut HashSet<InstId>, changed: &mut bool| {
                if !dst.contains(&l) {
                    if dst.len() < MAX_CLOSED_PROV {
                        dst.push(l);
                        *changed = true;
                    } else if ovf.insert(l) {
                        *changed = true;
                    }
                }
            };

        let mut carrier_insts: Vec<(FuncId, InstId)> = Vec::new();
        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == harness_fid || fd.blocks.is_empty() {
                continue;
            }
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    let is_carrier = match &inst.op {
                        Op::Mov { .. } | Op::Phi { .. } | Op::LoadModuleVar { .. } => {
                            inst.result.is_some()
                        }
                        Op::GetLexVar { kind, .. } => {
                            *kind != LexEnvKind::Patch && inst.result.is_some()
                        }
                        Op::PutLexVar { kind, .. } => *kind != LexEnvKind::Patch,
                        Op::StoreModuleVar { .. } => true,
                        Op::Call {
                            args,
                            kind:
                                CallKind::Direct
                                | CallKind::Dynamic
                                | CallKind::New
                                | CallKind::Super
                                | CallKind::SuperArrow,
                            ..
                        } => !args.is_empty(),
                        _ => false,
                    };
                    if is_carrier {
                        carrier_insts.push((fid, iid));
                    }
                }
            }
        }

        const MAX_CARRIER_PASSES: usize = 64;
        let mut pass = 0usize;
        let mut carrier_capped = false;
        loop {
            let mut carrier_changed = false;
            for &(fid, iid) in &carrier_insts {
                let fi = fid.index();
                let Some(fd) = module.func(fid) else {
                    continue;
                };
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::Mov { src } => {
                        if let Some(r) = inst.result {
                            if let Some(cs) = val_cls.get(src).cloned() {
                                let dst = val_cls.entry(r).or_default();
                                for c in cs {
                                    push_cls(dst, c, &mut overflow_cls, &mut carrier_changed);
                                }
                            }
                            if let Some(ls) = val_lit.get(src).cloned() {
                                let dst = val_lit.entry(r).or_default();
                                for l in ls {
                                    push_lit(dst, l, &mut overflow_lit, &mut carrier_changed);
                                }
                            }
                        }
                    }
                    Op::Phi { entries } => {
                        if let Some(r) = inst.result {
                            let mut c_acc = Vec::new();
                            let mut l_acc = Vec::new();
                            let mut dummy = false;
                            for (edge, inc) in entries {
                                if edge_is_pruned_exceptional(module, edge) {
                                    continue;
                                }
                                if let Some(cs) = val_cls.get(inc) {
                                    for &c in cs {
                                        push_cls(&mut c_acc, c, &mut overflow_cls, &mut dummy);
                                    }
                                }
                                if let Some(ls) = val_lit.get(inc) {
                                    for &l in ls {
                                        push_lit(&mut l_acc, l, &mut overflow_lit, &mut dummy);
                                    }
                                }
                            }
                            if !c_acc.is_empty() {
                                let dst = val_cls.entry(r).or_default();
                                for c in c_acc {
                                    push_cls(dst, c, &mut overflow_cls, &mut carrier_changed);
                                }
                            }
                            if !l_acc.is_empty() {
                                let dst = val_lit.entry(r).or_default();
                                for l in l_acc {
                                    push_lit(dst, l, &mut overflow_lit, &mut carrier_changed);
                                }
                            }
                        }
                    }
                    Op::PutLexVar {
                        slot, value, kind, ..
                    } if *kind != LexEnvKind::Patch => {
                        for &eid in static_lex_env.env_ids_at(iid) {
                            if let Some(cs) = val_cls.get(value) {
                                let dst = lex_cls.entry((eid, *slot)).or_default();
                                for &c in cs {
                                    push_cls(dst, c, &mut overflow_cls, &mut carrier_changed);
                                }
                            }
                            if let Some(ls) = val_lit.get(value) {
                                let dst = lex_lit.entry((eid, *slot)).or_default();
                                for &l in ls {
                                    push_lit(dst, l, &mut overflow_lit, &mut carrier_changed);
                                }
                            }
                        }
                    }
                    Op::GetLexVar { slot, kind, .. } if *kind != LexEnvKind::Patch => {
                        if let Some(r) = inst.result {
                            for &eid in static_lex_env.env_ids_at(iid) {
                                if let Some(cs) = lex_cls.get(&(eid, *slot)) {
                                    let dst = val_cls.entry(r).or_default();
                                    for &c in cs {
                                        push_cls(dst, c, &mut overflow_cls, &mut carrier_changed);
                                    }
                                }
                                if let Some(ls) = lex_lit.get(&(eid, *slot)) {
                                    let dst = val_lit.entry(r).or_default();
                                    for &l in ls {
                                        push_lit(dst, l, &mut overflow_lit, &mut carrier_changed);
                                    }
                                }
                            }
                        }
                    }
                    Op::StoreModuleVar { index, value } => {
                        let sr = ModuleSlotRef {
                            class_id: fd.class_id,
                            slot: *index,
                        };
                        if let Some(cs) = val_cls.get(value) {
                            let dst = mod_cls.entry(sr).or_default();
                            for &c in cs {
                                push_cls(dst, c, &mut overflow_cls, &mut carrier_changed);
                            }
                        }
                        if let Some(ls) = val_lit.get(value) {
                            let dst = mod_lit.entry(sr).or_default();
                            for &l in ls {
                                push_lit(dst, l, &mut overflow_lit, &mut carrier_changed);
                            }
                        }
                    }
                    Op::LoadModuleVar { index, kind } => {
                        if let Some(r) = inst.result {
                            if kind.is_local() {
                                let sr = ModuleSlotRef {
                                    class_id: fd.class_id,
                                    slot: *index,
                                };
                                if let Some(cs) = mod_cls.get(&sr) {
                                    let dst = val_cls.entry(r).or_default();
                                    for &c in cs {
                                        push_cls(dst, c, &mut overflow_cls, &mut carrier_changed);
                                    }
                                }
                                if let Some(ls) = mod_lit.get(&sr) {
                                    let dst = val_lit.entry(r).or_default();
                                    for &l in ls {
                                        push_lit(dst, l, &mut overflow_lit, &mut carrier_changed);
                                    }
                                }
                            } else if let Some(t) = links.external_load(fd.class_id, *index) {
                                for sr in &t.slots {
                                    if let Some(cs) = mod_cls.get(sr) {
                                        let dst = val_cls.entry(r).or_default();
                                        for &c in cs {
                                            push_cls(
                                                dst,
                                                c,
                                                &mut overflow_cls,
                                                &mut carrier_changed,
                                            );
                                        }
                                    }
                                    if let Some(ls) = mod_lit.get(sr) {
                                        let dst = val_lit.entry(r).or_default();
                                        for &l in ls {
                                            push_lit(
                                                dst,
                                                l,
                                                &mut overflow_lit,
                                                &mut carrier_changed,
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                    Op::Call {
                        callee,
                        this,
                        args,
                        kind:
                            kind @ (CallKind::Direct
                            | CallKind::Dynamic
                            | CallKind::New
                            | CallKind::Super
                            | CallKind::SuperArrow),
                    } => {
                        if reactive.is_observed_decorator_call(iid)
                            && let Some(r) = inst.result
                            && let [arg0] = args.as_slice()
                            && let Some(cs) = val_cls.get(arg0).cloned()
                        {
                            let dst = val_cls.entry(r).or_default();
                            for c in cs {
                                push_cls(dst, c, &mut overflow_cls, &mut carrier_changed);
                            }
                        }
                        let mut resolved_cals: Vec<FuncId> =
                            callgraph.callees_of_call_at(iid).to_vec();
                        if resolved_cals.is_empty()
                            && *kind == CallKind::New
                            && let Some(cs) = val_cls.get(callee)
                            && !cs.is_empty()
                        {
                            for &c in cs {
                                if let Some(cls) = classes.get(c as usize)
                                    && !resolved_cals.contains(&cls.ctor)
                                {
                                    resolved_cals.push(cls.ctor);
                                }
                            }
                        }
                        let cals_internal_ok = !resolved_cals.is_empty()
                            && resolved_cals.iter().all(|&cf| {
                                Some(cf) != harness_fid
                                    && !func_has_variadic[cf.index()]
                                    && matches!(
                                        param_binding(module, cf),
                                        ParamBinding::Precise { .. }
                                    )
                                    && module.func(cf).is_some_and(|cfd| {
                                        !cfd.is_external && !cfd.blocks.is_empty()
                                    })
                            });
                        let call_target_closed = cals_internal_ok
                            && (callgraph
                                .edge_at(iid)
                                .is_some_and(|e| e.resolution_complete)
                                || (*kind == CallKind::New
                                    && val_cls.get(callee).is_some_and(|cs| {
                                        !cs.is_empty()
                                            && cs.iter().all(|&c| {
                                                classes.get(c as usize).is_some_and(|cls| {
                                                    cls.ctor_self_well_behaved
                                                        && resolved_cals.contains(&cls.ctor)
                                                })
                                            })
                                    }))
                                || (matches!(kind, CallKind::Direct | CallKind::Dynamic)
                                    && this.is_some()
                                    && (ctor_owner[fi].is_some() || method_owner[fi].is_some())
                                    && resolved_cals
                                        .iter()
                                        .all(|&cf| method_owner[cf.index()].is_some())));
                        if call_target_closed {
                            for (ai, &av) in args.iter().enumerate() {
                                if *callee == av || *this == Some(av) {
                                    continue;
                                }
                                if let Some(ls) = val_lit.get(&av).cloned() {
                                    carrier_changed |= lit_forwarded_call_args.insert((iid, ai));
                                    for &cf in &resolved_cals {
                                        if let ParamBinding::Precise { formal_base, .. } =
                                            param_binding(module, cf)
                                            && let Some(cfd) = module.func(cf)
                                            && let Some(&fv) = cfd.params.get(formal_base + ai)
                                        {
                                            let dst = val_lit.entry(fv).or_default();
                                            for l in &ls {
                                                push_lit(
                                                    dst,
                                                    *l,
                                                    &mut overflow_lit,
                                                    &mut carrier_changed,
                                                );
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            if !carrier_changed {
                break;
            }
            pass += 1;
            if pass >= MAX_CARRIER_PASSES {
                carrier_capped = true;
                break;
            }
        }
        if carrier_capped {
            for cls in &mut classes {
                cls.class_obj_sealed = false;
            }
            for lit in obj_lits.values_mut() {
                lit.sealed = false;
            }
        }
        for c in overflow_cls {
            if let Some(cls) = classes.get_mut(c as usize) {
                cls.class_obj_sealed = false;
            }
        }
        for l in overflow_lit {
            if let Some(lit) = obj_lits.get_mut(&l) {
                lit.sealed = false;
            }
        }

        let resolve_enclosing_cls = |val: ValueId,
                                     fn_id: FuncId,
                                     val_cls_map: &HashMap<ValueId, Vec<u32>>,
                                     cls_slice: &[ClosedClassInfo]|
         -> Option<u32> {
            let pv = peel_movs(module, val);
            if let Some(ValueDef::Inst(ciid)) = module.value(pv).map(|v| v.def)
                && let Some(cidx) = class_by_inst.get(ciid.index()).copied().flatten()
                && cls_slice.get(cidx as usize).map(|c| c.enclosing_func) == Some(fn_id)
            {
                return Some(cidx);
            }
            if let Some(cs) = val_cls_map.get(&val).or_else(|| val_cls_map.get(&pv))
                && let [cidx] = cs.as_slice()
                && cls_slice
                    .get(*cidx as usize)
                    .is_some_and(|c| c.enclosing_func == fn_id && c.class_obj_sealed)
            {
                return Some(*cidx);
            }
            None
        };

        for (pfid, piid, pobj, pres) in proto_loads_cand {
            let Some(cidx) = resolve_enclosing_cls(pobj, pfid, &val_cls, &classes) else {
                continue;
            };
            let Some(pfd) = module.func(pfid) else {
                continue;
            };
            let all_uses_attach = pfd.blocks.iter().all(|&ub| {
                module.block(ub).is_none_or(|ubb| {
                    ubb.insts.iter().all(|&ui| {
                        let Some(uinst) = module.inst(ui) else {
                            return true;
                        };
                        let mut uses_pres = false;
                        uinst.op.for_each_operand(|ov| {
                            if peel_movs(module, ov) == pres {
                                uses_pres = true;
                            }
                        });
                        if !uses_pres {
                            return true;
                        }
                        match &uinst.op {
                            Op::Mov { .. } => true,
                            Op::DefineMethod {
                                object,
                                name,
                                func: mv,
                                ..
                            }
                            | Op::StoreOwnPropName {
                                object,
                                name,
                                value: mv,
                                ..
                            }
                            | Op::StoreProp {
                                object,
                                name,
                                value: mv,
                            } => {
                                peel_movs(module, *object) == pres
                                    && peel_movs(module, *mv) != pres
                                    && !matches!(
                                        module.sym.resolve(*name),
                                        Some("__proto__" | "constructor")
                                    )
                                    && peel_method_or_closure_func(module, *mv).is_some()
                            }
                            Op::DefineGetterSetterByValue {
                                obj,
                                key,
                                getter,
                                setter,
                                set_name,
                            } => {
                                peel_movs(module, *obj) == pres
                                    && peel_movs(module, *key) != pres
                                    && peel_movs(module, *getter) != pres
                                    && peel_movs(module, *setter) != pres
                                    && peel_movs(module, *set_name) != pres
                                    && matches!(
                                        classify_dyn_prop_key(module, *key),
                                        FieldKey::Named(sname)
                                            if !matches!(
                                                module.sym.resolve(sname),
                                                Some("__proto__" | "constructor")
                                            )
                                    )
                                    && (is_nullish_const_val(module, *getter)
                                        || peel_method_or_closure_func(module, *getter).is_some())
                                    && (is_nullish_const_val(module, *setter)
                                        || peel_method_or_closure_func(module, *setter).is_some())
                            }
                            _ => false,
                        }
                    })
                })
            });
            if all_uses_attach {
                sealed_proto_loads.insert(piid, cidx);
            }
        }

        let mut new_static_method_this = false;
        for (iid, sfid, sobj, sname, sval, is_def_method) in
            std::mem::take(&mut member_attach_cands)
        {
            let po = peel_movs(module, sobj);
            let mut attached: Option<(u32, bool, FuncId)> = None;
            if let Some(mfid) = peel_method_or_closure_func(module, sval) {
                if let Some(cidx) = resolve_enclosing_cls(sobj, sfid, &val_cls, &classes) {
                    if !matches!(module.sym.resolve(sname), Some("prototype" | "__proto__")) {
                        attached = Some((cidx, true, mfid));
                    }
                } else if let Some(ValueDef::Inst(oiid)) = module.value(po).map(|v| v.def)
                    && let Some(&cidx) = sealed_proto_loads.get(&oiid)
                    && classes.get(cidx as usize).map(|c| c.enclosing_func) == Some(sfid)
                    && !matches!(module.sym.resolve(sname), Some("__proto__" | "constructor"))
                {
                    attached = Some((cidx, false, mfid));
                }
            }
            if let Some((cidx, is_static, mfid)) = attached {
                class_attach_insts.insert(iid);
                if let Some(mslot) = method_owner.get_mut(mfid.index()) {
                    if mslot.is_none() {
                        *mslot = Some((cidx, is_static));
                        if let Some(sslot) = method_sym_of.get_mut(mfid.index()) {
                            *sslot = Some(sname);
                        }
                        if is_static
                            && let Some(tp) = this_param_of.get(mfid.index()).copied().flatten()
                        {
                            val_cls.entry(tp).or_default().push(cidx);
                            new_static_method_this = true;
                        }
                    } else if !is_def_method
                        && let Some(sslot) = method_sym_of.get_mut(mfid.index())
                    {
                        *sslot = Some(sname);
                    }
                }
                let mkind = module.func(mfid).map(|f| f.kind);
                if let Some(cls) = classes.get_mut(cidx as usize) {
                    match mkind {
                        Some(FunctionKind::Getter) => {
                            attached_accessor_funcs.push(mfid);
                            if is_static {
                                cls.static_accessors.insert(sname);
                                if let Some(prev) = cls.static_getters.insert(sname, mfid)
                                    && prev != mfid
                                {
                                    cls.ambiguous_static.insert(sname);
                                }
                            } else {
                                cls.instance_accessors.insert(sname);
                                if let Some(prev) = cls.instance_getters.insert(sname, mfid)
                                    && prev != mfid
                                {
                                    cls.ambiguous_instance.insert(sname);
                                }
                            }
                        }
                        Some(FunctionKind::Setter) => {
                            attached_accessor_funcs.push(mfid);
                            if is_static {
                                cls.static_accessors.insert(sname);
                            } else {
                                cls.instance_accessors.insert(sname);
                            }
                        }
                        _ => {
                            if is_static {
                                if let Some(prev) = cls.static_methods.insert(sname, mfid)
                                    && prev != mfid
                                {
                                    cls.ambiguous_static.insert(sname);
                                }
                            } else if let Some(prev) = cls.instance_methods.insert(sname, mfid)
                                && prev != mfid
                            {
                                cls.ambiguous_instance.insert(sname);
                            }
                        }
                    }
                }
            } else if is_def_method {
                if !is_fresh_plain_alloc_val(module, sobj) && !is_nullish_const_val(module, sobj) {
                    open_callable_written_base.insert(sname);
                }
            } else {
                all_named_stores.push((sfid, sobj, sname, sval));
            }
        }

        for (iid, afid, aobj, akey, agetter, asetter, aset_name) in
            std::mem::take(&mut accessor_attach_cands)
        {
            let po = peel_movs(module, aobj);
            let operands_disjoint = peel_movs(module, akey) != po
                && peel_movs(module, agetter) != po
                && peel_movs(module, asetter) != po
                && peel_movs(module, aset_name) != po;
            let getter_resolved = if is_nullish_const_val(module, agetter) {
                Some(None)
            } else {
                peel_method_or_closure_func(module, agetter).map(Some)
            };
            let setter_resolved = if is_nullish_const_val(module, asetter) {
                Some(None)
            } else {
                peel_method_or_closure_func(module, asetter).map(Some)
            };
            type AttachedAcc = (u32, bool, Sym, Option<FuncId>, Option<FuncId>);
            let mut attached: Option<AttachedAcc> = None;
            if operands_disjoint
                && let (Some(gf_opt), Some(sf_opt), FieldKey::Named(sname)) = (
                    getter_resolved,
                    setter_resolved,
                    classify_dyn_prop_key(module, akey),
                )
            {
                if let Some(cidx) = resolve_enclosing_cls(aobj, afid, &val_cls, &classes) {
                    if !matches!(module.sym.resolve(sname), Some("prototype" | "__proto__")) {
                        attached = Some((cidx, true, sname, gf_opt, sf_opt));
                    }
                } else if let Some(ValueDef::Inst(oiid)) = module.value(po).map(|v| v.def)
                    && let Some(&cidx) = sealed_proto_loads.get(&oiid)
                    && classes.get(cidx as usize).map(|c| c.enclosing_func) == Some(afid)
                    && !matches!(module.sym.resolve(sname), Some("__proto__" | "constructor"))
                {
                    attached = Some((cidx, false, sname, gf_opt, sf_opt));
                }
            }
            if let Some((cidx, is_static, sname, gf_opt, sf_opt)) = attached {
                class_attach_insts.insert(iid);
                if let Some(cls) = classes.get_mut(cidx as usize) {
                    if is_static {
                        cls.static_accessors.insert(sname);
                        cls.static_methods.remove(&sname);
                        if let Some(gfid) = gf_opt {
                            if let Some(prev) = cls.static_getters.insert(sname, gfid)
                                && prev != gfid
                            {
                                cls.ambiguous_static.insert(sname);
                            }
                        } else {
                            cls.static_getters.remove(&sname);
                        }
                    } else {
                        cls.instance_accessors.insert(sname);
                        cls.instance_methods.remove(&sname);
                        if let Some(gfid) = gf_opt {
                            if let Some(prev) = cls.instance_getters.insert(sname, gfid)
                                && prev != gfid
                            {
                                cls.ambiguous_instance.insert(sname);
                            }
                        } else {
                            cls.instance_getters.remove(&sname);
                        }
                    }
                }
                for mfid in [gf_opt, sf_opt].into_iter().flatten() {
                    attached_accessor_funcs.push(mfid);
                    if let Some(mslot) = method_owner.get_mut(mfid.index())
                        && mslot.is_none()
                    {
                        *mslot = Some((cidx, is_static));
                        if let Some(sslot) = method_sym_of.get_mut(mfid.index()) {
                            *sslot = Some(sname);
                        }
                        if is_static
                            && let Some(tp) = this_param_of.get(mfid.index()).copied().flatten()
                        {
                            val_cls.entry(tp).or_default().push(cidx);
                            new_static_method_this = true;
                        }
                    }
                }
            } else if !is_fresh_plain_alloc_val(module, aobj)
                && let FieldKey::Named(sname) = classify_dyn_prop_key(module, akey)
            {
                open_callable_written_base.insert(sname);
            }
        }

        if new_static_method_this {
            for &(_fid, iid) in &carrier_insts {
                if let Some(inst) = module.inst(iid)
                    && let Op::Mov { src } = &inst.op
                    && let Some(r) = inst.result
                    && let Some(cs) = val_cls.get(src).cloned()
                {
                    let dst = val_cls.entry(r).or_default();
                    for c in cs {
                        if !dst.contains(&c) && dst.len() < MAX_CLOSED_PROV {
                            dst.push(c);
                        }
                    }
                }
            }
        }

        // Validate every instruction use of `val_cls` and `val_lit`.
        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == harness_fid || fd.blocks.is_empty() {
                continue;
            }
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    let mut op_vals = Vec::new();
                    inst.op.for_each_operand(|v| {
                        if (val_cls.contains_key(&v) || val_lit.contains_key(&v))
                            && !op_vals.contains(&v)
                        {
                            op_vals.push(v);
                        }
                    });
                    for v in op_vals {
                        if let Some(cs) = val_cls.get(&v) {
                            let ok = if class_attach_insts.contains(&iid) {
                                true
                            } else {
                                match &inst.op {
                                    Op::Mov { .. }
                                    | Op::Phi { .. }
                                    | Op::ThrowUndefinedIfHole { .. }
                                    | Op::ThrowUndefinedIfHoleWithName { .. }
                                    | Op::ThrowIfNotObject { .. }
                                    | Op::Compare { .. }
                                    | Op::BinaryOp { .. }
                                    | Op::UnaryOp { .. }
                                    | Op::TestProp { .. }
                                    | Op::CondBranch { .. }
                                    | Op::Branch { .. }
                                    | Op::Switch(_) => true,
                                    Op::PutLexVar { kind, .. } => {
                                        *kind != LexEnvKind::Patch
                                            && !unmapped_lex_put_classes.contains(&fd.class_id)
                                            && !static_lex_env.env_ids_at(iid).is_empty()
                                    }
                                    Op::AsyncResolve { funcobj, value }
                                    | Op::AsyncReject { funcobj, value }
                                        if *funcobj == v && *value != v =>
                                    {
                                        true
                                    }
                                    Op::StoreModuleVar { index, .. } => {
                                        links.has_multi_record_esm()
                                            && !links.is_module_slot_dynamically_imported(
                                                ModuleSlotRef {
                                                    class_id: fd.class_id,
                                                    slot: *index,
                                                },
                                            )
                                    }
                                    Op::LoadProp { object, name } if *object == v => {
                                        match module.sym.resolve(*name) {
                                            Some("prototype") => {
                                                sealed_proto_loads.contains_key(&iid)
                                            }
                                            Some("__proto__") => false,
                                            _ => true,
                                        }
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
                                    } if *object == v && *value != v => {
                                        let name_ok = !matches!(
                                            module.sym.resolve(*name),
                                            Some("prototype" | "__proto__")
                                        );
                                        if name_ok {
                                            for &c in cs {
                                                if let Some(sw) = static_written.get_mut(c as usize)
                                                {
                                                    sw.insert(*name);
                                                }
                                            }
                                        }
                                        name_ok
                                    }
                                    Op::DefineClass(sub) | Op::DefineSendableClass(sub)
                                        if sub.heritage == Some(v) =>
                                    {
                                        true
                                    }
                                    Op::Call {
                                        callee,
                                        this,
                                        args,
                                        kind: CallKind::New,
                                    } => {
                                        let new_ok = *callee == v
                                            && this.is_none_or(|t| t != v)
                                            && !args.contains(&v);
                                        if new_ok {
                                            for &c in cs {
                                                if let Some(nc) = ctor_new_calls.get_mut(c as usize)
                                                    && !nc.contains(&iid)
                                                {
                                                    nc.push(iid);
                                                }
                                            }
                                        }
                                        new_ok
                                    }
                                    Op::Call {
                                        callee,
                                        this,
                                        args,
                                        kind: CallKind::Direct | CallKind::Dynamic,
                                    } if reactive.is_observed_decorator_call(iid)
                                        && *callee != v
                                        && *this != Some(v)
                                        && args.as_slice() == [v] =>
                                    {
                                        true
                                    }
                                    Op::Call {
                                        kind: CallKind::Direct | CallKind::Dynamic,
                                        ..
                                    } if is_safe_view_render_class_arg(
                                        module, reactive, iid, v,
                                    ) =>
                                    {
                                        true
                                    }
                                    Op::Call {
                                        callee,
                                        this: Some(t),
                                        args,
                                        kind: CallKind::Direct | CallKind::Dynamic | CallKind::Apply,
                                    } if *t == v && *callee != v && !args.contains(&v) => matches!(
                                        module.value(peel_movs(module, *callee)).map(|cv| cv.def),
                                        Some(ValueDef::Inst(ciid))
                                            if matches!(
                                                module.inst(ciid).map(|ci| &ci.op),
                                                Some(
                                                    Op::LoadProp { object, name }
                                                        | Op::DefineMethod { object, name, .. }
                                                ) if (peel_movs(module, *object)
                                                    == peel_movs(module, v)
                                                    || val_cls.get(object) == Some(cs))
                                                    && module
                                                        .sym
                                                        .resolve(*name)
                                                        .is_none_or(|s| {
                                                            crate::builtins::classify_function_proto_method(s)
                                                                .is_none()
                                                        })
                                            )
                                    ),
                                    _ => false,
                                }
                            };
                            if !ok {
                                for &c in cs {
                                    if let Some(cls) = classes.get_mut(c as usize) {
                                        cls.class_obj_sealed = false;
                                    }
                                }
                            }
                        }
                        if let Some(ls) = val_lit.get(&v) {
                            let ok = match &inst.op {
                                Op::Mov { .. }
                                | Op::Phi { .. }
                                | Op::ThrowUndefinedIfHole { .. }
                                | Op::ThrowUndefinedIfHoleWithName { .. }
                                | Op::ThrowIfNotObject { .. }
                                | Op::Compare { .. }
                                | Op::BinaryOp { .. }
                                | Op::UnaryOp { .. }
                                | Op::TestProp { .. }
                                | Op::CondBranch { .. }
                                | Op::Branch { .. }
                                | Op::Switch(_) => true,
                                Op::PutLexVar { kind, .. } => {
                                    *kind != LexEnvKind::Patch
                                        && !unmapped_lex_put_classes.contains(&fd.class_id)
                                        && !static_lex_env.env_ids_at(iid).is_empty()
                                }
                                Op::StoreModuleVar { index, .. } => {
                                    links.has_multi_record_esm()
                                        && !links.is_module_slot_dynamically_imported(
                                            ModuleSlotRef {
                                                class_id: fd.class_id,
                                                slot: *index,
                                            },
                                        )
                                }
                                Op::LoadProp { object, name } if *object == v => {
                                    module.sym.resolve(*name) != Some("__proto__")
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
                                } if *object == v && *value != v => {
                                    let name_ok = module.sym.resolve(*name) != Some("__proto__");
                                    if name_ok {
                                        for &l in ls {
                                            if let Some(lit) = obj_lits.get_mut(&l) {
                                                let list = lit.stores.entry(*name).or_default();
                                                if !list.contains(&(fid, *value)) {
                                                    list.push((fid, *value));
                                                }
                                            }
                                        }
                                    }
                                    name_ok
                                }
                                Op::DefineMethod {
                                    object,
                                    name,
                                    func: mval,
                                    ..
                                } if *object == v && *mval != v => {
                                    let name_ok = module.sym.resolve(*name) != Some("__proto__");
                                    if name_ok {
                                        for &l in ls {
                                            if let Some(lit) = obj_lits.get_mut(&l) {
                                                let list = lit.stores.entry(*name).or_default();
                                                if !list.contains(&(fid, *mval)) {
                                                    list.push((fid, *mval));
                                                }
                                            }
                                        }
                                    }
                                    name_ok
                                }
                                Op::Call {
                                    callee,
                                    this,
                                    args,
                                    kind:
                                        kind @ (CallKind::Direct
                                        | CallKind::Dynamic
                                        | CallKind::New
                                        | CallKind::Super
                                        | CallKind::SuperSpread
                                        | CallKind::SuperForwardAllArgs
                                        | CallKind::SuperArrow),
                                } if *callee != v
                                    && *this != Some(v)
                                    && ((matches!(
                                        *kind,
                                        CallKind::Super
                                            | CallKind::SuperSpread
                                            | CallKind::SuperForwardAllArgs
                                    ) && ctor_owner[fi]
                                        .and_then(|c| classes.get(c as usize))
                                        .is_some_and(|cls| {
                                            reactive.is_sdk_base_subclass(cls.def_inst)
                                        }))
                                        || reactive.sdk_super_method_call(iid).is_some()
                                        || reactive.is_new_channel_handle_call(iid)
                                        || args.iter().enumerate().all(|(ai, &av)| {
                                            av != v || lit_forwarded_call_args.contains(&(iid, ai))
                                        })) =>
                                {
                                    true
                                }
                                Op::Call {
                                    callee,
                                    this: Some(t),
                                    args,
                                    kind: CallKind::Direct | CallKind::Dynamic | CallKind::Apply,
                                } if *t == v && *callee != v && !args.contains(&v) => matches!(
                                    module.value(peel_movs(module, *callee)).map(|cv| cv.def),
                                    Some(ValueDef::Inst(ciid))
                                        if matches!(
                                            module.inst(ciid).map(|ci| &ci.op),
                                            Some(
                                                Op::LoadProp { object, name }
                                                    | Op::DefineMethod { object, name, .. }
                                            ) if (peel_movs(module, *object)
                                                == peel_movs(module, v)
                                                || val_lit.get(object) == Some(ls))
                                                && module
                                                    .sym
                                                    .resolve(*name)
                                                    .is_none_or(|s| {
                                                        crate::builtins::classify_function_proto_method(s)
                                                            .is_none()
                                                    })
                                        )
                                ),
                                _ => false,
                            };
                            if !ok {
                                for &l in ls {
                                    if let Some(lit) = obj_lits.get_mut(&l) {
                                        lit.sealed = false;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    for (_iid, sfid, sobj, sname, sval, is_def_method) in member_attach_cands {
        if is_def_method {
            if !is_fresh_plain_alloc_val(module, sobj) {
                open_callable_written_base.insert(sname);
            }
        } else {
            all_named_stores.push((sfid, sobj, sname, sval));
        }
    }
    for (_iid, _afid, aobj, akey, _agetter, _asetter, _aset_name) in accessor_attach_cands {
        if !is_fresh_plain_alloc_val(module, aobj)
            && let FieldKey::Named(sname) = classify_dyn_prop_key(module, akey)
        {
            open_callable_written_base.insert(sname);
        }
    }

    // Pass 3: `class_inst_sealed` via `inst_mutator_funcs` cone (recognizing reactive
    // wrappers, `loadDocument`, `registerNamedRoute`, and `finalizeConstruction` polyfill).
    if n_classes > 0 {
        let mut inst_mutator_funcs = FuncBitSet::new(n_funcs);
        let mut fn_q = VecDeque::new();
        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == harness_fid || fd.blocks.is_empty() {
                continue;
            }
            let mut is_mut = false;
            'scan_m: for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    if class_attach_insts.contains(&iid) || reactive.is_polyfill_reflect_set(iid) {
                        continue;
                    }
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::StoreProp { object, name, .. }
                        | Op::StoreOwnPropName { object, name, .. }
                        | Op::DefineMethod { object, name, .. } => {
                            if module.sym.resolve(*name) == Some("__proto__")
                                && !is_fresh_plain_alloc_val(module, *object)
                            {
                                is_mut = true;
                                break 'scan_m;
                            }
                        }
                        Op::StorePropDyn { object, key, value }
                        | Op::StoreOwnPropDyn {
                            object, key, value, ..
                        } => {
                            let fk = classify_dyn_prop_key(module, *key);
                            let proto_write = matches!(
                                fk,
                                FieldKey::Named(name) if module.sym.resolve(name) == Some("__proto__")
                            );
                            if !is_fresh_plain_alloc_val(module, *object)
                                && (proto_write
                                    || (fk == FieldKey::AnyDynamic
                                        && !definitely_not_callable(module, *value)))
                            {
                                is_mut = true;
                                break 'scan_m;
                            }
                        }
                        Op::StoreSuper {
                            key: SuperKey::Dynamic(_),
                            value,
                            ..
                        } => {
                            if !definitely_not_callable(module, *value) {
                                is_mut = true;
                                break 'scan_m;
                            }
                        }
                        Op::CopyDataProps { dst, .. }
                        | Op::DefineGetterSetterByValue { obj: dst, .. }
                        | Op::SetObjectWithProto { obj: dst, .. } => {
                            if !is_fresh_plain_alloc_val(module, *dst) {
                                is_mut = true;
                                break 'scan_m;
                            }
                        }
                        Op::Call {
                            callee, this, args, ..
                        } => {
                            if let Some(psc) = reactive.view_param_sync_call(iid) {
                                if psc.prop.is_none()
                                    && !definitely_not_callable(module, psc.value)
                                    && !is_fresh_plain_alloc_val(module, psc.recv)
                                {
                                    is_mut = true;
                                    break 'scan_m;
                                }
                                continue;
                            }
                            let pcal = peel_movs(module, *callee);
                            if let Some(ValueDef::Inst(ciid)) = module.value(pcal).map(|v| v.def) {
                                let args0_non_fresh = args
                                    .first()
                                    .is_none_or(|&t| !is_fresh_plain_alloc_val(module, t));
                                match module.inst(ciid).map(|i| &i.op) {
                                    Some(Op::LoadProp { name, .. })
                                        if args0_non_fresh
                                            && matches!(
                                                module.sym.resolve(*name),
                                                Some(
                                                    "defineProperty"
                                                        | "defineProperties"
                                                        | "setPrototypeOf"
                                                )
                                            ) =>
                                    {
                                        is_mut = true;
                                        break 'scan_m;
                                    }
                                    Some(Op::LoadProp { name, .. })
                                        if matches!(
                                            module.sym.resolve(*name),
                                            Some("__defineGetter__" | "__defineSetter__")
                                        ) && this.is_none_or(|t| {
                                            !is_fresh_plain_alloc_val(module, t)
                                        }) =>
                                    {
                                        is_mut = true;
                                        break 'scan_m;
                                    }
                                    Some(Op::LoadProp { object, name })
                                        if args0_non_fresh
                                            && matches!(
                                                module.sym.resolve(*name),
                                                Some("assign" | "set")
                                            )
                                            && is_object_or_reflect_global(module, *object) =>
                                    {
                                        is_mut = true;
                                        break 'scan_m;
                                    }
                                    Some(Op::LoadProp { object, name })
                                        if args0_non_fresh
                                            && is_proxy_callee(module, *object, *name) =>
                                    {
                                        is_mut = true;
                                        break 'scan_m;
                                    }
                                    Some(Op::TryGetGlobal { name, .. })
                                        if args0_non_fresh
                                            && module.sym.resolve(*name) == Some("Proxy") =>
                                    {
                                        is_mut = true;
                                        break 'scan_m;
                                    }
                                    _ => {}
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            if is_mut && inst_mutator_funcs.set(fi) {
                fn_q.push_back(fid);
            }
        }

        let mut func_writes_shared_nonprim = vec![false; n_funcs];
        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == harness_fid || fd.blocks.is_empty() {
                continue;
            }
            'scan_sh: for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::PutLexVar { value, .. }
                        | Op::StoreModuleVar { value, .. }
                        | Op::StoreGlobal { value, .. }
                        | Op::StoreGlobalRecord { value, .. }
                        | Op::TryStoreGlobal { value, .. }
                            if !is_definitely_primitive_val(module, *value)
                                && peel_method_or_closure_func(module, *value).is_none()
                                && !val_cls.contains_key(value) =>
                        {
                            func_writes_shared_nonprim[fi] = true;
                            break 'scan_sh;
                        }
                        _ => {}
                    }
                }
            }
        }

        while let Some(curr) = fn_q.pop_front() {
            for &ciid in callgraph.callers_of(curr) {
                let Some(cf) = links.inst_func(module, ciid) else {
                    continue;
                };
                if Some(cf) == harness_fid || inst_mutator_funcs.get(cf.index()) {
                    continue;
                }
                let prim_only_call = !func_writes_shared_nonprim[cf.index()]
                    && match module.inst(ciid).map(|i| &i.op) {
                        Some(Op::Call {
                            this,
                            args,
                            kind:
                                CallKind::Direct | CallKind::Dynamic | CallKind::New | CallKind::Super,
                            ..
                        }) => {
                            let this_safe = this.is_none_or(|t| {
                                is_definitely_primitive_val(module, t)
                                    || val_cls.get(&t).is_some_and(|cs| {
                                        !cs.is_empty()
                                            && cs.iter().all(|&c| {
                                                classes
                                                    .get(c as usize)
                                                    .is_some_and(|cls| cls.class_obj_sealed)
                                            })
                                    })
                            });
                            this_safe
                                && args.iter().all(|&a| is_definitely_primitive_val(module, a))
                        }
                        _ => false,
                    };
                if !prim_only_call && inst_mutator_funcs.set(cf.index()) {
                    fn_q.push_back(cf);
                }
            }
        }

        let pta_mutated_sites_opt = compute_pta_mutated_sites(
            module,
            links,
            reactive,
            callgraph,
            oracle,
            &class_attach_insts,
            &this_param_of,
            &ctor_owner,
            &method_owner,
            &func_sync_returns,
            &mut classes,
        );
        if let (Some(pta_mutated), Some(hfid)) = (&pta_mutated_sites_opt, harness_fid)
            && let Some(hfd) = module.func(hfid)
        {
            for &b in &hfd.blocks {
                if let Some(bb) = module.block(b) {
                    for &iid in &bb.insts {
                        if pta_mutated.contains(&iid)
                            && matches!(
                                module.inst(iid).map(|i| &i.op),
                                Some(Op::Call {
                                    kind: CallKind::New | CallKind::NewSpread,
                                    ..
                                })
                            )
                        {
                            for &cf in callgraph.callees_of_call_at(iid) {
                                if let Some(cidx) = ctor_owner.get(cf.index()).copied().flatten()
                                    && let Some(cls) = classes.get_mut(cidx as usize)
                                {
                                    cls.class_inst_sealed = false;
                                }
                            }
                        }
                    }
                }
            }
        }

        if !inst_mutator_funcs.is_empty() {
            let mut shadowed_clean_builtin_props: HashSet<Sym> = HashSet::new();
            let is_clean_builtin_member_sym = |s: Sym| {
                matches!(
                    module.sym.resolve(s),
                    Some(
                        "isArray"
                            | "is"
                            | "isNaN"
                            | "isFinite"
                            | "isInteger"
                            | "isSafeInteger"
                            | "now"
                    )
                )
            };
            for &(_sfid, sobj, sname, sval) in &all_named_stores {
                let pobj = peel_movs(module, sobj);
                let is_cls_or_proto = val_cls.contains_key(&sobj)
                    || val_cls.contains_key(&pobj)
                    || matches!(
                        module.value(pobj).map(|v| v.def),
                        Some(ValueDef::Inst(oi)) if sealed_proto_loads.contains_key(&oi)
                    );
                if !is_fresh_plain_alloc_val(module, sobj)
                    && !is_cls_or_proto
                    && !definitely_not_callable(module, sval)
                    && is_clean_builtin_member_sym(sname)
                {
                    shadowed_clean_builtin_props.insert(sname);
                }
            }
            for &sname in &open_callable_written_base {
                if is_clean_builtin_member_sym(sname) {
                    shadowed_clean_builtin_props.insert(sname);
                }
            }
            let mut mutator_prop_syms: HashSet<Sym> = HashSet::new();
            for (fi, fd) in module.functions.iter().enumerate() {
                if inst_mutator_funcs.get(fi) {
                    mutator_prop_syms.insert(fd.name);
                    if let Some(msym) = method_sym_of[fi] {
                        mutator_prop_syms.insert(msym);
                    }
                }
            }
            for &(_sfid, _sobj, sname, sval) in &all_named_stores {
                if let Some(mf) = peel_method_or_closure_func(module, sval)
                    && inst_mutator_funcs.get(mf.index())
                {
                    mutator_prop_syms.insert(sname);
                }
            }
            for (fi, fd) in module.functions.iter().enumerate() {
                let fid = FuncId::new(fi as u32);
                if Some(fid) == harness_fid || fd.blocks.is_empty() {
                    continue;
                }
                let caller_in_mut_cone = !reactive.is_route_factory_func(fid)
                    && (func_escaped_as_val_for_ret(module, fid, callgraph)
                        || callgraph.callers_of(fid).iter().any(|&ciid| {
                            !callgraph
                                .edge_at(ciid)
                                .is_some_and(|e| e.resolution_complete)
                                || links.inst_func(module, ciid).is_some_and(|cf| {
                                    inst_mutator_funcs.get(cf.index())
                                        || func_writes_shared_nonprim[cf.index()]
                                        || caller_escapes_call_result(
                                            module,
                                            reactive,
                                            callgraph,
                                            &global_written_syms,
                                            &shadowed_clean_builtin_props,
                                            has_dyn_global_store,
                                            cf,
                                            ciid,
                                        )
                                })
                        }));
                let mut new_sites: Vec<(InstId, ValueId, Vec<FuncId>)> = Vec::new();
                for &b in &fd.blocks {
                    let Some(bb) = module.block(b) else { continue };
                    for &iid in &bb.insts {
                        let Some(inst) = module.inst(iid) else {
                            continue;
                        };
                        if let Op::Call {
                            callee,
                            kind: CallKind::New | CallKind::NewSpread,
                            ..
                        } = &inst.op
                            && let Some(rv) = inst.result
                        {
                            let mut cals: Vec<FuncId> = callgraph.callees_of_call_at(iid).to_vec();
                            if cals.is_empty()
                                && let Some(cs) = val_cls.get(callee)
                            {
                                for &c in cs {
                                    if let Some(cls) = classes.get(c as usize)
                                        && !cals.contains(&cls.ctor)
                                    {
                                        cals.push(cls.ctor);
                                    }
                                }
                            }
                            if cals.iter().any(|&cf| {
                                ctor_owner
                                    .get(cf.index())
                                    .copied()
                                    .flatten()
                                    .and_then(|cidx| classes.get(cidx as usize))
                                    .is_some_and(|cls| cls.class_inst_sealed)
                            }) {
                                new_sites.push((iid, rv, cals));
                            }
                        }
                    }
                }
                if new_sites.is_empty() {
                    continue;
                }
                let mut uses_of: HashMap<ValueId, Vec<InstId>> = HashMap::new();
                for &ab in &fd.blocks {
                    let Some(abb) = module.block(ab) else {
                        continue;
                    };
                    for &ai in &abb.insts {
                        let Some(ainst) = module.inst(ai) else {
                            continue;
                        };
                        ainst.op.for_each_operand(|ov| {
                            let list = uses_of.entry(ov).or_default();
                            if list.last() != Some(&ai) {
                                list.push(ai);
                            }
                        });
                    }
                }
                for (iid, rv, new_cals) in new_sites {
                    if !new_cals.iter().any(|&cf| {
                        ctor_owner
                            .get(cf.index())
                            .copied()
                            .flatten()
                            .and_then(|cidx| classes.get(cidx as usize))
                            .is_some_and(|cls| cls.class_inst_sealed)
                    }) {
                        continue;
                    }
                    let mut rv_aliases: HashSet<ValueId> = HashSet::from([rv]);
                    let mut local_containers: HashSet<ValueId> = HashSet::new();
                    let mut vq: VecDeque<ValueId> = VecDeque::from([rv]);
                    while let Some(cur_v) = vq.pop_front() {
                        let Some(u_list) = uses_of.get(&cur_v) else {
                            continue;
                        };
                        for &ai in u_list {
                            let Some(ainst) = module.inst(ai) else {
                                continue;
                            };
                            if let Some(ares) = ainst.result {
                                let hits = match &ainst.op {
                                    Op::Mov { src } => rv_aliases.contains(src),
                                    Op::Phi { entries } => {
                                        entries.iter().any(|(_, inc)| rv_aliases.contains(inc))
                                    }
                                    Op::ArraySpread { src, .. } => rv_aliases.contains(src),
                                    _ => false,
                                };
                                if hits && rv_aliases.insert(ares) {
                                    vq.push_back(ares);
                                }
                            }
                            match &ainst.op {
                                Op::StoreProp { object, value, .. }
                                | Op::StoreOwnPropName { object, value, .. }
                                | Op::StorePropIdx { object, value, .. }
                                | Op::StoreOwnPropIdx { object, value, .. }
                                | Op::StorePropDyn { object, value, .. }
                                | Op::StoreOwnPropDyn { object, value, .. }
                                | Op::ArraySpread {
                                    dst: object,
                                    src: value,
                                    ..
                                } if rv_aliases.contains(value)
                                    && is_fresh_plain_alloc_val(module, *object) =>
                                {
                                    let pobj = peel_movs(module, *object);
                                    local_containers.insert(*object);
                                    local_containers.insert(pobj);
                                    if rv_aliases.insert(*object) {
                                        vq.push_back(*object);
                                    }
                                    if rv_aliases.insert(pobj) {
                                        vq.push_back(pobj);
                                    }
                                }
                                Op::Call {
                                    callee,
                                    this: Some(t),
                                    args,
                                    ..
                                } if args.iter().any(|a| rv_aliases.contains(a))
                                    && is_fresh_plain_alloc_val(module, *t) =>
                                {
                                    let pcal = peel_movs(module, *callee);
                                    if let Some(ValueDef::Inst(ci)) =
                                        module.value(pcal).map(|v| v.def)
                                        && let Some(Op::LoadProp { name, .. }) =
                                            module.inst(ci).map(|i| &i.op)
                                        && matches!(
                                            module.sym.resolve(*name),
                                            Some("push" | "unshift" | "splice")
                                        )
                                    {
                                        let pt = peel_movs(module, *t);
                                        local_containers.insert(*t);
                                        local_containers.insert(pt);
                                        if rv_aliases.insert(*t) {
                                            vq.push_back(*t);
                                        }
                                        if rv_aliases.insert(pt) {
                                            vq.push_back(pt);
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    let mut seen_ui: HashSet<InstId> = HashSet::new();
                    let mut escapes_to_mut = false;
                    'check_esc: for &av in &rv_aliases {
                        let Some(u_list) = uses_of.get(&av) else {
                            continue;
                        };
                        for &ui in u_list {
                            if ui == iid
                                || !seen_ui.insert(ui)
                                || is_non_mutating_reactive_call(module, reactive, ui)
                            {
                                continue;
                            }
                            let hit = match module.inst(ui).map(|ins| &ins.op) {
                                Some(Op::Call {
                                    callee,
                                    this,
                                    args,
                                    kind,
                                }) => {
                                    let pcal = peel_movs(module, *callee);
                                    if let Some(t) = *this
                                        && local_containers.contains(&t)
                                        && !rv_aliases.contains(callee)
                                        && let Some(ValueDef::Inst(ci)) =
                                            module.value(pcal).map(|v| v.def)
                                        && let Some(Op::LoadProp { object, name }) =
                                            module.inst(ci).map(|i| &i.op)
                                        && local_containers.contains(&peel_movs(module, *object))
                                        && matches!(
                                            module.sym.resolve(*name),
                                            Some(
                                                "push"
                                                    | "pop"
                                                    | "shift"
                                                    | "unshift"
                                                    | "splice"
                                                    | "slice"
                                                    | "concat"
                                                    | "includes"
                                                    | "indexOf"
                                                    | "join"
                                            )
                                        )
                                    {
                                        false
                                    } else {
                                        let passes_rv = rv_aliases.contains(callee)
                                            || this.is_some_and(|t| rv_aliases.contains(&t))
                                            || args.iter().any(|a| rv_aliases.contains(a));
                                        if !passes_rv {
                                            false
                                        } else {
                                            let is_refl_mut =
                                                match module.value(pcal).and_then(|v| match v.def {
                                                    ValueDef::Inst(ci) => {
                                                        module.inst(ci).map(|i| &i.op)
                                                    }
                                                    _ => None,
                                                }) {
                                                    Some(Op::LoadProp { name, .. })
                                                        if matches!(
                                                            module.sym.resolve(*name),
                                                            Some(
                                                                "defineProperty"
                                                                    | "defineProperties"
                                                                    | "setPrototypeOf"
                                                            )
                                                        ) =>
                                                    {
                                                        true
                                                    }
                                                    Some(Op::LoadProp { object, name })
                                                        if matches!(
                                                            module.sym.resolve(*name),
                                                            Some("assign" | "set")
                                                        ) && is_object_or_reflect_global(
                                                            module, *object,
                                                        ) =>
                                                    {
                                                        true
                                                    }
                                                    Some(Op::TryGetGlobal { name, .. })
                                                        if module.sym.resolve(*name)
                                                            == Some("Proxy") =>
                                                    {
                                                        true
                                                    }
                                                    _ => false,
                                                };
                                            if is_refl_mut {
                                                true
                                            } else {
                                                let cals = callgraph.callees_of_call_at(ui);
                                                let edge_complete = callgraph
                                                    .edge_at(ui)
                                                    .is_some_and(|e| e.resolution_complete);
                                                let is_self_nonmut_method_call = !rv_aliases
                                                    .contains(callee)
                                                    && !args.iter().any(|a| rv_aliases.contains(a))
                                                    && this
                                                        .is_some_and(|t| rv_aliases.contains(&t))
                                                    && new_cals.iter().all(|&ncf| {
                                                        ctor_owner
                                                            .get(ncf.index())
                                                            .copied()
                                                            .flatten()
                                                            .and_then(|cidx| {
                                                                classes.get(cidx as usize)
                                                            })
                                                            .is_some_and(|cls| {
                                                                cls.class_inst_sealed
                                                            })
                                                    })
                                                    && match module.value(pcal).map(|v| v.def) {
                                                        Some(ValueDef::Inst(ci)) => matches!(
                                                            module.inst(ci).map(|i| &i.op),
                                                            Some(Op::LoadProp { object, name })
                                                                if rv_aliases.contains(&peel_movs(module, *object))
                                                                    && !mutator_prop_syms.contains(name)
                                                        ),
                                                        _ => false,
                                                    };
                                                if !cals.is_empty()
                                                    && (edge_complete || is_self_nonmut_method_call)
                                                {
                                                    cals.iter().any(|&cf| {
                                                        inst_mutator_funcs.get(cf.index())
                                                            || func_writes_shared_nonprim
                                                                [cf.index()]
                                                    })
                                                } else {
                                                    !is_non_mutating_clean_builtin_call(
                                                        module,
                                                        &global_written_syms,
                                                        &shadowed_clean_builtin_props,
                                                        has_dyn_global_store,
                                                        pcal,
                                                        *kind,
                                                        args.len(),
                                                        &rv_aliases,
                                                        *callee,
                                                    )
                                                }
                                            }
                                        }
                                    }
                                }
                                Some(
                                    Op::Return { value: Some(ret_v) }
                                    | Op::AsyncResolve { value: ret_v, .. },
                                ) if caller_in_mut_cone => rv_aliases.contains(ret_v),
                                Some(
                                    Op::StoreGlobal { value, .. }
                                    | Op::StoreGlobalRecord { value, .. }
                                    | Op::TryStoreGlobal { value, .. }
                                    | Op::PutLexVar { value, .. }
                                    | Op::StoreModuleVar { value, .. },
                                ) => rv_aliases.contains(value),
                                Some(
                                    Op::StoreProp { object, value, .. }
                                    | Op::StoreOwnPropName { object, value, .. }
                                    | Op::StorePropIdx { object, value, .. }
                                    | Op::StoreOwnPropIdx { object, value, .. },
                                ) => {
                                    rv_aliases.contains(value)
                                        && !local_containers.contains(object)
                                        && !is_fresh_plain_alloc_val(module, *object)
                                }
                                Some(
                                    Op::StorePropDyn { object, key, value }
                                    | Op::StoreOwnPropDyn {
                                        object, key, value, ..
                                    },
                                ) => {
                                    if local_containers.contains(object) {
                                        false
                                    } else if rv_aliases.contains(object) {
                                        classify_dyn_prop_key(module, *key) == FieldKey::AnyDynamic
                                            && !definitely_not_callable(module, *value)
                                    } else {
                                        rv_aliases.contains(value)
                                            && !is_fresh_plain_alloc_val(module, *object)
                                    }
                                }
                                Some(
                                    Op::CopyDataProps { dst: object, .. }
                                    | Op::DefineGetterSetterByValue { obj: object, .. }
                                    | Op::SetObjectWithProto { obj: object, .. },
                                ) => rv_aliases.contains(object),
                                _ => false,
                            };
                            if hit {
                                escapes_to_mut = true;
                                break 'check_esc;
                            }
                        }
                    }
                    if escapes_to_mut {
                        let should_unseal = match &pta_mutated_sites_opt {
                            Some(pta_mutated) => {
                                pta_mutated.contains(&iid)
                                    || oracle.site_may_escape_to_host(iid) != Some(false)
                            }
                            None => true,
                        };
                        if should_unseal {
                            for &cf in &new_cals {
                                if let Some(cidx) = ctor_owner.get(cf.index()).copied().flatten()
                                    && let Some(cls) = classes.get_mut(cidx as usize)
                                {
                                    cls.class_inst_sealed = false;
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Pass 4: escaped callables, torn-off property names, unsealed reactive wrappers,
    // and baseline `CallKind::Apply` open-`this` method flags.
    let mut func_escaped_as_val = FuncBitSet::new(n_funcs);
    for afid in attached_accessor_funcs {
        func_escaped_as_val.set(afid.index());
    }
    let mut obj_lit_method_funcs = FuncBitSet::new(n_funcs);
    for lit in obj_lits.values() {
        for mfs in lit.methods.values() {
            for &mf in mfs {
                obj_lit_method_funcs.set(mf.index());
                if !lit.sealed {
                    func_escaped_as_val.set(mf.index());
                }
            }
        }
    }

    let mut torn_off_prop_syms: HashSet<Sym> = HashSet::new();
    let mut all_prop_calls: Vec<(InstId, Sym)> = Vec::new();
    let mut ctor_super_calls: Vec<Vec<InstId>> = vec![Vec::new(); n_classes];
    let mut direct_func_calls: HashMap<FuncId, Vec<InstId>> = HashMap::new();
    let ctor_sym: Option<Sym> = (0..module.sym.len())
        .map(|i| Sym::new(i as u32))
        .find(|&s| module.sym.resolve(s) == Some("constructor"));

    let mut unsealed_wrappers: HashSet<InstId> = HashSet::new();
    let mut wrapper_val_map: HashMap<ValueId, InstId> = HashMap::new();
    for (w_iid, _) in reactive.wrapper_calls_iter() {
        if let Some(r) = module.inst(w_iid).and_then(|i| i.result) {
            wrapper_val_map.insert(r, w_iid);
        }
    }

    for (fi, fd) in module.functions.iter().enumerate() {
        let fid = FuncId::new(fi as u32);
        if Some(fid) == harness_fid || fd.blocks.is_empty() {
            continue;
        }
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                if class_attach_insts.contains(&iid) {
                    continue;
                }
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                if let Op::Mov { src } = &inst.op
                    && let Some(r) = inst.result
                    && let Some(&w_iid) = wrapper_val_map.get(src)
                {
                    wrapper_val_map.insert(r, w_iid);
                }
                inst.op.for_each_operand(|ov| {
                    if let Some(&w_iid) = wrapper_val_map.get(&ov) {
                        let safe_wrapper_use = match &inst.op {
                            Op::Mov { .. } => true,
                            Op::StoreProp { object, value, .. }
                            | Op::StoreOwnPropName { object, value, .. }
                                if *value == ov && *object != ov =>
                            {
                                // Stored onto `this.<__backing>` (including derived `super(...)`
                                // constructor result) or a sealed object literal.
                                let pobj = peel_movs(module, *object);
                                let is_ctor_super_this = matches!(
                                    module.value(pobj).and_then(|v| match v.def {
                                        ValueDef::Inst(si) => module.inst(si).map(|i| &i.op),
                                        _ => None,
                                    }),
                                    Some(Op::Call {
                                        kind: CallKind::Super
                                            | CallKind::SuperForwardAllArgs
                                            | CallKind::SuperSpread,
                                        ..
                                    })
                                );
                                this_param_of[fi] == Some(pobj)
                                    || is_ctor_super_this
                                    || obj_lits
                                        .get(&match module.value(pobj).map(|v| v.def) {
                                            Some(ValueDef::Inst(li)) => li,
                                            _ => InstId::new(u32::MAX),
                                        })
                                        .is_some_and(|l| l.sealed)
                            }
                            Op::LoadProp { object, .. } if *object == ov => true,
                            Op::Call { .. }
                                if reactive.provide_call(iid).is_some()
                                    || reactive.wrapper_call(iid).is_some()
                                    || reactive.wrapper_method_call(iid).is_some() =>
                            {
                                true
                            }
                            _ => false,
                        };
                        if !safe_wrapper_use {
                            unsealed_wrappers.insert(w_iid);
                        }
                    }
                });
                match &inst.op {
                    Op::Mov { .. } => {}
                    Op::AllocClosure { func: src } => {
                        let psrc = peel_movs(module, *src);
                        if let Some(ValueDef::Inst(siid)) = module.value(psrc).map(|v| v.def)
                            && !sealed_proto_loads.contains_key(&siid)
                            && let Some(
                                Op::LoadProp { name, .. }
                                | Op::LoadSuper {
                                    key: SuperKey::Name(name),
                                    ..
                                },
                            ) = module.inst(siid).map(|i| &i.op)
                        {
                            torn_off_prop_syms.insert(*name);
                        }
                    }
                    Op::Call {
                        callee,
                        this,
                        args,
                        kind,
                    } => {
                        if matches!(
                            kind,
                            CallKind::Super | CallKind::SuperForwardAllArgs | CallKind::SuperSpread
                        ) && let Some(oc) =
                            ctor_owner[fi].or_else(|| method_owner[fi].map(|(c, _)| c))
                        {
                            ctor_super_calls[oc as usize].push(iid);
                        }
                        let pcal = peel_movs(module, *callee);
                        if let Some(ValueDef::Inst(ciid)) = module.value(pcal).map(|v| v.def)
                            && let Some(
                                Op::LoadProp { name, .. }
                                | Op::LoadSuper {
                                    key: SuperKey::Name(name),
                                    ..
                                },
                            ) = module.inst(ciid).map(|i| &i.op)
                        {
                            all_prop_calls.push((iid, *name));
                        }
                        if let Some(df) = peel_closure_func_val(module, *callee) {
                            direct_func_calls.entry(df).or_default().push(iid);
                        }
                        for ov in this.iter().copied().chain(args.iter().copied()) {
                            let pov = peel_movs(module, ov);
                            if let Some(ValueDef::Inst(oiid)) = module.value(pov).map(|v| v.def)
                                && !sealed_proto_loads.contains_key(&oiid)
                                && !is_bound_declare_watch_cb_operand(module, reactive, iid, ov)
                                && let Some(
                                    Op::LoadProp { name, .. }
                                    | Op::LoadSuper {
                                        key: SuperKey::Name(name),
                                        ..
                                    },
                                ) = module.inst(oiid).map(|i| &i.op)
                            {
                                torn_off_prop_syms.insert(*name);
                            }
                            if let Some(ef) = peel_closure_func_val(module, ov) {
                                func_escaped_as_val.set(ef.index());
                            }
                        }
                    }
                    _ => {
                        inst.op.for_each_operand(|ov| {
                            let pov = peel_movs(module, ov);
                            if let Some(ValueDef::Inst(oiid)) = module.value(pov).map(|v| v.def)
                                && !sealed_proto_loads.contains_key(&oiid)
                                && let Some(
                                    Op::LoadProp { name, .. }
                                    | Op::LoadSuper {
                                        key: SuperKey::Name(name),
                                        ..
                                    },
                                ) = module.inst(oiid).map(|i| &i.op)
                            {
                                torn_off_prop_syms.insert(*name);
                            }
                            if let Some(ef) = peel_closure_func_val(module, ov) {
                                func_escaped_as_val.set(ef.index());
                            }
                        });
                    }
                }
            }
        }
    }

    // Baseline conservative `base_method_this_open`: any `CallKind::Apply` with
    // `this == None` or primitive/nullish `this` immediately opens its target methods'
    // `this`; per-round evaluation in `mod.rs` refines receiver provenance checks
    // for all `apply_calls`.
    let mut base_method_this_open = vec![false; n_funcs];
    for ac in &apply_calls {
        let clearly_invalid_this = ac.this.is_none_or(|t| {
            is_nullish_const_val(module, t) || is_definitely_primitive_val(module, t)
        });
        if clearly_invalid_this {
            for &cf in callgraph.callees_of_call_at(ac.call_iid) {
                if let Some(slot) = base_method_this_open.get_mut(cf.index()) {
                    *slot = true;
                }
            }
            if let Some(df) = peel_closure_func_val(module, ac.callee)
                && let Some(slot) = base_method_this_open.get_mut(df.index())
            {
                *slot = true;
            }
            let pcal = peel_movs(module, ac.callee);
            if let Some(ValueDef::Inst(ciid)) = module.value(pcal).map(|v| v.def)
                && let Some(Op::LoadProp { name, .. }) = module.inst(ciid).map(|i| &i.op)
            {
                for (mfi, msym_opt) in method_sym_of.iter().enumerate() {
                    if *msym_opt == Some(*name) {
                        base_method_this_open[mfi] = true;
                    }
                }
            }
        }
    }

    let sync_return_funcs: Vec<FuncId> = (0..n_funcs)
        .filter(|&fi| !func_is_async_or_gen[fi] && !func_sync_returns[fi].is_empty())
        .map(|fi| FuncId::new(fi as u32))
        .collect();

    ClosedHarvest {
        func_entry_inst,
        this_param_of,
        classes,
        class_by_inst,
        method_owner,
        method_sym_of,
        ctor_owner,
        obj_lit_method_funcs,
        all_prop_calls,
        ctor_sym,
        obj_lits,
        lex_stores,
        lex_explicit_readers,
        unsealed_lex_env_sites,
        unmapped_lex_put_classes,
        mod_slot_keys,
        global_written_syms,
        open_callable_written_base,
        all_named_stores,
        func_sync_returns,
        sync_return_funcs,
        func_ret_nullish_only,
        func_has_variadic,
        static_written,
        ctor_new_calls,
        func_escaped_as_val,
        torn_off_prop_syms,
        ctor_super_calls,
        direct_func_calls,
        apply_calls,
        base_method_this_open,
        unsealed_wrappers,
    }
}
