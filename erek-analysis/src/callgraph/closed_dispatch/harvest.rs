//! Whole-module structural harvest pass (Pass 1) for [`super::ClosedDispatchIndex`] (`#97`).
//!
//! Extracts class definitions, object literals, lexical/module stores, constructor
//! self-return shapes, `CallKind::Apply` sites, and reactive wrapper sealability,
//! then delegates carrier propagation and mutator-cone sealing to [`super::sealing`].

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use erek_ir::op::SuperKey;
use erek_ir::{
    CallKind, ClassId, Const, FuncId, FunctionKind, InstId, LexEnvKind, LitMethodKind, Module, Op,
    Sym, ValueDef, ValueId,
};

use super::ClosedDispatchOracle;
use super::eval::{
    ClosedClassInfo, ClosedObjLitInfo, ClosedSuperRef, SdkBaseKind, is_clean_external_base_val,
    is_nullish_const_val,
};
use super::sealing::seal_carriers_and_instances;
use crate::callgraph::CallGraph;
use crate::callgraph::reactive::ReactiveModelIndex;
use crate::control::CoroutineIndex;
use crate::dataflow::callable::{FuncBitSet, ParamBinding, classify_dyn_prop_key, param_binding};
use crate::dataflow::heap::{FieldKey, peel_movs};
use crate::dataflow::lex_env::StaticLexEnvIndex;
use crate::module_link::{ModuleLinkTable, ModuleSlotRef};

pub(super) type MemberAttachCand = (InstId, FuncId, ValueId, Sym, ValueId, bool);
pub(super) type AccessorAttachCand = (InstId, FuncId, ValueId, ValueId, ValueId, ValueId, ValueId);

#[derive(Clone, Copy)]
pub(super) struct ApplyCallSite {
    pub(super) call_iid: InstId,
    pub(super) caller: FuncId,
    pub(super) callee: ValueId,
    pub(super) this: Option<ValueId>,
}

pub(super) struct ClosedHarvest {
    pub(super) func_entry_inst: Vec<Option<InstId>>,
    pub(super) this_param_of: Vec<Option<ValueId>>,
    pub(super) classes: Vec<ClosedClassInfo>,
    pub(super) class_by_inst: Vec<Option<u32>>,
    pub(super) method_owner: Vec<Option<(u32, bool)>>,
    pub(super) method_sym_of: Vec<Option<Sym>>,
    pub(super) ctor_owner: Vec<Option<u32>>,
    pub(super) obj_lit_method_funcs: FuncBitSet,
    pub(super) all_prop_calls: Vec<(InstId, Sym)>,
    pub(super) ctor_sym: Option<Sym>,
    pub(super) obj_lits: BTreeMap<InstId, ClosedObjLitInfo>,
    pub(super) lex_stores: BTreeMap<(u32, u16), Vec<(FuncId, ValueId)>>,
    pub(super) lex_explicit_readers: HashMap<(InstId, u16), Vec<(FuncId, ValueId)>>,
    pub(super) unsealed_lex_env_sites: HashSet<InstId>,
    pub(super) unmapped_lex_put_classes: HashSet<ClassId>,
    pub(super) mod_slot_keys: BTreeSet<ModuleSlotRef>,
    pub(super) global_written_syms: HashSet<Sym>,
    pub(super) open_callable_written_base: HashSet<Sym>,
    pub(super) all_named_stores: Vec<(FuncId, ValueId, Sym, ValueId)>,
    pub(super) func_sync_returns: Vec<Vec<ValueId>>,
    pub(super) sync_return_funcs: Vec<FuncId>,
    pub(super) func_ret_nullish_only: Vec<bool>,
    pub(super) func_has_variadic: Vec<bool>,
    pub(super) static_written: Vec<HashSet<Sym>>,
    pub(super) ctor_new_calls: Vec<Vec<InstId>>,
    pub(super) func_escaped_as_val: FuncBitSet,
    pub(super) torn_off_prop_syms: HashSet<Sym>,
    pub(super) ctor_super_calls: Vec<Vec<InstId>>,
    pub(super) direct_func_calls: HashMap<FuncId, Vec<InstId>>,
    pub(super) apply_calls: Vec<ApplyCallSite>,
    pub(super) base_method_this_open: Vec<bool>,
    pub(super) unsealed_wrappers: HashSet<InstId>,
}

impl ClosedHarvest {
    #[expect(
        clippy::too_many_arguments,
        reason = "internal constructor harvesting precomputed module-wide indexes"
    )]
    pub(super) fn build(
        module: &Module,
        links: &ModuleLinkTable,
        static_lex_env: &StaticLexEnvIndex,
        coroutines: &CoroutineIndex,
        reactive: &ReactiveModelIndex,
        callgraph: &CallGraph,
        oracle: &dyn ClosedDispatchOracle,
        harness_fid: Option<FuncId>,
        has_dyn_global_store: bool,
    ) -> Self {
        let n_funcs = module.functions.len();
        let n_insts = module.insts.len();

        let mut func_entry_inst = vec![None; n_funcs];
        let mut this_param_of = vec![None; n_funcs];
        for fi in 0..n_funcs {
            let fid = FuncId::new(fi as u32);
            if let Some(fd) = module.func(fid) {
                func_entry_inst[fi] = fd
                    .blocks
                    .first()
                    .and_then(|&b| module.block(b))
                    .and_then(|bb| bb.insts.first().copied());
            }
            if let ParamBinding::Precise {
                this_slot: Some(ts),
                ..
            } = param_binding(module, fid)
            {
                this_param_of[fi] = module.func(fid).and_then(|fd| fd.params.get(ts).copied());
            }
        }

        let mut classes: Vec<ClosedClassInfo> = Vec::new();
        let mut class_by_inst: Vec<Option<u32>> = vec![None; n_insts];
        let mut method_owner: Vec<Option<(u32, bool)>> = vec![None; n_funcs];
        let mut method_sym_of: Vec<Option<Sym>> = vec![None; n_funcs];
        let mut ctor_owner: Vec<Option<u32>> = vec![None; n_funcs];
        let mut obj_lits: BTreeMap<InstId, ClosedObjLitInfo> = BTreeMap::new();
        let mut lex_stores: BTreeMap<(u32, u16), Vec<(FuncId, ValueId)>> = BTreeMap::new();
        let mut lex_explicit_readers: HashMap<(InstId, u16), Vec<(FuncId, ValueId)>> =
            HashMap::new();
        let mut unsealed_lex_env_sites: HashSet<InstId> = HashSet::new();
        let mut unmapped_lex_put_classes: HashSet<ClassId> = HashSet::new();
        let mut mod_slot_keys: BTreeSet<ModuleSlotRef> = BTreeSet::new();
        let mut global_written_syms: HashSet<Sym> = HashSet::new();
        let open_callable_written_base: HashSet<Sym> = HashSet::new();
        let mut all_named_stores: Vec<(FuncId, ValueId, Sym, ValueId)> = Vec::new();
        let mut proto_loads_cand: Vec<(FuncId, InstId, ValueId, ValueId)> = Vec::new();
        let mut member_attach_cands: Vec<MemberAttachCand> = Vec::new();
        let mut accessor_attach_cands: Vec<AccessorAttachCand> = Vec::new();
        let mut attached_accessor_funcs: Vec<FuncId> = Vec::new();
        let mut func_sync_returns: Vec<Vec<ValueId>> = vec![Vec::new(); n_funcs];
        let mut func_is_async_or_gen = vec![false; n_funcs];
        let mut func_has_variadic = vec![false; n_funcs];
        let mut apply_calls: Vec<ApplyCallSite> = Vec::new();

        // Index ONLY empty `AllocObject` literals inside `LifecycleHarness` that are used
        // exclusively as `args[1]` (`params`) of `CallKind::New` (`new View(undefined, {})`),
        // never host `Want` / `lifecycle componentContext` placeholders passed to `onCreate` or `.context`.
        if let Some(hfid) = harness_fid
            && let Some(hfd) = module.func(hfid)
        {
            let mut cand_empty_allocs: HashMap<ValueId, InstId> = HashMap::new();
            let mut has_any_use: HashSet<InstId> = HashSet::new();
            let mut invalid_allocs: HashSet<InstId> = HashSet::new();
            for &b in &hfd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    if let Op::AllocObject { shape } = &inst.op
                        && let Some(res) = inst.result
                        && matches!(
                            module.consts.get(*shape),
                            Some(Const::ObjectLiteral { keys, .. }) if keys.is_empty()
                        )
                    {
                        cand_empty_allocs.insert(res, iid);
                    }
                }
            }
            for &b in &hfd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    if let Op::Mov { src } = &inst.op {
                        let ps = peel_movs(module, *src);
                        if let Some(&alloc_iid) = cand_empty_allocs.get(&ps)
                            && let Some(r) = inst.result
                        {
                            cand_empty_allocs.insert(r, alloc_iid);
                        }
                        continue;
                    }
                    inst.op.for_each_operand(|ov| {
                        let pov = peel_movs(module, ov);
                        let Some(&alloc_iid) = cand_empty_allocs.get(&pov) else {
                            return;
                        };
                        has_any_use.insert(alloc_iid);
                        let ok = match &inst.op {
                            Op::Call {
                                callee,
                                this,
                                args,
                                kind: CallKind::New,
                            } => {
                                peel_movs(module, *callee) != pov
                                    && this.is_none_or(|t| peel_movs(module, t) != pov)
                                    && args
                                        .iter()
                                        .enumerate()
                                        .all(|(ai, &av)| peel_movs(module, av) != pov || ai == 1)
                            }
                            _ => false,
                        };
                        if !ok {
                            invalid_allocs.insert(alloc_iid);
                        }
                    });
                }
            }
            for &alloc_iid in &has_any_use {
                if !invalid_allocs.contains(&alloc_iid) {
                    obj_lits.insert(
                        alloc_iid,
                        ClosedObjLitInfo {
                            sealed: true,
                            ..ClosedObjLitInfo::default()
                        },
                    );
                }
            }
        }

        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == harness_fid || fd.blocks.is_empty() {
                continue;
            }
            if matches!(
                fd.kind,
                FunctionKind::Async
                    | FunctionKind::AsyncArrow
                    | FunctionKind::Generator
                    | FunctionKind::AsyncGenerator
            ) {
                func_is_async_or_gen[fi] = true;
            }
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::AsyncFunctionEnter
                        | Op::CreateGenerator { .. }
                        | Op::CreateAsyncGenerator { .. } => {
                            func_is_async_or_gen[fi] = true;
                        }
                        Op::GetUnmappedArgs | Op::CopyRestArgs { .. } => {
                            func_has_variadic[fi] = true;
                        }
                        Op::DefineClass(cls) | Op::DefineSendableClass(cls) => {
                            let cidx = classes.len() as u32;
                            if let Some(slot) = class_by_inst.get_mut(iid.index()) {
                                *slot = Some(cidx);
                            }
                            if let Some(cslot) = ctor_owner.get_mut(cls.ctor.index()) {
                                *cslot = Some(cidx);
                            }
                            let mut static_methods = BTreeMap::new();
                            let mut instance_methods = BTreeMap::new();
                            let mut static_getters = BTreeMap::new();
                            let mut instance_getters = BTreeMap::new();
                            let mut static_accessors = HashSet::new();
                            let mut instance_accessors = HashSet::new();
                            let mut ambiguous_static = HashSet::new();
                            let mut ambiguous_instance = HashSet::new();

                            if let Some(Const::ArrayLiteral(items)) = module.consts.get(cls.members)
                            {
                                let tail_count =
                                    items.last().and_then(|&tc| match module.consts.get(tc) {
                                        Some(Const::Int8(v)) if (*v as i8) >= 0 => {
                                            Some(*v as usize)
                                        }
                                        Some(Const::Int32(v)) if (*v as i32) >= 0 => {
                                            Some(*v as usize)
                                        }
                                        Some(Const::Number(bits)) => {
                                            let v = f64::from_bits(*bits);
                                            (v.is_finite() && v >= 0.0).then_some(v as usize)
                                        }
                                        Some(Const::Int64(v)) if *v >= 0 => Some(*v as usize),
                                        Some(Const::UInt64(v)) => usize::try_from(*v).ok(),
                                        _ => None,
                                    });
                                let mut idx = 0usize;
                                let mut pair_idx = 0usize;
                                while idx + 1 < items.len() {
                                    if let (
                                        Some(Const::String(name_sym)),
                                        Some(Const::MethodRef {
                                            func: mfid,
                                            kind: lit_kind,
                                        }),
                                    ) = (
                                        module.consts.get(items[idx]),
                                        module.consts.get(items[idx + 1]),
                                    ) {
                                        let (is_static, mkind) = if let Some(attr) =
                                            cls.member_attrs.get(pair_idx)
                                        {
                                            (attr.is_static, Some(attr.kind))
                                        } else {
                                            let st = cls.member_attrs.is_empty()
                                                && tail_count.is_some_and(|n| pair_idx >= n);
                                            let fk = match lit_kind {
                                                LitMethodKind::Getter => Some(FunctionKind::Getter),
                                                LitMethodKind::Setter => Some(FunctionKind::Setter),
                                                _ => module.func(*mfid).map(|f| f.kind),
                                            };
                                            (st, fk)
                                        };
                                        if let Some(mslot) = method_owner.get_mut(mfid.index()) {
                                            *mslot = Some((cidx, is_static));
                                        }
                                        if let Some(sslot) = method_sym_of.get_mut(mfid.index()) {
                                            *sslot = Some(*name_sym);
                                        }
                                        match mkind {
                                            Some(FunctionKind::Getter) => {
                                                attached_accessor_funcs.push(*mfid);
                                                if is_static {
                                                    static_accessors.insert(*name_sym);
                                                    if let Some(prev) =
                                                        static_getters.insert(*name_sym, *mfid)
                                                        && prev != *mfid
                                                    {
                                                        ambiguous_static.insert(*name_sym);
                                                    }
                                                } else {
                                                    instance_accessors.insert(*name_sym);
                                                    if let Some(prev) =
                                                        instance_getters.insert(*name_sym, *mfid)
                                                        && prev != *mfid
                                                    {
                                                        ambiguous_instance.insert(*name_sym);
                                                    }
                                                }
                                            }
                                            Some(FunctionKind::Setter) => {
                                                attached_accessor_funcs.push(*mfid);
                                                if is_static {
                                                    static_accessors.insert(*name_sym);
                                                } else {
                                                    instance_accessors.insert(*name_sym);
                                                }
                                            }
                                            _ => {
                                                if is_static {
                                                    if let Some(prev) =
                                                        static_methods.insert(*name_sym, *mfid)
                                                        && prev != *mfid
                                                    {
                                                        ambiguous_static.insert(*name_sym);
                                                    }
                                                } else if let Some(prev) =
                                                    instance_methods.insert(*name_sym, *mfid)
                                                    && prev != *mfid
                                                {
                                                    ambiguous_instance.insert(*name_sym);
                                                }
                                            }
                                        }
                                        pair_idx += 1;
                                        idx += 2;
                                    } else {
                                        idx += 1;
                                    }
                                }
                            }

                            let heritage_opt =
                                cls.heritage.filter(|&hv| !is_nullish_const_val(module, hv));
                            classes.push(ClosedClassInfo {
                                def_inst: iid,
                                ctor: cls.ctor,
                                enclosing_func: fid,
                                heritage: heritage_opt,
                                static_methods,
                                instance_methods,
                                static_getters,
                                instance_getters,
                                static_accessors,
                                instance_accessors,
                                ambiguous_static,
                                ambiguous_instance,
                                ctor_self_well_behaved: false,
                                ctor_chain_well_behaved: false,
                                super_ref: if heritage_opt.is_none() {
                                    ClosedSuperRef::Root
                                } else {
                                    ClosedSuperRef::Unresolved
                                },
                                sub_classes: Vec::new(),
                                class_obj_sealed: true,
                                all_subclasses_sealed: false,
                                class_inst_sealed: true,
                            });
                        }
                        Op::AllocObject { shape } => {
                            let mut lit = ClosedObjLitInfo {
                                sealed: true,
                                ..ClosedObjLitInfo::default()
                            };
                            if let Some(Const::ObjectLiteral { keys, values }) =
                                module.consts.get(*shape)
                            {
                                for (&kc, &vc) in keys.iter().zip(values.iter()) {
                                    if let Some(Const::String(ksym)) = module.consts.get(kc) {
                                        match module.consts.get(vc) {
                                            Some(Const::MethodRef {
                                                func: mfid,
                                                kind: lit_kind,
                                            }) if !matches!(
                                                lit_kind,
                                                LitMethodKind::Getter | LitMethodKind::Setter
                                            ) =>
                                            {
                                                lit.methods.entry(*ksym).or_default().push(*mfid);
                                            }
                                            _ => {
                                                lit.invalid_props.insert(*ksym);
                                            }
                                        }
                                    }
                                }
                            }
                            obj_lits.insert(iid, lit);
                        }
                        Op::LoadProp { object, name }
                            if module.sym.resolve(*name) == Some("prototype") =>
                        {
                            if let Some(pres) = inst.result {
                                proto_loads_cand.push((fid, iid, *object, pres));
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
                        } => {
                            member_attach_cands.push((iid, fid, *object, *name, *value, false));
                            let po = peel_movs(module, *object);
                            if let Some(ValueDef::Inst(oiid)) = module.value(po).map(|v| v.def) {
                                if matches!(
                                    module.inst(oiid).map(|i| &i.op),
                                    Some(Op::LoadGlobalObject)
                                ) {
                                    global_written_syms.insert(*name);
                                }
                                if let Some(lit) = obj_lits.get_mut(&oiid) {
                                    lit.stores.entry(*name).or_default().push((fid, *value));
                                }
                            }
                        }
                        Op::DefineMethod {
                            object, name, func, ..
                        } => {
                            member_attach_cands.push((iid, fid, *object, *name, *func, true));
                            let po = peel_movs(module, *object);
                            if let Some(ValueDef::Inst(oiid)) = module.value(po).map(|v| v.def) {
                                if matches!(
                                    module.inst(oiid).map(|i| &i.op),
                                    Some(Op::LoadGlobalObject)
                                ) {
                                    global_written_syms.insert(*name);
                                }
                                if let Some(lit) = obj_lits.get_mut(&oiid) {
                                    lit.stores.entry(*name).or_default().push((fid, *func));
                                }
                            }
                        }
                        Op::DefineGetterSetterByValue {
                            obj,
                            key,
                            getter,
                            setter,
                            set_name,
                        } => {
                            accessor_attach_cands
                                .push((iid, fid, *obj, *key, *getter, *setter, *set_name));
                        }
                        Op::StoreSuper {
                            key: SuperKey::Name(name),
                            this_value,
                            value,
                        } => {
                            all_named_stores.push((fid, *this_value, *name, *value));
                        }
                        Op::StorePropDyn { object, key, value }
                        | Op::StoreOwnPropDyn {
                            object, key, value, ..
                        } => {
                            if let FieldKey::Named(name) = classify_dyn_prop_key(module, *key) {
                                all_named_stores.push((fid, *object, name, *value));
                            } else {
                                let po = peel_movs(module, *object);
                                if let Some(ValueDef::Inst(oiid)) = module.value(po).map(|v| v.def)
                                    && matches!(
                                        module.inst(oiid).map(|i| &i.op),
                                        Some(Op::LoadGlobalObject)
                                    )
                                {
                                    // Dynamic write on `globalThis`: treat as `has_dyn_global_store`.
                                }
                            }
                        }
                        Op::Call {
                            kind: CallKind::Direct | CallKind::Dynamic,
                            ..
                        } if reactive
                            .view_param_sync_call(iid)
                            .is_some_and(|psc| psc.prop.is_some()) =>
                        {
                            if let Some(psc) = reactive.view_param_sync_call(iid)
                                && let Some(prop) = psc.prop
                            {
                                all_named_stores.push((fid, psc.recv, prop, psc.value));
                            }
                        }
                        Op::PutLexVar {
                            slot, value, kind, ..
                        } if *kind != LexEnvKind::Patch => {
                            let eids = static_lex_env.env_ids_at(iid);
                            if eids.is_empty() {
                                unmapped_lex_put_classes.insert(fd.class_id);
                            } else {
                                for &eid in eids {
                                    lex_stores
                                        .entry((eid, *slot))
                                        .or_default()
                                        .push((fid, *value));
                                }
                            }
                        }
                        Op::GetLexVar { slot, kind, .. } if *kind != LexEnvKind::Patch => {
                            let eids = static_lex_env.env_ids_at(iid);
                            if eids.is_empty() {
                                for &ub in &fd.blocks {
                                    if let Some(ubb) = module.block(ub) {
                                        for &ui in &ubb.insts {
                                            if matches!(
                                                module.inst(ui).map(|ins| &ins.op),
                                                Some(
                                                    Op::NewLexEnv { .. }
                                                        | Op::NewLexEnvWithName { .. }
                                                )
                                            ) {
                                                unsealed_lex_env_sites.insert(ui);
                                            }
                                        }
                                    }
                                }
                            } else if let Some(res_v) = inst.result {
                                for &es in static_lex_env.explicit_sites_at(iid) {
                                    lex_explicit_readers
                                        .entry((es, *slot))
                                        .or_default()
                                        .push((fid, res_v));
                                }
                            }
                        }
                        Op::StoreModuleVar { index, .. } => {
                            mod_slot_keys.insert(ModuleSlotRef {
                                class_id: fd.class_id,
                                slot: *index,
                            });
                        }
                        Op::StoreGlobal { name, .. }
                        | Op::StoreGlobalRecord { name, .. }
                        | Op::TryStoreGlobal { name, .. } => {
                            global_written_syms.insert(*name);
                        }
                        Op::Call {
                            callee,
                            this,
                            kind: CallKind::Apply,
                            ..
                        } => {
                            apply_calls.push(ApplyCallSite {
                                call_iid: iid,
                                caller: fid,
                                callee: *callee,
                                this: *this,
                            });
                        }
                        Op::Return { value: Some(rv) } => {
                            func_sync_returns[fi].push(*rv);
                        }
                        _ => {}
                    }
                }
            }
        }

        // Evaluate `ctor_self_well_behaved` and initial external-base `super_ref`
        // (treating dynamic global writes conservatively via `has_dyn_global_store`).
        for cls in &mut classes {
            let ctor_this = this_param_of.get(cls.ctor.index()).copied().flatten();
            let wb = module.func(cls.ctor).is_some_and(|cfd| {
                if cfd.is_external || cfd.blocks.is_empty() {
                    return false;
                }
                let mut self_vals: HashSet<ValueId> = HashSet::new();
                if let Some(ct) = ctor_this {
                    self_vals.insert(ct);
                }
                for &cb in &cfd.blocks {
                    let Some(cbb) = module.block(cb) else {
                        continue;
                    };
                    for &ci in &cbb.insts {
                        if let Some(cinst) = module.inst(ci)
                            && let Some(cres) = cinst.result
                            && matches!(
                                cinst.op,
                                Op::Call {
                                    kind: CallKind::Super
                                        | CallKind::SuperForwardAllArgs
                                        | CallKind::SuperSpread,
                                    ..
                                }
                            )
                        {
                            self_vals.insert(cres);
                        }
                    }
                }
                let mut ch = true;
                while ch {
                    ch = false;
                    for &cb in &cfd.blocks {
                        let Some(cbb) = module.block(cb) else {
                            continue;
                        };
                        for &ci in &cbb.insts {
                            let Some(cinst) = module.inst(ci) else {
                                continue;
                            };
                            let Some(cres) = cinst.result else {
                                continue;
                            };
                            if self_vals.contains(&cres) {
                                continue;
                            }
                            let is_self = match &cinst.op {
                                Op::Mov { src } => {
                                    self_vals.contains(src) || is_nullish_const_val(module, *src)
                                }
                                Op::Phi { entries } => {
                                    !entries.is_empty()
                                        && entries.iter().all(|(_, inc)| {
                                            self_vals.contains(inc)
                                                || is_nullish_const_val(module, *inc)
                                        })
                                }
                                Op::GetLexVar { slot, kind, .. }
                                    if *kind != LexEnvKind::Patch
                                        && !unmapped_lex_put_classes.contains(&cfd.class_id) =>
                                {
                                    let eids = static_lex_env.env_ids_at(ci);
                                    !eids.is_empty()
                                        && eids.iter().all(|&eid| {
                                            lex_stores.get(&(eid, *slot)).is_some_and(|st| {
                                                !st.is_empty()
                                                    && st.iter().all(|&(sfid, sv)| {
                                                        sfid == cls.ctor
                                                            && (self_vals.contains(&sv)
                                                                || is_nullish_const_val(module, sv))
                                                    })
                                            })
                                        })
                                }
                                _ => false,
                            };
                            if is_self {
                                ch |= self_vals.insert(cres);
                            }
                        }
                    }
                }
                cfd.blocks.iter().all(|&cb| {
                    module.block(cb).is_none_or(|cbb| {
                        cbb.insts
                            .iter()
                            .all(|&ci| match module.inst(ci).map(|ins| &ins.op) {
                                Some(Op::Return { value: Some(rv) }) => {
                                    let prv = peel_movs(module, *rv);
                                    self_vals.contains(rv)
                                        || self_vals.contains(&prv)
                                        || is_nullish_const_val(module, prv)
                                }
                                _ => true,
                            })
                    })
                })
            });
            if reactive.is_direct_sdk_view_class(cls.def_inst) {
                cls.super_ref = ClosedSuperRef::KnownSdkBase(SdkBaseKind::ReactiveView);
            } else if reactive.is_direct_sdk_lifecycle_class(cls.def_inst) {
                cls.super_ref = ClosedSuperRef::KnownSdkBase(SdkBaseKind::HostLifecycle);
            } else if !has_dyn_global_store
                && cls.heritage.is_some_and(|hv| {
                    is_clean_external_base_val(
                        module,
                        links,
                        &global_written_syms,
                        cls.enclosing_func,
                        hv,
                    )
                })
            {
                cls.super_ref = ClosedSuperRef::ExternalBase;
            }
            cls.ctor_self_well_behaved = wb;
            cls.ctor_chain_well_behaved = wb
                && matches!(
                    cls.super_ref,
                    ClosedSuperRef::Root
                        | ClosedSuperRef::KnownSdkBase(_)
                        | ClosedSuperRef::ExternalBase
                );
        }

        let mut func_ret_nullish_only = vec![false; n_funcs];
        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) != harness_fid
                && !fd.is_external
                && !fd.blocks.is_empty()
                && !func_is_async_or_gen[fi]
                && func_sync_returns[fi]
                    .iter()
                    .all(|&rv| is_nullish_const_val(module, rv))
            {
                func_ret_nullish_only[fi] = true;
            }
        }

        seal_carriers_and_instances(
            module,
            links,
            static_lex_env,
            coroutines,
            reactive,
            callgraph,
            oracle,
            harness_fid,
            has_dyn_global_store,
            func_entry_inst,
            this_param_of,
            classes,
            class_by_inst,
            method_owner,
            method_sym_of,
            ctor_owner,
            obj_lits,
            lex_stores,
            lex_explicit_readers,
            unsealed_lex_env_sites,
            unmapped_lex_put_classes,
            mod_slot_keys,
            global_written_syms,
            open_callable_written_base,
            all_named_stores,
            proto_loads_cand,
            member_attach_cands,
            accessor_attach_cands,
            attached_accessor_funcs,
            func_sync_returns,
            func_ret_nullish_only,
            func_is_async_or_gen,
            func_has_variadic,
            apply_calls,
        )
    }
}
