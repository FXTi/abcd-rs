//! ArkUI `ViewPU` / `View` / `ViewV2` / `BaseCustomDialog` and OHOS lifecycle
//! (`UIAbility`, `*ExtensionAbility`, `AbilityStage`) local component hierarchy,
//! `this` tracking, and `super(...)` / `super.<m>(...)` / method override
//! resolution (`#97`, `#99`).

use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

use abcd_analysis::dataflow::definitely_not_callable;
use abcd_analysis::dataflow::heap::peel_movs;
use abcd_analysis::dataflow::ifds::CallGraphOracle;
use abcd_analysis::dataflow::{ParamBinding, const_string_sym, param_binding};
use abcd_ir::{
    CallKind, ClassId, Const, ConstId, FuncId, FunctionKind, InstId, LexEnvKind, LitMethodKind,
    Module, Op, Sym, ValueDef, ValueId,
};

use super::TaintProblem;
use super::arkui_ohos::{
    SdkBaseKind, is_nullish_val, is_plausible_view_this_recv, is_sdk_storage_ident,
    peel_movs_and_hole_checks, resolve_sdk_base_kind,
};

#[inline]
pub(super) fn is_view_bookkeeping_method_name(name: &str) -> bool {
    matches!(
        name,
        "finalizeConstruction"
            | "updateDirtyElements"
            | "id__"
            | "aboutToBeDeletedInternal"
            | "purgeDependencyOnElmtId"
            | "purgeVariableDependenciesOnElmtId"
            | "markStatic"
            | "rerender"
            | "getUniqueId"
            | "isFirstRender"
            | "aboutToReuseInternal"
            | "aboutToRecycleInternal"
            | "recycleSelf"
            | "resetStateVarsOnReuse"
            | "__mkRepeatAPI"
    )
}

#[inline]
pub(super) fn is_modeled_sdk_view_method_name(name: &str) -> bool {
    matches!(
        name,
        "declareWatch"
            | "observeComponentCreation"
            | "observeComponentCreation2"
            | "ifElseBranchUpdateFunction"
            | "forEachUpdateFunction"
            | "initParam"
            | "updateParam"
    ) || is_view_bookkeeping_method_name(name)
}

fn peel_callable_func(module: &Module, root: ValueId) -> Option<FuncId> {
    let mut cur = root;
    for _ in 0..16 {
        let pv = peel_movs(module, cur);
        let v = module.value(pv)?;
        match v.def {
            ValueDef::Const(cid) => {
                return match module.consts.get(cid) {
                    Some(Const::MethodRef { func, .. }) => Some(*func),
                    _ => None,
                };
            }
            ValueDef::Inst(iid) => match &module.inst(iid)?.op {
                Op::DefineFunc { body, .. } => return Some(*body),
                Op::AllocClosure { func }
                | Op::CreateGenerator { func }
                | Op::CreateAsyncGenerator { func }
                | Op::DefineMethod { func, .. } => {
                    cur = *func;
                }
                Op::LoadConst(cid) => {
                    return match module.consts.get(*cid) {
                        Some(Const::MethodRef { func, .. }) => Some(*func),
                        _ => None,
                    };
                }
                _ => return None,
            },
            ValueDef::Param(_) | ValueDef::ExceptionParam(_) => return None,
        }
    }
    None
}

#[inline]
fn merge_sdk_kind(
    dst: &mut HashMap<ValueId, Option<SdkBaseKind>>,
    v: ValueId,
    k: Option<SdkBaseKind>,
) {
    match dst.get_mut(&v) {
        None => {
            dst.insert(v, k);
        }
        Some(slot) => {
            if *slot != k {
                *slot = None;
            }
        }
    }
}

pub(super) struct LocalViewHierarchy {
    pub(super) ctor_to_class_site: HashMap<FuncId, InstId>,
    view_class_sites: HashSet<InstId>,
    sdk_base_class_sites: HashSet<InstId>,
    direct_sdk_base_classes: HashSet<InstId>,
    proto_mutated_classes: HashSet<InstId>,
    class_super_site: HashMap<InstId, InstId>,
    class_sub_sites: HashMap<InstId, Vec<InstId>>,
    pub(super) view_func_class_site: HashMap<FuncId, InstId>,
    pub(super) sdk_func_class_site: HashMap<FuncId, InstId>,
    pub(super) ambiguous_sdk_funcs: HashSet<FuncId>,
    ctor_of_sdk_func: HashMap<FuncId, FuncId>,
    direct_sdk_member_funcs: HashSet<FuncId>,
    own_inst_overrides: HashSet<(InstId, Sym)>,
    bridged_prop_set: HashSet<(InstId, Sym)>,
    dyn_overridden_classes: HashSet<InstId>,
    inst_methods_by_class: HashMap<(InstId, Sym), Vec<FuncId>>,
    shadowed_sdk_view_methods: HashSet<Sym>,
    all_sdk_view_methods_shadowed: bool,
    valid_sdk_this: HashMap<FuncId, HashSet<ValueId>>,
    non_this_lex_slots: HashSet<(u32, u16)>,
}

impl LocalViewHierarchy {
    pub(super) fn build(problem: &TaintProblem<'_>) -> Self {
        let module = problem.module;
        let links = &problem.links;
        let lex_env = &problem.static_lex_env;

        let mut class_sites_ordered: Vec<(InstId, FuncId, FuncId, Option<ValueId>)> = Vec::new();
        let mut ctor_to_class_site: HashMap<FuncId, InstId> = HashMap::new();
        let mut val_cls: HashMap<ValueId, Vec<InstId>> = HashMap::new();
        let mut lex_cls: HashMap<(u32, u16), Vec<InstId>> = HashMap::new();
        let mut mod_cls: HashMap<(ClassId, u32), Vec<InstId>> = HashMap::new();
        let mut val_sdk: HashMap<ValueId, Option<SdkBaseKind>> = HashMap::new();
        let mut lex_sdk: HashMap<(u32, u16), Option<SdkBaseKind>> = HashMap::new();
        let mut mod_sdk: HashMap<(ClassId, u32), Option<SdkBaseKind>> = HashMap::new();
        let mut observed_calls: HashSet<InstId> = HashSet::new();
        let mut carrier_insts: Vec<(ClassId, InstId)> = Vec::new();

        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == problem.harness.fid || fd.blocks.is_empty() {
                continue;
            }
            let f_cid = links.func_class(fid).unwrap_or(fd.class_id);
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    if let Some(r) = inst.result
                        && let Some(sk) =
                            resolve_sdk_base_kind(module, links, &problem.global_stores, f_cid, r)
                    {
                        val_sdk.insert(r, Some(sk));
                    }
                    match &inst.op {
                        Op::DefineClass(cls) | Op::DefineSendableClass(cls) => {
                            class_sites_ordered.push((iid, fid, cls.ctor, cls.heritage));
                            ctor_to_class_site.insert(cls.ctor, iid);
                            if let Some(r) = inst.result {
                                val_cls.entry(r).or_default().push(iid);
                            }
                        }
                        Op::Mov { .. } | Op::Phi { .. } | Op::LoadModuleVar { .. } => {
                            if inst.result.is_some() {
                                carrier_insts.push((f_cid, iid));
                            }
                        }
                        Op::LoadProp { object, .. } => {
                            if inst.result.is_some() {
                                let po = peel_movs(module, *object);
                                if matches!(
                                    module.value(po).and_then(|v| match v.def {
                                        ValueDef::Inst(oi) => module.inst(oi).map(|i| &i.op),
                                        _ => None,
                                    }),
                                    Some(Op::GetModuleNamespace { .. })
                                ) {
                                    carrier_insts.push((f_cid, iid));
                                }
                            }
                        }
                        Op::PutLexVar { kind, .. } if *kind != LexEnvKind::Patch => {
                            carrier_insts.push((f_cid, iid));
                        }
                        Op::GetLexVar { kind, .. } if *kind != LexEnvKind::Patch => {
                            if inst.result.is_some() {
                                carrier_insts.push((f_cid, iid));
                            }
                        }
                        Op::StoreModuleVar { .. } => {
                            carrier_insts.push((f_cid, iid));
                        }
                        Op::Call {
                            callee,
                            args,
                            kind: CallKind::Direct | CallKind::Dynamic,
                            ..
                        } if args.len() == 1 => {
                            if matches!(
                                is_sdk_storage_ident(
                                    module,
                                    links,
                                    &problem.global_stores,
                                    f_cid,
                                    *callee,
                                ),
                                Some("Observed" | "ObservedV2")
                            ) {
                                observed_calls.insert(iid);
                                if inst.result.is_some() {
                                    carrier_insts.push((f_cid, iid));
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        let push_site = |dst: &mut Vec<InstId>, s: InstId| {
            if !dst.contains(&s) && dst.len() < 32 {
                dst.push(s);
            }
        };
        if !val_cls.is_empty() || !val_sdk.is_empty() {
            for _ in 0..4 {
                for &(f_cid, iid) in &carrier_insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::Mov { src } => {
                            if let Some(r) = inst.result {
                                if let Some(cs) = val_cls.get(src).cloned() {
                                    let dst = val_cls.entry(r).or_default();
                                    for c in cs {
                                        push_site(dst, c);
                                    }
                                }
                                if let Some(&sk) = val_sdk.get(src) {
                                    merge_sdk_kind(&mut val_sdk, r, sk);
                                }
                            }
                        }
                        Op::Phi { entries } => {
                            if let Some(r) = inst.result {
                                let mut acc = Vec::new();
                                for (_, inc) in entries {
                                    if let Some(cs) = val_cls.get(inc) {
                                        for &c in cs {
                                            push_site(&mut acc, c);
                                        }
                                    }
                                }
                                if !acc.is_empty() {
                                    let dst = val_cls.entry(r).or_default();
                                    for c in acc {
                                        push_site(dst, c);
                                    }
                                }
                                if !entries.is_empty()
                                    && entries.iter().all(|(_, inc)| {
                                        *inc == r
                                            || is_nullish_val(module, *inc)
                                            || val_sdk.get(inc).is_some_and(Option::is_some)
                                    })
                                    && entries.iter().any(|(_, inc)| {
                                        *inc != r && val_sdk.get(inc).is_some_and(Option::is_some)
                                    })
                                {
                                    for (_, inc) in entries {
                                        if *inc != r
                                            && !is_nullish_val(module, *inc)
                                            && let Some(&sk) = val_sdk.get(inc)
                                        {
                                            merge_sdk_kind(&mut val_sdk, r, sk);
                                        }
                                    }
                                }
                            }
                        }
                        Op::PutLexVar {
                            slot, value, kind, ..
                        } if *kind != LexEnvKind::Patch => {
                            if let Some(cs) = val_cls.get(value).cloned() {
                                for &eid in lex_env.env_ids_at(iid) {
                                    let dst = lex_cls.entry((eid, *slot)).or_default();
                                    for &c in &cs {
                                        push_site(dst, c);
                                    }
                                }
                            }
                            if !is_nullish_val(module, *value) {
                                let pv = peel_movs_and_hole_checks(module, *value);
                                let sk = val_sdk
                                    .get(value)
                                    .copied()
                                    .or_else(|| val_sdk.get(&pv).copied())
                                    .unwrap_or(None);
                                for &eid in lex_env.env_ids_at(iid) {
                                    match lex_sdk.get_mut(&(eid, *slot)) {
                                        None => {
                                            lex_sdk.insert((eid, *slot), sk);
                                        }
                                        Some(slot_sk) => {
                                            if *slot_sk != sk {
                                                *slot_sk = None;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        Op::GetLexVar { slot, kind, .. } if *kind != LexEnvKind::Patch => {
                            if let Some(r) = inst.result {
                                let eids = lex_env.env_ids_at(iid);
                                for &eid in eids {
                                    if let Some(cs) = lex_cls.get(&(eid, *slot)).cloned() {
                                        let dst = val_cls.entry(r).or_default();
                                        for c in cs {
                                            push_site(dst, c);
                                        }
                                    }
                                }
                                if !eids.is_empty()
                                    && eids.iter().all(|&eid| {
                                        lex_sdk.get(&(eid, *slot)).is_some_and(Option::is_some)
                                    })
                                {
                                    for &eid in eids {
                                        if let Some(&sk) = lex_sdk.get(&(eid, *slot)) {
                                            merge_sdk_kind(&mut val_sdk, r, sk);
                                        }
                                    }
                                }
                            }
                        }
                        Op::StoreModuleVar { index, value } => {
                            if let Some(cs) = val_cls.get(value).cloned() {
                                let dst = mod_cls.entry((f_cid, *index)).or_default();
                                for c in cs {
                                    push_site(dst, c);
                                }
                            }
                            if !is_nullish_val(module, *value) {
                                let pv = peel_movs_and_hole_checks(module, *value);
                                let sk = val_sdk
                                    .get(value)
                                    .copied()
                                    .or_else(|| val_sdk.get(&pv).copied())
                                    .unwrap_or(None);
                                match mod_sdk.get_mut(&(f_cid, *index)) {
                                    None => {
                                        mod_sdk.insert((f_cid, *index), sk);
                                    }
                                    Some(slot_sk) => {
                                        if *slot_sk != sk {
                                            *slot_sk = None;
                                        }
                                    }
                                }
                            }
                        }
                        Op::LoadModuleVar { index, kind } => {
                            if let Some(r) = inst.result {
                                if kind.is_local() {
                                    if let Some(cs) = mod_cls.get(&(f_cid, *index)).cloned() {
                                        let dst = val_cls.entry(r).or_default();
                                        for c in cs {
                                            push_site(dst, c);
                                        }
                                    }
                                    if let Some(&sk) = mod_sdk.get(&(f_cid, *index))
                                        && sk.is_some()
                                    {
                                        merge_sdk_kind(&mut val_sdk, r, sk);
                                    }
                                } else if let Some(ext) = links.external_load(f_cid, *index) {
                                    for sr in &ext.slots {
                                        if let Some(cs) =
                                            mod_cls.get(&(sr.class_id, sr.slot)).cloned()
                                        {
                                            let dst = val_cls.entry(r).or_default();
                                            for c in cs {
                                                push_site(dst, c);
                                            }
                                        }
                                    }
                                    if ext.external_imports.is_empty()
                                        && !ext.slots.is_empty()
                                        && ext.slots.iter().all(|sr| {
                                            mod_sdk
                                                .get(&(sr.class_id, sr.slot))
                                                .is_some_and(Option::is_some)
                                        })
                                    {
                                        for sr in &ext.slots {
                                            if let Some(&sk) = mod_sdk.get(&(sr.class_id, sr.slot))
                                            {
                                                merge_sdk_kind(&mut val_sdk, r, sk);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        Op::LoadProp { object, name } => {
                            if let Some(r) = inst.result {
                                let po = peel_movs(module, *object);
                                if let Some(ValueDef::Inst(oi)) = module.value(po).map(|v| v.def)
                                    && let Some(Op::GetModuleNamespace { index }) =
                                        module.inst(oi).map(|i| &i.op)
                                    && let Some(ns_cid) = links.namespace_target(f_cid, *index)
                                    && let Some(slots) =
                                        links.namespace_exports(ns_cid).and_then(|m| m.get(name))
                                {
                                    for sr in slots {
                                        if let Some(cs) =
                                            mod_cls.get(&(sr.class_id, sr.slot)).cloned()
                                        {
                                            let dst = val_cls.entry(r).or_default();
                                            for c in cs {
                                                push_site(dst, c);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        Op::Call { args, .. } if observed_calls.contains(&iid) => {
                            if let Some(r) = inst.result
                                && let [arg0] = args.as_slice()
                            {
                                if let Some(cs) = val_cls.get(arg0).cloned() {
                                    let dst = val_cls.entry(r).or_default();
                                    for c in cs {
                                        push_site(dst, c);
                                    }
                                }
                                if let Some(&sk) = val_sdk.get(arg0) {
                                    merge_sdk_kind(&mut val_sdk, r, sk);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        let mut view_class_sites: HashSet<InstId> = HashSet::new();
        let mut sdk_base_class_sites: HashSet<InstId> = HashSet::new();
        let mut direct_sdk_base_classes: HashSet<InstId> = HashSet::new();
        let mut class_super_site: HashMap<InstId, InstId> = HashMap::new();
        let mut class_sub_sites: HashMap<InstId, Vec<InstId>> = HashMap::new();

        for &(cls_site, enc_fid, _ctor, heritage) in &class_sites_ordered {
            let Some(hv) = heritage else { continue };
            let phv = peel_movs(module, hv);
            let f_cid = links
                .func_class(enc_fid)
                .or_else(|| module.func(enc_fid).map(|f| f.class_id))
                .unwrap_or(ClassId::new(0));
            let cls_cands = val_cls.get(&hv).or_else(|| val_cls.get(&phv));
            let sdk_kind_opt = val_sdk
                .get(&hv)
                .copied()
                .flatten()
                .or_else(|| val_sdk.get(&phv).copied().flatten())
                .or_else(|| {
                    resolve_sdk_base_kind(module, links, &problem.global_stores, f_cid, hv)
                });
            if let Some(cs) = cls_cands
                && !cs.is_empty()
            {
                if sdk_kind_opt.is_none()
                    && let [sup_site] = cs.as_slice()
                    && *sup_site != cls_site
                {
                    class_super_site.insert(cls_site, *sup_site);
                    class_sub_sites.entry(*sup_site).or_default().push(cls_site);
                }
            } else if let Some(sk) = sdk_kind_opt {
                direct_sdk_base_classes.insert(cls_site);
                sdk_base_class_sites.insert(cls_site);
                if sk == SdkBaseKind::ArkUiView {
                    view_class_sites.insert(cls_site);
                }
            }
        }

        let mut grew = true;
        while grew {
            grew = false;
            for &(cls_site, ..) in &class_sites_ordered {
                if let Some(&sup) = class_super_site.get(&cls_site) {
                    if view_class_sites.contains(&sup) && view_class_sites.insert(cls_site) {
                        grew = true;
                    }
                    if sdk_base_class_sites.contains(&sup) && sdk_base_class_sites.insert(cls_site)
                    {
                        grew = true;
                    }
                }
            }
        }

        if sdk_base_class_sites.is_empty() {
            return Self {
                ctor_to_class_site,
                view_class_sites,
                sdk_base_class_sites,
                direct_sdk_base_classes,
                proto_mutated_classes: HashSet::new(),
                class_super_site,
                class_sub_sites,
                view_func_class_site: HashMap::new(),
                sdk_func_class_site: HashMap::new(),
                ambiguous_sdk_funcs: HashSet::new(),
                ctor_of_sdk_func: HashMap::new(),
                direct_sdk_member_funcs: HashSet::new(),
                own_inst_overrides: HashSet::new(),
                bridged_prop_set: HashSet::new(),
                dyn_overridden_classes: HashSet::new(),
                inst_methods_by_class: HashMap::new(),
                shadowed_sdk_view_methods: HashSet::new(),
                all_sdk_view_methods_shadowed: false,
                valid_sdk_this: HashMap::new(),
                non_this_lex_slots: HashSet::new(),
            };
        }

        let mut bridged_prop_set: HashSet<(InstId, Sym)> = HashSet::new();
        if let Some(pi) = problem.arkui.prop_index() {
            for &cs in &view_class_sites {
                for br in pi.bridges_of_class(cs) {
                    bridged_prop_set.insert((cs, br.prop));
                }
            }
        }

        let mut proto_to_cls: HashMap<ValueId, InstId> = HashMap::new();
        let mut sdk_view_protos: HashSet<ValueId> = HashSet::new();
        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == problem.harness.fid || fd.blocks.is_empty() {
                continue;
            }
            let f_cid = links.func_class(fid).unwrap_or(fd.class_id);
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::LoadProp { object, name }
                            if module.sym.resolve(*name) == Some("prototype") =>
                        {
                            let pobj = peel_movs(module, *object);
                            if let Some(r) = inst.result {
                                if let Some(cs) = val_cls.get(object).or_else(|| val_cls.get(&pobj))
                                    && let [cls_site] = cs.as_slice()
                                {
                                    proto_to_cls.insert(r, *cls_site);
                                } else if val_sdk
                                    .get(object)
                                    .copied()
                                    .flatten()
                                    .or_else(|| val_sdk.get(&pobj).copied().flatten())
                                    .or_else(|| {
                                        resolve_sdk_base_kind(
                                            module,
                                            links,
                                            &problem.global_stores,
                                            f_cid,
                                            *object,
                                        )
                                    })
                                    .is_some()
                                {
                                    sdk_view_protos.insert(r);
                                }
                            }
                        }
                        Op::Mov { src } => {
                            if let Some(r) = inst.result {
                                if let Some(&cls_site) = proto_to_cls.get(src) {
                                    proto_to_cls.insert(r, cls_site);
                                }
                                if sdk_view_protos.contains(src) {
                                    sdk_view_protos.insert(r);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        let mut view_func_class_site: HashMap<FuncId, InstId> = HashMap::new();
        let mut sdk_func_class_site: HashMap<FuncId, InstId> = HashMap::new();
        let mut ambiguous_sdk_funcs: HashSet<FuncId> = HashSet::new();
        let mut ctor_of_sdk_func: HashMap<FuncId, FuncId> = HashMap::new();
        let mut direct_sdk_member_funcs: HashSet<FuncId> = HashSet::new();
        let mut proto_mutated_classes: HashSet<InstId> = HashSet::new();
        let mut own_inst_overrides: HashSet<(InstId, Sym)> = HashSet::new();
        let mut dyn_overridden_classes: HashSet<InstId> = HashSet::new();
        let mut inst_methods_by_class: HashMap<(InstId, Sym), Vec<FuncId>> = HashMap::new();
        let mut shadowed_sdk_view_methods: HashSet<Sym> = HashSet::new();
        let mut all_sdk_view_methods_shadowed = false;

        let bind_sdk_func = |sdk_map: &mut HashMap<FuncId, InstId>,
                             ambig: &mut HashSet<FuncId>,
                             fid: FuncId,
                             cs: InstId| {
            if let Some(&prev) = sdk_map.get(&fid) {
                if prev != cs {
                    ambig.insert(fid);
                }
            } else {
                sdk_map.insert(fid, cs);
            }
        };

        let push_method =
            |map: &mut HashMap<(InstId, Sym), Vec<FuncId>>, cs: InstId, sym: Sym, fid: FuncId| {
                if module
                    .func(fid)
                    .is_some_and(|f| !f.is_external && !f.blocks.is_empty())
                {
                    let list = map.entry((cs, sym)).or_default();
                    if !list.contains(&fid) {
                        list.push(fid);
                    }
                }
            };

        for &(cls_site, _enc_fid, ctor, _heritage) in &class_sites_ordered {
            let is_view_cls = view_class_sites.contains(&cls_site);
            let is_sdk_cls = sdk_base_class_sites.contains(&cls_site);
            if is_view_cls {
                view_func_class_site.insert(ctor, cls_site);
            }
            if is_sdk_cls {
                bind_sdk_func(
                    &mut sdk_func_class_site,
                    &mut ambiguous_sdk_funcs,
                    ctor,
                    cls_site,
                );
                ctor_of_sdk_func.insert(ctor, ctor);
                direct_sdk_member_funcs.insert(ctor);
            }
            let Some(Op::DefineClass(cls) | Op::DefineSendableClass(cls)) =
                module.inst(cls_site).map(|i| &i.op)
            else {
                continue;
            };
            let mut c_stack = vec![cls.members];
            let mut c_seen: Vec<ConstId> = Vec::new();
            while let Some(cur_cid) = c_stack.pop() {
                if c_seen.contains(&cur_cid) || c_seen.len() >= 16 {
                    continue;
                }
                c_seen.push(cur_cid);
                match module.consts.get(cur_cid) {
                    Some(Const::LiteralBufferRef(inner)) => c_stack.push(*inner),
                    Some(Const::ArrayLiteral(items)) => {
                        let tail_count = items.last().and_then(|&tc| match module.consts.get(tc) {
                            Some(Const::Int8(v)) if (*v as i8) >= 0 => Some(*v as usize),
                            Some(Const::Int32(v)) if (*v as i32) >= 0 => Some(*v as usize),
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
                                if is_view_cls {
                                    view_func_class_site.insert(*mfid, cls_site);
                                }
                                if is_sdk_cls {
                                    bind_sdk_func(
                                        &mut sdk_func_class_site,
                                        &mut ambiguous_sdk_funcs,
                                        *mfid,
                                        cls_site,
                                    );
                                    direct_sdk_member_funcs.insert(*mfid);
                                }
                                let (is_static, mkind) =
                                    if let Some(attr) = cls.member_attrs.get(pair_idx) {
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
                                if !is_static {
                                    if !matches!(
                                        mkind,
                                        Some(FunctionKind::Getter | FunctionKind::Setter)
                                    ) {
                                        own_inst_overrides.insert((cls_site, *name_sym));
                                        push_method(
                                            &mut inst_methods_by_class,
                                            cls_site,
                                            *name_sym,
                                            *mfid,
                                        );
                                    } else if !bridged_prop_set.contains(&(cls_site, *name_sym)) {
                                        own_inst_overrides.insert((cls_site, *name_sym));
                                    }
                                }
                                pair_idx += 1;
                                idx += 2;
                            } else {
                                idx += 1;
                            }
                        }
                    }
                    Some(Const::ObjectLiteral { keys, values }) => {
                        for (&kc, &vc) in keys.iter().zip(values.iter()) {
                            if let (
                                Some(Const::String(name_sym)),
                                Some(Const::MethodRef {
                                    func: mfid,
                                    kind: lit_kind,
                                }),
                            ) = (module.consts.get(kc), module.consts.get(vc))
                            {
                                if is_view_cls {
                                    view_func_class_site.insert(*mfid, cls_site);
                                }
                                if is_sdk_cls {
                                    bind_sdk_func(
                                        &mut sdk_func_class_site,
                                        &mut ambiguous_sdk_funcs,
                                        *mfid,
                                        cls_site,
                                    );
                                    direct_sdk_member_funcs.insert(*mfid);
                                }
                                if !matches!(
                                    lit_kind,
                                    LitMethodKind::Getter | LitMethodKind::Setter
                                ) {
                                    own_inst_overrides.insert((cls_site, *name_sym));
                                    push_method(
                                        &mut inst_methods_by_class,
                                        cls_site,
                                        *name_sym,
                                        *mfid,
                                    );
                                } else if !bridged_prop_set.contains(&(cls_site, *name_sym)) {
                                    own_inst_overrides.insert((cls_site, *name_sym));
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == problem.harness.fid || fd.blocks.is_empty() {
                continue;
            }
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::SetObjectWithProto { obj, .. } => {
                            let pobj = peel_movs(module, *obj);
                            if let Some(&cls_site) =
                                proto_to_cls.get(obj).or_else(|| proto_to_cls.get(&pobj))
                            {
                                proto_mutated_classes.insert(cls_site);
                            }
                            if let Some(cs) = val_cls.get(obj).or_else(|| val_cls.get(&pobj)) {
                                for &cls_site in cs {
                                    proto_mutated_classes.insert(cls_site);
                                }
                            }
                            if sdk_view_protos.contains(obj) || sdk_view_protos.contains(&pobj) {
                                all_sdk_view_methods_shadowed = true;
                            }
                        }
                        Op::DefineMethod {
                            object,
                            name,
                            func: mval,
                            ..
                        }
                        | Op::StoreProp {
                            object,
                            name,
                            value: mval,
                        }
                        | Op::StoreOwnPropName {
                            object,
                            name,
                            value: mval,
                            ..
                        } => {
                            let pobj = peel_movs(module, *object);
                            if module.sym.resolve(*name) == Some("__proto__") {
                                if let Some(&cls_site) =
                                    proto_to_cls.get(object).or_else(|| proto_to_cls.get(&pobj))
                                {
                                    proto_mutated_classes.insert(cls_site);
                                }
                                if let Some(cs) = val_cls.get(object).or_else(|| val_cls.get(&pobj))
                                {
                                    for &cls_site in cs {
                                        proto_mutated_classes.insert(cls_site);
                                    }
                                }
                            }
                            if sdk_view_protos.contains(object) || sdk_view_protos.contains(&pobj) {
                                if !definitely_not_callable(module, *mval) {
                                    shadowed_sdk_view_methods.insert(*name);
                                }
                            } else if let Some(&cls_site) =
                                proto_to_cls.get(object).or_else(|| proto_to_cls.get(&pobj))
                            {
                                own_inst_overrides.insert((cls_site, *name));
                                if let Some(mfid) = peel_callable_func(module, *mval) {
                                    push_method(&mut inst_methods_by_class, cls_site, *name, mfid);
                                    if view_class_sites.contains(&cls_site) {
                                        view_func_class_site.insert(mfid, cls_site);
                                    }
                                    if sdk_base_class_sites.contains(&cls_site) {
                                        bind_sdk_func(
                                            &mut sdk_func_class_site,
                                            &mut ambiguous_sdk_funcs,
                                            mfid,
                                            cls_site,
                                        );
                                        direct_sdk_member_funcs.insert(mfid);
                                    }
                                }
                            } else if let Some(cs) =
                                val_cls.get(object).or_else(|| val_cls.get(&pobj))
                                && let [cls_site] = cs.as_slice()
                                && let Some(mfid) = peel_callable_func(module, *mval)
                            {
                                if view_class_sites.contains(cls_site) {
                                    view_func_class_site.insert(mfid, *cls_site);
                                }
                                if sdk_base_class_sites.contains(cls_site) {
                                    bind_sdk_func(
                                        &mut sdk_func_class_site,
                                        &mut ambiguous_sdk_funcs,
                                        mfid,
                                        *cls_site,
                                    );
                                    direct_sdk_member_funcs.insert(mfid);
                                }
                            }
                        }
                        Op::DefineGetterSetterByValue {
                            obj,
                            key,
                            getter,
                            setter,
                            ..
                        } => {
                            let pobj = peel_movs(module, *obj);
                            if sdk_view_protos.contains(obj) || sdk_view_protos.contains(&pobj) {
                                if let Some(ksym) = const_string_sym(module, *key) {
                                    shadowed_sdk_view_methods.insert(ksym);
                                } else {
                                    all_sdk_view_methods_shadowed = true;
                                }
                            } else if let Some(&cls_site) =
                                proto_to_cls.get(obj).or_else(|| proto_to_cls.get(&pobj))
                            {
                                if let Some(ksym) = const_string_sym(module, *key) {
                                    if !bridged_prop_set.contains(&(cls_site, ksym)) {
                                        own_inst_overrides.insert((cls_site, ksym));
                                    }
                                } else {
                                    dyn_overridden_classes.insert(cls_site);
                                }
                                for &v in [getter, setter] {
                                    if let Some(mfid) = peel_callable_func(module, v) {
                                        if view_class_sites.contains(&cls_site) {
                                            view_func_class_site.insert(mfid, cls_site);
                                        }
                                        if sdk_base_class_sites.contains(&cls_site) {
                                            bind_sdk_func(
                                                &mut sdk_func_class_site,
                                                &mut ambiguous_sdk_funcs,
                                                mfid,
                                                cls_site,
                                            );
                                            direct_sdk_member_funcs.insert(mfid);
                                        }
                                    }
                                }
                            }
                        }
                        Op::StorePropDyn { object, key, .. }
                        | Op::StoreOwnPropDyn { object, key, .. } => {
                            let pobj = peel_movs(module, *object);
                            if sdk_view_protos.contains(object) || sdk_view_protos.contains(&pobj) {
                                if let Some(ksym) = const_string_sym(module, *key) {
                                    shadowed_sdk_view_methods.insert(ksym);
                                } else {
                                    all_sdk_view_methods_shadowed = true;
                                }
                            } else if let Some(&cls_site) =
                                proto_to_cls.get(object).or_else(|| proto_to_cls.get(&pobj))
                            {
                                if let Some(ksym) = const_string_sym(module, *key) {
                                    own_inst_overrides.insert((cls_site, ksym));
                                    if module.sym.resolve(ksym) == Some("__proto__") {
                                        proto_mutated_classes.insert(cls_site);
                                    }
                                } else {
                                    dyn_overridden_classes.insert(cls_site);
                                    proto_mutated_classes.insert(cls_site);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        // Close `sdk_func_class_site` and `view_func_class_site` over lexically nested closures.
        let mut init_sdk_fns: Vec<FuncId> = sdk_func_class_site.keys().copied().collect();
        init_sdk_fns.sort();
        let mut work: VecDeque<FuncId> = init_sdk_fns.into_iter().collect();
        while let Some(sf) = work.pop_front() {
            let Some(&cs) = sdk_func_class_site.get(&sf) else {
                continue;
            };
            let is_view = view_func_class_site.contains_key(&sf);
            let enc_ctor = ctor_of_sdk_func.get(&sf).copied();
            let Some(sfd) = module.func(sf) else { continue };
            for &b in &sfd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    let nested = match &inst.op {
                        Op::DefineFunc { body, .. } => Some(*body),
                        Op::AllocClosure { func }
                        | Op::CreateGenerator { func }
                        | Op::CreateAsyncGenerator { func } => peel_callable_func(module, *func),
                        _ => None,
                    };
                    if let Some(nf) = nested {
                        let first_visit = !sdk_func_class_site.contains_key(&nf);
                        bind_sdk_func(&mut sdk_func_class_site, &mut ambiguous_sdk_funcs, nf, cs);
                        if ambiguous_sdk_funcs.contains(&sf) {
                            ambiguous_sdk_funcs.insert(nf);
                        }
                        if is_view && !view_func_class_site.contains_key(&nf) {
                            view_func_class_site.insert(nf, cs);
                        }
                        if let Some(cf) = enc_ctor
                            && module.func(nf).is_some_and(|nfd| {
                                matches!(nfd.kind, FunctionKind::Arrow | FunctionKind::AsyncArrow)
                            })
                        {
                            ctor_of_sdk_func.entry(nf).or_insert(cf);
                        }
                        if first_visit {
                            work.push_back(nf);
                        }
                    }
                }
            }
        }

        // Compute valid `this` values across `sdk_func_class_site` and check instance-field
        // arrow/callable assignments (`this.onPropChanged = (p) => ...` or `this.declareWatch = evil`).
        let mut valid_sdk_this: HashMap<FuncId, HashSet<ValueId>> = HashMap::new();
        let mut this_lex_slots: HashSet<(u32, u16)> = HashSet::new();
        let mut non_this_lex_slots: HashSet<(u32, u16)> = HashSet::new();

        let mut sdk_fns_sorted: Vec<(FuncId, InstId)> =
            sdk_func_class_site.iter().map(|(&f, &c)| (f, c)).collect();
        sdk_fns_sorted.sort_by_key(|&(f, _)| f);

        for &(sf, _cs) in &sdk_fns_sorted {
            let Some(sfd) = module.func(sf) else { continue };
            let tset = valid_sdk_this.entry(sf).or_default();
            if (direct_sdk_member_funcs.contains(&sf)
                || !matches!(sfd.kind, FunctionKind::Arrow | FunctionKind::AsyncArrow))
                && let ParamBinding::Precise {
                    this_slot: Some(ts),
                    ..
                } = param_binding(module, sf)
                && let Some(&tp) = sfd.params.get(ts)
            {
                tset.insert(tp);
            }
            for &b in &sfd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    if let Some(inst) = module.inst(iid)
                        && matches!(
                            inst.op,
                            Op::Call {
                                kind: CallKind::Super
                                    | CallKind::SuperForwardAllArgs
                                    | CallKind::SuperSpread
                                    | CallKind::SuperArrow,
                                ..
                            }
                        )
                        && let Some(sr) = inst.result
                    {
                        tset.insert(sr);
                    }
                }
            }
        }

        for _ in 0..3 {
            for &(sf, _cs) in &sdk_fns_sorted {
                let Some(sfd) = module.func(sf) else { continue };
                for &b in &sfd.blocks {
                    let Some(bb) = module.block(b) else { continue };
                    for &iid in &bb.insts {
                        let Some(inst) = module.inst(iid) else {
                            continue;
                        };
                        match &inst.op {
                            Op::Mov { src } => {
                                if let Some(r) = inst.result
                                    && valid_sdk_this.get(&sf).is_some_and(|s| s.contains(src))
                                {
                                    valid_sdk_this.entry(sf).or_default().insert(r);
                                }
                            }
                            Op::Phi { entries } => {
                                if let Some(r) = inst.result
                                    && !entries.is_empty()
                                    && entries.iter().all(|(_, inc)| {
                                        *inc == r
                                            || valid_sdk_this
                                                .get(&sf)
                                                .is_some_and(|s| s.contains(inc))
                                    })
                                    && entries.iter().any(|(_, inc)| *inc != r)
                                {
                                    valid_sdk_this.entry(sf).or_default().insert(r);
                                }
                            }
                            Op::PutLexVar {
                                slot, value, kind, ..
                            } if *kind != LexEnvKind::Patch => {
                                let pv = peel_movs(module, *value);
                                let is_t = valid_sdk_this
                                    .get(&sf)
                                    .is_some_and(|s| s.contains(value) || s.contains(&pv));
                                for &eid in lex_env.env_ids_at(iid) {
                                    if is_t {
                                        this_lex_slots.insert((eid, *slot));
                                    } else {
                                        non_this_lex_slots.insert((eid, *slot));
                                    }
                                }
                            }
                            Op::GetLexVar { slot, kind, .. } if *kind != LexEnvKind::Patch => {
                                if let Some(r) = inst.result {
                                    let eids = lex_env.env_ids_at(iid);
                                    let is_captured_this = if eids.is_empty() {
                                        true
                                    } else {
                                        eids.iter().all(|&eid| {
                                            this_lex_slots.contains(&(eid, *slot))
                                                && !non_this_lex_slots.contains(&(eid, *slot))
                                        })
                                    };
                                    if is_captured_this {
                                        valid_sdk_this.entry(sf).or_default().insert(r);
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
        }

        for &(sf, cs) in &sdk_fns_sorted {
            if !view_class_sites.contains(&cs) {
                continue;
            }
            let Some(sfd) = module.func(sf) else { continue };
            for &b in &sfd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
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
                        }
                        | Op::DefineMethod {
                            object,
                            name,
                            func: value,
                            ..
                        } => {
                            let po = peel_movs(module, *object);
                            let on_this = valid_sdk_this
                                .get(&sf)
                                .is_some_and(|s| s.contains(object) || s.contains(&po));
                            if on_this {
                                if module
                                    .sym
                                    .resolve(*name)
                                    .is_some_and(is_modeled_sdk_view_method_name)
                                    && !definitely_not_callable(module, *value)
                                {
                                    own_inst_overrides.insert((cs, *name));
                                }
                                let oracle = problem.oracle.borrow();
                                for mf in
                                    crate::gap::resolve_callback_funcs(module, &oracle, *value, iid)
                                {
                                    push_method(&mut inst_methods_by_class, cs, *name, mf);
                                }
                            }
                        }
                        Op::StorePropDyn { object, key, value }
                        | Op::StoreOwnPropDyn {
                            object, key, value, ..
                        } => {
                            let po = peel_movs(module, *object);
                            let on_this = valid_sdk_this
                                .get(&sf)
                                .is_some_and(|s| s.contains(object) || s.contains(&po));
                            if on_this && !definitely_not_callable(module, *value) {
                                if let Some(ksym) = const_string_sym(module, *key) {
                                    if module
                                        .sym
                                        .resolve(ksym)
                                        .is_some_and(is_modeled_sdk_view_method_name)
                                    {
                                        own_inst_overrides.insert((cs, ksym));
                                    }
                                } else {
                                    dyn_overridden_classes.insert(cs);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        Self {
            ctor_to_class_site,
            view_class_sites,
            sdk_base_class_sites,
            direct_sdk_base_classes,
            proto_mutated_classes,
            class_super_site,
            class_sub_sites,
            view_func_class_site,
            sdk_func_class_site,
            ambiguous_sdk_funcs,
            ctor_of_sdk_func,
            direct_sdk_member_funcs,
            own_inst_overrides,
            bridged_prop_set,
            dyn_overridden_classes,
            inst_methods_by_class,
            shadowed_sdk_view_methods,
            all_sdk_view_methods_shadowed,
            valid_sdk_this,
            non_this_lex_slots,
        }
    }

    /// Whether `iid` inside `fid` is a `super(...)` call in a **direct** subclass
    /// constructor of an unshadowed SDK base class (`ViewPU` or OHOS lifecycle).
    /// Returns `Some(ctor_fid)` when matched.
    pub(super) fn is_direct_sdk_super_ctor_call(
        &self,
        module: &Module,
        fid: FuncId,
        kind: CallKind,
        callee: ValueId,
    ) -> Option<FuncId> {
        if self.ambiguous_sdk_funcs.contains(&fid) {
            return None;
        }
        let &ctor_fid = self.ctor_of_sdk_func.get(&fid)?;
        match kind {
            CallKind::Super | CallKind::SuperSpread | CallKind::SuperForwardAllArgs => {
                if fid != ctor_fid {
                    return None;
                }
            }
            CallKind::SuperArrow => {
                let pcal = peel_movs(module, callee);
                if matches!(
                    module.value(pcal).and_then(|v| match v.def {
                        ValueDef::Inst(li) => module.inst(li).map(|i| &i.op),
                        _ => None,
                    }),
                    Some(Op::LoadSuper { .. })
                ) {
                    return None;
                }
            }
            _ => return None,
        }
        let &cls_site = self.ctor_to_class_site.get(&ctor_fid)?;
        if !self.direct_sdk_base_classes.contains(&cls_site)
            || self.proto_mutated_classes.contains(&cls_site)
        {
            return None;
        }
        Some(ctor_fid)
    }

    /// Returns `false` iff `cls_site`'s static inheritance chain ends at an unshadowed
    /// external SDK base class and **no** internal user superclass strictly above
    /// `cls_site` defines `method_sym` (nor is `method_sym` shadowed on `SDKBase.prototype`).
    pub(super) fn is_method_defined_in_strict_superclasses(
        &self,
        cls_site: InstId,
        method_sym: Sym,
    ) -> bool {
        if !self.sdk_base_class_sites.contains(&cls_site)
            || self.all_sdk_view_methods_shadowed
            || self.shadowed_sdk_view_methods.contains(&method_sym)
            || self.proto_mutated_classes.contains(&cls_site)
        {
            return true;
        }
        let mut top = cls_site;
        let mut cur = self.class_super_site.get(&cls_site).copied();
        let mut seen_up: Vec<InstId> = vec![cls_site];
        while let Some(anc) = cur {
            if seen_up.contains(&anc) || seen_up.len() >= 16 {
                return true;
            }
            seen_up.push(anc);
            if self.proto_mutated_classes.contains(&anc)
                || self.dyn_overridden_classes.contains(&anc)
                || self.own_inst_overrides.contains(&(anc, method_sym))
                || self.bridged_prop_set.contains(&(anc, method_sym))
            {
                return true;
            }
            top = anc;
            cur = self.class_super_site.get(&anc).copied();
        }
        !self.direct_sdk_base_classes.contains(&top)
    }

    pub(super) fn is_method_overridden_in_hierarchy(
        &self,
        cls_site: InstId,
        method_sym: Sym,
    ) -> bool {
        if self.all_sdk_view_methods_shadowed
            || self.shadowed_sdk_view_methods.contains(&method_sym)
            || self.proto_mutated_classes.contains(&cls_site)
        {
            return true;
        }
        // Check `cls_site` and its internal superclasses.
        let mut cur = Some(cls_site);
        let mut seen_up: Vec<InstId> = Vec::new();
        while let Some(cs) = cur {
            if seen_up.contains(&cs) || seen_up.len() >= 16 {
                break;
            }
            seen_up.push(cs);
            if self.proto_mutated_classes.contains(&cs)
                || self.dyn_overridden_classes.contains(&cs)
                || self.own_inst_overrides.contains(&(cs, method_sym))
            {
                return true;
            }
            cur = self.class_super_site.get(&cs).copied();
        }
        // Check internal subclasses of `cls_site`.
        let mut q: VecDeque<InstId> = VecDeque::new();
        let mut seen_down: HashSet<InstId> = HashSet::new();
        if let Some(subs) = self.class_sub_sites.get(&cls_site) {
            for &s in subs {
                if seen_down.insert(s) {
                    q.push_back(s);
                }
            }
        }
        while let Some(sub) = q.pop_front() {
            if seen_down.len() > 64 {
                return true;
            }
            if self.proto_mutated_classes.contains(&sub)
                || self.dyn_overridden_classes.contains(&sub)
                || self.own_inst_overrides.contains(&(sub, method_sym))
            {
                return true;
            }
            if let Some(kids) = self.class_sub_sites.get(&sub) {
                for &k in kids {
                    if seen_down.insert(k) {
                        q.push_back(k);
                    }
                }
            }
        }
        false
    }

    fn is_hierarchy_this_at(
        &self,
        problem: &TaintProblem<'_>,
        fid: FuncId,
        call_iid: InstId,
        recv_obj: ValueId,
        allowed_class_sites: &HashSet<InstId>,
    ) -> bool {
        let pv = peel_movs(problem.module, recv_obj);
        if self
            .valid_sdk_this
            .get(&fid)
            .is_some_and(|s| s.contains(&recv_obj) || s.contains(&pv))
        {
            return true;
        }
        if let Some(ValueDef::Inst(giid)) = problem.module.value(pv).map(|v| v.def)
            && let Some(Op::GetLexVar { slot, kind, .. }) = problem.module.inst(giid).map(|i| &i.op)
            && *kind != LexEnvKind::Patch
        {
            let eids = problem.static_lex_env.env_ids_at(giid);
            if !eids.is_empty()
                && eids
                    .iter()
                    .all(|&eid| !self.non_this_lex_slots.contains(&(eid, *slot)))
            {
                return true;
            }
        }
        if !self.direct_sdk_member_funcs.contains(&fid)
            && matches!(
                problem.module.value(pv).map(|v| v.def),
                Some(ValueDef::Inst(_))
            )
            && is_plausible_view_this_recv(problem.module, pv)
        {
            let info = problem.oracle.borrow().site_info_at(pv, call_iid);
            if !info.sites.is_empty() && !info.has_unknown {
                return info.sites.iter().all(|s| {
                    problem.callgraph.callees_of_call_at(s).iter().all(|cf| {
                        self.ctor_to_class_site
                            .get(cf)
                            .is_some_and(|cs| allowed_class_sites.contains(cs))
                    })
                });
            }
        }
        false
    }

    #[inline]
    pub(super) fn is_view_class_site(&self, cls_site: InstId) -> bool {
        self.view_class_sites.contains(&cls_site)
    }

    #[inline]
    pub(super) fn is_view_this_at(
        &self,
        problem: &TaintProblem<'_>,
        fid: FuncId,
        call_iid: InstId,
        recv_obj: ValueId,
    ) -> bool {
        self.view_func_class_site.contains_key(&fid)
            && self.is_hierarchy_this_at(problem, fid, call_iid, recv_obj, &self.view_class_sites)
    }

    #[inline]
    pub(super) fn is_sdk_this_at(
        &self,
        problem: &TaintProblem<'_>,
        fid: FuncId,
        call_iid: InstId,
        recv_obj: ValueId,
    ) -> bool {
        self.sdk_func_class_site.contains_key(&fid)
            && self.is_hierarchy_this_at(
                problem,
                fid,
                call_iid,
                recv_obj,
                &self.sdk_base_class_sites,
            )
    }

    pub(super) fn resolve_view_method_targets(
        &self,
        cls_site: InstId,
        method_sym: Sym,
    ) -> Vec<FuncId> {
        let mut out: BTreeSet<FuncId> = BTreeSet::new();
        // Nearest definition up the superclass chain from `cls_site`.
        let mut cur = Some(cls_site);
        let mut seen_up: Vec<InstId> = Vec::new();
        while let Some(cs) = cur {
            if seen_up.contains(&cs) || seen_up.len() >= 16 {
                break;
            }
            seen_up.push(cs);
            if let Some(ms) = self.inst_methods_by_class.get(&(cs, method_sym)) {
                for &mf in ms {
                    out.insert(mf);
                }
                break;
            }
            cur = self.class_super_site.get(&cs).copied();
        }
        // Plus any overriding definitions on internal subclasses of `cls_site`.
        let mut q: VecDeque<InstId> = VecDeque::new();
        let mut seen_down: HashSet<InstId> = HashSet::new();
        if let Some(subs) = self.class_sub_sites.get(&cls_site) {
            for &s in subs {
                if seen_down.insert(s) {
                    q.push_back(s);
                }
            }
        }
        while let Some(sub) = q.pop_front() {
            if seen_down.len() > 64 {
                break;
            }
            if let Some(ms) = self.inst_methods_by_class.get(&(sub, method_sym)) {
                for &mf in ms {
                    out.insert(mf);
                }
            }
            if let Some(kids) = self.class_sub_sites.get(&sub) {
                for &k in kids {
                    if seen_down.insert(k) {
                        q.push_back(k);
                    }
                }
            }
        }
        out.into_iter().collect()
    }
}
