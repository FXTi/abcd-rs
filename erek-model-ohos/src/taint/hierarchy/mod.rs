//! Local ArkUI `ViewPU` / `View` / `ViewV2` & OHOS lifecycle class hierarchy index.

mod methods;
mod queries;

use std::collections::{HashMap, HashSet};

use erek_analysis::dataflow::peel_movs;
use erek_ir::{
    CallKind, ClassId, Const, FuncId, InstId, LexEnvKind, Module, Op, Sym, ValueDef, ValueId,
};
use erek_taint::platform::ReactiveTaintViewCtx;

use super::ohos_sdk::{
    SdkBaseKind, is_nullish_val, is_sdk_storage_ident, peel_movs_and_hole_checks,
    resolve_sdk_base_kind,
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

pub(super) fn peel_callable_func(module: &Module, root: ValueId) -> Option<FuncId> {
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
    pub(super) fn build(ctx: &ReactiveTaintViewCtx<'_, '_>) -> Self {
        let module = ctx.module();
        let links = ctx.links();
        let lex_env = ctx.static_lex_env();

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
            if Some(fid) == ctx.harness_func() || fd.blocks.is_empty() {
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
                            resolve_sdk_base_kind(module, links, ctx.global_stores(), f_cid, r)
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
                                    ctx.global_stores(),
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
                .or_else(|| resolve_sdk_base_kind(module, links, ctx.global_stores(), f_cid, hv));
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
        if let Some(pi) = ctx.reactive_model() {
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
            if Some(fid) == ctx.harness_func() || fd.blocks.is_empty() {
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
                                            ctx.global_stores(),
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

        let mut hier = Self {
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
            bridged_prop_set,
            dyn_overridden_classes: HashSet::new(),
            inst_methods_by_class: HashMap::new(),
            shadowed_sdk_view_methods: HashSet::new(),
            all_sdk_view_methods_shadowed: false,
            valid_sdk_this: HashMap::new(),
            non_this_lex_slots: HashSet::new(),
        };
        hier.populate_methods_and_this(
            ctx,
            &class_sites_ordered,
            &val_cls,
            &proto_to_cls,
            &sdk_view_protos,
        );
        hier
    }
}
