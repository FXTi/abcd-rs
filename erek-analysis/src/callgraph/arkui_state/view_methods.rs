//! Helper routines for [`super::ArkUiPropertyIndex`]: SDK symbol resolution,
//! reactive getter/setter body recognition, `ViewPU` / `ViewV2` `this` carrier
//! tracking, `@Watch` (`this.declareWatch`), render-closure calls, `@Param`
//! sync (`initParam` / `updateParam`), and SDK bookkeeping method indexing.

use std::collections::{BTreeMap, HashMap, HashSet};

use erek_ir::{
    CallKind, ClassId, Const, FuncId, InstId, LexEnvKind, Module, Op, Sym, ValueDef, ValueId,
};

use crate::dataflow::callable::{ParamBinding, const_string_sym, param_binding};
use crate::dataflow::heap::peel_movs;
use crate::dataflow::lex_env::StaticLexEnvIndex;
use crate::module_link::ModuleLinkTable;

use super::{ArkUiWrapperKind, StorageChannel};

type AccessorLookup = HashMap<(InstId, bool, Sym), (Option<FuncId>, Option<FuncId>)>;

/// Indexed `this.declareWatch(prop, cb)` call site inside an ArkUI view class.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct DeclareWatchCall {
    pub(crate) recv: ValueId,
    pub(crate) cb: ValueId,
}

/// Indexed ArkUI `ViewPU` render-closure call site on `this`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ViewRenderCall {
    /// `this.observeComponentCreation(cb)` / `this.observeComponentCreation2(cb, ViewClass)`.
    ObserveComponent {
        cb: ValueId,
        view_class: Option<ValueId>,
    },
    /// `this.ifElseBranchUpdateFunction(branchId, cb)`.
    IfElseBranch { cb: ValueId },
    /// `this.forEachUpdateFunction(elmtId, arr, itemGen, keyGen?, ...)`.
    ForEachUpdate {
        arr: ValueId,
        generators: Box<[ValueId]>,
    },
}

/// Indexed `ViewV2` `this.initParam(name, val)` / `this.updateParam(name, val)` call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ViewParamSyncCall {
    pub(crate) recv: ValueId,
    pub(crate) prop: Option<Sym>,
    pub(crate) value: ValueId,
}

/// Output of indexing `ViewPU` / `ViewV2` `this.<mname>(...)` SDK methods.
#[derive(Default)]
pub(super) struct IndexedViewSdkCalls {
    pub(super) declare_watch_calls: HashMap<InstId, DeclareWatchCall>,
    pub(super) view_render_calls: HashMap<InstId, ViewRenderCall>,
    pub(super) view_param_sync_calls: HashMap<InstId, ViewParamSyncCall>,
    pub(super) view_this_bookkeeping_calls: HashSet<InstId>,
    pub(super) view_cand_bookkeeping_calls: HashSet<InstId>,
    pub(super) view_method_loads: HashMap<InstId, ValueId>,
}

/// Whether `name` is one of the 15 pure void/primitive ArkUI `ViewPU` / `ViewV2`
/// SDK bookkeeping methods.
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

/// Whether `name` is an ArkUI `ViewPU` / `View` / `ViewV2` / `BaseCustomDialog`
/// lifecycle/render method invoked by ACE Engine on mounted child components,
/// returning `Some(takes_params_obj)`.
pub(super) fn classify_view_lifecycle_method_name(name: &str) -> Option<bool> {
    match name {
        "updateStateVars" | "aboutToReuse" => Some(true),
        "aboutToAppear" | "onPageShow" | "initialRender" | "build" | "rerender" | "onBackPress"
        | "onPageHide" | "aboutToDisappear" | "aboutToBeDeleted" => Some(false),
        _ => None,
    }
}

/// Whether `name` is one of the 21 OpenHarmony Stage/FA SDK lifecycle base
/// classes (`UIAbility`, `Ability`, `*ExtensionAbility`, `AbilityStage`).
pub(super) fn is_ohos_lifecycle_sdk_base_name(name: &str) -> bool {
    matches!(
        name,
        "UIAbility"
            | "Ability"
            | "UIExtensionAbility"
            | "FormExtensionAbility"
            | "BackupExtensionAbility"
            | "WorkSchedulerExtensionAbility"
            | "ServiceExtensionAbility"
            | "DataShareExtensionAbility"
            | "AccessibilityExtensionAbility"
            | "EnterpriseAdminExtensionAbility"
            | "InputMethodExtensionAbility"
            | "WallpaperExtensionAbility"
            | "DriverExtensionAbility"
            | "ShareExtensionAbility"
            | "ActionExtensionAbility"
            | "PhotoEditorExtensionAbility"
            | "AutoFillExtensionAbility"
            | "EmbeddedUIExtensionAbility"
            | "VpnExtensionAbility"
            | "ExtensionAbility"
            | "AbilityStage"
    )
}

/// Whether `name` is a native ArkUI or OHOS lifecycle class/wrapper/decorator/singleton
/// symbol injected by ACE Engine / ArkRuntime (shadowed only by explicit global writes to `name`).
pub(super) fn is_arkui_core_global_ident(name: &str) -> bool {
    matches!(
        name,
        "ViewPU"
            | "View"
            | "ViewV2"
            | "BaseCustomDialog"
            | "Observed"
            | "ObservedV2"
            | "ObservedObject"
            | "SubscriberManager"
            | "AppStorage"
            | "LocalStorage"
            | "loadDocument"
            | "registerNamedRoute"
    ) || is_ohos_lifecycle_sdk_base_name(name)
        || classify_wrapper_ctor_name(name).is_some()
}

pub(super) fn view_hierarchy_defines_member_in(
    start_site: InstId,
    prop: Sym,
    class_super_site: &HashMap<InstId, InstId>,
    own_non_bridge_inst_members: &HashSet<(InstId, Sym)>,
    bridges_by_class_prop: &HashMap<(InstId, Sym), super::ReactiveAccessorBridge>,
    accessor_lookup: &AccessorLookup,
) -> bool {
    let mut cur = start_site;
    let mut visited = HashSet::new();
    while visited.len() < 64 && visited.insert(cur) {
        if own_non_bridge_inst_members.contains(&(cur, prop))
            || bridges_by_class_prop.contains_key(&(cur, prop))
            || accessor_lookup.contains_key(&(cur, false, prop))
        {
            return true;
        }
        match class_super_site.get(&cur) {
            Some(&sup) => cur = sup,
            None => break,
        }
    }
    false
}

pub(super) fn view_family_defines_member_in(
    start_site: InstId,
    prop: Sym,
    class_super_site: &HashMap<InstId, InstId>,
    class_sub_sites: &HashMap<InstId, Vec<InstId>>,
    own_non_bridge_inst_members: &HashSet<(InstId, Sym)>,
    bridges_by_class_prop: &HashMap<(InstId, Sym), super::ReactiveAccessorBridge>,
    accessor_lookup: &AccessorLookup,
) -> bool {
    if view_hierarchy_defines_member_in(
        start_site,
        prop,
        class_super_site,
        own_non_bridge_inst_members,
        bridges_by_class_prop,
        accessor_lookup,
    ) {
        return true;
    }
    let mut stack = vec![start_site];
    let mut visited = HashSet::from([start_site]);
    while let Some(cur) = stack.pop() {
        if let Some(subs) = class_sub_sites.get(&cur) {
            for &sub in subs {
                if visited.len() < 128 && visited.insert(sub) {
                    if own_non_bridge_inst_members.contains(&(sub, prop))
                        || bridges_by_class_prop.contains_key(&(sub, prop))
                        || accessor_lookup.contains_key(&(sub, false, prop))
                    {
                        return true;
                    }
                    stack.push(sub);
                }
            }
        }
    }
    false
}

#[expect(
    clippy::too_many_arguments,
    reason = "indexes ViewPU/ViewV2 `this.<mname>` SDK calls against finalized class member/bridge tables"
)]
pub(super) fn index_view_sdk_member_calls(
    module: &Module,
    lex_env: &StaticLexEnvIndex,
    view_class_sites: &HashSet<InstId>,
    view_related_funcs: &HashSet<FuncId>,
    view_inst_func_owners: &HashMap<FuncId, Vec<InstId>>,
    class_super_site: &HashMap<InstId, InstId>,
    own_non_bridge_inst_members: &HashSet<(InstId, Sym)>,
    bridges_by_class_prop: &HashMap<(InstId, Sym), super::ReactiveAccessorBridge>,
    accessor_lookup: &AccessorLookup,
) -> IndexedViewSdkCalls {
    let mut out = IndexedViewSdkCalls::default();
    if view_class_sites.is_empty() || view_related_funcs.is_empty() {
        return out;
    }

    let mut class_sub_sites: HashMap<InstId, Vec<InstId>> = HashMap::new();
    for (&sub, &sup) in class_super_site {
        let list = class_sub_sites.entry(sup).or_default();
        if !list.contains(&sub) {
            list.push(sub);
        }
    }

    let view_this_vals =
        compute_view_this_vals(module, lex_env, view_related_funcs, view_inst_func_owners);

    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.blocks.is_empty() {
            continue;
        }
        let fid = FuncId::new(fi as u32);
        if !view_related_funcs.contains(&fid) {
            continue;
        }
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                let Op::Call {
                    callee,
                    this,
                    args,
                    kind: CallKind::Direct | CallKind::Dynamic,
                } = &inst.op
                else {
                    continue;
                };
                let pcal = peel_movs(module, *callee);
                let Some(ValueDef::Inst(load_iid)) = module.value(pcal).map(|v| v.def) else {
                    continue;
                };
                let Some(Op::LoadProp { object, name }) = module.inst(load_iid).map(|i| &i.op)
                else {
                    continue;
                };
                let recv = peel_movs(module, *object);
                if !this.is_none_or(|t| peel_movs(module, t) == recv) {
                    continue;
                }
                let Some(mname) = module.sym.resolve(*name) else {
                    continue;
                };

                if is_view_bookkeeping_method_name(mname) {
                    out.view_cand_bookkeeping_calls.insert(iid);
                    if let Some(owner_sites) = view_this_vals
                        .get(object)
                        .or_else(|| view_this_vals.get(&recv))
                        && !owner_sites.is_empty()
                        && owner_sites.iter().all(|&cs| {
                            !view_family_defines_member_in(
                                cs,
                                *name,
                                class_super_site,
                                &class_sub_sites,
                                own_non_bridge_inst_members,
                                bridges_by_class_prop,
                                accessor_lookup,
                            )
                        })
                    {
                        out.view_this_bookkeeping_calls.insert(iid);
                        out.view_method_loads.insert(load_iid, recv);
                    }
                    continue;
                }

                let Some(owner_sites) = view_this_vals
                    .get(object)
                    .or_else(|| view_this_vals.get(&recv))
                else {
                    continue;
                };
                if owner_sites.is_empty()
                    || owner_sites.iter().any(|&cs| {
                        view_family_defines_member_in(
                            cs,
                            *name,
                            class_super_site,
                            &class_sub_sites,
                            own_non_bridge_inst_members,
                            bridges_by_class_prop,
                            accessor_lookup,
                        )
                    })
                {
                    continue;
                }

                match mname {
                    "declareWatch" if args.len() >= 2 => {
                        out.declare_watch_calls
                            .insert(iid, DeclareWatchCall { recv, cb: args[1] });
                        out.view_method_loads.insert(load_iid, recv);
                    }
                    "observeComponentCreation" | "observeComponentCreation2"
                        if !args.is_empty() =>
                    {
                        out.view_render_calls.insert(
                            iid,
                            ViewRenderCall::ObserveComponent {
                                cb: args[0],
                                view_class: args.get(1).copied(),
                            },
                        );
                        out.view_method_loads.insert(load_iid, recv);
                    }
                    "ifElseBranchUpdateFunction" if args.len() >= 2 => {
                        out.view_render_calls
                            .insert(iid, ViewRenderCall::IfElseBranch { cb: args[1] });
                        out.view_method_loads.insert(load_iid, recv);
                    }
                    "forEachUpdateFunction" if args.len() >= 3 => {
                        let gen_end = args.len().min(4);
                        out.view_render_calls.insert(
                            iid,
                            ViewRenderCall::ForEachUpdate {
                                arr: args[1],
                                generators: args[2..gen_end].to_vec().into_boxed_slice(),
                            },
                        );
                        out.view_method_loads.insert(load_iid, recv);
                    }
                    "initParam" | "updateParam" if args.len() >= 2 => {
                        out.view_param_sync_calls.insert(
                            iid,
                            ViewParamSyncCall {
                                recv,
                                prop: const_string_sym(module, args[0]),
                                value: args[1],
                            },
                        );
                        out.view_method_loads.insert(load_iid, recv);
                    }
                    _ => {}
                }
            }
        }
    }

    out
}

pub(super) fn compute_view_this_vals(
    module: &Module,
    lex_env: &StaticLexEnvIndex,
    view_related_funcs: &HashSet<FuncId>,
    view_inst_func_owners: &HashMap<FuncId, Vec<InstId>>,
) -> HashMap<ValueId, Vec<InstId>> {
    let push_cls = |dst: &mut Vec<InstId>, s: InstId| {
        if !dst.contains(&s) && dst.len() < 16 {
            dst.push(s);
        }
    };
    let mut view_this_vals: HashMap<ValueId, Vec<InstId>> = HashMap::new();
    let mut base_seeds: HashSet<ValueId> = HashSet::new();

    for (fi, fd) in module.functions.iter().enumerate() {
        let fid = FuncId::new(fi as u32);
        let Some(owners) = view_inst_func_owners.get(&fid) else {
            continue;
        };
        if let ParamBinding::Precise {
            this_slot: Some(ts),
            ..
        } = param_binding(module, fid)
            && let Some(&tp) = fd.params.get(ts)
        {
            base_seeds.insert(tp);
            let dst = view_this_vals.entry(tp).or_default();
            for &cs in owners {
                push_cls(dst, cs);
            }
        }
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                if let Some(res) = inst.result
                    && matches!(
                        inst.op,
                        Op::Call {
                            kind: CallKind::Super
                                | CallKind::SuperSpread
                                | CallKind::SuperForwardAllArgs,
                            ..
                        }
                    )
                {
                    base_seeds.insert(res);
                    let dst = view_this_vals.entry(res).or_default();
                    for &cs in owners {
                        push_cls(dst, cs);
                    }
                }
            }
        }
    }

    let mut lex_pos: HashMap<(u32, u16), Vec<InstId>> = HashMap::new();
    for _pass in 0..4 {
        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if !view_related_funcs.contains(&fid) || fd.blocks.is_empty() {
                continue;
            }
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::Mov { src }
                        | Op::ThrowUndefinedIfHole { value: src, .. }
                        | Op::ThrowUndefinedIfHoleWithName { value: src, .. } => {
                            if let Some(r) = inst.result
                                && let Some(cs) = view_this_vals.get(src).cloned()
                            {
                                let dst = view_this_vals.entry(r).or_default();
                                for c in cs {
                                    push_cls(dst, c);
                                }
                            }
                        }
                        Op::Phi { entries } => {
                            if let Some(r) = inst.result {
                                let mut acc = Vec::new();
                                for (_, inc) in entries {
                                    if let Some(cs) = view_this_vals.get(inc) {
                                        for &c in cs {
                                            push_cls(&mut acc, c);
                                        }
                                    }
                                }
                                if !acc.is_empty() {
                                    let dst = view_this_vals.entry(r).or_default();
                                    for c in acc {
                                        push_cls(dst, c);
                                    }
                                }
                            }
                        }
                        Op::PutLexVar {
                            slot, value, kind, ..
                        } if *kind != LexEnvKind::Patch => {
                            if let Some(cs) = view_this_vals.get(value).cloned() {
                                for &eid in lex_env.env_ids_at(iid) {
                                    let dst = lex_pos.entry((eid, *slot)).or_default();
                                    for c in &cs {
                                        push_cls(dst, *c);
                                    }
                                }
                            }
                        }
                        Op::GetLexVar { slot, kind, .. } if *kind != LexEnvKind::Patch => {
                            if let Some(r) = inst.result {
                                let eids = lex_env.env_ids_at(iid);
                                if !eids.is_empty() {
                                    for &eid in eids {
                                        if let Some(cs) = lex_pos.get(&(eid, *slot)).cloned() {
                                            let dst = view_this_vals.entry(r).or_default();
                                            for c in cs {
                                                push_cls(dst, c);
                                            }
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
    }

    // Deflationary validation: strip any lexical slot or `Phi` that also receives
    // a non-nullish non-`view_this` value anywhere in the module.
    let mut poisoned_lex: HashSet<(u32, u16)> = HashSet::new();
    for _deflate in 0..4 {
        let mut changed = false;
        for fd in &module.functions {
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    if let Op::PutLexVar {
                        slot, value, kind, ..
                    } = &inst.op
                        && *kind != LexEnvKind::Patch
                        && !is_nullish_val(module, *value)
                        && !view_this_vals.contains_key(value)
                        && !view_this_vals.contains_key(&peel_movs(module, *value))
                    {
                        for &eid in lex_env.env_ids_at(iid) {
                            if lex_pos.contains_key(&(eid, *slot))
                                && poisoned_lex.insert((eid, *slot))
                            {
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if !view_related_funcs.contains(&fid) || fd.blocks.is_empty() {
                continue;
            }
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    let Some(r) = inst.result else {
                        continue;
                    };
                    if base_seeds.contains(&r) || !view_this_vals.contains_key(&r) {
                        continue;
                    }
                    let valid = match &inst.op {
                        Op::Mov { src }
                        | Op::ThrowUndefinedIfHole { value: src, .. }
                        | Op::ThrowUndefinedIfHoleWithName { value: src, .. } => {
                            view_this_vals.contains_key(src)
                        }
                        Op::Phi { entries } => {
                            !entries.is_empty()
                                && entries.iter().all(|(_, inc)| {
                                    is_nullish_val(module, *inc) || view_this_vals.contains_key(inc)
                                })
                        }
                        Op::GetLexVar { slot, kind, .. } if *kind != LexEnvKind::Patch => {
                            let eids = lex_env.env_ids_at(iid);
                            !eids.is_empty()
                                && eids.iter().all(|&eid| {
                                    lex_pos.contains_key(&(eid, *slot))
                                        && !poisoned_lex.contains(&(eid, *slot))
                                })
                        }
                        _ => false,
                    };
                    if !valid {
                        view_this_vals.remove(&r);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    view_this_vals
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks storage factory receiver against global/import shadowing and enclosing ViewPU context"
)]
pub(super) fn classify_confirmed_storage_recv(
    module: &Module,
    links: &ModuleLinkTable,
    global_written_syms: &HashSet<Sym>,
    explicit_global_written_syms: &HashSet<Sym>,
    view_related_funcs: &HashSet<FuncId>,
    in_func: FuncId,
    object: ValueId,
    this: Option<ValueId>,
    method_name: &str,
) -> Option<StorageChannel> {
    let pobj = peel_movs(module, object);
    if this.is_some_and(|t| peel_movs(module, t) != pobj) {
        return None;
    }
    match resolve_clean_sdk_ident(
        module,
        links,
        global_written_syms,
        explicit_global_written_syms,
        in_func,
        pobj,
    )
    .as_deref()
    {
        Some("AppStorage") => return Some(StorageChannel::App),
        Some("LocalStorage") => return Some(StorageChannel::Local),
        _ => {}
    }
    if let Some(ValueDef::Inst(oiid)) = module.value(pobj).map(|v| v.def)
        && let Some(Op::Call {
            callee,
            kind: CallKind::New,
            ..
        }) = module.inst(oiid).map(|i| &i.op)
        && resolve_clean_sdk_ident(
            module,
            links,
            global_written_syms,
            explicit_global_written_syms,
            in_func,
            *callee,
        )
        .is_some_and(|s| s == "LocalStorage")
    {
        return Some(StorageChannel::Local);
    }
    if !view_related_funcs.contains(&in_func) {
        return None;
    }
    let ch = if method_name.starts_with("createStorage") {
        StorageChannel::App
    } else if method_name.starts_with("createLocalStorage") {
        StorageChannel::Local
    } else {
        return None;
    };
    if let ParamBinding::Precise {
        this_slot: Some(ts),
        ..
    } = param_binding(module, in_func)
        && module
            .func(in_func)
            .and_then(|fd| fd.params.get(ts).copied())
            == Some(pobj)
    {
        return Some(ch);
    }
    matches!(
        module.value(pobj).and_then(|v| match v.def {
            ValueDef::Inst(si) => module.inst(si).map(|i| &i.op),
            _ => None,
        }),
        Some(Op::Call {
            kind: CallKind::Super | CallKind::SuperForwardAllArgs | CallKind::SuperSpread,
            ..
        })
    )
    .then_some(ch)
}

pub(super) fn classify_wrapper_ctor_name(name: &str) -> Option<ArkUiWrapperKind> {
    match name {
        "ObservedPropertySimplePU"
        | "ObservedPropertyObjectPU"
        | "ObservedPropertySimple"
        | "ObservedPropertyObject"
        | "ObservedPropertyAbstractPU" => Some(ArkUiWrapperKind::ObservedLocal),
        "SynchedPropertySimpleOneWayPU"
        | "SynchedPropertyObjectOneWayPU"
        | "SynchedPropertySimpleOneWay"
        | "SynchedPropertyObjectOneWay" => Some(ArkUiWrapperKind::SynchedOneWay),
        "SynchedPropertySimpleTwoWayPU"
        | "SynchedPropertyObjectTwoWayPU"
        | "SynchedPropertySimpleTwoWay"
        | "SynchedPropertyObjectTwoWay" => Some(ArkUiWrapperKind::SynchedTwoWay),
        "SynchedPropertyNesedObjectPU" | "SynchedPropertyNestedObjectPU" => {
            Some(ArkUiWrapperKind::SynchedObjectLink)
        }
        _ => None,
    }
}

pub(super) fn is_global_obj_val(module: &Module, v: ValueId) -> bool {
    let pv = peel_movs(module, v);
    let Some(ValueDef::Inst(iid)) = module.value(pv).map(|val| val.def) else {
        return false;
    };
    matches!(module.inst(iid).map(|i| &i.op), Some(Op::LoadGlobalObject))
}

pub(super) fn is_nullish_val(module: &Module, v: ValueId) -> bool {
    let pv = peel_movs(module, v);
    let cid = match module.value(pv).map(|val| val.def) {
        Some(ValueDef::Const(c)) => Some(c),
        Some(ValueDef::Inst(iid)) => match module.inst(iid).map(|i| &i.op) {
            Some(Op::LoadConst(c)) => Some(*c),
            _ => None,
        },
        _ => None,
    };
    cid.is_some_and(|c| {
        matches!(
            module.consts.get(c),
            Some(Const::Undefined | Const::Null | Const::LitNull(_) | Const::Hole)
        )
    })
}

pub(super) fn peel_callable_func(module: &Module, mut cur: ValueId) -> Option<FuncId> {
    let mut visited = HashSet::new();
    while visited.len() < 16 && visited.insert(cur) {
        let v = module.value(cur)?;
        match v.def {
            ValueDef::Const(cid) => {
                return match module.consts.get(cid) {
                    Some(Const::MethodRef { func, .. }) => Some(*func),
                    _ => None,
                };
            }
            ValueDef::Inst(iid) => match module.inst(iid).map(|i| &i.op)? {
                Op::Mov { src }
                | Op::AllocClosure { func: src }
                | Op::CreateGenerator { func: src }
                | Op::CreateAsyncGenerator { func: src }
                | Op::DefineMethod { func: src, .. } => {
                    cur = peel_movs(module, *src);
                }
                Op::DefineFunc { body, .. } => return Some(*body),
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

/// Peel `Mov` and `ThrowUndefinedIfHole*` guards with an explicit cycle guard.
pub(super) fn peel_movs_and_hole_checks(module: &Module, mut cur: ValueId) -> ValueId {
    let mut visited = HashSet::new();
    while visited.len() < 16 && visited.insert(cur) {
        let Some(ValueDef::Inst(iid)) = module.value(cur).map(|v| v.def) else {
            break;
        };
        match module.inst(iid).map(|i| &i.op) {
            Some(
                Op::Mov { src }
                | Op::ThrowUndefinedIfHole { value: src, .. }
                | Op::ThrowUndefinedIfHoleWithName { value: src, .. },
            ) => cur = *src,
            _ => break,
        }
    }
    cur
}

/// Resolve an unshadowed global or external SDK module import leaf identifier
/// (e.g. `"ViewPU"`, `"ObservedPropertyObjectPU"`, `"ObservedObject"`, `"Observed"`).
pub(super) fn resolve_clean_sdk_ident(
    module: &Module,
    links: &ModuleLinkTable,
    global_written_syms: &HashSet<Sym>,
    explicit_global_written_syms: &HashSet<Sym>,
    in_func: FuncId,
    val: ValueId,
) -> Option<String> {
    let pv = peel_movs_and_hole_checks(module, val);
    let ValueDef::Inst(iid) = module.value(pv)?.def else {
        return None;
    };
    let f_cid = links.func_class(in_func).unwrap_or_else(|| {
        module
            .func(in_func)
            .map_or(ClassId::new(0), |fd| fd.class_id)
    });
    let check_global = |name: Sym| -> Option<String> {
        let s = module.sym.resolve(name)?;
        let shadowed = if is_arkui_core_global_ident(s) {
            explicit_global_written_syms.contains(&name)
        } else {
            global_written_syms.contains(&name)
        };
        (!shadowed).then(|| s.to_owned())
    };
    match &module.inst(iid)?.op {
        Op::TryGetGlobal { name, .. } => check_global(*name),
        Op::LoadProp { object, name } => {
            if is_global_obj_val(module, *object) {
                return check_global(*name);
            }
            let po = peel_movs_and_hole_checks(module, *object);
            let ValueDef::Inst(oiid) = module.value(po)?.def else {
                return None;
            };
            match &module.inst(oiid)?.op {
                Op::LoadModuleVar { index, kind } if !kind.is_local() => {
                    let t = links.external_load(f_cid, *index)?;
                    if !t.slots.is_empty() || !t.namespace_classes.is_empty() {
                        return None;
                    }
                    let prop_s = module.sym.resolve(*name)?;
                    if prop_s != "default" {
                        return Some(prop_s.to_owned());
                    }
                    for &(spec, _) in &t.external_imports {
                        if let Some(spec_s) = module.sym.resolve(spec)
                            && let Some(tail) = spec_s.rsplit(['.', ':', '/']).next()
                            && !tail.is_empty()
                        {
                            return Some(tail.to_owned());
                        }
                    }
                    None
                }
                Op::GetModuleNamespace { index } => {
                    if links.namespace_target(f_cid, *index).is_some() {
                        return None;
                    }
                    let prop_s = module.sym.resolve(*name)?;
                    if prop_s != "default" {
                        return Some(prop_s.to_owned());
                    }
                    let spec_s = module
                        .class_es_module(f_cid)
                        .and_then(|em| em.module_requests.get(*index as usize))
                        .and_then(|mr| module.sym.resolve(mr.specifier))?;
                    let tail = spec_s.rsplit(['.', ':', '/']).next()?;
                    (!tail.is_empty()).then(|| tail.to_owned())
                }
                _ => None,
            }
        }
        Op::LoadModuleVar { index, kind } if !kind.is_local() => {
            let t = links.external_load(f_cid, *index)?;
            if !t.slots.is_empty() || !t.namespace_classes.is_empty() {
                return None;
            }
            for &(spec, imp) in &t.external_imports {
                let imp_s = module.sym.resolve(imp).unwrap_or("");
                if !imp_s.is_empty() && imp_s != "default" {
                    return Some(imp_s.to_owned());
                }
                if let Some(spec_s) = module.sym.resolve(spec)
                    && let Some(tail) = spec_s.rsplit(['.', ':', '/']).next()
                    && !tail.is_empty()
                {
                    return Some(tail.to_owned());
                }
            }
            None
        }
        _ => None,
    }
}

pub(super) fn is_view_prototype_val(
    module: &Module,
    links: &ModuleLinkTable,
    global_written_syms: &HashSet<Sym>,
    explicit_global_written_syms: &HashSet<Sym>,
    in_func: FuncId,
    val: ValueId,
) -> bool {
    let pv = peel_movs(module, val);
    let Some(ValueDef::Inst(iid)) = module.value(pv).map(|v| v.def) else {
        return false;
    };
    let Some(Op::LoadProp { object, name }) = module.inst(iid).map(|i| &i.op) else {
        return false;
    };
    module.sym.resolve(*name) == Some("prototype")
        && resolve_clean_sdk_ident(
            module,
            links,
            global_written_syms,
            explicit_global_written_syms,
            in_func,
            *object,
        )
        .is_some_and(|s| {
            matches!(
                s.as_str(),
                "ViewPU" | "View" | "ViewV2" | "BaseCustomDialog"
            )
        })
}

/// Match `get <prop>() { return this.<backing_prop>.get(); }` (or `.getUnmonitored()`
/// or `ObservedObject.GetRawObject(this.<backing_prop>.get())`), returning
/// `Some((backing_prop, unwraps_observed))`.
pub(super) fn recognize_reactive_getter_body(
    module: &Module,
    getter_fid: FuncId,
    get_raw_object_calls: &BTreeMap<InstId, ValueId>,
) -> Option<(Sym, bool)> {
    let fd = module.func(getter_fid)?;
    if fd.is_external || fd.blocks.is_empty() {
        return None;
    }
    let ParamBinding::Precise {
        this_slot: Some(ts),
        ..
    } = param_binding(module, getter_fid)
    else {
        return None;
    };
    let this_val = *fd.params.get(ts)?;

    let match_get_call = |call_iid: InstId| -> Option<Sym> {
        let Op::Call {
            callee,
            this,
            args,
            kind: CallKind::Direct | CallKind::Dynamic,
        } = &module.inst(call_iid)?.op
        else {
            return None;
        };
        if !args.is_empty() {
            return None;
        }
        let pcal = peel_movs(module, *callee);
        let ValueDef::Inst(load_m_iid) = module.value(pcal)?.def else {
            return None;
        };
        let Op::LoadProp {
            object: wrapper_val,
            name: m_sym,
        } = &module.inst(load_m_iid)?.op
        else {
            return None;
        };
        if !matches!(module.sym.resolve(*m_sym), Some("get" | "getUnmonitored")) {
            return None;
        }
        if !this.is_none_or(|t| peel_movs(module, t) == peel_movs(module, *wrapper_val)) {
            return None;
        }
        let pw = peel_movs(module, *wrapper_val);
        let ValueDef::Inst(load_b_iid) = module.value(pw)?.def else {
            return None;
        };
        let Op::LoadProp {
            object: base_this,
            name: backing_prop,
        } = &module.inst(load_b_iid)?.op
        else {
            return None;
        };
        (peel_movs(module, *base_this) == this_val).then_some(*backing_prop)
    };

    let mut found_backing: Option<Sym> = None;
    let mut unwraps_observed = false;
    let mut allowed_calls: HashSet<InstId> = HashSet::new();

    for &b in &fd.blocks {
        let bb = module.block(b)?;
        for &iid in &bb.insts {
            let inst = module.inst(iid)?;
            if let Op::Return { value: Some(rv) } = &inst.op {
                let prv = peel_movs(module, *rv);
                if is_nullish_val(module, prv) {
                    continue;
                }
                let ValueDef::Inst(ret_call_iid) = module.value(prv)?.def else {
                    return None;
                };
                let (bp, unwrapped) =
                    if let Some(&raw_arg) = get_raw_object_calls.get(&ret_call_iid) {
                        let praw = peel_movs(module, raw_arg);
                        let ValueDef::Inst(inner_iid) = module.value(praw)?.def else {
                            return None;
                        };
                        allowed_calls.insert(ret_call_iid);
                        allowed_calls.insert(inner_iid);
                        (match_get_call(inner_iid)?, true)
                    } else {
                        allowed_calls.insert(ret_call_iid);
                        (match_get_call(ret_call_iid)?, false)
                    };
                if let Some(prev) = found_backing
                    && prev != bp
                {
                    return None;
                }
                found_backing = Some(bp);
                unwraps_observed |= unwrapped;
            }
        }
    }

    let bp = found_backing?;
    for &b in &fd.blocks {
        let bb = module.block(b)?;
        for &iid in &bb.insts {
            let inst = module.inst(iid)?;
            match &inst.op {
                Op::Mov { .. }
                | Op::LoadConst(_)
                | Op::LoadGlobalObject
                | Op::TryGetGlobal { .. }
                | Op::LoadModuleVar { .. }
                | Op::GetModuleNamespace { .. }
                | Op::LoadProp { .. }
                | Op::Return { .. }
                | Op::Branch { .. }
                | Op::CondBranch { .. }
                | Op::Switch(_)
                | Op::GetEnv { .. }
                | Op::Unreachable => {}
                Op::Call { .. } if allowed_calls.contains(&iid) => {}
                _ => return None,
            }
        }
    }
    Some((bp, unwraps_observed))
}

/// Verify `set <prop>(newValue) { this.<backing_prop>.set(newValue); }` (allowing
/// optional `if (newValue !== undefined)` / `!== null` guards and `.reset(newValue)`).
pub(super) fn recognize_reactive_setter_body(
    module: &Module,
    setter_fid: FuncId,
    expected_backing: Sym,
) -> bool {
    let Some(fd) = module.func(setter_fid) else {
        return false;
    };
    if fd.is_external || fd.blocks.is_empty() {
        return false;
    }
    let ParamBinding::Precise {
        this_slot: Some(ts),
        formal_base,
    } = param_binding(module, setter_fid)
    else {
        return false;
    };
    let Some(&this_val) = fd.params.get(ts) else {
        return false;
    };
    let Some(&new_val_param) = fd.params.get(formal_base) else {
        return false;
    };

    let mut saw_set_call = false;
    for &b in &fd.blocks {
        let Some(bb) = module.block(b) else {
            return false;
        };
        for &iid in &bb.insts {
            let Some(inst) = module.inst(iid) else {
                return false;
            };
            match &inst.op {
                Op::Mov { .. }
                | Op::Phi { .. }
                | Op::LoadConst(_)
                | Op::LoadProp { .. }
                | Op::Compare { .. }
                | Op::UnaryOp { .. }
                | Op::CondBranch { .. }
                | Op::Branch { .. }
                | Op::Switch(_)
                | Op::GetEnv { .. }
                | Op::Unreachable => {}
                Op::Return { value } => {
                    if value.is_some_and(|rv| !is_nullish_val(module, rv)) {
                        return false;
                    }
                }
                Op::Call {
                    callee,
                    this,
                    args,
                    kind: CallKind::Direct | CallKind::Dynamic,
                } => {
                    if args.len() != 1 || peel_movs(module, args[0]) != new_val_param {
                        return false;
                    }
                    let pcal = peel_movs(module, *callee);
                    let Some(ValueDef::Inst(load_m_iid)) = module.value(pcal).map(|v| v.def) else {
                        return false;
                    };
                    let Some(Op::LoadProp {
                        object: wrapper_val,
                        name: m_sym,
                    }) = module.inst(load_m_iid).map(|i| &i.op)
                    else {
                        return false;
                    };
                    if !matches!(module.sym.resolve(*m_sym), Some("set" | "reset")) {
                        return false;
                    }
                    if !this.is_none_or(|t| peel_movs(module, t) == peel_movs(module, *wrapper_val))
                    {
                        return false;
                    }
                    let pw = peel_movs(module, *wrapper_val);
                    let Some(ValueDef::Inst(load_b_iid)) = module.value(pw).map(|v| v.def) else {
                        return false;
                    };
                    let Some(Op::LoadProp {
                        object: base_this,
                        name: backing_prop,
                    }) = module.inst(load_b_iid).map(|i| &i.op)
                    else {
                        return false;
                    };
                    if peel_movs(module, *base_this) != this_val
                        || *backing_prop != expected_backing
                    {
                        return false;
                    }
                    saw_set_call = true;
                }
                _ => return false,
            }
        }
    }
    saw_set_call
}
