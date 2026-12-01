//! Imperative `AppStorage` / `LocalStorage` instance & reactive-handle provenance
//! helpers (`#97`, `#99`).

use std::collections::{HashMap, HashSet};

use abcd_analysis::callgraph::ArkUiPropertyIndex;
use abcd_analysis::dataflow::StaticLexEnvIndex;
use abcd_analysis::dataflow::heap::peel_movs;
use abcd_analysis::module_link::ModuleLinkTable;
use abcd_ir::{CallKind, ClassId, FuncId, InstId, LexEnvKind, Module, Op, Sym, ValueId};

use crate::fact::HeapKey;
use crate::oracle::Oracle;

use super::TaintProblem;
use super::arkui::{
    APP_STORAGE_ANY_SYM, LOCAL_STORAGE_ANY_SYM, PROVIDE_ANY_SYM, is_app_storage_sym,
    is_local_storage_sym, is_provide_sym,
};

use super::arkui_ohos::{
    is_nullish_val, is_plausible_view_this_recv, is_sdk_storage_ident, is_storage_api_prop_name,
    member_call_recv_and_name, peel_movs_and_hole_checks,
};

/// Metadata for an imperative `AppStorage` / `LocalStorage` reactive property handle
/// (`prop`, `link`, `ref`, `setAndProp`, `setAndLink`, `create*Storage*`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct StorageHandleInfo {
    /// Synthetic storage channel symbol (`storage_sym(ch, k)` or `storage_any_sym(ch)`).
    pub(super) channel_sym: Sym,
    /// `true` for two-way handles (`link`, `ref`, `setAndLink`, `create*StorageLink`),
    /// `false` for one-way handles (`prop`, `setAndProp`, `create*StorageProp`).
    pub(super) is_two_way: bool,
}

pub(super) struct LocalStoragePreScan {
    pub(super) local_storage_vals: HashSet<ValueId>,
    pub(super) local_storage_alloc_sites: HashSet<InstId>,
    pub(super) local_storage_new_calls: HashSet<InstId>,
    pub(super) local_storage_new_inits: HashMap<InstId, ValueId>,
    pub(super) app_storage_shadowed: bool,
    pub(super) local_storage_shadowed: bool,
}

impl LocalStoragePreScan {
    /// Whether `recv_obj` at `call_iid` is an unshadowed `LocalStorage` instance
    /// (proven either by local/class-field carrier tracking or by Rung-2 `oracle`).
    #[inline]
    pub(super) fn is_local_storage_instance_at(
        &self,
        oracle: &Oracle<'_>,
        recv_obj: ValueId,
        call_iid: InstId,
    ) -> bool {
        if self.local_storage_shadowed {
            return false;
        }
        if self.local_storage_vals.contains(&recv_obj) {
            return true;
        }
        if matches!(oracle, Oracle::Rung2(..)) && !self.local_storage_alloc_sites.is_empty() {
            let info = oracle.site_info_at(recv_obj, call_iid);
            if !info.has_unknown
                && !info.sites.is_empty()
                && info
                    .sites
                    .iter()
                    .all(|s| self.local_storage_alloc_sites.contains(&s))
            {
                return true;
            }
        }
        false
    }
}

/// Pre-scan `LocalStorage` instances (`new LocalStorage(...)`, `LocalStorage.GetShared()` /
/// `.getShared()`, and un-overridden `this.__localStorage_` / `this.storage` on `ViewPU` and
/// OHOS Ability / manager classes) across `Mov`, `Phi`, `LexVar`, `ModuleVar`, and class
/// properties, while checking for `AppStorage` / `LocalStorage` API monkey-patching.
pub(super) fn collect_local_storage_and_shadowing(
    module: &Module,
    links: &ModuleLinkTable,
    static_lex_env: &StaticLexEnvIndex,
    prop_idx: &ArkUiPropertyIndex,
    func_class_sites: &[Option<InstId>],
    global_stores: &HashMap<Sym, Vec<ValueId>>,
) -> LocalStoragePreScan {
    let mut bridged_view_props: HashSet<(InstId, Sym)> = HashSet::new();
    for (raw_idx, inst) in module.insts.iter().enumerate() {
        if let Op::DefineClass(cls) | Op::DefineSendableClass(cls) = &inst.op {
            let def_iid = InstId::new(raw_idx as u32);
            if let Some(csite) = prop_idx.class_site_of_ctor(cls.ctor) {
                for br in prop_idx.bridges_of_class(csite) {
                    bridged_view_props.insert((def_iid, br.prop));
                    bridged_view_props.insert((def_iid, br.backing_prop));
                }
            }
        }
    }

    let mut local_storage_vals: HashSet<ValueId> = HashSet::new();
    let mut local_storage_alloc_sites: HashSet<InstId> = HashSet::new();
    let mut local_storage_new_calls: HashSet<InstId> = HashSet::new();
    let mut local_storage_new_inits: HashMap<InstId, ValueId> = HashMap::new();
    let mut app_storage_protos: HashSet<ValueId> = HashSet::new();
    let mut local_storage_protos: HashSet<ValueId> = HashSet::new();
    let mut carriers: Vec<(FuncId, ClassId, Option<InstId>, InstId)> = Vec::new();

    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.blocks.is_empty() {
            continue;
        }
        let fid = FuncId::new(fi as u32);
        let f_cid = links.func_class(fid).unwrap_or(fd.class_id);
        let cls_site = func_class_sites.get(fi).copied().flatten();
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::Call {
                        callee,
                        args,
                        kind: CallKind::New,
                        ..
                    } if prop_idx.wrapper_kind(iid).is_none() => {
                        if is_sdk_storage_ident(module, links, global_stores, f_cid, *callee)
                            == Some("LocalStorage")
                        {
                            local_storage_alloc_sites.insert(iid);
                            local_storage_new_calls.insert(iid);
                            if let Some(&init_v) = args.first() {
                                local_storage_new_inits.insert(iid, init_v);
                            }
                            if let Some(r) = inst.result {
                                local_storage_vals.insert(r);
                            }
                        }
                    }
                    Op::Call {
                        callee,
                        this,
                        kind: CallKind::Direct | CallKind::Dynamic,
                        ..
                    } if prop_idx.wrapper_kind(iid).is_none() => {
                        if let Some((recv_obj, "getShared" | "GetShared")) =
                            member_call_recv_and_name(module, *callee, *this)
                            && is_sdk_storage_ident(module, links, global_stores, f_cid, recv_obj)
                                == Some("LocalStorage")
                        {
                            local_storage_alloc_sites.insert(iid);
                            if let Some(r) = inst.result {
                                local_storage_vals.insert(r);
                            }
                        }
                    }
                    Op::LoadProp { object, name } => {
                        if module.sym.resolve(*name) == Some("prototype")
                            && let Some(r) = inst.result
                        {
                            match is_sdk_storage_ident(module, links, global_stores, f_cid, *object)
                            {
                                Some("AppStorage") => {
                                    app_storage_protos.insert(r);
                                }
                                Some("LocalStorage") => {
                                    local_storage_protos.insert(r);
                                }
                                _ => {}
                            }
                        }
                        if inst.result.is_some() {
                            carriers.push((fid, f_cid, cls_site, iid));
                        }
                    }
                    Op::Mov { .. }
                    | Op::Phi { .. }
                    | Op::PutLexVar { .. }
                    | Op::GetLexVar { .. }
                    | Op::StoreModuleVar { .. }
                    | Op::LoadModuleVar { .. }
                    | Op::StoreProp { .. }
                    | Op::StoreOwnPropName { .. } => {
                        carriers.push((fid, f_cid, cls_site, iid));
                    }
                    _ => {}
                }
            }
        }
    }

    let mut ls_lex_slots: HashSet<(u32, u16)> = HashSet::new();
    let mut non_ls_lex_slots: HashSet<(u32, u16)> = HashSet::new();
    let mut ls_mod_slots: HashSet<(ClassId, u32)> = HashSet::new();
    let mut non_ls_mod_slots: HashSet<(ClassId, u32)> = HashSet::new();
    let mut ls_cls_props: HashSet<(ClassId, Option<InstId>, Sym)> = HashSet::new();
    let mut non_ls_cls_props: HashSet<(ClassId, Option<InstId>, Sym)> = HashSet::new();

    for _ in 0..4 {
        let mut changed = false;
        for &(fid, f_cid, cls_site, iid) in &carriers {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            match &inst.op {
                Op::Mov { src } => {
                    if let Some(r) = inst.result {
                        if local_storage_vals.contains(src) {
                            changed |= local_storage_vals.insert(r);
                        }
                        if app_storage_protos.contains(src) {
                            changed |= app_storage_protos.insert(r);
                        }
                        if local_storage_protos.contains(src) {
                            changed |= local_storage_protos.insert(r);
                        }
                    }
                }
                Op::Phi { entries } => {
                    if let Some(r) = inst.result
                        && !entries.is_empty()
                        && entries.iter().all(|(_, inc)| {
                            *inc == r
                                || local_storage_vals.contains(inc)
                                || is_nullish_val(module, *inc)
                        })
                        && entries
                            .iter()
                            .any(|(_, inc)| *inc != r && local_storage_vals.contains(inc))
                    {
                        changed |= local_storage_vals.insert(r);
                    }
                }
                Op::PutLexVar {
                    slot, value, kind, ..
                } if *kind != LexEnvKind::Patch => {
                    let pv = peel_movs_and_hole_checks(module, *value);
                    let is_ls =
                        local_storage_vals.contains(value) || local_storage_vals.contains(&pv);
                    let is_null = !is_ls && is_nullish_val(module, *value);
                    for &eid in static_lex_env.env_ids_at(iid) {
                        if is_ls {
                            ls_lex_slots.insert((eid, *slot));
                        } else if !is_null {
                            non_ls_lex_slots.insert((eid, *slot));
                        }
                    }
                }
                Op::GetLexVar { slot, kind, .. } if *kind != LexEnvKind::Patch => {
                    if let Some(r) = inst.result {
                        let eids = static_lex_env.env_ids_at(iid);
                        if !eids.is_empty()
                            && eids.iter().all(|&eid| {
                                ls_lex_slots.contains(&(eid, *slot))
                                    && !non_ls_lex_slots.contains(&(eid, *slot))
                            })
                        {
                            changed |= local_storage_vals.insert(r);
                        }
                    }
                }
                Op::StoreModuleVar { index, value } => {
                    let pv = peel_movs_and_hole_checks(module, *value);
                    if local_storage_vals.contains(value) || local_storage_vals.contains(&pv) {
                        ls_mod_slots.insert((f_cid, *index));
                    } else if !is_nullish_val(module, *value) {
                        non_ls_mod_slots.insert((f_cid, *index));
                    }
                }
                Op::LoadModuleVar { index, kind } => {
                    if let Some(r) = inst.result {
                        if kind.is_local() {
                            if ls_mod_slots.contains(&(f_cid, *index))
                                && !non_ls_mod_slots.contains(&(f_cid, *index))
                            {
                                changed |= local_storage_vals.insert(r);
                            }
                        } else if let Some(ext) = links.external_load(f_cid, *index)
                            && ext.external_imports.is_empty()
                            && !ext.slots.is_empty()
                            && ext.slots.iter().all(|sr| {
                                ls_mod_slots.contains(&(sr.class_id, sr.slot))
                                    && !non_ls_mod_slots.contains(&(sr.class_id, sr.slot))
                            })
                        {
                            changed |= local_storage_vals.insert(r);
                        }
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
                    if is_plausible_view_this_recv(module, *object) {
                        let pv = peel_movs_and_hole_checks(module, *value);
                        if local_storage_vals.contains(value) || local_storage_vals.contains(&pv) {
                            ls_cls_props.insert((f_cid, cls_site, *name));
                        } else if !is_nullish_val(module, *value) {
                            non_ls_cls_props.insert((f_cid, cls_site, *name));
                        }
                    }
                }
                Op::LoadProp { object, name } => {
                    if let Some(r) = inst.result
                        && is_plausible_view_this_recv(module, *object)
                    {
                        let key = (f_cid, cls_site, *name);
                        let is_explicit_prop =
                            ls_cls_props.contains(&key) && !non_ls_cls_props.contains(&key);
                        let is_builtin_view_ls = prop_idx.is_view_related_func(fid)
                            && matches!(
                                module.sym.resolve(*name),
                                Some(
                                    "__localStorage_"
                                        | "_localStorage_"
                                        | "localStorage_"
                                        | "storage_"
                                        | "storage"
                                )
                            )
                            && !non_ls_cls_props.contains(&key)
                            && cls_site.is_none_or(|cs| !bridged_view_props.contains(&(cs, *name)));
                        if is_explicit_prop || is_builtin_view_ls {
                            changed |= local_storage_vals.insert(r);
                        }
                    }
                }
                _ => {}
            }
        }
        if !changed {
            break;
        }
    }

    let mut app_storage_shadowed = false;
    let mut local_storage_shadowed = false;
    for fd in &module.functions {
        if fd.blocks.is_empty() {
            continue;
        }
        let f_cid = fd.class_id;
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                let (mutated_obj, touches_api_prop): (Option<ValueId>, bool) = match &inst.op {
                    Op::StoreProp { object, name, .. }
                    | Op::StoreOwnPropName { object, name, .. }
                    | Op::DefineMethod { object, name, .. } => (
                        Some(*object),
                        module
                            .sym
                            .resolve(*name)
                            .is_none_or(is_storage_api_prop_name),
                    ),
                    Op::StorePropDyn { object, key, .. }
                    | Op::StoreOwnPropDyn { object, key, .. }
                    | Op::DeleteProp { object, key } => (
                        Some(*object),
                        prop_idx
                            .resolve_const_string_sym(module, *key)
                            .and_then(|s| module.sym.resolve(s))
                            .is_none_or(is_storage_api_prop_name),
                    ),
                    Op::DefineGetterSetterByValue { obj, key, .. } => (
                        Some(*obj),
                        prop_idx
                            .resolve_const_string_sym(module, *key)
                            .and_then(|s| module.sym.resolve(s))
                            .is_none_or(is_storage_api_prop_name),
                    ),
                    Op::StorePropIdx { object, .. } | Op::StoreOwnPropIdx { object, .. } => {
                        (Some(*object), false)
                    }
                    Op::SetObjectWithProto { obj, .. } => (Some(*obj), true),
                    Op::CopyDataProps { dst, .. } => (Some(*dst), true),
                    _ => (None, false),
                };
                if let Some(obj) = mutated_obj
                    && touches_api_prop
                {
                    let po = peel_movs_and_hole_checks(module, obj);
                    let sdk_id = is_sdk_storage_ident(module, links, global_stores, f_cid, po);
                    if sdk_id == Some("AppStorage")
                        || app_storage_protos.contains(&obj)
                        || app_storage_protos.contains(&po)
                    {
                        app_storage_shadowed = true;
                    }
                    if sdk_id == Some("LocalStorage")
                        || local_storage_vals.contains(&obj)
                        || local_storage_vals.contains(&po)
                        || local_storage_protos.contains(&obj)
                        || local_storage_protos.contains(&po)
                    {
                        local_storage_shadowed = true;
                    }
                }
            }
        }
    }

    LocalStoragePreScan {
        local_storage_vals,
        local_storage_alloc_sites,
        local_storage_new_calls,
        local_storage_new_inits,
        app_storage_shadowed,
        local_storage_shadowed,
    }
}

pub(super) type HandlePropStore = (InstId, ValueId, Vec<InstId>);
pub(super) type StorageHandlePropagation = (HashMap<ValueId, Vec<InstId>>, Vec<HandlePropStore>);

/// Propagate reactive storage handle `InstId`s (`prop`, `link`, `ref`, `setAndProp`,
/// `setAndLink`, `create*Storage*`) across `Mov`, `Phi`, `LexVar`, `ModuleVar`, and
/// class properties so `.get()` / `.set(nv)` / `.aboutToBeDeleted()` resolve cleanly.
pub(super) fn propagate_storage_handle_vals(
    module: &Module,
    links: &ModuleLinkTable,
    static_lex_env: &StaticLexEnvIndex,
    func_class_sites: &[Option<InstId>],
    bridged_peers: &HashMap<Sym, Vec<Sym>>,
    storage_handles: &HashMap<InstId, StorageHandleInfo>,
) -> StorageHandlePropagation {
    let mut val_handles: HashMap<ValueId, Vec<InstId>> = HashMap::new();
    if storage_handles.is_empty() {
        return (val_handles, Vec::new());
    }
    let mut sorted_hs: Vec<InstId> = storage_handles.keys().copied().collect();
    sorted_hs.sort_unstable();
    for hs in sorted_hs {
        if let Some(res) = module.inst(hs).and_then(|i| i.result) {
            val_handles.entry(res).or_default().push(hs);
        }
    }

    let push_uniq = |dst: &mut Vec<InstId>, s: InstId| -> bool {
        if dst.contains(&s) || dst.len() >= 16 {
            false
        } else {
            dst.push(s);
            true
        }
    };

    let mut lex_handles: HashMap<(u32, u16), Vec<InstId>> = HashMap::new();
    let mut mod_handles: HashMap<(ClassId, u32), Vec<InstId>> = HashMap::new();
    let mut prop_handles: HashMap<(ClassId, Option<InstId>, Sym), Vec<InstId>> = HashMap::new();

    for _ in 0..4 {
        let mut changed = false;
        for (fi, fd) in module.functions.iter().enumerate() {
            if fd.blocks.is_empty() {
                continue;
            }
            let fid = FuncId::new(fi as u32);
            let f_cid = links.func_class(fid).unwrap_or(fd.class_id);
            let cls_site = func_class_sites.get(fi).copied().flatten();
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::Mov { src } => {
                            if let Some(r) = inst.result
                                && let Some(hs) = val_handles.get(src).cloned()
                            {
                                let dst = val_handles.entry(r).or_default();
                                for s in hs {
                                    changed |= push_uniq(dst, s);
                                }
                            }
                        }
                        Op::Phi { entries } => {
                            if let Some(r) = inst.result {
                                let mut acc = Vec::new();
                                for (_, inc) in entries {
                                    if let Some(hs) = val_handles.get(inc) {
                                        for &s in hs {
                                            let _ = push_uniq(&mut acc, s);
                                        }
                                    }
                                }
                                if !acc.is_empty() {
                                    let dst = val_handles.entry(r).or_default();
                                    for s in acc {
                                        changed |= push_uniq(dst, s);
                                    }
                                }
                            }
                        }
                        Op::PutLexVar {
                            slot, value, kind, ..
                        } if *kind != LexEnvKind::Patch => {
                            let pv = peel_movs(module, *value);
                            if let Some(hs) = val_handles
                                .get(value)
                                .or_else(|| val_handles.get(&pv))
                                .cloned()
                            {
                                for &eid in static_lex_env.env_ids_at(iid) {
                                    let dst = lex_handles.entry((eid, *slot)).or_default();
                                    for s in &hs {
                                        changed |= push_uniq(dst, *s);
                                    }
                                }
                            }
                        }
                        Op::GetLexVar { slot, kind, .. } if *kind != LexEnvKind::Patch => {
                            if let Some(r) = inst.result {
                                for &eid in static_lex_env.env_ids_at(iid) {
                                    if let Some(hs) = lex_handles.get(&(eid, *slot)).cloned() {
                                        let dst = val_handles.entry(r).or_default();
                                        for s in hs {
                                            changed |= push_uniq(dst, s);
                                        }
                                    }
                                }
                            }
                        }
                        Op::StoreModuleVar { index, value } => {
                            let pv = peel_movs(module, *value);
                            if let Some(hs) = val_handles
                                .get(value)
                                .or_else(|| val_handles.get(&pv))
                                .cloned()
                            {
                                let dst = mod_handles.entry((f_cid, *index)).or_default();
                                for s in hs {
                                    changed |= push_uniq(dst, s);
                                }
                            }
                        }
                        Op::LoadModuleVar { index, kind } => {
                            if let Some(r) = inst.result {
                                if kind.is_local() {
                                    if let Some(hs) = mod_handles.get(&(f_cid, *index)).cloned() {
                                        let dst = val_handles.entry(r).or_default();
                                        for s in hs {
                                            changed |= push_uniq(dst, s);
                                        }
                                    }
                                } else if let Some(ext) = links.external_load(f_cid, *index) {
                                    for sr in &ext.slots {
                                        if let Some(hs) =
                                            mod_handles.get(&(sr.class_id, sr.slot)).cloned()
                                        {
                                            let dst = val_handles.entry(r).or_default();
                                            for s in hs {
                                                changed |= push_uniq(dst, s);
                                            }
                                        }
                                    }
                                }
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
                            let pv = peel_movs(module, *value);
                            if let Some(hs) = val_handles
                                .get(value)
                                .or_else(|| val_handles.get(&pv))
                                .cloned()
                            {
                                let _ = object;
                                let dst = prop_handles.entry((f_cid, cls_site, *name)).or_default();
                                for &s in &hs {
                                    changed |= push_uniq(dst, s);
                                }
                                if let Some(peers) = bridged_peers.get(name) {
                                    for &peer in peers {
                                        let pdst = prop_handles
                                            .entry((f_cid, cls_site, peer))
                                            .or_default();
                                        for &s in &hs {
                                            changed |= push_uniq(pdst, s);
                                        }
                                    }
                                }
                            }
                        }
                        Op::LoadProp { name, .. } => {
                            if let Some(r) = inst.result
                                && let Some(hs) =
                                    prop_handles.get(&(f_cid, cls_site, *name)).cloned()
                            {
                                let dst = val_handles.entry(r).or_default();
                                for s in hs {
                                    changed |= push_uniq(dst, s);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut handle_prop_stores: Vec<(InstId, ValueId, Vec<InstId>)> = Vec::new();
    for fd in &module.functions {
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                if let Some(
                    Op::StoreProp { object, value, .. }
                    | Op::StoreOwnPropName { object, value, .. },
                ) = module.inst(iid).map(|i| &i.op)
                {
                    let pv = peel_movs(module, *value);
                    if let Some(hs) = val_handles.get(value).or_else(|| val_handles.get(&pv)) {
                        handle_prop_stores.push((iid, *object, hs.clone()));
                    }
                }
            }
        }
    }

    (val_handles, handle_prop_stores)
}

pub(super) struct WrapperReadPruneCtx<'a> {
    pub(super) module: &'a Module,
    pub(super) links: &'a ModuleLinkTable,
    pub(super) func_class_sites: &'a [Option<InstId>],
    pub(super) readable_channel_props: &'a HashMap<(ClassId, Option<InstId>, Sym), Vec<Sym>>,
    pub(super) wrapper_get_calls: &'a HashMap<InstId, ValueId>,
    pub(super) wrapper_set_calls: &'a HashMap<InstId, (ValueId, ValueId)>,
    pub(super) handle_get_calls: &'a HashMap<InstId, Vec<InstId>>,
    pub(super) handle_set_calls: &'a HashMap<InstId, (Vec<InstId>, ValueId)>,
    pub(super) bookkeeping_noop_calls: &'a HashSet<InstId>,
    pub(super) provide_calls: &'a HashMap<InstId, (Sym, ValueId)>,
    pub(super) storage_handles: &'a HashMap<InstId, StorageHandleInfo>,
    pub(super) channel_write_calls: &'a HashMap<InstId, Vec<(Sym, ValueId)>>,
}

/// Prune wrapper/handle-allocating calls (`Consume`, `initializeConsume`, `createStorage*`,
/// `AppStorage.link/prop/setAndLink/setAndProp`) from `channel_read_calls` (and default-arg
/// storage `wrapper_init_args`) when their SSA result is used exclusively as a reactive
/// wrapper/handle (`#97`, `#99`).
pub(super) fn prune_pure_wrapper_channel_reads(
    ctx: &WrapperReadPruneCtx<'_>,
    candidates: &[(FuncId, InstId, Option<ValueId>)],
    channel_read_calls: &mut HashMap<InstId, Sym>,
    wrapper_init_args: &mut HashMap<InstId, ValueId>,
) {
    let module = ctx.module;
    let mut start = 0usize;
    while start < candidates.len() {
        let fid = candidates[start].0;
        let mut end = start + 1;
        while end < candidates.len() && candidates[end].0 == fid {
            end += 1;
        }
        let Some(fd) = module.func(fid) else {
            start = end;
            continue;
        };
        let f_cid = ctx.links.func_class(fid).unwrap_or(fd.class_id);
        let cls_site = ctx.func_class_sites.get(fid.index()).copied().flatten();

        let mut mov_outs: HashMap<ValueId, Vec<ValueId>> = HashMap::new();
        let mut uses_of: HashMap<ValueId, Vec<InstId>> = HashMap::new();
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &uiid in &bb.insts {
                let Some(uinst) = module.inst(uiid) else {
                    continue;
                };
                if let Op::Mov { src } = &uinst.op
                    && let Some(dst) = uinst.result
                {
                    mov_outs.entry(*src).or_default().push(dst);
                }
                uinst.op.for_each_operand(|ov| {
                    let list = uses_of.entry(ov).or_default();
                    if list.last() != Some(&uiid) {
                        list.push(uiid);
                    }
                });
            }
        }

        for &(_, cand_iid, res_opt) in &candidates[start..end] {
            let mut pure = true;
            if let Some(v_wrap) = res_opt {
                let v_root = peel_movs(module, v_wrap);
                let mut aliases: Vec<ValueId> = vec![v_wrap];
                let mut q_idx = 0usize;
                while q_idx < aliases.len() {
                    let cur = aliases[q_idx];
                    q_idx += 1;
                    if let Some(outs) = mov_outs.get(&cur) {
                        for &dst in outs {
                            if !aliases.contains(&dst) {
                                aliases.push(dst);
                            }
                        }
                    }
                }

                let is_wrap_val =
                    |v: ValueId| -> bool { aliases.contains(&v) || peel_movs(module, v) == v_root };

                'uses: for &av in &aliases {
                    let Some(use_list) = uses_of.get(&av) else {
                        continue;
                    };
                    for &use_iid in use_list {
                        let Some(uinst) = module.inst(use_iid) else {
                            pure = false;
                            break 'uses;
                        };
                        let ok = match &uinst.op {
                            Op::Mov { src } => aliases.contains(src),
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
                                is_wrap_val(*value)
                                    && !is_wrap_val(*object)
                                    && is_plausible_view_this_recv(module, *object)
                                    && ctx
                                        .readable_channel_props
                                        .contains_key(&(f_cid, cls_site, *name))
                            }
                            Op::Call {
                                callee, this, args, ..
                            } if use_iid != cand_iid => {
                                let no_arg_or_cal =
                                    !is_wrap_val(*callee) && args.iter().all(|&a| !is_wrap_val(a));
                                let modeled_recv = ctx
                                    .wrapper_get_calls
                                    .get(&use_iid)
                                    .is_some_and(|&r| is_wrap_val(r))
                                    || ctx.wrapper_set_calls.get(&use_iid).is_some_and(
                                        |&(r, val_v)| is_wrap_val(r) && !is_wrap_val(val_v),
                                    )
                                    || (ctx.handle_get_calls.contains_key(&use_iid)
                                        && this.is_some_and(is_wrap_val))
                                    || (ctx
                                        .handle_set_calls
                                        .get(&use_iid)
                                        .is_some_and(|&(_, val_v)| !is_wrap_val(val_v))
                                        && this.is_some_and(is_wrap_val));
                                (no_arg_or_cal && modeled_recv)
                                    || ctx.bookkeeping_noop_calls.contains(&use_iid)
                                    || ctx.provide_calls.contains_key(&use_iid)
                            }
                            _ => false,
                        };
                        if !ok {
                            pure = false;
                            break 'uses;
                        }
                    }
                }
            }
            if pure {
                channel_read_calls.remove(&cand_iid);
                if ctx.storage_handles.contains_key(&cand_iid)
                    && ctx.channel_write_calls.contains_key(&cand_iid)
                {
                    wrapper_init_args.remove(&cand_iid);
                }
            }
        }
        start = end;
    }
}

impl TaintProblem<'_> {
    /// Lazily pre-index all candidate heap allocation sites written to channel `want`
    /// (including dynamic-writer fallbacks) so `channel_fact_matches` runs in `O(1)`
    /// hash lookup + binary search on cache hits (`#97`, `#99`).
    pub(super) fn channel_write_heap_sites_match(&self, want: Sym, hk: HeapKey) -> bool {
        let Some(site) = hk.site() else {
            return false;
        };
        if let Some(slice) = self.channel_write_sites_memo.borrow().get(&want) {
            return Self::site_in_sorted_slice(site, slice);
        }
        let built = self.build_channel_write_heap_sites(want);
        let matched = Self::site_in_sorted_slice(site, &built);
        self.channel_write_sites_memo
            .borrow_mut()
            .insert(want, built);
        matched
    }

    pub(super) fn for_each_channel_write_heap_site(&self, want: Sym, mut f: impl FnMut(InstId)) {
        if let Some(slice) = self.channel_write_sites_memo.borrow().get(&want) {
            for &s in slice.iter() {
                f(s);
            }
            return;
        }
        let built = self.build_channel_write_heap_sites(want);
        for &s in built.iter() {
            f(s);
        }
        self.channel_write_sites_memo
            .borrow_mut()
            .insert(want, built);
    }

    #[inline]
    fn site_in_sorted_slice(site: InstId, slice: &[InstId]) -> bool {
        if slice.len() <= 8 {
            slice.contains(&site)
        } else {
            slice.binary_search(&site).is_ok()
        }
    }

    fn collect_raw_channel_write_sites(&self, csym: Sym, out: &mut Vec<InstId>) {
        let Some(writes) = self.arkui.channel_writes_by_sym.get(&csym) else {
            return;
        };
        for &(wiid, wval) in writes {
            if self.cannot_be_user_heap_site(wval) {
                continue;
            }
            if let Some(cached) = self.throw_replay_sites.get(&(wiid, wval)) {
                out.extend(cached.iter());
                continue;
            }
            out.extend(self.oracle.borrow().known_sites_at(wval, wiid).iter());
            if let Some(fs) = self.fresh_result_site(wval) {
                out.push(fs);
            }
            if let Some(cs) = self.closed_param_sites(wval) {
                out.extend(cs.iter());
            }
        }
    }

    fn build_channel_write_heap_sites(&self, want: Sym) -> Box<[InstId]> {
        let mut out: Vec<InstId> = Vec::new();
        if want == PROVIDE_ANY_SYM {
            for &s in self.arkui.channel_writes_by_sym.keys() {
                if is_provide_sym(s) {
                    self.collect_raw_channel_write_sites(s, &mut out);
                }
            }
        } else if want == APP_STORAGE_ANY_SYM {
            for &s in self.arkui.channel_writes_by_sym.keys() {
                if is_app_storage_sym(s) {
                    self.collect_raw_channel_write_sites(s, &mut out);
                }
            }
        } else if want == LOCAL_STORAGE_ANY_SYM {
            for &s in self.arkui.channel_writes_by_sym.keys() {
                if is_local_storage_sym(s) {
                    self.collect_raw_channel_write_sites(s, &mut out);
                }
            }
        } else {
            self.collect_raw_channel_write_sites(want, &mut out);
            if is_provide_sym(want) && self.arkui.has_dynamic_provider {
                self.collect_raw_channel_write_sites(PROVIDE_ANY_SYM, &mut out);
            }
            if is_app_storage_sym(want) && self.arkui.has_dynamic_app_storage_writer {
                self.collect_raw_channel_write_sites(APP_STORAGE_ANY_SYM, &mut out);
            }
            if is_local_storage_sym(want) && self.arkui.has_dynamic_local_storage_writer {
                self.collect_raw_channel_write_sites(LOCAL_STORAGE_ANY_SYM, &mut out);
            }
        }
        out.sort_unstable();
        out.dedup();
        out.into_boxed_slice()
    }
}
