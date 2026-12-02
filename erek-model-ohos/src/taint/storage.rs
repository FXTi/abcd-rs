//! Imperative `AppStorage` / `LocalStorage` instance & monkey-patching pre-scan (`ADR-26` §3).

use std::collections::{HashMap, HashSet};

use erek_analysis::callgraph::ReactiveModelIndex;
use erek_analysis::dataflow::StaticLexEnvIndex;
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::{CallKind, ClassId, FuncId, InstId, LexEnvKind, Module, Op, Sym, ValueId};

use erek_taint::oracle::Oracle;

use super::ohos_sdk::{
    is_nullish_val, is_plausible_view_this_recv, is_sdk_storage_ident, is_storage_api_prop_name,
    member_call_recv_and_name, peel_movs_and_hole_checks,
};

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
    prop_idx: &ReactiveModelIndex,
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
