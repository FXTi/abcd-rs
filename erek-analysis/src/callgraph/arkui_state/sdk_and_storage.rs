//! OpenHarmony lifecycle SDK base classes (`UIAbility`, `*ExtensionAbility`,
//! `AbilityStage`) `super(...)` / `super.<method>(...)` indexing and imperative
//! `AppStorage` / `LocalStorage` channel indexing for [`super::ArkUiPropertyIndex`].

use std::collections::{BTreeMap, HashMap, HashSet};

use erek_ir::{
    CallKind, ClassId, FuncId, FunctionKind, InstId, LexEnvKind, Module, Op, SuperKey, Sym,
    ValueDef, ValueId,
};

use crate::dataflow::callable::{const_string_sym, definitely_not_callable};
use crate::dataflow::heap::peel_movs;
use crate::dataflow::lex_env::StaticLexEnvIndex;
use crate::module_link::{ModuleLinkTable, ModuleSlotRef};
use crate::ohmurl::OhmUrl;

use super::const_strings::{
    ConstStringAnalysis, build_const_string_carriers, is_definitely_pure_primitive_val,
};
use super::view_methods::{
    compute_view_this_vals, is_arkui_core_global_ident, is_global_obj_val, is_nullish_val,
    is_ohos_lifecycle_sdk_base_name, peel_callable_func, peel_movs_and_hole_checks,
    resolve_clean_sdk_ident, view_family_defines_member_in, view_hierarchy_defines_member_in,
};
use super::{
    ArkUiWrapperKind, ReactiveAccessorBridge, StorageChannel, WrapperCallSite, WrapperMethodSite,
};

type AccessorLookup = HashMap<(InstId, bool, Sym), (Option<FuncId>, Option<FuncId>)>;

/// Statically confirmed `AppStorage` or `LocalStorage` imperative API call site
/// (excluding reactive wrapper factories, which are stored in `wrapper_calls`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum StorageApiCall {
    /// `setOrCreate(k, v)` / `set(k, v)` (writes `value` into `key` on `channel`).
    Write {
        channel: StorageChannel,
        key: Option<Sym>,
        value: ValueId,
    },
    /// `get(k)` (reads from `key` on `channel`).
    Read {
        channel: StorageChannel,
        key: Option<Sym>,
    },
    /// `LocalStorage.GetShared()` / `LocalStorage.getShared()`.
    GetShared,
    /// `new LocalStorage(initObj?)`.
    NewLocalStorage { init_obj: Option<ValueId> },
    /// `keys()` (returns iterator of string keys; never yields user heap objects).
    Keys,
    /// `has(k)`, `delete(k)`, `clear()`, `size()`, `aboutToBeDeleted()`.
    PrimitiveNoop,
}

/// Candidate dynamic `LocalStorage` instance method operation when the receiver
/// flows through parameters or object fields rather than a local SSA carrier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CandLocalStorageOp {
    Write {
        key: Option<Sym>,
        value: ValueId,
    },
    Read {
        key: Option<Sym>,
    },
    Wrapper {
        key: Option<Sym>,
        init_arg: Option<ValueId>,
        two_way: bool,
    },
    Keys,
    PrimitiveNoop,
}

/// Candidate `recv.<storage_method>(...)` call site for dynamic `LocalStorage`
/// receiver resolution in Rung-2 PTA.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CandLocalStorageCall {
    pub(crate) func: FuncId,
    pub(crate) load_inst: InstId,
    pub(crate) recv: ValueId,
    pub(crate) method_sym: Sym,
    pub(crate) op: CandLocalStorageOp,
}

/// Output of indexing OHOS lifecycle SDK base classes, `super.<method>(...)`
/// calls, and `AppStorage` / `LocalStorage` operations.
#[derive(Default)]
pub(super) struct IndexedSdkAndStorage {
    pub(super) sdk_lifecycle_class_sites: HashSet<InstId>,
    pub(super) sdk_super_method_loads: HashSet<InstId>,
    pub(super) sdk_super_method_calls: HashMap<InstId, bool>,
    pub(super) storage_api_calls: BTreeMap<InstId, StorageApiCall>,
    pub(super) cand_local_storage_calls: BTreeMap<InstId, CandLocalStorageCall>,
    pub(super) cand_local_storage_loads: HashMap<InstId, ValueId>,
    pub(super) local_storage_method_syms: HashSet<Sym>,
    pub(super) view_local_storage_loads: HashSet<InstId>,
    pub(super) all_storage_writer_funcs: [Vec<FuncId>; 2],
    pub(super) dyn_storage_writer_funcs: [Vec<FuncId>; 2],
    pub(super) storage_writer_funcs_by_key: [HashMap<Sym, Vec<FuncId>>; 2],
    pub(super) has_any_dyn_storage_read: [bool; 2],
    pub(super) storage_write_site_count: [usize; 2],
    pub(super) dyn_storage_write_site_count: [usize; 2],
    pub(super) const_strings: ConstStringAnalysis,
}

fn is_local_storage_method_name(name: &str) -> bool {
    matches!(
        name,
        "setOrCreate"
            | "SetOrCreate"
            | "set"
            | "Set"
            | "get"
            | "Get"
            | "prop"
            | "Prop"
            | "link"
            | "Link"
            | "setAndProp"
            | "SetAndProp"
            | "setAndLink"
            | "SetAndLink"
            | "has"
            | "Has"
            | "delete"
            | "Delete"
            | "clear"
            | "Clear"
            | "keys"
            | "Keys"
            | "size"
            | "Size"
            | "aboutToBeDeleted"
    )
}

fn is_object_proto_meta_sym(module: &Module, sym: Sym) -> bool {
    matches!(
        module.sym.resolve(sym),
        Some(
            "constructor"
                | "__proto__"
                | "prototype"
                | "__defineGetter__"
                | "__defineSetter__"
                | "__lookupGetter__"
                | "__lookupSetter__"
        )
    )
}

/// Resolve an unshadowed global or `@ohos.*` / `@kit.*` / `@system.*` / `@hms.*` /
/// `@arkts.*` external ESM import leaf identifier for OHOS lifecycle base classes.
fn resolve_direct_ohos_sdk_ident(
    module: &Module,
    links: &ModuleLinkTable,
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
        (is_ohos_lifecycle_sdk_base_name(s) && !explicit_global_written_syms.contains(&name))
            .then(|| s.to_owned())
    };
    let extract_sdk_import_ident = |spec: Sym, imp: Sym| -> Option<String> {
        let spec_s = module.sym.resolve(spec)?;
        if !OhmUrl::is_sdk_specifier(spec_s) {
            return None;
        }
        let imp_s = module.sym.resolve(imp).unwrap_or("");
        if !imp_s.is_empty() && imp_s != "default" {
            return is_ohos_lifecycle_sdk_base_name(imp_s).then(|| imp_s.to_owned());
        }
        let tail = spec_s.rsplit(['.', ':', '/']).next()?;
        is_ohos_lifecycle_sdk_base_name(tail).then(|| tail.to_owned())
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
            let prop_s = module.sym.resolve(*name)?;
            match &module.inst(oiid)?.op {
                Op::LoadModuleVar { index, kind } if !kind.is_local() => {
                    let t = links.external_load(f_cid, *index)?;
                    if !t.slots.is_empty() || !t.namespace_classes.is_empty() {
                        return None;
                    }
                    if prop_s != "default" {
                        let any_sdk = t.external_imports.iter().any(|&(spec, _)| {
                            module
                                .sym
                                .resolve(spec)
                                .is_some_and(OhmUrl::is_sdk_specifier)
                        });
                        return (any_sdk && is_ohos_lifecycle_sdk_base_name(prop_s))
                            .then(|| prop_s.to_owned());
                    }
                    for &(spec, imp) in &t.external_imports {
                        if let Some(found) = extract_sdk_import_ident(spec, imp) {
                            return Some(found);
                        }
                    }
                    None
                }
                Op::GetModuleNamespace { index } => {
                    if links.namespace_target(f_cid, *index).is_some() {
                        return None;
                    }
                    let req_spec = module
                        .class_es_module(f_cid)
                        .and_then(|em| em.module_requests.get(*index as usize))
                        .and_then(|mr| module.sym.resolve(mr.specifier))?;
                    if !OhmUrl::is_sdk_specifier(req_spec) {
                        return None;
                    }
                    if prop_s != "default" {
                        return is_ohos_lifecycle_sdk_base_name(prop_s).then(|| prop_s.to_owned());
                    }
                    let tail = req_spec.rsplit(['.', ':', '/']).next()?;
                    is_ohos_lifecycle_sdk_base_name(tail).then(|| tail.to_owned())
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
                if let Some(found) = extract_sdk_import_ident(spec, imp) {
                    return Some(found);
                }
            }
            None
        }
        _ => None,
    }
}

/// Propagate clean SDK identifiers (`UIAbility`, `AppStorage`, `LocalStorage`, …)
/// across `Mov`, `ThrowUndefinedIfHole*`, `Phi`, unpoisoned `PutLexVar`→`GetLexVar`,
/// and unpoisoned `StoreModuleVar`→`LoadModuleVar`.
pub(super) fn build_sdk_ident_carriers(
    module: &Module,
    links: &ModuleLinkTable,
    lex_env: &StaticLexEnvIndex,
    global_written_syms: &HashSet<Sym>,
    explicit_global_written_syms: &HashSet<Sym>,
    carrier_insts: &[(ClassId, InstId)],
) -> HashMap<ValueId, String> {
    let mut val_ident: HashMap<ValueId, String> = HashMap::new();
    let mut base_seeds: HashSet<ValueId> = HashSet::new();

    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.blocks.is_empty() {
            continue;
        }
        let fid = FuncId::new(fi as u32);
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                let Some(res) = inst.result else { continue };
                if !matches!(
                    inst.op,
                    Op::TryGetGlobal { .. } | Op::LoadProp { .. } | Op::LoadModuleVar { .. }
                ) {
                    continue;
                }
                let ident_opt = resolve_direct_ohos_sdk_ident(
                    module,
                    links,
                    explicit_global_written_syms,
                    fid,
                    res,
                )
                .or_else(|| {
                    resolve_clean_sdk_ident(
                        module,
                        links,
                        global_written_syms,
                        explicit_global_written_syms,
                        fid,
                        res,
                    )
                    .filter(|s| {
                        is_arkui_core_global_ident(s) && !is_ohos_lifecycle_sdk_base_name(s)
                    })
                });
                if let Some(ident) = ident_opt {
                    base_seeds.insert(res);
                    val_ident.insert(res, ident);
                }
            }
        }
    }

    if val_ident.is_empty() {
        return val_ident;
    }

    let merge_ident = |slot: &mut Option<Option<String>>, incoming: &str| match slot {
        None => *slot = Some(Some(incoming.to_owned())),
        Some(Some(prev)) if prev == incoming => {}
        Some(cur @ Some(_)) => *cur = None,
        Some(None) => {}
    };

    let mut lex_ident: HashMap<(u32, u16), Option<String>> = HashMap::new();
    let mut mod_ident: HashMap<ModuleSlotRef, Option<String>> = HashMap::new();

    for _pass in 0..3 {
        lex_ident.clear();
        mod_ident.clear();
        for &(class_id, iid) in carrier_insts {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            match &inst.op {
                Op::Mov { src }
                | Op::ThrowUndefinedIfHole { value: src, .. }
                | Op::ThrowUndefinedIfHoleWithName { value: src, .. } => {
                    if let Some(r) = inst.result
                        && !base_seeds.contains(&r)
                        && let Some(id_s) = val_ident.get(src).cloned()
                    {
                        val_ident.insert(r, id_s);
                    }
                }
                Op::Phi { entries } => {
                    if let Some(r) = inst.result
                        && !base_seeds.contains(&r)
                        && !entries.is_empty()
                    {
                        let mut merged: Option<Option<String>> = None;
                        let mut poisoned = false;
                        for (_, inc) in entries {
                            if is_nullish_val(module, *inc) {
                                continue;
                            }
                            if let Some(id_s) = val_ident.get(inc) {
                                merge_ident(&mut merged, id_s);
                            } else {
                                poisoned = true;
                                break;
                            }
                        }
                        if !poisoned && let Some(Some(id_s)) = merged {
                            val_ident.insert(r, id_s);
                        } else {
                            val_ident.remove(&r);
                        }
                    }
                }
                Op::PutLexVar {
                    slot, value, kind, ..
                } if *kind != LexEnvKind::Patch => {
                    if is_nullish_val(module, *value) {
                        continue;
                    }
                    let id_opt = val_ident.get(value).cloned();
                    for &eid in lex_env.env_ids_at(iid) {
                        match (&id_opt, lex_ident.get_mut(&(eid, *slot))) {
                            (Some(id_s), None) => {
                                lex_ident.insert((eid, *slot), Some(id_s.clone()));
                            }
                            (Some(id_s), Some(Some(prev))) if prev == id_s => {}
                            (_, Some(cur)) => *cur = None,
                            (None, None) => {
                                lex_ident.insert((eid, *slot), None);
                            }
                        }
                    }
                }
                Op::GetLexVar { slot, kind, .. } if *kind != LexEnvKind::Patch => {
                    if let Some(r) = inst.result
                        && !base_seeds.contains(&r)
                    {
                        let eids = lex_env.env_ids_at(iid);
                        let mut merged: Option<Option<String>> = None;
                        let mut ok = !eids.is_empty();
                        for &eid in eids {
                            match lex_ident.get(&(eid, *slot)) {
                                Some(Some(id_s)) => merge_ident(&mut merged, id_s),
                                _ => {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        if ok && let Some(Some(id_s)) = merged {
                            val_ident.insert(r, id_s);
                        } else {
                            val_ident.remove(&r);
                        }
                    }
                }
                Op::StoreModuleVar { index, value } if links.has_multi_record_esm() => {
                    if is_nullish_val(module, *value) {
                        continue;
                    }
                    let sr = ModuleSlotRef {
                        class_id,
                        slot: *index,
                    };
                    match (val_ident.get(value), mod_ident.get_mut(&sr)) {
                        (Some(id_s), None) => {
                            mod_ident.insert(sr, Some(id_s.clone()));
                        }
                        (Some(id_s), Some(Some(prev))) if prev == id_s => {}
                        (_, Some(cur)) => *cur = None,
                        (None, None) => {
                            mod_ident.insert(sr, None);
                        }
                    }
                }
                Op::LoadModuleVar { index, kind }
                    if links.has_multi_record_esm()
                        && !base_seeds.contains(&inst.result.unwrap_or(ValueId::new(0))) =>
                {
                    if let Some(r) = inst.result
                        && !base_seeds.contains(&r)
                    {
                        let slots: Vec<ModuleSlotRef> = if kind.is_local() {
                            vec![ModuleSlotRef {
                                class_id,
                                slot: *index,
                            }]
                        } else if let Some(t) = links.external_load(class_id, *index)
                            && !t.unresolved_external
                            && t.namespace_classes.is_empty()
                        {
                            t.slots.clone()
                        } else {
                            Vec::new()
                        };
                        let mut merged: Option<Option<String>> = None;
                        let mut ok = !slots.is_empty();
                        for sr in slots {
                            match mod_ident.get(&sr) {
                                Some(Some(id_s)) => merge_ident(&mut merged, id_s),
                                _ => {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        if ok && let Some(Some(id_s)) = merged {
                            val_ident.insert(r, id_s);
                        } else {
                            val_ident.remove(&r);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    val_ident
}

pub(super) fn resolve_ohos_lifecycle_base_with_carriers(
    module: &Module,
    links: &ModuleLinkTable,
    explicit_global_written_syms: &HashSet<Sym>,
    sdk_ident_carriers: &HashMap<ValueId, String>,
    in_func: FuncId,
    val: ValueId,
) -> bool {
    let pv = peel_movs_and_hole_checks(module, val);
    if sdk_ident_carriers
        .get(&val)
        .or_else(|| sdk_ident_carriers.get(&pv))
        .is_some_and(|s| is_ohos_lifecycle_sdk_base_name(s))
    {
        return true;
    }
    resolve_direct_ohos_sdk_ident(module, links, explicit_global_written_syms, in_func, val)
        .is_some()
}

#[expect(
    clippy::too_many_arguments,
    reason = "indexes OHOS SDK super.<method>(...) and AppStorage/LocalStorage operations from finalized class tables"
)]
pub(super) fn index_sdk_super_and_storage(
    module: &Module,
    links: &ModuleLinkTable,
    lex_env: &StaticLexEnvIndex,
    explicit_global_written_syms: &HashSet<Sym>,
    sdk_ident_carriers: &HashMap<ValueId, String>,
    class_sites_ordered: &[(InstId, FuncId, FuncId, Option<ValueId>)],
    view_class_sites: &HashSet<InstId>,
    sdk_lifecycle_class_sites: HashSet<InstId>,
    view_related_funcs: &HashSet<FuncId>,
    view_inst_func_owners: &HashMap<FuncId, Vec<InstId>>,
    class_super_site: &HashMap<InstId, InstId>,
    proto_to_cls: &HashMap<ValueId, InstId>,
    val_cls: &HashMap<ValueId, Vec<InstId>>,
    own_non_bridge_inst_members: &HashSet<(InstId, Sym)>,
    bridges_by_class_prop: &HashMap<(InstId, Sym), ReactiveAccessorBridge>,
    accessor_lookup: &AccessorLookup,
    observed_decorator_calls: &HashSet<InstId>,
    carrier_insts: &[(ClassId, InstId)],
    wrapper_calls: &mut BTreeMap<InstId, WrapperCallSite>,
    wrapper_method_calls: &mut BTreeMap<InstId, WrapperMethodSite>,
) -> IndexedSdkAndStorage {
    let mut out = IndexedSdkAndStorage {
        sdk_lifecycle_class_sites,
        ..IndexedSdkAndStorage::default()
    };

    let mut app_storage_explicitly_shadowed = false;
    let mut local_storage_explicitly_shadowed = false;
    for si in 0..module.sym.len() {
        let sym = Sym::new(si as u32);
        if let Some(s) = module.sym.resolve(sym) {
            if is_local_storage_method_name(s) {
                out.local_storage_method_syms.insert(sym);
            }
            if s == "AppStorage" && explicit_global_written_syms.contains(&sym) {
                app_storage_explicitly_shadowed = true;
            }
            if s == "LocalStorage" && explicit_global_written_syms.contains(&sym) {
                local_storage_explicitly_shadowed = true;
            }
        }
    }

    // 1. Detect prototypes with dynamic/open mutations so `super.<m>(...)` stays
    //    conservative if an intermediate user prototype was dynamically mutated.
    let mut open_proto_classes: HashSet<InstId> = HashSet::new();
    for fd in &module.functions {
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::StoreProp { object, name, .. }
                    | Op::StoreOwnPropName { object, name, .. }
                    | Op::DefineMethod { object, name, .. } => {
                        let pobj = peel_movs(module, *object);
                        if module.sym.resolve(*name) == Some("__proto__")
                            && let Some(&cs) =
                                proto_to_cls.get(object).or_else(|| proto_to_cls.get(&pobj))
                        {
                            open_proto_classes.insert(cs);
                        }
                        if matches!(module.sym.resolve(*name), Some("prototype" | "__proto__"))
                            && let Some(cs_list) =
                                val_cls.get(object).or_else(|| val_cls.get(&pobj))
                        {
                            for &cs in cs_list {
                                open_proto_classes.insert(cs);
                            }
                        }
                    }
                    Op::StorePropDyn { object, key, value }
                    | Op::StoreOwnPropDyn {
                        object, key, value, ..
                    } => {
                        let pobj = peel_movs(module, *object);
                        if let Some(&cs) =
                            proto_to_cls.get(object).or_else(|| proto_to_cls.get(&pobj))
                            && (const_string_sym(module, *key).is_none()
                                || !definitely_not_callable(module, *value))
                            && const_string_sym(module, *key).is_none()
                        {
                            open_proto_classes.insert(cs);
                        }
                    }
                    Op::CopyDataProps { dst: obj, .. } | Op::SetObjectWithProto { obj, .. } => {
                        let pobj = peel_movs(module, *obj);
                        if let Some(&cs) = proto_to_cls.get(obj).or_else(|| proto_to_cls.get(&pobj))
                        {
                            open_proto_classes.insert(cs);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    // 2. Index `super.<m>(...)` inside methods/constructors/arrows of classes whose
    //    static inheritance chain ends at an SDK base class (`ViewPU` / `UIAbility` / …)
    //    and defines no intermediate user `<m>`.
    let mut sdk_inst_func_owners: HashMap<FuncId, Vec<InstId>> = HashMap::new();
    let mut non_sdk_func_owners: HashSet<FuncId> = HashSet::new();
    let push_owner = |map: &mut HashMap<FuncId, Vec<InstId>>, f: FuncId, cs: InstId| {
        let list = map.entry(f).or_default();
        if !list.contains(&cs) && list.len() < 16 {
            list.push(cs);
        }
    };

    for &(cls_site, _enc_fid, ctor, _heritage) in class_sites_ordered {
        let is_sdk_sub = view_class_sites.contains(&cls_site)
            || out.sdk_lifecycle_class_sites.contains(&cls_site);
        if is_sdk_sub {
            push_owner(&mut sdk_inst_func_owners, ctor, cls_site);
        } else {
            non_sdk_func_owners.insert(ctor);
        }
        if let Some(Op::DefineClass(cls) | Op::DefineSendableClass(cls)) =
            module.inst(cls_site).map(|i| &i.op)
            && let Some(erek_ir::Const::ArrayLiteral(items)) = module.consts.get(cls.members)
        {
            let tail_count = items.last().and_then(|&tc| match module.consts.get(tc) {
                Some(erek_ir::Const::Int8(v)) if (*v as i8) >= 0 => Some(*v as usize),
                Some(erek_ir::Const::Int32(v)) if (*v as i32) >= 0 => Some(*v as usize),
                Some(erek_ir::Const::Number(bits)) => {
                    let v = f64::from_bits(*bits);
                    (v.is_finite() && v >= 0.0).then_some(v as usize)
                }
                _ => None,
            });
            let mut idx = 0usize;
            let mut pair_idx = 0usize;
            while idx + 1 < items.len() {
                if let (
                    Some(erek_ir::Const::String(_)),
                    Some(erek_ir::Const::MethodRef { func: mfid, .. }),
                ) = (
                    module.consts.get(items[idx]),
                    module.consts.get(items[idx + 1]),
                ) {
                    let is_static = cls.member_attrs.get(pair_idx).map_or_else(
                        || tail_count.is_some_and(|n| pair_idx >= n),
                        |a| a.is_static,
                    );
                    if !is_static && is_sdk_sub {
                        push_owner(&mut sdk_inst_func_owners, *mfid, cls_site);
                    } else {
                        non_sdk_func_owners.insert(*mfid);
                    }
                    pair_idx += 1;
                    idx += 2;
                } else {
                    idx += 1;
                }
            }
        }
    }
    for fd in &module.functions {
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                if let Op::DefineMethod {
                    object, func: mval, ..
                }
                | Op::StoreProp {
                    object,
                    value: mval,
                    ..
                }
                | Op::StoreOwnPropName {
                    object,
                    value: mval,
                    ..
                } = &inst.op
                    && let Some(mfid) = peel_callable_func(module, *mval)
                {
                    let pobj = peel_movs(module, *object);
                    if let Some(&cls_site) =
                        proto_to_cls.get(object).or_else(|| proto_to_cls.get(&pobj))
                    {
                        if view_class_sites.contains(&cls_site)
                            || out.sdk_lifecycle_class_sites.contains(&cls_site)
                        {
                            push_owner(&mut sdk_inst_func_owners, mfid, cls_site);
                        } else {
                            non_sdk_func_owners.insert(mfid);
                        }
                    } else {
                        non_sdk_func_owners.insert(mfid);
                    }
                }
            }
        }
    }

    // Propagate lexical `super` ownership into nested arrow functions.
    let mut arrow_work: Vec<FuncId> = sdk_inst_func_owners.keys().copied().collect();
    let mut arrow_visited: HashSet<FuncId> = arrow_work.iter().copied().collect();
    while let Some(pfid) = arrow_work.pop() {
        if non_sdk_func_owners.contains(&pfid) {
            continue;
        }
        let Some(owners) = sdk_inst_func_owners.get(&pfid).cloned() else {
            continue;
        };
        let Some(pfd) = module.func(pfid) else {
            continue;
        };
        for &b in &pfd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                let child_opt = match &inst.op {
                    Op::DefineFunc { body, .. } => Some(*body),
                    Op::AllocClosure { func } => peel_callable_func(module, *func),
                    _ => None,
                };
                if let Some(cfid) = child_opt
                    && matches!(
                        module.func(cfid).map(|f| f.kind),
                        Some(FunctionKind::Arrow | FunctionKind::AsyncArrow)
                    )
                {
                    for &cs in &owners {
                        push_owner(&mut sdk_inst_func_owners, cfid, cs);
                    }
                    if arrow_visited.insert(cfid) {
                        arrow_work.push(cfid);
                    }
                }
            }
        }
    }

    let chain_is_clean_and_omits_prop = |start_cls: InstId, prop: Sym| -> bool {
        if open_proto_classes.contains(&start_cls) {
            return false;
        }
        let mut cur_opt = class_super_site.get(&start_cls).copied();
        let mut visited = HashSet::from([start_cls]);
        while let Some(sup) = cur_opt {
            if visited.len() >= 64 || !visited.insert(sup) || open_proto_classes.contains(&sup) {
                return false;
            }
            if view_hierarchy_defines_member_in(
                sup,
                prop,
                class_super_site,
                own_non_bridge_inst_members,
                bridges_by_class_prop,
                accessor_lookup,
            ) {
                return false;
            }
            cur_opt = class_super_site.get(&sup).copied();
        }
        true
    };

    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.blocks.is_empty() {
            continue;
        }
        let fid = FuncId::new(fi as u32);
        if non_sdk_func_owners.contains(&fid) {
            continue;
        }
        let Some(owners) = sdk_inst_func_owners.get(&fid) else {
            continue;
        };
        if owners.is_empty() {
            continue;
        }

        // Collect all `LoadSuper { key: SuperKey::Name(m), this_value }` in `fid`.
        let mut super_loads: HashMap<InstId, (ValueId, Sym, ValueId)> = HashMap::new();
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                if let Some(inst) = module.inst(iid)
                    && let Some(res) = inst.result
                    && let Op::LoadSuper {
                        key: SuperKey::Name(msym),
                        this_value,
                    } = &inst.op
                    && !is_object_proto_meta_sym(module, *msym)
                    && owners
                        .iter()
                        .all(|&cs| chain_is_clean_and_omits_prop(cs, *msym))
                {
                    super_loads.insert(iid, (res, *msym, *this_value));
                }
            }
        }
        if super_loads.is_empty() {
            continue;
        }

        // Track `Mov` aliases of `super_loads` and verify every non-`Mov` use is
        // exclusively `callee` of a `Direct | Dynamic` call with matching `this`.
        let mut val_to_load: HashMap<ValueId, InstId> = HashMap::new();
        for (&liid, &(lres, _, _)) in &super_loads {
            val_to_load.insert(lres, liid);
        }
        for _pass in 0..2 {
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    if let Some(inst) = module.inst(iid)
                        && let Some(r) = inst.result
                        && let Op::Mov { src } = &inst.op
                        && let Some(&liid) = val_to_load.get(src)
                    {
                        val_to_load.insert(r, liid);
                    }
                }
            }
        }

        let mut used_vals_in_fn: HashSet<ValueId> = HashSet::new();
        let mut disqualified_loads: HashSet<InstId> = HashSet::new();
        let mut matched_calls: Vec<(InstId, InstId, Option<ValueId>)> = Vec::new();
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                inst.op.for_each_operand(|ov| {
                    used_vals_in_fn.insert(ov);
                });
                match &inst.op {
                    Op::Mov { .. } => {}
                    Op::Call {
                        callee,
                        this,
                        args,
                        kind: CallKind::Direct | CallKind::Dynamic,
                    } if val_to_load.contains_key(callee) => {
                        let liid = val_to_load[callee];
                        let &(_, _, sup_this) = &super_loads[&liid];
                        let this_ok = this.is_none_or(|t| {
                            !val_to_load.contains_key(&t)
                                && peel_movs(module, t) == peel_movs(module, sup_this)
                        });
                        let args_ok = args.iter().all(|a| !val_to_load.contains_key(a));
                        if this_ok && args_ok {
                            matched_calls.push((liid, iid, inst.result));
                        } else {
                            disqualified_loads.insert(liid);
                        }
                    }
                    _ => {
                        inst.op.for_each_operand(|ov| {
                            if let Some(&liid) = val_to_load.get(&ov) {
                                disqualified_loads.insert(liid);
                            }
                        });
                    }
                }
            }
        }

        for &liid in super_loads.keys() {
            if !disqualified_loads.contains(&liid) {
                out.sdk_super_method_loads.insert(liid);
            }
        }
        for (liid, call_iid, res_opt) in matched_calls {
            if !disqualified_loads.contains(&liid) {
                let result_used = res_opt.is_some_and(|rv| used_vals_in_fn.contains(&rv));
                out.sdk_super_method_calls.insert(call_iid, result_used);
            }
        }
    }

    // 3. Guard against `AppStorage` / `LocalStorage` monkey-patching or escape.
    let resolve_storage_global = |in_func: FuncId, v: ValueId| -> Option<&'static str> {
        let pv = peel_movs_and_hole_checks(module, v);
        if let Some(s) = sdk_ident_carriers
            .get(&v)
            .or_else(|| sdk_ident_carriers.get(&pv))
        {
            return match s.as_str() {
                "AppStorage" if !app_storage_explicitly_shadowed => Some("AppStorage"),
                "LocalStorage" if !local_storage_explicitly_shadowed => Some("LocalStorage"),
                _ => None,
            };
        }
        match resolve_clean_sdk_ident(
            module,
            links,
            explicit_global_written_syms,
            explicit_global_written_syms,
            in_func,
            v,
        )
        .as_deref()
        {
            Some("AppStorage") if !app_storage_explicitly_shadowed => Some("AppStorage"),
            Some("LocalStorage") if !local_storage_explicitly_shadowed => Some("LocalStorage"),
            _ => None,
        }
    };

    let mut app_storage_shadowed = app_storage_explicitly_shadowed;
    let mut local_storage_shadowed = local_storage_explicitly_shadowed;
    let mut local_storage_proto_vals: HashSet<ValueId> = HashSet::new();

    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.blocks.is_empty() {
            continue;
        }
        let fid = FuncId::new(fi as u32);
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                if let Some(r) = inst.result {
                    match &inst.op {
                        Op::LoadProp { object, name }
                            if module.sym.resolve(*name) == Some("prototype")
                                && resolve_storage_global(fid, *object) == Some("LocalStorage") =>
                        {
                            local_storage_proto_vals.insert(r);
                        }
                        Op::Mov { src } if local_storage_proto_vals.contains(src) => {
                            local_storage_proto_vals.insert(r);
                        }
                        _ => {}
                    }
                }
                let mut check_escape = |ov: ValueId| {
                    let which = if local_storage_proto_vals.contains(&ov) {
                        Some("LocalStorageProto")
                    } else {
                        resolve_storage_global(fid, ov)
                    };
                    let Some(tag) = which else { return };
                    let safe = match &inst.op {
                        Op::Mov { .. }
                        | Op::Phi { .. }
                        | Op::ThrowUndefinedIfHole { .. }
                        | Op::ThrowUndefinedIfHoleWithName { .. }
                        | Op::Compare { .. }
                        | Op::UnaryOp { .. }
                        | Op::CondBranch { .. }
                        | Op::Branch { .. }
                        | Op::Switch(_)
                        | Op::PutLexVar { .. }
                        | Op::StoreModuleVar { .. } => true,
                        Op::LoadProp { object, name }
                            if *object == ov && tag != "LocalStorageProto" =>
                        {
                            module.sym.resolve(*name) != Some("__proto__")
                        }
                        Op::Call {
                            callee,
                            this,
                            args,
                            kind: CallKind::New,
                        } if tag == "LocalStorage" => {
                            *callee == ov && this.is_none_or(|t| t != ov) && !args.contains(&ov)
                        }
                        Op::Call {
                            callee,
                            this,
                            args,
                            kind: CallKind::Direct | CallKind::Dynamic,
                        } if tag != "LocalStorageProto" => {
                            *callee != ov && !args.contains(&ov) && this.is_none_or(|t| t == ov)
                        }
                        _ => false,
                    };
                    if !safe {
                        if tag == "AppStorage" {
                            app_storage_shadowed = true;
                        } else {
                            local_storage_shadowed = true;
                        }
                    }
                };
                inst.op.for_each_operand(&mut check_escape);
            }
        }
    }

    // 4. Track `this` carriers across both `ViewPU` (`view_class_sites`) and OHOS
    //    lifecycle SDK classes (`sdk_lifecycle_class_sites`: `UIAbility`, `*ExtensionAbility`, …)
    //    so `this.storage = undefined` + `this.storage = new LocalStorage()` is cleanly recognized.
    let mut class_sub_sites: HashMap<InstId, Vec<InstId>> = HashMap::new();
    for (&sub, &sup) in class_super_site {
        let list = class_sub_sites.entry(sup).or_default();
        if !list.contains(&sub) {
            list.push(sub);
        }
    }
    let view_this_vals = if !view_class_sites.is_empty() && !view_related_funcs.is_empty() {
        compute_view_this_vals(module, lex_env, view_related_funcs, view_inst_func_owners)
    } else {
        HashMap::new()
    };

    let mut clean_sdk_inst_owners: HashMap<FuncId, Vec<InstId>> = HashMap::new();
    for (&f, owners) in &sdk_inst_func_owners {
        if !non_sdk_func_owners.contains(&f) {
            clean_sdk_inst_owners.insert(f, owners.clone());
        }
    }
    let mut sdk_related_funcs: HashSet<FuncId> = clean_sdk_inst_owners.keys().copied().collect();
    let mut sdk_fn_work: Vec<FuncId> = sdk_related_funcs.iter().copied().collect();
    while let Some(sf) = sdk_fn_work.pop() {
        let Some(sfd) = module.func(sf) else { continue };
        for &b in &sfd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                let inner_fid = match &inst.op {
                    Op::DefineFunc { body, .. } => Some(*body),
                    Op::AllocClosure { func }
                    | Op::CreateGenerator { func }
                    | Op::CreateAsyncGenerator { func } => peel_callable_func(module, *func),
                    _ => None,
                };
                if let Some(cfid) = inner_fid
                    && sdk_related_funcs.insert(cfid)
                {
                    sdk_fn_work.push(cfid);
                }
            }
        }
    }
    let sdk_this_vals = if !clean_sdk_inst_owners.is_empty() {
        compute_view_this_vals(module, lex_env, &sdk_related_funcs, &clean_sdk_inst_owners)
    } else {
        HashMap::new()
    };

    // Track `New(SdkClass)` instance values and identify SDK classes whose instances
    // escape to arbitrary external mutators.
    let mut sdk_inst_vals = sdk_this_vals.clone();
    let mut escaped_sdk_inst_classes: HashSet<InstId> = open_proto_classes.clone();
    for fd in &module.functions {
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
                    && let Some(r) = inst.result
                {
                    let pcal = peel_movs(module, *callee);
                    if let Some(cs_list) = val_cls.get(callee).or_else(|| val_cls.get(&pcal)) {
                        let sdk_cs: Vec<InstId> = cs_list
                            .iter()
                            .copied()
                            .filter(|cs| {
                                view_class_sites.contains(cs)
                                    || out.sdk_lifecycle_class_sites.contains(cs)
                            })
                            .collect();
                        if !sdk_cs.is_empty() {
                            sdk_inst_vals.insert(r, sdk_cs);
                        }
                    }
                }
            }
        }
    }
    for _pass in 0..2 {
        for fd in &module.functions {
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    if let Some(inst) = module.inst(iid)
                        && let Some(r) = inst.result
                        && let Op::Mov { src } = &inst.op
                        && !sdk_inst_vals.contains_key(&r)
                        && let Some(cs_list) = sdk_inst_vals.get(src).cloned()
                    {
                        sdk_inst_vals.insert(r, cs_list);
                    }
                }
            }
        }
    }

    for fd in &module.functions {
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                inst.op.for_each_operand(|ov| {
                    if let Some(cs_list) = sdk_inst_vals.get(&ov) {
                        let safe = match &inst.op {
                            Op::Mov { .. }
                            | Op::Phi { .. }
                            | Op::ThrowUndefinedIfHole { .. }
                            | Op::ThrowUndefinedIfHoleWithName { .. }
                            | Op::ThrowIfNotObject { .. }
                            | Op::Compare { .. }
                            | Op::UnaryOp { .. }
                            | Op::BinaryOp { .. }
                            | Op::TestProp { .. }
                            | Op::CondBranch { .. }
                            | Op::Branch { .. }
                            | Op::Switch(_)
                            | Op::PutLexVar { .. } => true,
                            Op::Return { value: Some(rv) } if *rv == ov => {
                                fd.kind == FunctionKind::Constructor
                            }
                            Op::LoadProp { object, name } if *object == ov => {
                                module.sym.resolve(*name) != Some("__proto__")
                            }
                            Op::LoadSuper { this_value, .. } => *this_value == ov,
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
                            } if *object == ov && *value != ov => {
                                module.sym.resolve(*name) != Some("__proto__")
                            }
                            Op::DefineMethod {
                                object,
                                name,
                                func: mval,
                                ..
                            } if *object == ov && *mval != ov => {
                                module.sym.resolve(*name) != Some("__proto__")
                            }
                            Op::Call {
                                callee,
                                this,
                                args,
                                kind,
                            } => {
                                if matches!(
                                    kind,
                                    CallKind::Super
                                        | CallKind::SuperSpread
                                        | CallKind::SuperForwardAllArgs
                                ) {
                                    *callee != ov
                                        && (*kind == CallKind::SuperForwardAllArgs
                                            || !args.contains(&ov))
                                } else {
                                    *callee != ov && *this == Some(ov) && !args.contains(&ov)
                                }
                            }
                            _ => false,
                        };
                        if !safe {
                            for &cs in cs_list {
                                escaped_sdk_inst_classes.insert(cs);
                            }
                        }
                    }
                });
            }
        }
    }

    let family_all_sites = |start_site: InstId| -> Vec<InstId> {
        let mut sites = Vec::new();
        let mut cur = start_site;
        let mut up_vis = HashSet::new();
        while up_vis.len() < 64 && up_vis.insert(cur) {
            sites.push(cur);
            match class_super_site.get(&cur) {
                Some(&sup) => cur = sup,
                None => break,
            }
        }
        let mut stack = sites.clone();
        let mut dn_vis: HashSet<InstId> = sites.iter().copied().collect();
        while let Some(c) = stack.pop() {
            if let Some(subs) = class_sub_sites.get(&c) {
                for &sub in subs {
                    if dn_vis.len() < 128 && dn_vis.insert(sub) {
                        sites.push(sub);
                        stack.push(sub);
                    }
                }
            }
        }
        sites
    };

    // 5. Seed confirmed `LocalStorage` instance values (`LocalStorage.GetShared()`,
    //    `new LocalStorage(...)`, unshadowed `ViewPU` `this.__localStorage_` / `this.storage`)
    //    and propagate across clean SSA, lexical, module, and SDK class instance fields
    //    (skipping `is_nullish_val` initializers such as `this.storage = undefined`).
    let mut non_nullish_written_sdk_props: HashSet<(InstId, Sym)> = HashSet::new();
    for fd in &module.functions {
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                if let Op::StoreProp {
                    object,
                    name,
                    value,
                }
                | Op::StoreOwnPropName {
                    object,
                    name,
                    value,
                    ..
                } = &inst.op
                    && !is_nullish_val(module, *value)
                {
                    let pobj = peel_movs(module, *object);
                    if let Some(owners) = sdk_inst_vals
                        .get(object)
                        .or_else(|| sdk_inst_vals.get(&pobj))
                    {
                        for &cs in owners {
                            non_nullish_written_sdk_props.insert((cs, *name));
                        }
                    }
                } else if let Op::DefineMethod { object, name, .. } = &inst.op {
                    let pobj = peel_movs(module, *object);
                    if let Some(owners) = sdk_inst_vals
                        .get(object)
                        .or_else(|| sdk_inst_vals.get(&pobj))
                    {
                        for &cs in owners {
                            non_nullish_written_sdk_props.insert((cs, *name));
                        }
                    }
                }
            }
        }
    }

    let mut confirmed_ls_vals: HashSet<ValueId> = HashSet::new();
    let mut ls_base_seeds: HashSet<ValueId> = HashSet::new();
    let mut cand_sdk_prop_loads: Vec<(InstId, ValueId, Sym, Vec<InstId>)> = Vec::new();
    let mut sdk_prop_stores: Vec<(Vec<InstId>, Sym, ValueId, bool)> = Vec::new();
    let mut unmapped_lex_puts: HashSet<(ClassId, u8, u16)> = HashSet::new();

    let record_writer =
        |out: &mut IndexedSdkAndStorage, ch: StorageChannel, f: FuncId, key: Option<Sym>| {
            let ci = ch.idx();
            out.storage_write_site_count[ci] += 1;
            if key.is_none() {
                out.dyn_storage_write_site_count[ci] += 1;
            }
            if !out.all_storage_writer_funcs[ci].contains(&f) {
                out.all_storage_writer_funcs[ci].push(f);
            }
            match key {
                Some(ksym) => {
                    let list = out.storage_writer_funcs_by_key[ci].entry(ksym).or_default();
                    if !list.contains(&f) {
                        list.push(f);
                    }
                }
                None => {
                    if !out.dyn_storage_writer_funcs[ci].contains(&f) {
                        out.dyn_storage_writer_funcs[ci].push(f);
                    }
                }
            }
        };

    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.blocks.is_empty() {
            continue;
        }
        let fid = FuncId::new(fi as u32);
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::PutLexVar { slot, kind, .. } => {
                        if *kind == LexEnvKind::Patch || lex_env.env_ids_at(iid).is_empty() {
                            let ktag = match kind {
                                LexEnvKind::Plain => 0,
                                LexEnvKind::Sendable => 1,
                                LexEnvKind::Patch => 2,
                            };
                            unmapped_lex_puts.insert((fd.class_id, ktag, *slot));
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
                    } if !is_nullish_val(module, *value) => {
                        let pobj = peel_movs(module, *object);
                        if let Some(owners) = sdk_inst_vals
                            .get(object)
                            .or_else(|| sdk_inst_vals.get(&pobj))
                        {
                            sdk_prop_stores.push((owners.clone(), *name, *value, false));
                        }
                    }
                    Op::DefineMethod {
                        object,
                        name,
                        func: mval,
                        ..
                    } => {
                        let pobj = peel_movs(module, *object);
                        if let Some(owners) = sdk_inst_vals
                            .get(object)
                            .or_else(|| sdk_inst_vals.get(&pobj))
                        {
                            sdk_prop_stores.push((owners.clone(), *name, *mval, true));
                        }
                    }
                    Op::LoadProp { object, name } if !local_storage_shadowed => {
                        let recv = peel_movs(module, *object);
                        let is_builtin_view_ls = matches!(
                            module.sym.resolve(*name),
                            Some("__localStorage_" | "storage")
                        ) && view_this_vals
                            .get(object)
                            .or_else(|| view_this_vals.get(&recv))
                            .is_some_and(|owners| {
                                !owners.is_empty()
                                    && owners.iter().all(|&cs| {
                                        let fam = family_all_sites(cs);
                                        !view_family_defines_member_in(
                                            cs,
                                            *name,
                                            class_super_site,
                                            &class_sub_sites,
                                            own_non_bridge_inst_members,
                                            bridges_by_class_prop,
                                            accessor_lookup,
                                        ) && fam.iter().all(|&fcs| {
                                            !escaped_sdk_inst_classes.contains(&fcs)
                                                && !non_nullish_written_sdk_props
                                                    .contains(&(fcs, *name))
                                        })
                                    })
                            });
                        if is_builtin_view_ls {
                            out.view_local_storage_loads.insert(iid);
                            if let Some(r) = inst.result {
                                ls_base_seeds.insert(r);
                                confirmed_ls_vals.insert(r);
                            }
                        } else if let Some(r) = inst.result
                            && let Some(owners) = sdk_this_vals
                                .get(object)
                                .or_else(|| sdk_this_vals.get(&recv))
                            && !owners.is_empty()
                        {
                            cand_sdk_prop_loads.push((iid, r, *name, owners.clone()));
                        }
                    }
                    Op::Call {
                        callee,
                        args,
                        kind: CallKind::New,
                        ..
                    } if !local_storage_shadowed
                        && resolve_storage_global(fid, *callee) == Some("LocalStorage") =>
                    {
                        out.storage_api_calls.insert(
                            iid,
                            StorageApiCall::NewLocalStorage {
                                init_obj: args.first().copied(),
                            },
                        );
                        if args.first().is_some_and(|&v| {
                            !is_nullish_val(module, v)
                                && !is_definitely_pure_primitive_val(module, v)
                        }) {
                            record_writer(&mut out, StorageChannel::Local, fid, None);
                        }
                        if let Some(r) = inst.result {
                            ls_base_seeds.insert(r);
                            confirmed_ls_vals.insert(r);
                        }
                    }
                    Op::Call {
                        callee,
                        this,
                        kind: CallKind::Direct | CallKind::Dynamic,
                        ..
                    } if !local_storage_shadowed => {
                        let pcal = peel_movs(module, *callee);
                        if let Some(ValueDef::Inst(liid)) = module.value(pcal).map(|v| v.def)
                            && let Some(Op::LoadProp { object, name }) =
                                module.inst(liid).map(|i| &i.op)
                            && matches!(module.sym.resolve(*name), Some("GetShared" | "getShared"))
                            && this
                                .is_none_or(|t| peel_movs(module, t) == peel_movs(module, *object))
                            && resolve_storage_global(fid, *object) == Some("LocalStorage")
                        {
                            out.storage_api_calls.insert(iid, StorageApiCall::GetShared);
                            if let Some(r) = inst.result {
                                ls_base_seeds.insert(r);
                                confirmed_ls_vals.insert(r);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    if !confirmed_ls_vals.is_empty() {
        let mut ls_lex: HashMap<(u32, u16), (bool, bool)> = HashMap::new();
        let mut ls_mod: HashMap<ModuleSlotRef, (bool, bool)> = HashMap::new();
        let mut ls_sdk_prop: HashMap<(InstId, Sym), (bool, bool)> = HashMap::new();

        for _pass in 0..4 {
            ls_lex.clear();
            ls_mod.clear();
            ls_sdk_prop.clear();

            for &(ref owners, prop, val, force_bad) in &sdk_prop_stores {
                let is_ls = !force_bad
                    && (confirmed_ls_vals.contains(&val)
                        || confirmed_ls_vals.contains(&peel_movs(module, val)));
                for &cs in owners {
                    let entry = ls_sdk_prop.entry((cs, prop)).or_insert((false, false));
                    if is_ls {
                        entry.0 = true;
                    } else {
                        entry.1 = true;
                    }
                }
            }

            for &(class_id, iid) in carrier_insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::PutLexVar {
                        slot, value, kind, ..
                    } if *kind != LexEnvKind::Patch => {
                        if is_nullish_val(module, *value) {
                            continue;
                        }
                        let is_ls = confirmed_ls_vals.contains(value)
                            || confirmed_ls_vals.contains(&peel_movs(module, *value));
                        for &eid in lex_env.env_ids_at(iid) {
                            let entry = ls_lex.entry((eid, *slot)).or_insert((false, false));
                            if is_ls {
                                entry.0 = true;
                            } else {
                                entry.1 = true;
                            }
                        }
                    }
                    Op::StoreModuleVar { index, value } if links.has_multi_record_esm() => {
                        if is_nullish_val(module, *value) {
                            continue;
                        }
                        let is_ls = confirmed_ls_vals.contains(value)
                            || confirmed_ls_vals.contains(&peel_movs(module, *value));
                        let sr = ModuleSlotRef {
                            class_id,
                            slot: *index,
                        };
                        let entry = ls_mod.entry(sr).or_insert((false, false));
                        if is_ls {
                            entry.0 = true;
                        } else {
                            entry.1 = true;
                        }
                    }
                    _ => {}
                }
            }

            for &(_load_iid, r, prop, ref owners) in &cand_sdk_prop_loads {
                if ls_base_seeds.contains(&r) {
                    continue;
                }
                let ok = owners.iter().all(|&cs| {
                    if view_family_defines_member_in(
                        cs,
                        prop,
                        class_super_site,
                        &class_sub_sites,
                        own_non_bridge_inst_members,
                        bridges_by_class_prop,
                        accessor_lookup,
                    ) {
                        return false;
                    }
                    let fam = family_all_sites(cs);
                    let mut fam_has_ls = false;
                    for fcs in fam {
                        if escaped_sdk_inst_classes.contains(&fcs) {
                            return false;
                        }
                        if let Some(&(h_ls, h_bad)) = ls_sdk_prop.get(&(fcs, prop)) {
                            if h_bad {
                                return false;
                            }
                            fam_has_ls |= h_ls;
                        }
                    }
                    fam_has_ls
                });
                if ok {
                    confirmed_ls_vals.insert(r);
                } else {
                    confirmed_ls_vals.remove(&r);
                }
            }

            for &(class_id, iid) in carrier_insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::Mov { src }
                    | Op::ThrowUndefinedIfHole { value: src, .. }
                    | Op::ThrowUndefinedIfHoleWithName { value: src, .. } => {
                        if let Some(r) = inst.result
                            && !ls_base_seeds.contains(&r)
                        {
                            if confirmed_ls_vals.contains(src) {
                                confirmed_ls_vals.insert(r);
                            } else {
                                confirmed_ls_vals.remove(&r);
                            }
                        }
                    }
                    Op::Phi { entries } => {
                        if let Some(r) = inst.result
                            && !ls_base_seeds.contains(&r)
                        {
                            let has_ls = entries
                                .iter()
                                .any(|(_, inc)| confirmed_ls_vals.contains(inc));
                            let all_ok = !entries.is_empty()
                                && entries.iter().all(|(_, inc)| {
                                    is_nullish_val(module, *inc) || confirmed_ls_vals.contains(inc)
                                });
                            if has_ls && all_ok {
                                confirmed_ls_vals.insert(r);
                            } else {
                                confirmed_ls_vals.remove(&r);
                            }
                        }
                    }
                    Op::GetLexVar { slot, kind, .. } if *kind != LexEnvKind::Patch => {
                        if let Some(r) = inst.result
                            && !ls_base_seeds.contains(&r)
                        {
                            let ktag = match kind {
                                LexEnvKind::Plain => 0,
                                LexEnvKind::Sendable => 1,
                                LexEnvKind::Patch => 2,
                            };
                            let eids = lex_env.env_ids_at(iid);
                            let ok = !unmapped_lex_puts.contains(&(class_id, ktag, *slot))
                                && !eids.is_empty()
                                && eids.iter().all(|&eid| {
                                    ls_lex
                                        .get(&(eid, *slot))
                                        .is_some_and(|&(h_ls, h_bad)| h_ls && !h_bad)
                                });
                            if ok {
                                confirmed_ls_vals.insert(r);
                            } else {
                                confirmed_ls_vals.remove(&r);
                            }
                        }
                    }
                    Op::LoadModuleVar { index, kind } if links.has_multi_record_esm() => {
                        if let Some(r) = inst.result
                            && !ls_base_seeds.contains(&r)
                        {
                            let slots: Vec<ModuleSlotRef> = if kind.is_local() {
                                vec![ModuleSlotRef {
                                    class_id,
                                    slot: *index,
                                }]
                            } else if let Some(t) = links.external_load(class_id, *index)
                                && !t.unresolved_external
                                && t.namespace_classes.is_empty()
                            {
                                t.slots.clone()
                            } else {
                                Vec::new()
                            };
                            let ok = !slots.is_empty()
                                && slots.iter().all(|sr| {
                                    ls_mod.get(sr).is_some_and(|&(h_ls, h_bad)| h_ls && !h_bad)
                                });
                            if ok {
                                confirmed_ls_vals.insert(r);
                            } else {
                                confirmed_ls_vals.remove(&r);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    // 6. Classify `AppStorage.<m>(...)`, confirmed `LocalStorage.<m>(...)`,
    //    `ViewPU` `this.createStorage*` / `this.createLocalStorage*`, and dynamic
    //    `LocalStorage` candidate calls.
    let const_analysis = build_const_string_carriers(
        module,
        links,
        lex_env,
        class_super_site,
        accessor_lookup,
        observed_decorator_calls,
    );
    let resolve_storage_key =
        |k: ValueId| -> Option<Sym> { const_analysis.const_string_sym(module, k) };
    let has_any_local_storage_source = !out.view_local_storage_loads.is_empty()
        || out.storage_api_calls.values().any(|sac| {
            matches!(
                sac,
                StorageApiCall::NewLocalStorage { .. } | StorageApiCall::GetShared
            )
        });

    let mut storage_wrapper_calls: BTreeMap<InstId, WrapperCallSite> = BTreeMap::new();

    for (fi, fd) in module.functions.iter().enumerate() {
        if fd.blocks.is_empty() {
            continue;
        }
        let fid = FuncId::new(fi as u32);
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                if out.storage_api_calls.contains_key(&iid) {
                    continue;
                }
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

                // `ViewPU` `this.createStorageLink` / `createStorageProp` /
                // `createLocalStorageLink` / `createLocalStorageProp`
                if matches!(
                    mname,
                    "createStorageLink"
                        | "createStorageProp"
                        | "createLocalStorageLink"
                        | "createLocalStorageProp"
                ) {
                    let view_owners = view_this_vals
                        .get(object)
                        .or_else(|| view_this_vals.get(&recv));
                    if let Some(owners) = view_owners
                        && !owners.is_empty()
                    {
                        let overridden = owners.iter().any(|&cs| {
                            view_family_defines_member_in(
                                cs,
                                *name,
                                class_super_site,
                                &class_sub_sites,
                                own_non_bridge_inst_members,
                                bridges_by_class_prop,
                                accessor_lookup,
                            )
                        });
                        if overridden {
                            wrapper_calls.remove(&iid);
                        } else {
                            let ch = if mname.starts_with("createStorage") {
                                StorageChannel::App
                            } else {
                                StorageChannel::Local
                            };
                            let shadowed = match ch {
                                StorageChannel::App => app_storage_shadowed,
                                StorageChannel::Local => local_storage_shadowed,
                            };
                            let two_way = mname.ends_with("Link");
                            let key_val = args.first().copied();
                            let key = key_val.and_then(resolve_storage_key);
                            let init_arg = args.get(1).copied();
                            if !shadowed
                                && (two_way
                                    || init_arg.is_some_and(|iv| {
                                        !is_definitely_pure_primitive_val(module, iv)
                                    }))
                            {
                                record_writer(&mut out, ch, fid, key);
                            }
                            storage_wrapper_calls.insert(
                                iid,
                                WrapperCallSite {
                                    func: fid,
                                    kind: ArkUiWrapperKind::StorageBacked,
                                    init_arg,
                                    storage_channel: (!shadowed).then_some(ch),
                                    storage_key_val: key_val,
                                    storage_key: key,
                                    storage_two_way: two_way,
                                },
                            );
                            continue;
                        }
                    }
                }

                let is_app_storage = !app_storage_shadowed
                    && resolve_storage_global(fid, *object) == Some("AppStorage");
                let is_confirmed_ls = !local_storage_shadowed
                    && (confirmed_ls_vals.contains(object)
                        || confirmed_ls_vals.contains(&recv)
                        || resolve_storage_global(fid, *object) == Some("LocalStorage"));

                if is_app_storage || is_confirmed_ls {
                    let ch = if is_app_storage {
                        StorageChannel::App
                    } else {
                        StorageChannel::Local
                    };
                    match mname {
                        "setOrCreate" | "SetOrCreate" | "set" | "Set" if args.len() >= 2 => {
                            let key = resolve_storage_key(args[0]);
                            if !is_definitely_pure_primitive_val(module, args[1]) {
                                record_writer(&mut out, ch, fid, key);
                            }
                            out.storage_api_calls.insert(
                                iid,
                                StorageApiCall::Write {
                                    channel: ch,
                                    key,
                                    value: args[1],
                                },
                            );
                        }
                        "get" | "Get" if !args.is_empty() => {
                            let key = resolve_storage_key(args[0]);
                            out.storage_api_calls
                                .insert(iid, StorageApiCall::Read { channel: ch, key });
                        }
                        "prop" | "Prop" if !args.is_empty() => {
                            let key = resolve_storage_key(args[0]);
                            storage_wrapper_calls.insert(
                                iid,
                                WrapperCallSite {
                                    func: fid,
                                    kind: ArkUiWrapperKind::StorageBacked,
                                    init_arg: None,
                                    storage_channel: Some(ch),
                                    storage_key_val: Some(args[0]),
                                    storage_key: key,
                                    storage_two_way: false,
                                },
                            );
                        }
                        "link" | "Link" if !args.is_empty() => {
                            let key = resolve_storage_key(args[0]);
                            record_writer(&mut out, ch, fid, key);
                            storage_wrapper_calls.insert(
                                iid,
                                WrapperCallSite {
                                    func: fid,
                                    kind: ArkUiWrapperKind::StorageBacked,
                                    init_arg: None,
                                    storage_channel: Some(ch),
                                    storage_key_val: Some(args[0]),
                                    storage_key: key,
                                    storage_two_way: true,
                                },
                            );
                        }
                        "setAndProp" | "SetAndProp" if args.len() >= 2 => {
                            let key = resolve_storage_key(args[0]);
                            if !is_definitely_pure_primitive_val(module, args[1]) {
                                record_writer(&mut out, ch, fid, key);
                            }
                            storage_wrapper_calls.insert(
                                iid,
                                WrapperCallSite {
                                    func: fid,
                                    kind: ArkUiWrapperKind::StorageBacked,
                                    init_arg: Some(args[1]),
                                    storage_channel: Some(ch),
                                    storage_key_val: Some(args[0]),
                                    storage_key: key,
                                    storage_two_way: false,
                                },
                            );
                        }
                        "setAndLink" | "SetAndLink" if args.len() >= 2 => {
                            let key = resolve_storage_key(args[0]);
                            record_writer(&mut out, ch, fid, key);
                            storage_wrapper_calls.insert(
                                iid,
                                WrapperCallSite {
                                    func: fid,
                                    kind: ArkUiWrapperKind::StorageBacked,
                                    init_arg: Some(args[1]),
                                    storage_channel: Some(ch),
                                    storage_key_val: Some(args[0]),
                                    storage_key: key,
                                    storage_two_way: true,
                                },
                            );
                        }
                        "keys" | "Keys" => {
                            out.storage_api_calls.insert(iid, StorageApiCall::Keys);
                        }
                        "has" | "Has" | "delete" | "Delete" | "clear" | "Clear" | "size"
                        | "Size" | "aboutToBeDeleted" => {
                            out.storage_api_calls
                                .insert(iid, StorageApiCall::PrimitiveNoop);
                        }
                        _ => {}
                    }
                    continue;
                }

                // Dynamic `LocalStorage` candidate (`fn helper(s: LocalStorage) { s.get("k") }`),
                // gated on the module actually creating/loading at least one `LocalStorage`
                // instance and never polluting `storage_writer_funcs`.
                let recv_definitely_not_ls = matches!(
                    module.value(recv).and_then(|v| match v.def {
                        ValueDef::Inst(riid) => module.inst(riid).map(|i| &i.op),
                        _ => None,
                    }),
                    Some(
                        Op::AllocObject { .. }
                            | Op::AllocArray { .. }
                            | Op::DefineClass(_)
                            | Op::DefineSendableClass(_)
                            | Op::LoadGlobalObject
                    )
                );
                if has_any_local_storage_source
                    && !local_storage_shadowed
                    && !recv_definitely_not_ls
                    && is_local_storage_method_name(mname)
                {
                    let cand_op = match mname {
                        "setOrCreate" | "SetOrCreate" | "set" | "Set" if args.len() >= 2 => {
                            Some(CandLocalStorageOp::Write {
                                key: resolve_storage_key(args[0]),
                                value: args[1],
                            })
                        }
                        "get" | "Get" if !args.is_empty() => Some(CandLocalStorageOp::Read {
                            key: resolve_storage_key(args[0]),
                        }),
                        "prop" | "Prop" if !args.is_empty() => Some(CandLocalStorageOp::Wrapper {
                            key: resolve_storage_key(args[0]),
                            init_arg: None,
                            two_way: false,
                        }),
                        "link" | "Link" if !args.is_empty() => Some(CandLocalStorageOp::Wrapper {
                            key: resolve_storage_key(args[0]),
                            init_arg: None,
                            two_way: true,
                        }),
                        "setAndProp" | "SetAndProp" if args.len() >= 2 => {
                            Some(CandLocalStorageOp::Wrapper {
                                key: resolve_storage_key(args[0]),
                                init_arg: Some(args[1]),
                                two_way: false,
                            })
                        }
                        "setAndLink" | "SetAndLink" if args.len() >= 2 => {
                            Some(CandLocalStorageOp::Wrapper {
                                key: resolve_storage_key(args[0]),
                                init_arg: Some(args[1]),
                                two_way: true,
                            })
                        }
                        "keys" | "Keys" => Some(CandLocalStorageOp::Keys),
                        "has" | "Has" | "delete" | "Delete" | "clear" | "Clear" | "size"
                        | "Size" | "aboutToBeDeleted" => Some(CandLocalStorageOp::PrimitiveNoop),
                        _ => None,
                    };
                    if let Some(op) = cand_op {
                        out.cand_local_storage_calls.insert(
                            iid,
                            CandLocalStorageCall {
                                func: fid,
                                load_inst: load_iid,
                                recv,
                                method_sym: *name,
                                op,
                            },
                        );
                        out.cand_local_storage_loads.insert(load_iid, recv);
                    }
                }
            }
        }
    }

    // Upgrade any pre-existing `WrapperKind::StorageBacked` entries in `wrapper_calls`
    // (e.g. `this.createStorageProp(IMPORTED_KEY)` or `(new LocalStorage()).setAndLink(...)`)
    // that were not superseded by `storage_wrapper_calls`, then merge `storage_wrapper_calls`.
    for (&wiid, wc) in wrapper_calls.iter_mut() {
        if storage_wrapper_calls.contains_key(&wiid) || wc.kind != ArkUiWrapperKind::StorageBacked {
            continue;
        }
        let Some(ch) = wc.storage_channel else {
            continue;
        };
        let shadowed = match ch {
            StorageChannel::App => app_storage_shadowed,
            StorageChannel::Local => local_storage_shadowed,
        };
        if shadowed {
            wc.storage_channel = None;
            continue;
        }
        if wc.storage_key.is_none() {
            wc.storage_key = wc.storage_key_val.and_then(resolve_storage_key);
        }
        if wc.storage_two_way
            || wc
                .init_arg
                .is_some_and(|iv| !is_definitely_pure_primitive_val(module, iv))
        {
            record_writer(&mut out, ch, wc.func, wc.storage_key);
        }
    }
    for (wiid, wsite) in storage_wrapper_calls {
        wrapper_calls.insert(wiid, wsite);
        wrapper_method_calls.remove(&wiid);
    }

    // Compute per-channel static `has_any_dyn_storage_read` ONLY from confirmed
    // `storage_api_calls` and confirmed `wrapper_calls` (candidate `LocalStorage`
    // calls on dynamic receivers activate `dyn_storage_read_active` lazily in PTA).
    for sac in out.storage_api_calls.values() {
        if let StorageApiCall::Read { channel, key: None } = *sac {
            out.has_any_dyn_storage_read[channel.idx()] = true;
        }
    }
    for wc in wrapper_calls.values() {
        if let Some(ch) = wc.storage_channel
            && wc.storage_key.is_none()
        {
            out.has_any_dyn_storage_read[ch.idx()] = true;
        }
    }
    out.const_strings = const_analysis;

    out
}
