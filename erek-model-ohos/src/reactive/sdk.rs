//! OpenHarmony lifecycle SDK base classes (`UIAbility`, `*ExtensionAbility`,
//! `AbilityStage`) identifier carriers and `super.<method>(...)` indexing.

use std::collections::{BTreeMap, HashMap, HashSet};

use erek_analysis::callgraph::reactive::{
    CandChannelHandleCall, ChannelApiCall, ChannelDomain, ReactiveAccessorBridge,
    peel_callable_func,
};
use erek_analysis::dataflow::const_strings::{
    AccessorKey, AccessorPair, ConstStringAnalysis, is_nullish_val, peel_movs_and_hole_checks,
};
use erek_analysis::dataflow::{
    StaticLexEnvIndex, const_string_sym, definitely_not_callable, peel_movs,
};
use erek_analysis::module_link::{ModuleLinkTable, ModuleSlotRef};
use erek_ir::{
    CallKind, ClassId, FuncId, FunctionKind, InstId, LexEnvKind, Module, Op, SuperKey, Sym,
    ValueDef, ValueId,
};

use crate::ohmurl::OhmUrl;

use super::view_methods::{
    is_arkui_core_global_ident, is_global_obj_val, is_ohos_lifecycle_sdk_base_name,
    resolve_clean_sdk_ident, view_hierarchy_defines_member_in,
};

type AccessorLookup = HashMap<AccessorKey, AccessorPair>;

pub(super) struct SdkStorageCtx<'a> {
    pub(super) module: &'a Module,
    pub(super) links: &'a ModuleLinkTable,
    pub(super) lex_env: &'a StaticLexEnvIndex,
    pub(super) explicit_global_written_syms: &'a HashSet<Sym>,
    pub(super) sdk_ident_carriers: &'a HashMap<ValueId, String>,
    pub(super) class_sites_ordered: &'a [(InstId, FuncId, FuncId, Option<ValueId>)],
    pub(super) view_class_sites: &'a HashSet<InstId>,
    pub(super) view_related_funcs: &'a HashSet<FuncId>,
    pub(super) view_inst_func_owners: &'a HashMap<FuncId, Vec<InstId>>,
    pub(super) class_super_site: &'a HashMap<InstId, InstId>,
    pub(super) proto_to_cls: &'a HashMap<ValueId, InstId>,
    pub(super) val_cls: &'a HashMap<ValueId, Vec<InstId>>,
    pub(super) own_non_bridge_inst_members: &'a HashSet<(InstId, Sym)>,
    pub(super) bridges_by_class_prop: &'a HashMap<(InstId, Sym), ReactiveAccessorBridge>,
    pub(super) accessor_lookup: &'a AccessorLookup,
    pub(super) observed_decorator_calls: &'a HashSet<InstId>,
    pub(super) carrier_insts: &'a [(ClassId, InstId)],
}

/// calls, and `AppStorage` / `LocalStorage` operations.
#[derive(Default)]
pub(super) struct IndexedSdkAndStorage {
    pub(super) sdk_lifecycle_class_sites: HashSet<InstId>,
    pub(super) sdk_super_method_loads: HashSet<InstId>,
    pub(super) sdk_super_method_calls: HashMap<InstId, bool>,
    pub(super) storage_api_calls: BTreeMap<InstId, ChannelApiCall>,
    pub(super) cand_local_storage_calls: BTreeMap<InstId, CandChannelHandleCall>,
    pub(super) cand_local_storage_loads: HashMap<InstId, ValueId>,
    pub(super) local_storage_method_syms: HashSet<Sym>,
    pub(super) view_local_storage_loads: HashSet<InstId>,
    pub(super) all_storage_writer_funcs: [Vec<FuncId>; ChannelDomain::COUNT],
    pub(super) dyn_storage_writer_funcs: [Vec<FuncId>; ChannelDomain::COUNT],
    pub(super) storage_writer_funcs_by_key: [HashMap<Sym, Vec<FuncId>>; ChannelDomain::COUNT],
    pub(super) has_any_dyn_storage_read: [bool; ChannelDomain::COUNT],
    pub(super) storage_write_site_count: [usize; ChannelDomain::COUNT],
    pub(super) dyn_storage_write_site_count: [usize; ChannelDomain::COUNT],
    pub(super) const_strings: ConstStringAnalysis,
}

pub(super) fn is_local_storage_method_name(name: &str) -> bool {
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

pub(super) fn is_object_proto_meta_sym(module: &Module, sym: Sym) -> bool {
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

pub(super) struct SdkSuperResult {
    pub(super) out: IndexedSdkAndStorage,
    pub(super) app_storage_explicitly_shadowed: bool,
    pub(super) local_storage_explicitly_shadowed: bool,
    pub(super) open_proto_classes: HashSet<InstId>,
    pub(super) sdk_inst_func_owners: HashMap<FuncId, Vec<InstId>>,
    pub(super) non_sdk_func_owners: HashSet<FuncId>,
}

pub(super) fn record_writer(
    out: &mut IndexedSdkAndStorage,
    ch: ChannelDomain,
    f: FuncId,
    key: Option<Sym>,
) {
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
}

pub(super) fn init_and_index_sdk_super(
    ctx: &SdkStorageCtx<'_>,
    sdk_lifecycle_class_sites: HashSet<InstId>,
) -> SdkSuperResult {
    let module = ctx.module;
    let explicit_global_written_syms = ctx.explicit_global_written_syms;
    let class_sites_ordered = ctx.class_sites_ordered;
    let view_class_sites = ctx.view_class_sites;
    let class_super_site = ctx.class_super_site;
    let proto_to_cls = ctx.proto_to_cls;
    let val_cls = ctx.val_cls;
    let own_non_bridge_inst_members = ctx.own_non_bridge_inst_members;
    let bridges_by_class_prop = ctx.bridges_by_class_prop;
    let accessor_lookup = ctx.accessor_lookup;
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

    SdkSuperResult {
        out,
        app_storage_explicitly_shadowed,
        local_storage_explicitly_shadowed,
        open_proto_classes,
        sdk_inst_func_owners,
        non_sdk_func_owners,
    }
}
