//! OpenHarmony / ArkUI V1 & V2 (`ViewPU`, `View`, `ViewV2`, `BaseCustomDialog`)
//! reactive state, `@Provide` / `@Consume`, `@Observed` / `@ObservedV2`,
//! `AppStorage` (`DOMAIN_0`), `LocalStorage` (`DOMAIN_1`), `@Watch`, and
//! `LazyForEach` [`ReactiveModelIndex`] builder (`ADR-26` §3, `#109`).

mod accessors;
mod observed;
mod sdk;
mod storage;
mod storage_handles;
mod view_methods;
mod wrappers;

use std::collections::{BTreeSet, HashMap, HashSet};

use erek_analysis::callgraph::reactive::{
    ChannelCanaryPolicy, ChannelDomain, DataSourceMethodKind, ReactiveModelIndex,
};
use erek_analysis::dataflow::const_strings::{is_nullish_val, peel_movs_and_hole_checks};
use erek_analysis::dataflow::{StaticLexEnvIndex, const_string_sym, peel_movs};
use erek_analysis::module_link::{ModuleLinkTable, ModuleSlotRef};
use erek_ir::{CallKind, ClassId, FuncId, InstId, LexEnvKind, Module, Op, Sym, ValueId};

use self::accessors::{CollectedAccessors, collect_prototypes_and_accessors};
use self::observed::{FinalizedBridgesAndViews, finalize_bridges_and_escaped_views};
use self::sdk::{build_sdk_ident_carriers, resolve_ohos_lifecycle_base_with_carriers};
use self::view_methods::{
    is_global_obj_val, is_view_bookkeeping_method_name, resolve_clean_sdk_ident,
};
use self::wrappers::{ScannedWrappersAndUi, scan_wrappers_and_ui_calls};

/// OpenHarmony `AppStorage` (`DOMAIN_0`) and `LocalStorage` (`DOMAIN_1`) canary
/// thresholds for Rung-2 pointer analysis (`64` catch-all writes, `8` dynamic-key writes).
pub const OHOS_CHANNEL_CANARY_POLICY: ChannelCanaryPolicy = ChannelCanaryPolicy {
    max_exact_catchall_writes: 64,
    max_exact_wildcard_writes: 8,
};

fn is_ohos_host_lifecycle_base_prop_name(prop_name: &str) -> bool {
    matches!(
        prop_name,
        "context"
            | "launchWant"
            | "lastRequestWant"
            | "callee"
            | "onCreate"
            | "onDestroy"
            | "onDestroyAsync"
            | "onWindowStageCreate"
            | "onWindowStageWillDestroy"
            | "onWindowStageDestroy"
            | "onWindowStageRestore"
            | "onForeground"
            | "onBackground"
            | "onNewWant"
            | "onContinue"
            | "onSaveState"
            | "onSaveStateAsync"
            | "onShare"
            | "onPrepareToTerminate"
            | "onPrepareToTerminateAsync"
            | "onBackPressed"
            | "onSessionCreate"
            | "onSessionDestroy"
            | "onDump"
            | "onConfigurationUpdate"
            | "onConfigurationUpdated"
            | "onMemoryLevel"
            | "onAcceptWant"
            | "onAcceptWantAsync"
            | "onNewProcessRequest"
            | "onNewProcessRequestAsync"
            | "onConnect"
            | "onConnectAsync"
            | "onDisconnect"
            | "onDisconnectAsync"
            | "onRequest"
            | "onReconnect"
            | "onAddForm"
            | "onCastToNormalForm"
            | "onUpdateForm"
            | "onChangeFormVisibility"
            | "onFormEvent"
            | "onRemoveForm"
            | "onAcquireFormState"
            | "onShareForm"
            | "onAcquireFormData"
            | "onStopForm"
            | "onFormLocationChanged"
            | "onSizeChanged"
            | "onBackup"
            | "onBackupEx"
            | "onRestore"
            | "onRestoreEx"
            | "onProcess"
            | "onRelease"
            | "onWorkStart"
            | "onWorkStop"
            | "onStartContentEditing"
            | "onCollaborate"
    )
}

pub(super) const SDK_PROP_CREATE: u8 = 1 << 0;
pub(super) const SDK_PROP_ANIMATE_TO: u8 = 1 << 1;
pub(super) const SDK_PROP_ANIMATE_TO_IMM: u8 = 1 << 2;
pub(super) const SDK_PROP_GET: u8 = 1 << 3;

pub(super) fn sdk_member_prop_bit(name: &str) -> Option<u8> {
    match name {
        "create" => Some(SDK_PROP_CREATE),
        "animateTo" => Some(SDK_PROP_ANIMATE_TO),
        "animateToImmediately" => Some(SDK_PROP_ANIMATE_TO_IMM),
        "Get" => Some(SDK_PROP_GET),
        _ => None,
    }
}

/// Build the whole-module OpenHarmony / ArkUI [`ReactiveModelIndex`] using a freshly
/// constructed [`StaticLexEnvIndex`].
#[must_use]
pub fn build_ohos_reactive_index(module: &Module, links: &ModuleLinkTable) -> ReactiveModelIndex {
    let lex_env = StaticLexEnvIndex::build(module, links);
    build_ohos_reactive_index_with_lex_env(module, links, &lex_env)
}

/// Build the whole-module OpenHarmony / ArkUI [`ReactiveModelIndex`] reusing `lex_env`.
#[must_use]
pub fn build_ohos_reactive_index_with_lex_env(
    module: &Module,
    links: &ModuleLinkTable,
    lex_env: &StaticLexEnvIndex,
) -> ReactiveModelIndex {
    let mut global_written_syms: HashSet<Sym> = HashSet::new();
    let mut has_dyn_global_store = false;
    for fd in &module.functions {
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::StoreGlobal { name, .. }
                    | Op::StoreGlobalRecord { name, .. }
                    | Op::TryStoreGlobal { name, .. } => {
                        global_written_syms.insert(*name);
                    }
                    Op::StoreProp { object, name, .. }
                    | Op::StoreOwnPropName { object, name, .. }
                    | Op::DefineMethod { object, name, .. } => {
                        if is_global_obj_val(module, *object) {
                            global_written_syms.insert(*name);
                        }
                    }
                    Op::StorePropDyn { object, key, .. }
                    | Op::StoreOwnPropDyn { object, key, .. }
                    | Op::DefineGetterSetterByValue {
                        obj: object, key, ..
                    }
                    | Op::DeleteProp { object, key } => {
                        if is_global_obj_val(module, *object) {
                            if let Some(ksym) = const_string_sym(module, *key) {
                                global_written_syms.insert(ksym);
                            } else {
                                has_dyn_global_store = true;
                            }
                        }
                    }
                    Op::CopyDataProps { dst: object, .. }
                    | Op::SetObjectWithProto { obj: object, .. }
                        if is_global_obj_val(module, *object) =>
                    {
                        has_dyn_global_store = true;
                    }
                    _ => {}
                }
            }
        }
    }
    let explicit_global_written_syms = global_written_syms.clone();
    if has_dyn_global_store {
        for si in 0..module.sym.len() {
            global_written_syms.insert(Sym::new(si as u32));
        }
    }

    let mut on_finish_syms = Vec::new();
    let mut data_source_method_syms = Vec::new();
    let mut listener_method_syms = HashSet::new();
    let mut view_bookkeeping_syms = HashSet::new();
    let mut subscriber_manager_noop_syms = HashSet::new();
    for si in 0..module.sym.len() {
        let sym = Sym::new(si as u32);
        if let Some(s) = module.sym.resolve(sym) {
            if is_view_bookkeeping_method_name(s) {
                view_bookkeeping_syms.insert(sym);
            }
            if matches!(s, "delete" | "id__") {
                subscriber_manager_noop_syms.insert(sym);
            }
            match s {
                "onFinish" => on_finish_syms.push(sym),
                "getData" => {
                    data_source_method_syms.push((sym, DataSourceMethodKind::GetData));
                }
                "totalCount" => {
                    data_source_method_syms.push((sym, DataSourceMethodKind::TotalCount));
                }
                "registerDataChangeListener" => {
                    data_source_method_syms.push((sym, DataSourceMethodKind::RegisterListener));
                }
                "unregisterDataChangeListener" => {
                    data_source_method_syms.push((sym, DataSourceMethodKind::UnregisterListener));
                }
                "onDataReloaded" | "onDataAdded" | "onDataAdd" | "onDataMoved" | "onDataMove"
                | "onDataDeleted" | "onDataDelete" | "onDataChanged" | "onDataChange"
                | "onDatasetChange" => {
                    listener_method_syms.insert(sym);
                }
                _ => {}
            }
        }
    }

    // 1. Collect all `DefineClass` / `DefineSendableClass` sites and track
    //    `Cls` values across `Mov` / `Phi` / `PutLexVar` / `StoreModuleVar` / `Observed(Cls)`.
    let mut class_sites_ordered: Vec<(InstId, FuncId, FuncId, Option<ValueId>)> = Vec::new();
    let mut ctor_to_class_site: HashMap<FuncId, InstId> = HashMap::new();
    let mut val_cls: HashMap<ValueId, Vec<InstId>> = HashMap::new();
    let mut lex_cls: HashMap<(u32, u16), Vec<InstId>> = HashMap::new();
    let mut mod_cls: HashMap<ModuleSlotRef, Vec<InstId>> = HashMap::new();
    let mut observed_decorator_calls: HashSet<InstId> = HashSet::new();
    let mut carrier_insts: Vec<(ClassId, InstId)> = Vec::new();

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
                    Op::DefineClass(cls) | Op::DefineSendableClass(cls) => {
                        class_sites_ordered.push((iid, fid, cls.ctor, cls.heritage));
                        ctor_to_class_site.insert(cls.ctor, iid);
                        if let Some(r) = inst.result {
                            val_cls.entry(r).or_default().push(iid);
                        }
                    }
                    Op::Mov { .. }
                    | Op::ThrowUndefinedIfHole { .. }
                    | Op::ThrowUndefinedIfHoleWithName { .. }
                    | Op::Phi { .. }
                    | Op::LoadModuleVar { .. } => {
                        if inst.result.is_some() {
                            carrier_insts.push((fd.class_id, iid));
                        }
                    }
                    Op::PutLexVar { kind, .. } if *kind != LexEnvKind::Patch => {
                        carrier_insts.push((fd.class_id, iid));
                    }
                    Op::GetLexVar { kind, .. } if *kind != LexEnvKind::Patch => {
                        if inst.result.is_some() {
                            carrier_insts.push((fd.class_id, iid));
                        }
                    }
                    Op::StoreModuleVar { .. } => {
                        carrier_insts.push((fd.class_id, iid));
                    }
                    Op::Call {
                        callee,
                        this,
                        args,
                        kind: CallKind::Direct | CallKind::Dynamic,
                    } if args.len() == 1
                        && this.is_none_or(|t| is_nullish_val(module, t))
                        && resolve_clean_sdk_ident(
                            module,
                            links,
                            &global_written_syms,
                            &explicit_global_written_syms,
                            fid,
                            *callee,
                        )
                        .is_some_and(|s| matches!(s.as_str(), "Observed" | "ObservedV2")) =>
                    {
                        observed_decorator_calls.insert(iid);
                        if inst.result.is_some() {
                            carrier_insts.push((fd.class_id, iid));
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
    if !val_cls.is_empty() {
        for _pass in 0..3 {
            for &(class_id, iid) in &carrier_insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::Mov { src }
                    | Op::ThrowUndefinedIfHole { value: src, .. }
                    | Op::ThrowUndefinedIfHoleWithName { value: src, .. } => {
                        if let Some(r) = inst.result
                            && let Some(cs) = val_cls.get(src).cloned()
                        {
                            let dst = val_cls.entry(r).or_default();
                            for c in cs {
                                push_site(dst, c);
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
                        }
                    }
                    Op::PutLexVar {
                        slot, value, kind, ..
                    } if *kind != LexEnvKind::Patch => {
                        if let Some(cs) = val_cls.get(value).cloned() {
                            for &eid in lex_env.env_ids_at(iid) {
                                let dst = lex_cls.entry((eid, *slot)).or_default();
                                for c in &cs {
                                    push_site(dst, *c);
                                }
                            }
                        }
                    }
                    Op::GetLexVar { slot, kind, .. } if *kind != LexEnvKind::Patch => {
                        if let Some(r) = inst.result {
                            for &eid in lex_env.env_ids_at(iid) {
                                if let Some(cs) = lex_cls.get(&(eid, *slot)).cloned() {
                                    let dst = val_cls.entry(r).or_default();
                                    for c in cs {
                                        push_site(dst, c);
                                    }
                                }
                            }
                        }
                    }
                    Op::StoreModuleVar { index, value } => {
                        if let Some(cs) = val_cls.get(value).cloned() {
                            let sr = ModuleSlotRef {
                                class_id,
                                slot: *index,
                            };
                            let dst = mod_cls.entry(sr).or_default();
                            for c in cs {
                                push_site(dst, c);
                            }
                        }
                    }
                    Op::LoadModuleVar { index, kind } => {
                        if let Some(r) = inst.result {
                            if kind.is_local() {
                                let sr = ModuleSlotRef {
                                    class_id,
                                    slot: *index,
                                };
                                if let Some(cs) = mod_cls.get(&sr).cloned() {
                                    let dst = val_cls.entry(r).or_default();
                                    for c in cs {
                                        push_site(dst, c);
                                    }
                                }
                            } else if let Some(t) = links.external_load(class_id, *index) {
                                for sr in &t.slots {
                                    if let Some(cs) = mod_cls.get(sr).cloned() {
                                        let dst = val_cls.entry(r).or_default();
                                        for c in cs {
                                            push_site(dst, c);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    Op::Call { args, .. } if observed_decorator_calls.contains(&iid) => {
                        if let Some(r) = inst.result
                            && let [arg0] = args.as_slice()
                            && let Some(cs) = val_cls.get(arg0).cloned()
                        {
                            let dst = val_cls.entry(r).or_default();
                            for c in cs {
                                push_site(dst, c);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    let sdk_ident_carriers = build_sdk_ident_carriers(
        module,
        links,
        lex_env,
        &global_written_syms,
        &explicit_global_written_syms,
        &carrier_insts,
    );

    // 2. Identify `ViewPU` / `View` / `ViewV2` / `BaseCustomDialog` and OHOS
    //    lifecycle SDK (`UIAbility` / `*ExtensionAbility` / `AbilityStage`) classes.
    let mut view_class_sites: HashSet<InstId> = HashSet::new();
    let mut sdk_lifecycle_class_sites: HashSet<InstId> = HashSet::new();
    let mut class_super_site: HashMap<InstId, InstId> = HashMap::new();
    for &(cls_site, enc_fid, _ctor, heritage) in &class_sites_ordered {
        let Some(hv) = heritage else { continue };
        let phv = peel_movs_and_hole_checks(module, hv);
        if let Some(cs) = val_cls.get(&hv).or_else(|| val_cls.get(&phv))
            && let [sup_site] = cs.as_slice()
            && *sup_site != cls_site
        {
            class_super_site.insert(cls_site, *sup_site);
        } else if sdk_ident_carriers
            .get(&hv)
            .or_else(|| sdk_ident_carriers.get(&phv))
            .cloned()
            .or_else(|| {
                resolve_clean_sdk_ident(
                    module,
                    links,
                    &global_written_syms,
                    &explicit_global_written_syms,
                    enc_fid,
                    hv,
                )
            })
            .is_some_and(|s| {
                matches!(
                    s.as_str(),
                    "ViewPU" | "View" | "ViewV2" | "BaseCustomDialog"
                )
            })
        {
            view_class_sites.insert(cls_site);
        } else if resolve_ohos_lifecycle_base_with_carriers(
            module,
            links,
            &explicit_global_written_syms,
            &sdk_ident_carriers,
            enc_fid,
            hv,
        ) {
            sdk_lifecycle_class_sites.insert(cls_site);
        }
    }
    let mut grew = true;
    while grew {
        grew = false;
        for &(cls_site, ..) in &class_sites_ordered {
            if let Some(&sup) = class_super_site.get(&cls_site) {
                if !view_class_sites.contains(&cls_site) && view_class_sites.contains(&sup) {
                    view_class_sites.insert(cls_site);
                    grew = true;
                }
                if !sdk_lifecycle_class_sites.contains(&cls_site)
                    && sdk_lifecycle_class_sites.contains(&sup)
                {
                    sdk_lifecycle_class_sites.insert(cls_site);
                    grew = true;
                }
            }
        }
    }

    let mut acc_state = collect_prototypes_and_accessors(
        module,
        &class_sites_ordered,
        &view_class_sites,
        &class_super_site,
        &val_cls,
    );
    let mut wrap_state = scan_wrappers_and_ui_calls(
        module,
        links,
        &global_written_syms,
        &explicit_global_written_syms,
        &val_cls,
        &view_class_sites,
        &mut acc_state,
    );
    let finalized = finalize_bridges_and_escaped_views(
        module,
        links,
        lex_env,
        &explicit_global_written_syms,
        &sdk_ident_carriers,
        &class_sites_ordered,
        &view_class_sites,
        sdk_lifecycle_class_sites,
        &class_super_site,
        &val_cls,
        &observed_decorator_calls,
        &carrier_insts,
        &mut acc_state,
        &mut wrap_state,
    );
    let CollectedAccessors {
        class_accessors,
        sealed_accessor_attach_insts,
        own_non_bridge_inst_members,
        view_related_funcs,
        view_lifecycle_methods,
        ..
    } = acc_state;
    let ScannedWrappersAndUi {
        wrapper_calls,
        provide_calls_by_inst,
        providers_by_alias,
        has_dynamic_provide_alias,
        wrapper_method_calls,
        wrapper_method_loads,
        get_raw_object_calls,
        root_registration_calls,
        route_factory_funcs,
        polyfill_reflect_set_calls,
        animate_to_calls,
        lazy_foreach_calls,
        subscriber_manager_get_calls,
    } = wrap_state;
    let FinalizedBridgesAndViews {
        bridges_by_class_prop,
        bridges_by_class,
        accessors_by_class,
        accessor_lookup,
        escaped_view_classes,
        view_sdk,
        sdk_and_storage,
    } = finalized;
    let mut observed_classes: HashSet<InstId> = HashSet::new();
    for &dec_iid in &observed_decorator_calls {
        if let Some(Op::Call { args, .. }) = module.inst(dec_iid).map(|i| &i.op)
            && let [arg0] = args.as_slice()
        {
            let pa0 = peel_movs(module, *arg0);
            if let Some(cs) = val_cls.get(arg0).or_else(|| val_cls.get(&pa0)) {
                for &c in cs {
                    observed_classes.insert(c);
                }
            }
        }
    }

    let mut host_injected_inst_props: HashSet<Sym> = HashSet::new();
    let mut host_lifecycle_base_props: HashSet<Sym> = HashSet::new();
    for si in 0..module.sym.len() {
        let sym = Sym::new(si as u32);
        if let Some(s) = module.sym.resolve(sym) {
            if matches!(s, "context" | "launchWant" | "lastRequestWant" | "callee") {
                host_injected_inst_props.insert(sym);
            }
            if is_ohos_host_lifecycle_base_prop_name(s) {
                host_lifecycle_base_props.insert(sym);
            }
        }
    }

    let mut entry_set: BTreeSet<FuncId> = BTreeSet::new();
    for comp in crate::lifecycle::discover_components(module, links, None) {
        entry_set.insert(comp.ctor);
        for fids in comp.methods.values() {
            entry_set.extend(fids.iter().copied());
        }
    }
    let lifecycle_entry_funcs: Vec<FuncId> = entry_set.into_iter().collect();

    let view_channel_handle_loads: HashMap<InstId, ChannelDomain> = sdk_and_storage
        .view_local_storage_loads
        .into_iter()
        .map(|iid| (iid, ChannelDomain::DOMAIN_1))
        .collect();

    let has_any_dyn_channel_read = sdk_and_storage.has_any_dyn_storage_read;
    let channel_write_site_count = sdk_and_storage.storage_write_site_count;
    let dyn_channel_write_site_count = sdk_and_storage.dyn_storage_write_site_count;

    let mut model = ReactiveModelIndex {
        reactive_view_classes: view_class_sites,
        sdk_lifecycle_classes: sdk_and_storage.sdk_lifecycle_class_sites,
        observed_classes,
        view_related_funcs,
        escaped_view_classes,
        ctor_to_class_site,
        class_super_site,
        bridges_by_class_prop,
        bridges_by_class,
        own_non_bridge_inst_members,
        class_accessors,
        accessors_by_class,
        accessor_lookup,
        sealed_accessor_attach_insts,
        wrapper_calls,
        channel_api_calls: sdk_and_storage.storage_api_calls,
        cand_channel_handle_calls: sdk_and_storage.cand_local_storage_calls,
        cand_channel_handle_loads: sdk_and_storage.cand_local_storage_loads,
        channel_handle_method_syms: sdk_and_storage.local_storage_method_syms,
        view_channel_handle_loads,
        all_channel_writer_funcs: sdk_and_storage
            .all_storage_writer_funcs
            .map(Vec::into_boxed_slice),
        dyn_channel_writer_funcs: sdk_and_storage
            .dyn_storage_writer_funcs
            .map(Vec::into_boxed_slice),
        channel_writer_funcs_by_key: sdk_and_storage.storage_writer_funcs_by_key.map(|m| {
            m.into_iter()
                .map(|(k, v)| (k, v.into_boxed_slice()))
                .collect()
        }),
        has_any_dyn_channel_read,
        channel_write_site_count,
        dyn_channel_write_site_count,
        sdk_super_method_loads: sdk_and_storage.sdk_super_method_loads,
        sdk_super_calls: sdk_and_storage.sdk_super_method_calls,
        provide_calls_by_inst,
        providers_by_alias,
        has_dynamic_provide_alias,
        wrapper_method_calls,
        wrapper_method_loads,
        get_raw_object_calls,
        observed_decorator_calls,
        root_registration_calls,
        route_factory_funcs,
        polyfill_reflect_set_calls,
        animate_to_calls,
        data_source_calls: lazy_foreach_calls,
        declare_watch_calls: view_sdk.declare_watch_calls,
        view_render_calls: view_sdk.view_render_calls,
        view_param_sync_calls: view_sdk.view_param_sync_calls,
        bookkeeping_calls: view_sdk.view_this_bookkeeping_calls,
        cand_bookkeeping_calls: view_sdk.view_cand_bookkeeping_calls,
        view_method_loads: view_sdk.view_method_loads,
        bookkeeping_syms: view_bookkeeping_syms,
        view_lifecycle_methods,
        subscriber_registry_get_calls: subscriber_manager_get_calls,
        subscriber_registry_noop_syms: subscriber_manager_noop_syms,
        on_finish_syms: on_finish_syms.into_boxed_slice(),
        data_source_method_syms: data_source_method_syms.into_boxed_slice(),
        listener_method_syms,
        host_injected_inst_props,
        host_lifecycle_base_props,
        lifecycle_entry_funcs,
        const_strings: sdk_and_storage.const_strings,
    };
    model.rebuild_derived_tables();
    model.has_any_dyn_channel_read = has_any_dyn_channel_read;
    model.channel_write_site_count = channel_write_site_count;
    model.dyn_channel_write_site_count = dyn_channel_write_site_count;
    model
}
