//! ArkUI (`ViewPU` / `View` / `ViewV2` / `BaseCustomDialog`) reactive state wrapper,
//! prototype accessor bridge, `@Provide` / `@Consume`, `@Observed`, `animateTo`,
//! and `LazyForEach` index (`#97`, `#98`).
//!
//! Recognizes `es2abc` / `ets_loader`-lowered reactive state wrappers without
//! mutating the IR [`Module`], enabling `ClassHierarchyIndex`, Rung-2 PTA, and
//! `ClosedDispatchIndex` to resolve dispatch and value flow through `@State`,
//! `@Prop`, `@Link`, `@ObjectLink`, `@Provide`, `@Consume`, `@Observed`,
//! `Context.animateTo`, and `LazyForEach.create` while keeping
//! `@StorageLink` / `@StorageProp` / `@LocalStorage*` open.

mod const_strings;
mod init_cfg;
mod ns_imports;
mod sdk_and_storage;
mod view_methods;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use erek_ir::{
    CallKind, ClassId, Const, FuncId, FunctionKind, InstId, LexEnvKind, LitMethodKind, Module, Op,
    Sym, ValueDef, ValueId,
};

use self::const_strings::ConstStringAnalysis;
pub(crate) use self::const_strings::is_definitely_pure_primitive_val;
pub(crate) use self::sdk_and_storage::{CandLocalStorageCall, CandLocalStorageOp, StorageApiCall};
use self::sdk_and_storage::{
    build_sdk_ident_carriers, index_sdk_super_and_storage,
    resolve_ohos_lifecycle_base_with_carriers,
};
pub(crate) use self::view_methods::{DeclareWatchCall, ViewParamSyncCall, ViewRenderCall};
use self::view_methods::{
    classify_confirmed_storage_recv, classify_view_lifecycle_method_name,
    classify_wrapper_ctor_name, index_view_sdk_member_calls, is_global_obj_val, is_nullish_val,
    is_view_bookkeeping_method_name, is_view_prototype_val, peel_callable_func,
    peel_movs_and_hole_checks, recognize_reactive_getter_body, recognize_reactive_setter_body,
    resolve_clean_sdk_ident, view_hierarchy_defines_member_in,
};
use crate::dataflow::callable::{classify_dyn_prop_key, const_string_sym, definitely_not_callable};
use crate::dataflow::heap::{FieldKey, peel_movs};
use crate::dataflow::lex_env::StaticLexEnvIndex;
use crate::module_link::{ModuleLinkTable, ModuleSlotRef};

/// Sentinel [`Sym`] representing dynamic (non-constant-string) `this.addProvidedVar`
/// provider aliases in Rung-2 PTA so dynamic `@Provide` flows through a dedicated
/// wildcard channel rather than collapsing all `@Consume` wrappers to `Obj::Unknown`.
pub const ARKUI_DYNAMIC_PROVIDE_SYM: Sym = Sym::new(u32::MAX);

/// Classification of an ArkUI reactive property wrapper (`#97`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ArkUiWrapperKind {
    /// `@State` / `@Provide` local reactive wrapper (`ObservedPropertySimplePU`,
    /// `ObservedPropertyObjectPU`, `ObservedPropertySimple`,
    /// `ObservedPropertyObject`, `ObservedPropertyAbstractPU`).
    ObservedLocal,
    /// `@Prop` one-way child-synced wrapper (`SynchedPropertySimpleOneWayPU`,
    /// `SynchedPropertyObjectOneWayPU`, `SynchedPropertySimpleOneWay`,
    /// `SynchedPropertyObjectOneWay`).
    SynchedOneWay,
    /// `@Link` two-way child-synced wrapper (`SynchedPropertySimpleTwoWayPU`,
    /// `SynchedPropertyObjectTwoWayPU`, `SynchedPropertySimpleTwoWay`,
    /// `SynchedPropertyObjectTwoWay`).
    SynchedTwoWay,
    /// `@ObjectLink` nested `@Observed` object wrapper (`SynchedPropertyNesedObjectPU` —
    /// including upstream `ets_loader`'s spelling — and `SynchedPropertyNestedObjectPU`).
    SynchedObjectLink,
    /// `@Consume` ancestor-provided wrapper (`this.initializeConsume(alias, prop)`).
    Consume {
        /// Interned provider/consumer alias symbol.
        alias: Sym,
    },
    /// External `AppStorage` / `LocalStorage` wrapper (`createLocalStorageLink`,
    /// `createLocalStorageProp`, `setAndLink`, `setAndProp`, `createStorageLink`,
    /// `createStorageProp`) — always open (`Obj::Unknown`).
    StorageBacked,
}

/// Compiler-emitted prototype getter/setter bridge forwarding `this.<prop>` to
/// `this.<backing_prop>.get()` / `this.<backing_prop>.set(v)` (`#97`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReactiveAccessorBridge {
    /// Defining `Op::DefineClass` / `Op::DefineSendableClass` site.
    pub class_site: InstId,
    /// Public property name (e.g. `moreAlbums`).
    pub prop: Sym,
    /// Backing wrapper field on `this` (e.g. `__moreAlbums`).
    pub backing_prop: Sym,
    /// Getter function body.
    pub getter: FuncId,
    /// Optional setter function body.
    pub setter: Option<FuncId>,
    /// Whether the getter unwraps via `ObservedObject.GetRawObject(...)`.
    pub unwraps_observed: bool,
}

/// Distinct reactive/imperative storage namespace (`AppStorage` vs `LocalStorage`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum StorageChannel {
    /// Application-wide singleton `AppStorage` (`AppStorage.*`, `createStorageLink`/`createStorageProp`).
    App,
    /// Page/ability-scoped `LocalStorage` (`LocalStorage.*`, `new LocalStorage`, `this.storage`, `createLocalStorage*`).
    Local,
}

impl StorageChannel {
    pub(crate) const ALL: [Self; 2] = [Self::App, Self::Local];

    #[inline]
    pub(crate) const fn idx(self) -> usize {
        match self {
            Self::App => 0,
            Self::Local => 1,
        }
    }
}

/// Indexed ArkUI wrapper creation call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct WrapperCallSite {
    pub(crate) func: FuncId,
    pub(crate) kind: ArkUiWrapperKind,
    pub(crate) init_arg: Option<ValueId>,
    pub(crate) storage_channel: Option<StorageChannel>,
    pub(crate) storage_key_val: Option<ValueId>,
    pub(crate) storage_key: Option<Sym>,
    pub(crate) storage_two_way: bool,
}

/// Indexed `this.addProvidedVar(alias, value_or_wrapper, ...)` call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ProvideCallSite {
    pub(crate) call_inst: InstId,
    pub(crate) func: FuncId,
    pub(crate) alias: Sym,
    pub(crate) value: ValueId,
}

/// Operation performed by a call on a reactive wrapper receiver (`w.get()`, `w.set(v)`, …).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WrapperMethodOp {
    Get,
    Set(ValueId),
    LifecycleNoop,
}

/// Indexed candidate wrapper method call (`recv.<op>(...)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct WrapperMethodSite {
    pub(crate) func: FuncId,
    pub(crate) load_inst: InstId,
    pub(crate) recv: ValueId,
    pub(crate) op: WrapperMethodOp,
}

/// Attached non-bridged or bridged accessor record on a `DefineClass` site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct AttachedClassAccessor {
    pub(crate) attach_inst: Option<InstId>,
    pub(crate) class_site: InstId,
    pub(crate) is_static: bool,
    pub(crate) prop: Sym,
    pub(crate) getter: Option<FuncId>,
    pub(crate) setter: Option<FuncId>,
}

/// Indexed `LazyForEach.create(id, parentView, dataSource, itemGen, keyGen, ...)` call site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LazyForEachCall {
    pub(crate) data_source: ValueId,
    pub(crate) generators: Box<[ValueId]>,
}

/// Framework-invoked `IDataSource` method category for `LazyForEach.create`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DataSourceMethodKind {
    GetData,
    TotalCount,
    RegisterListener,
    UnregisterListener,
}

type AccessorKey = (InstId, bool, Sym);
type AccessorPair = (Option<FuncId>, Option<FuncId>);

const SDK_PROP_CREATE: u8 = 1 << 0;
const SDK_PROP_ANIMATE_TO: u8 = 1 << 1;
const SDK_PROP_ANIMATE_TO_IMM: u8 = 1 << 2;
const SDK_PROP_GET: u8 = 1 << 3;

fn sdk_member_prop_bit(name: &str) -> Option<u8> {
    match name {
        "create" => Some(SDK_PROP_CREATE),
        "animateTo" => Some(SDK_PROP_ANIMATE_TO),
        "animateToImmediately" => Some(SDK_PROP_ANIMATE_TO_IMM),
        "Get" => Some(SDK_PROP_GET),
        _ => None,
    }
}

/// Whole-module index of ArkUI `ViewPU` / `View` / `ViewV2` / `BaseCustomDialog` reactive
/// properties, prototype accessor bridges, `@Provide` / `@Consume` channels,
/// `@Observed` class forwarders, `Context.animateTo`, and `LazyForEach.create` (`#97`, `#98`).
#[derive(Clone, Debug, Default)]
pub struct ArkUiPropertyIndex {
    view_class_sites: HashSet<InstId>,
    sdk_lifecycle_class_sites: HashSet<InstId>,
    view_related_funcs: HashSet<FuncId>,
    escaped_view_classes: HashSet<InstId>,
    ctor_to_class_site: HashMap<FuncId, InstId>,
    class_super_site: HashMap<InstId, InstId>,
    bridges_by_class_prop: HashMap<(InstId, Sym), ReactiveAccessorBridge>,
    bridges_by_class: BTreeMap<InstId, Vec<ReactiveAccessorBridge>>,
    own_non_bridge_inst_members: HashSet<(InstId, Sym)>,
    class_accessors: Vec<AttachedClassAccessor>,
    accessors_by_class: HashMap<InstId, Box<[AttachedClassAccessor]>>,
    accessor_lookup: HashMap<AccessorKey, AccessorPair>,
    sealed_accessor_attach_insts: HashSet<InstId>,
    wrapper_calls: BTreeMap<InstId, WrapperCallSite>,
    storage_api_calls: BTreeMap<InstId, StorageApiCall>,
    cand_local_storage_calls: BTreeMap<InstId, CandLocalStorageCall>,
    cand_local_storage_loads: HashMap<InstId, ValueId>,
    local_storage_method_syms: HashSet<Sym>,
    view_local_storage_loads: HashSet<InstId>,
    all_storage_writer_funcs: [Box<[FuncId]>; 2],
    dyn_storage_writer_funcs: [Box<[FuncId]>; 2],
    storage_writer_funcs_by_key: [HashMap<Sym, Box<[FuncId]>>; 2],
    has_any_dyn_storage_read: [bool; 2],
    storage_write_site_count: [usize; 2],
    dyn_storage_write_site_count: [usize; 2],
    sdk_super_method_loads: HashSet<InstId>,
    sdk_super_method_calls: HashMap<InstId, bool>,
    provide_calls_by_inst: BTreeMap<InstId, ProvideCallSite>,
    providers_by_alias: BTreeMap<Sym, Vec<ProvideCallSite>>,
    has_dynamic_provide_alias: bool,
    wrapper_method_calls: BTreeMap<InstId, WrapperMethodSite>,
    wrapper_method_loads: HashMap<InstId, ValueId>,
    get_raw_object_calls: BTreeMap<InstId, ValueId>,
    observed_decorator_calls: HashSet<InstId>,
    root_registration_calls: HashSet<InstId>,
    route_factory_funcs: HashSet<FuncId>,
    polyfill_reflect_set_calls: HashSet<InstId>,
    animate_to_calls: HashMap<InstId, (ValueId, ValueId)>,
    lazy_foreach_calls: HashMap<InstId, LazyForEachCall>,
    declare_watch_calls: HashMap<InstId, DeclareWatchCall>,
    view_render_calls: HashMap<InstId, ViewRenderCall>,
    view_param_sync_calls: HashMap<InstId, ViewParamSyncCall>,
    view_this_bookkeeping_calls: HashSet<InstId>,
    view_cand_bookkeeping_calls: HashSet<InstId>,
    view_method_loads: HashMap<InstId, ValueId>,
    view_bookkeeping_syms: HashSet<Sym>,
    view_lifecycle_methods: HashMap<InstId, Vec<(Sym, FuncId, bool)>>,
    subscriber_manager_get_calls: HashSet<InstId>,
    subscriber_manager_noop_syms: HashSet<Sym>,
    on_finish_syms: Box<[Sym]>,
    data_source_method_syms: Box<[(Sym, DataSourceMethodKind)]>,
    listener_method_syms: HashSet<Sym>,
    const_strings: ConstStringAnalysis,
}

impl ArkUiPropertyIndex {
    /// Build the whole-module ArkUI reactive property index using a freshly
    /// constructed [`StaticLexEnvIndex`].
    #[must_use]
    pub fn build(module: &Module, links: &ModuleLinkTable) -> Self {
        let lex_env = StaticLexEnvIndex::build(module, links);
        Self::build_with_lex_env(module, links, &lex_env)
    }

    /// Build the whole-module ArkUI reactive property index reusing `lex_env`.
    #[must_use]
    pub fn build_with_lex_env(
        module: &Module,
        links: &ModuleLinkTable,
        lex_env: &StaticLexEnvIndex,
    ) -> Self {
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
                        data_source_method_syms
                            .push((sym, DataSourceMethodKind::UnregisterListener));
                    }
                    "onDataReloaded" | "onDataAdded" | "onDataAdd" | "onDataMoved"
                    | "onDataMove" | "onDataDeleted" | "onDataDelete" | "onDataChanged"
                    | "onDataChange" | "onDatasetChange" => {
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

        // 3. Collect prototype loads (`Cls.prototype`), accessors (`DefineClass` +
        //    `DefineGetterSetterByValue`), `ReactiveAccessorBridge`s, wrapper calls,
        //    `addProvidedVar`, `ObservedObject.GetRawObject`, `loadDocument` /
        //    `registerNamedRoute`, and `finalizeConstruction` polyfill `Reflect.set`.
        let mut proto_to_cls: HashMap<ValueId, InstId> = HashMap::new();
        for fd in &module.functions {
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
                            if let Some(r) = inst.result
                                && let Some(cs) = val_cls.get(object).or_else(|| val_cls.get(&pobj))
                                && let [cls_site] = cs.as_slice()
                            {
                                proto_to_cls.insert(r, *cls_site);
                            }
                        }
                        Op::Mov { src } => {
                            if let Some(r) = inst.result
                                && let Some(&cls_site) = proto_to_cls.get(src)
                            {
                                proto_to_cls.insert(r, cls_site);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        let mut class_accessors: Vec<AttachedClassAccessor> = Vec::new();
        let mut sealed_accessor_attach_insts: HashSet<InstId> = HashSet::new();
        let mut own_non_bridge_inst_members: HashSet<(InstId, Sym)> = HashSet::new();
        let mut view_related_funcs: HashSet<FuncId> = HashSet::new();
        let mut view_inst_func_owners: HashMap<FuncId, Vec<InstId>> = HashMap::new();
        let mut view_lifecycle_methods: HashMap<InstId, Vec<(Sym, FuncId, bool)>> = HashMap::new();
        let record_view_owner =
            |map: &mut HashMap<FuncId, Vec<InstId>>, fn_id: FuncId, cls_site: InstId| {
                let list = map.entry(fn_id).or_default();
                if !list.contains(&cls_site) && list.len() < 16 {
                    list.push(cls_site);
                }
            };
        let record_view_lifecycle = |map: &mut HashMap<InstId, Vec<(Sym, FuncId, bool)>>,
                                     cls_site: InstId,
                                     sym: Sym,
                                     mfid: FuncId| {
            if let Some(takes_params) = module
                .sym
                .resolve(sym)
                .and_then(classify_view_lifecycle_method_name)
            {
                let list = map.entry(cls_site).or_default();
                if !list.iter().any(|&(s, f, _)| s == sym && f == mfid) {
                    list.push((sym, mfid, takes_params));
                }
            }
        };

        // Accessors and own methods declared inside `DefineClass` / `DefineSendableClass` member arrays.
        for &(cls_site, _enc_fid, ctor, _heritage) in &class_sites_ordered {
            let is_view_cls = view_class_sites.contains(&cls_site);
            if is_view_cls {
                view_related_funcs.insert(ctor);
                record_view_owner(&mut view_inst_func_owners, ctor, cls_site);
            }
            let Some(Op::DefineClass(cls) | Op::DefineSendableClass(cls)) =
                module.inst(cls_site).map(|i| &i.op)
            else {
                continue;
            };
            let mut inline_getters: BTreeMap<(bool, Sym), FuncId> = BTreeMap::new();
            let mut inline_setters: BTreeMap<(bool, Sym), FuncId> = BTreeMap::new();
            if let Some(Const::ArrayLiteral(items)) = module.consts.get(cls.members) {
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
                            view_related_funcs.insert(*mfid);
                        }
                        let (is_static, mkind) = if let Some(attr) = cls.member_attrs.get(pair_idx)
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
                        if is_view_cls && !is_static {
                            record_view_owner(&mut view_inst_func_owners, *mfid, cls_site);
                        }
                        match mkind {
                            Some(FunctionKind::Getter) => {
                                inline_getters.insert((is_static, *name_sym), *mfid);
                            }
                            Some(FunctionKind::Setter) => {
                                inline_setters.insert((is_static, *name_sym), *mfid);
                            }
                            _ => {
                                if !is_static {
                                    own_non_bridge_inst_members.insert((cls_site, *name_sym));
                                    if is_view_cls {
                                        record_view_lifecycle(
                                            &mut view_lifecycle_methods,
                                            cls_site,
                                            *name_sym,
                                            *mfid,
                                        );
                                    }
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
            let mut all_keys: BTreeSet<(bool, Sym)> = BTreeSet::new();
            all_keys.extend(inline_getters.keys().copied());
            all_keys.extend(inline_setters.keys().copied());
            for (is_static, prop) in all_keys {
                class_accessors.push(AttachedClassAccessor {
                    attach_inst: None,
                    class_site: cls_site,
                    is_static,
                    prop,
                    getter: inline_getters.get(&(is_static, prop)).copied(),
                    setter: inline_setters.get(&(is_static, prop)).copied(),
                });
            }
        }

        // Pre-scan prototype method/accessor attachments onto `view_class_sites` (and
        // non-bridge prototype member overrides across all classes), then close
        // `view_related_funcs` over lexically nested closures (`DefineFunc` / `AllocClosure`).
        for fd in &module.functions {
            if fd.blocks.is_empty() {
                continue;
            }
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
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
                            if let Some(&cls_site) =
                                proto_to_cls.get(object).or_else(|| proto_to_cls.get(&pobj))
                            {
                                own_non_bridge_inst_members.insert((cls_site, *name));
                                if view_class_sites.contains(&cls_site)
                                    && let Some(mfid) = peel_callable_func(module, *mval)
                                {
                                    view_related_funcs.insert(mfid);
                                    record_view_owner(&mut view_inst_func_owners, mfid, cls_site);
                                    if !matches!(
                                        module.func(mfid).map(|f| f.kind),
                                        Some(FunctionKind::Getter | FunctionKind::Setter)
                                    ) {
                                        record_view_lifecycle(
                                            &mut view_lifecycle_methods,
                                            cls_site,
                                            *name,
                                            mfid,
                                        );
                                    }
                                }
                            } else if let Some(cs) =
                                val_cls.get(object).or_else(|| val_cls.get(&pobj))
                                && let [cls_site] = cs.as_slice()
                                && view_class_sites.contains(cls_site)
                                && let Some(mfid) = peel_callable_func(module, *mval)
                            {
                                view_related_funcs.insert(mfid);
                            }
                        }
                        Op::DefineGetterSetterByValue {
                            obj,
                            getter,
                            setter,
                            ..
                        } => {
                            let pobj = peel_movs(module, *obj);
                            let proto_cls_opt = proto_to_cls
                                .get(obj)
                                .copied()
                                .or_else(|| proto_to_cls.get(&pobj).copied());
                            let cls_opt = proto_cls_opt.or_else(|| {
                                val_cls
                                    .get(obj)
                                    .or_else(|| val_cls.get(&pobj))
                                    .and_then(|cs| match cs.as_slice() {
                                        [c] => Some(*c),
                                        _ => None,
                                    })
                            });
                            if let Some(cls_site) = cls_opt
                                && view_class_sites.contains(&cls_site)
                            {
                                for &v in [getter, setter] {
                                    if let Some(mfid) = peel_callable_func(module, v) {
                                        view_related_funcs.insert(mfid);
                                        if proto_cls_opt.is_some() {
                                            record_view_owner(
                                                &mut view_inst_func_owners,
                                                mfid,
                                                cls_site,
                                            );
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
        let mut view_fn_work: Vec<FuncId> = view_related_funcs.iter().copied().collect();
        while let Some(vf) = view_fn_work.pop() {
            let Some(vfd) = module.func(vf) else { continue };
            for &b in &vfd.blocks {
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
                        && view_related_funcs.insert(cfid)
                    {
                        view_fn_work.push(cfid);
                    }
                }
            }
        }

        let mut wrapper_calls: BTreeMap<InstId, WrapperCallSite> = BTreeMap::new();
        let mut provide_calls_by_inst: BTreeMap<InstId, ProvideCallSite> = BTreeMap::new();
        let mut providers_by_alias: BTreeMap<Sym, Vec<ProvideCallSite>> = BTreeMap::new();
        let mut has_dynamic_provide_alias = false;
        let mut wrapper_method_calls: BTreeMap<InstId, WrapperMethodSite> = BTreeMap::new();
        let mut wrapper_method_loads: HashMap<InstId, ValueId> = HashMap::new();
        let mut get_raw_object_calls: BTreeMap<InstId, ValueId> = BTreeMap::new();
        let mut root_registration_calls: HashSet<InstId> = HashSet::new();
        let mut route_factory_funcs: HashSet<FuncId> = HashSet::new();
        let mut polyfill_reflect_set_calls: HashSet<InstId> = HashSet::new();
        let mut animate_to_calls: HashMap<InstId, (ValueId, ValueId)> = HashMap::new();
        let mut lazy_foreach_calls: HashMap<InstId, LazyForEachCall> = HashMap::new();
        let mut subscriber_manager_get_calls: HashSet<InstId> = HashSet::new();

        // Precompute static member monkey-patching bits (`create`, `animateTo`,
        // `animateToImmediately`, `Get`) on non-fresh, non-user-class receivers so
        // `LazyForEach.create = evil` or `Context.animateTo = evil` stays conservative
        // while user `MyClass.create = fn` / `{ create: fn }` does not disable SDK modeling.
        let is_known_user_or_fresh_obj = |v: ValueId| -> bool {
            let pv = peel_movs(module, v);
            val_cls.contains_key(&v)
                || val_cls.contains_key(&pv)
                || proto_to_cls.contains_key(&v)
                || proto_to_cls.contains_key(&pv)
                || matches!(
                    module.value(pv).and_then(|val| match val.def {
                        ValueDef::Inst(oi) => module.inst(oi).map(|i| &i.op),
                        _ => None,
                    }),
                    Some(
                        Op::AllocObject { .. }
                            | Op::AllocArray { .. }
                            | Op::AllocClosure { .. }
                            | Op::CreateObjectWithExcludedKeys { .. }
                            | Op::DefineClass(_)
                            | Op::DefineSendableClass(_)
                    )
                )
        };
        let mut shadowed_sdk_props = 0u8;
        let mark_sdk_root_dyn =
            |fid: FuncId, v: ValueId, mask: &mut u8| match resolve_clean_sdk_ident(
                module,
                links,
                &global_written_syms,
                &explicit_global_written_syms,
                fid,
                v,
            )
            .as_deref()
            {
                Some("Context") => *mask |= SDK_PROP_ANIMATE_TO | SDK_PROP_ANIMATE_TO_IMM,
                Some("LazyForEach" | "ViewPU" | "View" | "ViewV2" | "BaseCustomDialog") => {
                    *mask |= SDK_PROP_CREATE;
                }
                Some("SubscriberManager") => *mask |= SDK_PROP_GET,
                _ => {}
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
                            if !is_global_obj_val(module, *object)
                                && !is_known_user_or_fresh_obj(*object)
                                && !definitely_not_callable(module, *value)
                                && let Some(bit) =
                                    module.sym.resolve(*name).and_then(sdk_member_prop_bit)
                            {
                                shadowed_sdk_props |= bit;
                            }
                        }
                        Op::DefineMethod { object, name, .. } => {
                            if !is_global_obj_val(module, *object)
                                && !is_known_user_or_fresh_obj(*object)
                                && let Some(bit) =
                                    module.sym.resolve(*name).and_then(sdk_member_prop_bit)
                            {
                                shadowed_sdk_props |= bit;
                            }
                        }
                        Op::StorePropDyn { object, key, value }
                        | Op::StoreOwnPropDyn {
                            object, key, value, ..
                        } => {
                            if !is_global_obj_val(module, *object)
                                && !is_known_user_or_fresh_obj(*object)
                            {
                                if let Some(ksym) = const_string_sym(module, *key) {
                                    if !definitely_not_callable(module, *value)
                                        && let Some(bit) =
                                            module.sym.resolve(ksym).and_then(sdk_member_prop_bit)
                                    {
                                        shadowed_sdk_props |= bit;
                                    }
                                } else {
                                    mark_sdk_root_dyn(fid, *object, &mut shadowed_sdk_props);
                                }
                            }
                        }
                        Op::DefineGetterSetterByValue { obj, key, .. }
                        | Op::DeleteProp { object: obj, key } => {
                            if !is_global_obj_val(module, *obj) && !is_known_user_or_fresh_obj(*obj)
                            {
                                if let Some(ksym) = const_string_sym(module, *key) {
                                    if let Some(bit) =
                                        module.sym.resolve(ksym).and_then(sdk_member_prop_bit)
                                    {
                                        shadowed_sdk_props |= bit;
                                    }
                                } else {
                                    mark_sdk_root_dyn(fid, *obj, &mut shadowed_sdk_props);
                                }
                            }
                        }
                        Op::CopyDataProps { dst: obj, .. } | Op::SetObjectWithProto { obj, .. } => {
                            mark_sdk_root_dyn(fid, *obj, &mut shadowed_sdk_props);
                        }
                        Op::Call { callee, args, .. } if !args.is_empty() => {
                            let pcal = peel_movs(module, *callee);
                            if let Some(ValueDef::Inst(ci)) = module.value(pcal).map(|v| v.def)
                                && let Some(Op::LoadProp { name, .. }) =
                                    module.inst(ci).map(|i| &i.op)
                            {
                                match module.sym.resolve(*name) {
                                    Some("defineProperty" | "set") => {
                                        let target = args[0];
                                        if !is_global_obj_val(module, target)
                                            && !is_known_user_or_fresh_obj(target)
                                        {
                                            if let Some(&k) = args.get(1)
                                                && let Some(ksym) = const_string_sym(module, k)
                                            {
                                                if let Some(bit) = module
                                                    .sym
                                                    .resolve(ksym)
                                                    .and_then(sdk_member_prop_bit)
                                                {
                                                    shadowed_sdk_props |= bit;
                                                }
                                            } else {
                                                mark_sdk_root_dyn(
                                                    fid,
                                                    target,
                                                    &mut shadowed_sdk_props,
                                                );
                                            }
                                        }
                                    }
                                    Some("defineProperties" | "setPrototypeOf" | "assign") => {
                                        mark_sdk_root_dyn(fid, args[0], &mut shadowed_sdk_props);
                                    }
                                    _ => {}
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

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
                        Op::DefineGetterSetterByValue {
                            obj,
                            key,
                            getter,
                            setter,
                            ..
                        } => {
                            let FieldKey::Named(prop) = classify_dyn_prop_key(module, *key) else {
                                continue;
                            };
                            if matches!(module.sym.resolve(prop), Some("__proto__" | "constructor"))
                            {
                                continue;
                            }
                            let pobj = peel_movs(module, *obj);
                            let target = if let Some(&cls_site) =
                                proto_to_cls.get(obj).or_else(|| proto_to_cls.get(&pobj))
                            {
                                Some((cls_site, false))
                            } else if let Some(cs) = val_cls.get(obj).or_else(|| val_cls.get(&pobj))
                                && let [cls_site] = cs.as_slice()
                                && module.sym.resolve(prop) != Some("prototype")
                            {
                                Some((*cls_site, true))
                            } else {
                                None
                            };
                            if let Some((cls_site, is_static)) = target {
                                let g_opt = if is_nullish_val(module, *getter) {
                                    Some(None)
                                } else {
                                    peel_callable_func(module, *getter).map(Some)
                                };
                                let s_opt = if is_nullish_val(module, *setter) {
                                    Some(None)
                                } else {
                                    peel_callable_func(module, *setter).map(Some)
                                };
                                if let (Some(gf), Some(sf)) = (g_opt, s_opt) {
                                    sealed_accessor_attach_insts.insert(iid);
                                    class_accessors.push(AttachedClassAccessor {
                                        attach_inst: Some(iid),
                                        class_site: cls_site,
                                        is_static,
                                        prop,
                                        getter: gf,
                                        setter: sf,
                                    });
                                }
                            }
                        }
                        Op::Call {
                            callee,
                            this: _,
                            args,
                            kind: CallKind::New,
                        } => {
                            if let Some(ident) = resolve_clean_sdk_ident(
                                module,
                                links,
                                &global_written_syms,
                                &explicit_global_written_syms,
                                fid,
                                *callee,
                            ) && let Some(wkind) = classify_wrapper_ctor_name(&ident)
                            {
                                wrapper_calls.insert(
                                    iid,
                                    WrapperCallSite {
                                        func: fid,
                                        kind: wkind,
                                        init_arg: args.first().copied(),
                                        storage_channel: None,
                                        storage_key_val: None,
                                        storage_key: None,
                                        storage_two_way: wkind == ArkUiWrapperKind::SynchedTwoWay,
                                    },
                                );
                            }
                        }
                        Op::Call {
                            callee,
                            this,
                            args,
                            kind: CallKind::Direct | CallKind::Dynamic,
                        } => {
                            // 1. Root page registrations: `loadDocument(...)`, `registerNamedRoute(...)`.
                            if let Some(ident) = resolve_clean_sdk_ident(
                                module,
                                links,
                                &global_written_syms,
                                &explicit_global_written_syms,
                                fid,
                                *callee,
                            ) {
                                if ident == "loadDocument" {
                                    root_registration_calls.insert(iid);
                                    continue;
                                }
                                if ident == "registerNamedRoute" {
                                    root_registration_calls.insert(iid);
                                    if let Some(&cb_val) = args.first()
                                        && let Some(rfid) = peel_callable_func(module, cb_val)
                                    {
                                        route_factory_funcs.insert(rfid);
                                    }
                                    continue;
                                }
                            }

                            // 2. Member calls (`LoadProp { object, name }`).
                            let pcal = peel_movs(module, *callee);
                            let Some(ValueDef::Inst(load_iid)) = module.value(pcal).map(|v| v.def)
                            else {
                                continue;
                            };
                            let Some(Op::LoadProp { object, name }) =
                                module.inst(load_iid).map(|i| &i.op)
                            else {
                                continue;
                            };
                            let Some(mname) = module.sym.resolve(*name) else {
                                continue;
                            };

                            // `ViewPU.create(page)` / `View.create(page)` / `ViewV2.create(comp)` /
                            // `BaseCustomDialog.create(dlg)` (and member `loadDocument(page)`).
                            if (mname == "loadDocument"
                                || (mname == "create"
                                    && (shadowed_sdk_props & SDK_PROP_CREATE) == 0))
                                && matches!(
                                    resolve_clean_sdk_ident(
                                        module,
                                        links,
                                        &global_written_syms,
                                        &explicit_global_written_syms,
                                        fid,
                                        *object,
                                    )
                                    .as_deref(),
                                    Some("ViewPU" | "View" | "ViewV2" | "BaseCustomDialog")
                                )
                            {
                                root_registration_calls.insert(iid);
                                continue;
                            }

                            // `Context.animateTo(param, cb)` / `Context.animateToImmediately(param, cb)`
                            if matches!(mname, "animateTo" | "animateToImmediately")
                                && args.len() >= 2
                                && sdk_member_prop_bit(mname)
                                    .is_some_and(|bit| (shadowed_sdk_props & bit) == 0)
                                && resolve_clean_sdk_ident(
                                    module,
                                    links,
                                    &global_written_syms,
                                    &explicit_global_written_syms,
                                    fid,
                                    *object,
                                )
                                .as_deref()
                                    == Some("Context")
                            {
                                animate_to_calls.insert(iid, (args[0], args[1]));
                                continue;
                            }

                            // `LazyForEach.create(id, parentView, dataSource, itemGen, keyGen, ...)`
                            if mname == "create"
                                && args.len() >= 4
                                && (shadowed_sdk_props & SDK_PROP_CREATE) == 0
                                && resolve_clean_sdk_ident(
                                    module,
                                    links,
                                    &global_written_syms,
                                    &explicit_global_written_syms,
                                    fid,
                                    *object,
                                )
                                .as_deref()
                                    == Some("LazyForEach")
                            {
                                let gen_end = args.len().min(6);
                                lazy_foreach_calls.insert(
                                    iid,
                                    LazyForEachCall {
                                        data_source: args[2],
                                        generators: args[3..gen_end].to_vec().into_boxed_slice(),
                                    },
                                );
                                continue;
                            }

                            // `ObservedObject.GetRawObject(x)`
                            if mname == "GetRawObject"
                                && args.len() == 1
                                && resolve_clean_sdk_ident(
                                    module,
                                    links,
                                    &global_written_syms,
                                    &explicit_global_written_syms,
                                    fid,
                                    *object,
                                )
                                .as_deref()
                                    == Some("ObservedObject")
                            {
                                get_raw_object_calls.insert(iid, args[0]);
                                continue;
                            }

                            // `SubscriberManager.Get()`
                            if mname == "Get"
                                && args.is_empty()
                                && (shadowed_sdk_props & SDK_PROP_GET) == 0
                                && resolve_clean_sdk_ident(
                                    module,
                                    links,
                                    &global_written_syms,
                                    &explicit_global_written_syms,
                                    fid,
                                    *object,
                                )
                                .as_deref()
                                    == Some("SubscriberManager")
                            {
                                subscriber_manager_get_calls.insert(iid);
                                continue;
                            }

                            // `Reflect.set(ViewPU.prototype, "finalizeConstruction", ...)` polyfill
                            if mname == "set"
                                && args.len() >= 2
                                && resolve_clean_sdk_ident(
                                    module,
                                    links,
                                    &global_written_syms,
                                    &explicit_global_written_syms,
                                    fid,
                                    *object,
                                )
                                .as_deref()
                                    == Some("Reflect")
                                && is_view_prototype_val(
                                    module,
                                    links,
                                    &global_written_syms,
                                    &explicit_global_written_syms,
                                    fid,
                                    args[0],
                                )
                                && const_string_sym(module, args[1])
                                    .and_then(|s| module.sym.resolve(s))
                                    == Some("finalizeConstruction")
                            {
                                polyfill_reflect_set_calls.insert(iid);
                                continue;
                            }

                            // `this.initializeConsume(alias, prop)` (inside ViewPU constructors/methods)
                            if mname == "initializeConsume"
                                && !args.is_empty()
                                && view_related_funcs.contains(&fid)
                                && this.is_none_or(|t| {
                                    peel_movs(module, t) == peel_movs(module, *object)
                                })
                            {
                                let alias_opt = if is_nullish_val(module, args[0]) {
                                    args.get(1).and_then(|&v| const_string_sym(module, v))
                                } else {
                                    const_string_sym(module, args[0])
                                };
                                if let Some(alias) = alias_opt {
                                    wrapper_calls.insert(
                                        iid,
                                        WrapperCallSite {
                                            func: fid,
                                            kind: ArkUiWrapperKind::Consume { alias },
                                            init_arg: None,
                                            storage_channel: None,
                                            storage_key_val: None,
                                            storage_key: None,
                                            storage_two_way: true,
                                        },
                                    );
                                } else {
                                    wrapper_calls.insert(
                                        iid,
                                        WrapperCallSite {
                                            func: fid,
                                            kind: ArkUiWrapperKind::StorageBacked,
                                            init_arg: None,
                                            storage_channel: None,
                                            storage_key_val: None,
                                            storage_key: None,
                                            storage_two_way: false,
                                        },
                                    );
                                }
                                continue;
                            }

                            // `this.addProvidedVar(alias, wrapper, ...)` (inside ViewPU constructors/methods)
                            if mname == "addProvidedVar"
                                && args.len() >= 2
                                && view_related_funcs.contains(&fid)
                                && this.is_none_or(|t| {
                                    peel_movs(module, t) == peel_movs(module, *object)
                                })
                            {
                                let alias = match const_string_sym(module, args[0]) {
                                    Some(sym) => sym,
                                    None => {
                                        has_dynamic_provide_alias = true;
                                        ARKUI_DYNAMIC_PROVIDE_SYM
                                    }
                                };
                                let info = ProvideCallSite {
                                    call_inst: iid,
                                    func: fid,
                                    alias,
                                    value: args[1],
                                };
                                provide_calls_by_inst.insert(iid, info);
                                providers_by_alias.entry(alias).or_default().push(info);
                                continue;
                            }

                            // Storage-backed factories (`createStorageLink`, `setAndLink`, …)
                            if matches!(
                                mname,
                                "createLocalStorageLink"
                                    | "createLocalStorageProp"
                                    | "setAndLink"
                                    | "setAndProp"
                                    | "createStorageLink"
                                    | "createStorageProp"
                            ) && let Some(ch) = classify_confirmed_storage_recv(
                                module,
                                links,
                                &global_written_syms,
                                &explicit_global_written_syms,
                                &view_related_funcs,
                                fid,
                                *object,
                                *this,
                                mname,
                            ) {
                                let two_way = mname.ends_with("Link");
                                wrapper_calls.insert(
                                    iid,
                                    WrapperCallSite {
                                        func: fid,
                                        kind: ArkUiWrapperKind::StorageBacked,
                                        init_arg: args.get(1).copied(),
                                        storage_channel: Some(ch),
                                        storage_key_val: args.first().copied(),
                                        storage_key: args
                                            .first()
                                            .and_then(|&k| const_string_sym(module, k)),
                                        storage_two_way: two_way,
                                    },
                                );
                                continue;
                            }

                            // Wrapper `.get()` / `.getUnmonitored()` / `.set(v)` / `.reset(v)` / `.aboutToBeDeleted()`
                            let recv_matches = this
                                .is_none_or(|t| peel_movs(module, t) == peel_movs(module, *object));
                            if recv_matches {
                                let wop = match (mname, args.as_slice()) {
                                    ("get" | "getUnmonitored", []) => Some(WrapperMethodOp::Get),
                                    ("set" | "reset", [val_arg, ..]) => {
                                        Some(WrapperMethodOp::Set(*val_arg))
                                    }
                                    (
                                        "aboutToBeDeleted"
                                        | "notifyPropertyHasBeenRead"
                                        | "syncPeerHasChanged"
                                        | "notifyPropertyHasChangedPU"
                                        | "purgeDependencyOnElmtId"
                                        | "delete",
                                        _,
                                    ) => Some(WrapperMethodOp::LifecycleNoop),
                                    _ => None,
                                };
                                if let Some(op) = wop {
                                    let recv = peel_movs(module, *object);
                                    wrapper_method_calls.insert(
                                        iid,
                                        WrapperMethodSite {
                                            func: fid,
                                            load_inst: load_iid,
                                            recv,
                                            op,
                                        },
                                    );
                                    wrapper_method_loads.insert(load_iid, recv);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        // 4. Recognize `ReactiveAccessorBridge`s among attached instance accessors.
        let mut bridges_by_class_prop: HashMap<(InstId, Sym), ReactiveAccessorBridge> =
            HashMap::new();
        let mut bridges_by_class: BTreeMap<InstId, Vec<ReactiveAccessorBridge>> = BTreeMap::new();
        for acc in &class_accessors {
            if acc.is_static {
                continue;
            }
            let Some(gfid) = acc.getter else {
                continue;
            };
            if let Some((backing_prop, unwraps_observed)) =
                recognize_reactive_getter_body(module, gfid, &get_raw_object_calls)
            {
                let setter_ok = acc
                    .setter
                    .is_none_or(|sfid| recognize_reactive_setter_body(module, sfid, backing_prop));
                if setter_ok {
                    let bridge = ReactiveAccessorBridge {
                        class_site: acc.class_site,
                        prop: acc.prop,
                        backing_prop,
                        getter: gfid,
                        setter: acc.setter,
                        unwraps_observed,
                    };
                    bridges_by_class_prop.insert((acc.class_site, acc.prop), bridge);
                    let list = bridges_by_class.entry(acc.class_site).or_default();
                    if !list.iter().any(|b| b.prop == bridge.prop) {
                        list.push(bridge);
                    }
                }
            }
        }

        let mut by_cls_tmp: HashMap<InstId, Vec<AttachedClassAccessor>> = HashMap::new();
        let mut accessor_lookup: HashMap<AccessorKey, AccessorPair> = HashMap::new();
        for &acc in &class_accessors {
            by_cls_tmp.entry(acc.class_site).or_default().push(acc);
            if !acc.is_static && bridges_by_class_prop.contains_key(&(acc.class_site, acc.prop)) {
                continue;
            }
            if !acc.is_static {
                own_non_bridge_inst_members.insert((acc.class_site, acc.prop));
            }
            let entry = accessor_lookup
                .entry((acc.class_site, acc.is_static, acc.prop))
                .or_insert((None, None));
            if let Some(g) = acc.getter {
                entry.0 = Some(g);
            }
            if let Some(s) = acc.setter {
                entry.1 = Some(s);
            }
        }
        let accessors_by_class: HashMap<InstId, Box<[AttachedClassAccessor]>> = by_cls_tmp
            .into_iter()
            .map(|(k, v)| (k, v.into_boxed_slice()))
            .collect();

        let view_sdk = index_view_sdk_member_calls(
            module,
            lex_env,
            &view_class_sites,
            &view_related_funcs,
            &view_inst_func_owners,
            &class_super_site,
            &own_non_bridge_inst_members,
            &bridges_by_class_prop,
            &accessor_lookup,
        );

        let sdk_and_storage = index_sdk_super_and_storage(
            module,
            links,
            lex_env,
            &explicit_global_written_syms,
            &sdk_ident_carriers,
            &class_sites_ordered,
            &view_class_sites,
            sdk_lifecycle_class_sites,
            &view_related_funcs,
            &view_inst_func_owners,
            &class_super_site,
            &proto_to_cls,
            &val_cls,
            &own_non_bridge_inst_members,
            &bridges_by_class_prop,
            &accessor_lookup,
            &observed_decorator_calls,
            &carrier_insts,
            &mut wrapper_calls,
            &mut wrapper_method_calls,
        );
        for &siid in sdk_and_storage.storage_api_calls.keys() {
            wrapper_method_calls.remove(&siid);
        }
        let const_strings = &sdk_and_storage.const_strings;
        // Upgrade cross-module / `#static_initializer` `@Provide` and `@Consume` aliases!
        if has_dynamic_provide_alias {
            providers_by_alias.clear();
            has_dynamic_provide_alias = false;
            for info in provide_calls_by_inst.values_mut() {
                if info.alias == ARKUI_DYNAMIC_PROVIDE_SYM
                    && let Some(Op::Call { args, .. }) = module.inst(info.call_inst).map(|i| &i.op)
                    && let Some(&a0) = args.first()
                    && let Some(resolved_sym) = const_strings.const_string_sym(module, a0)
                {
                    info.alias = resolved_sym;
                }
                if info.alias == ARKUI_DYNAMIC_PROVIDE_SYM {
                    has_dynamic_provide_alias = true;
                }
                providers_by_alias
                    .entry(info.alias)
                    .or_default()
                    .push(*info);
            }
        }
        for (&wiid, wc) in wrapper_calls.iter_mut() {
            if wc.kind == ArkUiWrapperKind::StorageBacked
                && wc.storage_channel.is_none()
                && let Some(Op::Call { callee, args, .. }) = module.inst(wiid).map(|i| &i.op)
                && let Some(&a0) = args.first()
                && let Some(alias) = if is_nullish_val(module, a0) {
                    args.get(1)
                        .and_then(|&v| const_strings.const_string_sym(module, v))
                } else {
                    const_strings.const_string_sym(module, a0)
                }
                && let Some(ValueDef::Inst(liid)) =
                    module.value(peel_movs(module, *callee)).map(|v| v.def)
                && let Some(Op::LoadProp { name, .. }) = module.inst(liid).map(|i| &i.op)
                && module.sym.resolve(*name) == Some("initializeConsume")
            {
                wc.kind = ArkUiWrapperKind::Consume { alias };
                wc.storage_two_way = true;
            }
        }

        // 5. Identify `ViewPU` classes whose class constructor value escapes to
        //    an unknown external caller (so external code could invoke `new View(parent, params)`
        //    with arbitrary `params`).
        let mut escaped_view_classes: HashSet<InstId> = HashSet::new();
        for (fi, fd) in module.functions.iter().enumerate() {
            if fd.blocks.is_empty() {
                continue;
            }
            let _ = fi;
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    if sealed_accessor_attach_insts.contains(&iid) {
                        continue;
                    }
                    let mut used_cls_vals = Vec::new();
                    inst.op.for_each_operand(|ov| {
                        if let Some(cs) = val_cls.get(&ov) {
                            for &c in cs {
                                if view_class_sites.contains(&c)
                                    && !used_cls_vals.contains(&(ov, c))
                                {
                                    used_cls_vals.push((ov, c));
                                }
                            }
                        }
                    });
                    for (ov, cls_site) in used_cls_vals {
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
                            | Op::Switch(_) => true,
                            Op::PutLexVar { kind, .. } => {
                                *kind != LexEnvKind::Patch && !lex_env.env_ids_at(iid).is_empty()
                            }
                            Op::StoreModuleVar { .. } => links.has_multi_record_esm(),
                            Op::LoadProp { object, name } if *object == ov => {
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
                            } if *object == ov && *value != ov => !matches!(
                                module.sym.resolve(*name),
                                Some("prototype" | "__proto__")
                            ),
                            Op::DefineMethod {
                                object,
                                name,
                                func: mval,
                                ..
                            } if *object == ov && *mval != ov => !matches!(
                                module.sym.resolve(*name),
                                Some("prototype" | "__proto__")
                            ),
                            Op::DefineClass(sub) | Op::DefineSendableClass(sub)
                                if sub.heritage == Some(ov) =>
                            {
                                true
                            }
                            Op::Call {
                                callee,
                                this,
                                args,
                                kind: CallKind::New,
                            } => {
                                *callee == ov && this.is_none_or(|t| t != ov) && !args.contains(&ov)
                            }
                            Op::Call {
                                callee,
                                this,
                                args,
                                kind: CallKind::Direct | CallKind::Dynamic,
                            } if observed_decorator_calls.contains(&iid) => {
                                *callee != ov && *this != Some(ov) && args.as_slice() == [ov]
                            }
                            Op::Call {
                                callee,
                                this,
                                args,
                                kind: CallKind::Direct | CallKind::Dynamic,
                            } if matches!(
                                view_sdk.view_render_calls.get(&iid),
                                Some(ViewRenderCall::ObserveComponent {
                                    view_class: Some(vc),
                                    ..
                                }) if *vc == ov
                            ) =>
                            {
                                *callee != ov
                                    && *this != Some(ov)
                                    && args.iter().enumerate().all(|(i, &av)| av != ov || i == 1)
                            }
                            _ => false,
                        };
                        if !safe {
                            escaped_view_classes.insert(cls_site);
                        }
                    }
                }
            }
        }

        Self {
            view_class_sites,
            sdk_lifecycle_class_sites: sdk_and_storage.sdk_lifecycle_class_sites,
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
            storage_api_calls: sdk_and_storage.storage_api_calls,
            cand_local_storage_calls: sdk_and_storage.cand_local_storage_calls,
            cand_local_storage_loads: sdk_and_storage.cand_local_storage_loads,
            local_storage_method_syms: sdk_and_storage.local_storage_method_syms,
            view_local_storage_loads: sdk_and_storage.view_local_storage_loads,
            all_storage_writer_funcs: sdk_and_storage
                .all_storage_writer_funcs
                .map(Vec::into_boxed_slice),
            dyn_storage_writer_funcs: sdk_and_storage
                .dyn_storage_writer_funcs
                .map(Vec::into_boxed_slice),
            storage_writer_funcs_by_key: sdk_and_storage.storage_writer_funcs_by_key.map(|m| {
                m.into_iter()
                    .map(|(k, v)| (k, v.into_boxed_slice()))
                    .collect()
            }),
            has_any_dyn_storage_read: sdk_and_storage.has_any_dyn_storage_read,
            storage_write_site_count: sdk_and_storage.storage_write_site_count,
            dyn_storage_write_site_count: sdk_and_storage.dyn_storage_write_site_count,
            sdk_super_method_loads: sdk_and_storage.sdk_super_method_loads,
            sdk_super_method_calls: sdk_and_storage.sdk_super_method_calls,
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
            lazy_foreach_calls,
            declare_watch_calls: view_sdk.declare_watch_calls,
            view_render_calls: view_sdk.view_render_calls,
            view_param_sync_calls: view_sdk.view_param_sync_calls,
            view_this_bookkeeping_calls: view_sdk.view_this_bookkeeping_calls,
            view_cand_bookkeeping_calls: view_sdk.view_cand_bookkeeping_calls,
            view_method_loads: view_sdk.view_method_loads,
            view_bookkeeping_syms,
            view_lifecycle_methods,
            subscriber_manager_get_calls,
            subscriber_manager_noop_syms,
            on_finish_syms: on_finish_syms.into_boxed_slice(),
            data_source_method_syms: data_source_method_syms.into_boxed_slice(),
            listener_method_syms,
            const_strings: sdk_and_storage.const_strings,
        }
    }

    /// Resolve `value` to an interned constant string [`Sym`] when proven
    /// module-wide invariant (`ConstStringAnalysis` + `peel_movs_and_hole_checks`
    /// + local `Const::String` / `LoadConst` fallback; `#97`).
    #[must_use]
    #[inline]
    pub fn resolve_const_string_sym(&self, module: &Module, value: ValueId) -> Option<Sym> {
        self.const_strings.const_string_sym(module, value)
    }

    /// Whether `class_site` is an ArkUI `ViewPU` / `View` / `BaseCustomDialog` component class.
    #[must_use]
    #[inline]
    pub fn is_view_class(&self, class_site: InstId) -> bool {
        self.view_class_sites.contains(&class_site)
    }

    /// Whether `func` is a constructor, method, accessor, or lexically nested
    /// closure of an ArkUI `ViewPU` / `View` / `BaseCustomDialog` component class.
    #[must_use]
    #[inline]
    pub fn is_view_related_func(&self, func: FuncId) -> bool {
        self.view_related_funcs.contains(&func)
    }

    /// Whether `class_site` is an ArkUI component class whose constructor value escaped.
    #[must_use]
    #[inline]
    pub fn is_view_class_escaped(&self, class_site: InstId) -> bool {
        self.escaped_view_classes.contains(&class_site)
    }

    /// Look up the `DefineClass` / `DefineSendableClass` site of `ctor`.
    #[must_use]
    #[inline]
    pub fn class_site_of_ctor(&self, ctor: FuncId) -> Option<InstId> {
        self.ctor_to_class_site.get(&ctor).copied()
    }

    /// Look up a `ReactiveAccessorBridge` on `class_site` (walking internal superclasses,
    /// stopping immediately if a subclass shadows `prop` with a non-bridge accessor or method).
    #[must_use]
    pub fn bridge_for(&self, class_site: InstId, prop: Sym) -> Option<ReactiveAccessorBridge> {
        let mut cur = class_site;
        let mut visited = HashSet::new();
        while visited.len() < 64 && visited.insert(cur) {
            if let Some(&b) = self.bridges_by_class_prop.get(&(cur, prop)) {
                return Some(b);
            }
            if self.own_non_bridge_inst_members.contains(&(cur, prop)) {
                return None;
            }
            match self.class_super_site.get(&cur) {
                Some(&sup) => cur = sup,
                None => break,
            }
        }
        None
    }

    /// All `ReactiveAccessorBridge`s declared directly on `class_site`.
    #[must_use]
    pub fn bridges_of_class(&self, class_site: InstId) -> &[ReactiveAccessorBridge] {
        self.bridges_by_class
            .get(&class_site)
            .map_or(&[], Vec::as_slice)
    }

    /// Look up the reactive wrapper kind constructed at `call_inst`.
    #[must_use]
    #[inline]
    pub fn wrapper_kind(&self, call_inst: InstId) -> Option<ArkUiWrapperKind> {
        self.wrapper_calls.get(&call_inst).map(|w| w.kind)
    }

    /// Whether at least one `this.addProvidedVar(alias, ...)` site exists in the module.
    #[must_use]
    #[inline]
    pub fn has_provider_for(&self, alias: Sym) -> bool {
        self.providers_by_alias
            .get(&alias)
            .is_some_and(|v| !v.is_empty())
    }

    /// Whether any `addProvidedVar` call in the module used a non-constant alias.
    #[must_use]
    #[inline]
    pub fn has_dynamic_provide_alias(&self) -> bool {
        self.has_dynamic_provide_alias
    }

    /// Whether `call_inst` is an `@Observed` / `@ObservedV2` class decorator call.
    #[must_use]
    #[inline]
    pub fn is_observed_decorator_call(&self, call_inst: InstId) -> bool {
        self.observed_decorator_calls.contains(&call_inst)
    }

    /// Whether `call_inst` is a root page registration (`loadDocument` / `registerNamedRoute`).
    #[must_use]
    #[inline]
    pub fn is_root_registration_call(&self, call_inst: InstId) -> bool {
        self.root_registration_calls.contains(&call_inst)
    }

    /// Whether `func` is a zero-arg route factory closure passed to `registerNamedRoute`.
    #[must_use]
    #[inline]
    pub fn is_route_factory_func(&self, func: FuncId) -> bool {
        self.route_factory_funcs.contains(&func)
    }

    /// Whether `call_inst` is `ets_loader`'s synthetic `Reflect.set(ViewPU.prototype, "finalizeConstruction", ...)`.
    #[must_use]
    #[inline]
    pub fn is_polyfill_reflect_set(&self, call_inst: InstId) -> bool {
        self.polyfill_reflect_set_calls.contains(&call_inst)
    }

    pub(crate) fn wrapper_call(&self, call_inst: InstId) -> Option<WrapperCallSite> {
        self.wrapper_calls.get(&call_inst).copied()
    }

    pub(crate) fn wrapper_calls_iter(
        &self,
    ) -> impl Iterator<Item = (InstId, WrapperCallSite)> + '_ {
        self.wrapper_calls.iter().map(|(&k, &v)| (k, v))
    }

    pub(crate) fn provide_call(&self, call_inst: InstId) -> Option<ProvideCallSite> {
        self.provide_calls_by_inst.get(&call_inst).copied()
    }

    pub(crate) fn providers_for(&self, alias: Sym) -> &[ProvideCallSite] {
        self.providers_by_alias
            .get(&alias)
            .map_or(&[], Vec::as_slice)
    }

    pub(crate) fn all_providers(&self) -> &BTreeMap<Sym, Vec<ProvideCallSite>> {
        &self.providers_by_alias
    }

    pub(crate) fn wrapper_method_call(&self, call_inst: InstId) -> Option<WrapperMethodSite> {
        self.wrapper_method_calls.get(&call_inst).copied()
    }

    pub(crate) fn wrapper_method_calls_iter(
        &self,
    ) -> impl Iterator<Item = (InstId, WrapperMethodSite)> + '_ {
        self.wrapper_method_calls.iter().map(|(&k, &v)| (k, v))
    }

    pub(crate) fn wrapper_method_load_recv(&self, load_inst: InstId) -> Option<ValueId> {
        self.wrapper_method_loads.get(&load_inst).copied()
    }

    pub(crate) fn get_raw_object_arg(&self, call_inst: InstId) -> Option<ValueId> {
        self.get_raw_object_calls.get(&call_inst).copied()
    }

    pub(crate) fn class_accessors(&self) -> &[AttachedClassAccessor] {
        &self.class_accessors
    }

    #[inline]
    pub(crate) fn accessors_of_class(&self, class_site: InstId) -> &[AttachedClassAccessor] {
        self.accessors_by_class
            .get(&class_site)
            .map_or(&[], Box::as_ref)
    }

    #[inline]
    pub(crate) fn non_bridge_accessor_on(
        &self,
        class_site: InstId,
        is_static: bool,
        prop: Sym,
    ) -> Option<(Option<FuncId>, Option<FuncId>)> {
        self.accessor_lookup
            .get(&(class_site, is_static, prop))
            .copied()
    }

    pub(crate) fn is_sealed_accessor_attach(&self, inst: InstId) -> bool {
        self.sealed_accessor_attach_insts.contains(&inst)
    }

    #[inline]
    pub(crate) fn has_own_non_bridge_inst_member(&self, class_site: InstId, prop: Sym) -> bool {
        self.own_non_bridge_inst_members
            .contains(&(class_site, prop))
    }

    #[inline]
    pub(crate) fn animate_to_call(&self, call_inst: InstId) -> Option<(ValueId, ValueId)> {
        self.animate_to_calls.get(&call_inst).copied()
    }

    #[inline]
    pub(crate) fn lazy_foreach_call(&self, call_inst: InstId) -> Option<&LazyForEachCall> {
        self.lazy_foreach_calls.get(&call_inst)
    }

    #[inline]
    pub(crate) fn on_finish_syms(&self) -> &[Sym] {
        &self.on_finish_syms
    }

    #[inline]
    pub(crate) fn data_source_method_syms(&self) -> &[(Sym, DataSourceMethodKind)] {
        &self.data_source_method_syms
    }

    #[inline]
    pub(crate) fn is_listener_method_sym(&self, sym: Sym) -> bool {
        self.listener_method_syms.contains(&sym)
    }

    #[inline]
    pub(crate) fn is_direct_sdk_view_class(&self, class_site: InstId) -> bool {
        self.view_class_sites.contains(&class_site)
            && !self.class_super_site.contains_key(&class_site)
    }

    #[inline]
    pub(crate) fn is_direct_sdk_lifecycle_class(&self, class_site: InstId) -> bool {
        self.sdk_lifecycle_class_sites.contains(&class_site)
            && !self.class_super_site.contains_key(&class_site)
    }

    #[inline]
    pub(crate) fn is_direct_sdk_base_class(&self, class_site: InstId) -> bool {
        self.is_direct_sdk_view_class(class_site) || self.is_direct_sdk_lifecycle_class(class_site)
    }

    #[inline]
    pub(crate) fn is_sdk_base_subclass(&self, class_site: InstId) -> bool {
        self.view_class_sites.contains(&class_site)
            || self.sdk_lifecycle_class_sites.contains(&class_site)
    }

    #[inline]
    pub(crate) fn is_sdk_super_method_load(&self, load_inst: InstId) -> bool {
        self.sdk_super_method_loads.contains(&load_inst)
    }

    #[inline]
    pub(crate) fn sdk_super_method_call(&self, call_inst: InstId) -> Option<bool> {
        self.sdk_super_method_calls.get(&call_inst).copied()
    }

    #[inline]
    pub(crate) fn storage_api_call(&self, call_inst: InstId) -> Option<StorageApiCall> {
        self.storage_api_calls.get(&call_inst).copied()
    }

    #[inline]
    pub(crate) fn is_storage_api_call(&self, call_inst: InstId) -> bool {
        self.storage_api_calls.contains_key(&call_inst)
    }

    #[inline]
    pub(crate) fn is_new_local_storage_call(&self, call_inst: InstId) -> bool {
        matches!(
            self.storage_api_calls.get(&call_inst),
            Some(StorageApiCall::NewLocalStorage { .. })
        )
    }

    #[inline]
    pub(crate) fn cand_local_storage_call(
        &self,
        call_inst: InstId,
    ) -> Option<CandLocalStorageCall> {
        self.cand_local_storage_calls.get(&call_inst).copied()
    }

    #[inline]
    pub(crate) fn cand_local_storage_load_recv(&self, load_inst: InstId) -> Option<ValueId> {
        self.cand_local_storage_loads.get(&load_inst).copied()
    }

    #[inline]
    pub(crate) fn is_local_storage_method_sym(&self, sym: Sym) -> bool {
        self.local_storage_method_syms.contains(&sym)
    }

    #[inline]
    pub(crate) fn is_view_local_storage_load(&self, load_inst: InstId) -> bool {
        self.view_local_storage_loads.contains(&load_inst)
    }

    #[inline]
    pub(crate) fn all_storage_writer_funcs(&self, ch: StorageChannel) -> &[FuncId] {
        &self.all_storage_writer_funcs[ch.idx()]
    }

    #[inline]
    pub(crate) fn dyn_storage_writer_funcs(&self, ch: StorageChannel) -> &[FuncId] {
        &self.dyn_storage_writer_funcs[ch.idx()]
    }

    #[inline]
    pub(crate) fn storage_writer_funcs_for_key(&self, ch: StorageChannel, key: Sym) -> &[FuncId] {
        self.storage_writer_funcs_by_key[ch.idx()]
            .get(&key)
            .map_or(&[], Box::as_ref)
    }

    #[inline]
    pub(crate) fn has_any_dyn_storage_read(&self, ch: StorageChannel) -> bool {
        self.has_any_dyn_storage_read[ch.idx()]
    }

    #[inline]
    pub(crate) fn storage_write_site_count(&self, ch: StorageChannel) -> usize {
        self.storage_write_site_count[ch.idx()]
    }

    #[inline]
    pub(crate) fn dyn_storage_write_site_count(&self, ch: StorageChannel) -> usize {
        self.dyn_storage_write_site_count[ch.idx()]
    }

    pub(crate) fn dyn_storage_write_pressure(
        &self,
        ch: StorageChannel,
        base: &crate::callgraph::CallGraph,
    ) -> usize {
        use crate::dataflow::ifds::CallGraphOracle;
        let caller_sum: usize = self
            .dyn_storage_writer_funcs(ch)
            .iter()
            .map(|&wf| base.callers_of(wf).len().max(1))
            .sum();
        caller_sum.saturating_add(self.dyn_storage_write_site_count(ch))
    }

    #[inline]
    pub(crate) fn class_super_of(&self, class_site: InstId) -> Option<InstId> {
        self.class_super_site.get(&class_site).copied()
    }

    #[inline]
    pub(crate) fn declare_watch_call(&self, call_inst: InstId) -> Option<DeclareWatchCall> {
        self.declare_watch_calls.get(&call_inst).copied()
    }

    #[inline]
    pub(crate) fn view_render_call(&self, call_inst: InstId) -> Option<&ViewRenderCall> {
        self.view_render_calls.get(&call_inst)
    }

    #[inline]
    pub(crate) fn view_param_sync_call(&self, call_inst: InstId) -> Option<ViewParamSyncCall> {
        self.view_param_sync_calls.get(&call_inst).copied()
    }

    #[inline]
    pub(crate) fn is_view_this_bookkeeping_call(&self, call_inst: InstId) -> bool {
        self.view_this_bookkeeping_calls.contains(&call_inst)
    }

    #[inline]
    pub(crate) fn is_view_cand_bookkeeping_call(&self, call_inst: InstId) -> bool {
        self.view_cand_bookkeeping_calls.contains(&call_inst)
    }

    #[inline]
    pub(crate) fn is_view_bookkeeping_sym(&self, sym: Sym) -> bool {
        self.view_bookkeeping_syms.contains(&sym)
    }

    #[inline]
    pub(crate) fn view_hierarchy_defines_member(&self, class_site: InstId, prop: Sym) -> bool {
        view_hierarchy_defines_member_in(
            class_site,
            prop,
            &self.class_super_site,
            &self.own_non_bridge_inst_members,
            &self.bridges_by_class_prop,
            &self.accessor_lookup,
        )
    }

    #[inline]
    pub(crate) fn view_method_load_recv(&self, load_inst: InstId) -> Option<ValueId> {
        self.view_method_loads.get(&load_inst).copied()
    }

    #[inline]
    pub(crate) fn is_subscriber_manager_get_call(&self, call_inst: InstId) -> bool {
        self.subscriber_manager_get_calls.contains(&call_inst)
    }

    #[inline]
    pub(crate) fn is_subscriber_manager_noop_sym(&self, sym: Sym) -> bool {
        self.subscriber_manager_noop_syms.contains(&sym)
    }

    #[inline]
    pub(crate) fn is_indirect_callback_call(&self, call_inst: InstId) -> bool {
        self.animate_to_calls.contains_key(&call_inst)
            || self.lazy_foreach_calls.contains_key(&call_inst)
            || self.declare_watch_calls.contains_key(&call_inst)
            || self.view_render_calls.contains_key(&call_inst)
    }

    pub(crate) fn view_lifecycle_methods_of(&self, class_site: InstId) -> Vec<(FuncId, bool)> {
        let mut out: Vec<(FuncId, bool)> = Vec::new();
        let mut shadowed_syms: HashSet<Sym> = HashSet::new();
        let mut cur = class_site;
        let mut visited = HashSet::new();
        while visited.len() < 32 && visited.insert(cur) {
            if let Some(list) = self.view_lifecycle_methods.get(&cur) {
                for &(sym, mfid, takes_params) in list {
                    if !shadowed_syms.contains(&sym) && !out.iter().any(|&(f, _)| f == mfid) {
                        out.push((mfid, takes_params));
                    }
                }
                for &(sym, _, _) in list {
                    shadowed_syms.insert(sym);
                }
            }
            match self.class_super_site.get(&cur) {
                Some(&sup) => cur = sup,
                None => break,
            }
        }
        out
    }
}
