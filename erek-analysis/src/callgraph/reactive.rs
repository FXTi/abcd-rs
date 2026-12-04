//! Engine-neutral pre-indexed reactive component, prototype accessor, wrapper
//! cell, context provider/consumer, and storage channel model (`ADR-26` §3).
//!
//! [`ReactiveModelIndex`] is a 100% monomorphic (`0` `dyn Trait`) dense lookup
//! table consumed by `ClassHierarchyIndex`, [`super::ClosedDispatchIndex`],
//! and Rung-2 PTA (`crate::dataflow::pta`).
//!
//! - By default, [`ReactiveModelIndex::from_es_accessors`] harvests standard
//!   ECMAScript `DefineClass` / `DefineSendableClass` inline getters/setters
//!   and `Cls.prototype` / `Cls` `DefineGetterSetterByValue` accessor attachments.
//! - External domain crates populate the reactive wrapper, context channel,
//!   and storage channel tables directly without introducing framework
//!   identifiers or virtual dispatch into `erek-analysis`.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use erek_ir::{
    CallKind, ClassId, Const, FuncId, FunctionKind, InstId, LexEnvKind, LitMethodKind, Module, Op,
    Sym, ValueDef, ValueId,
};

use crate::dataflow::callable::{ParamBinding, classify_dyn_prop_key, param_binding};
use crate::dataflow::const_strings::{
    AccessorKey, AccessorPair, ConstStringAnalysis, is_definitely_pure_primitive_val,
    is_nullish_val, peel_movs_and_hole_checks,
};
use crate::dataflow::heap::{FieldKey, peel_movs};
use crate::dataflow::lex_env::StaticLexEnvIndex;
use crate::module_link::{ModuleLinkTable, ModuleSlotRef};

/// Sentinel [`Sym`] representing dynamic (non-constant-string) context channel
/// provider aliases in Rung-2 PTA so dynamic providers flow through a dedicated
/// wildcard channel rather than collapsing unrelated consumers to `Obj::Unknown`.
pub const DYNAMIC_CONTEXT_CHANNEL_SYM: Sym = Sym::new(u32::MAX);

/// Dense identifier for an application-level or instance-scoped key-value
/// storage or event channel domain (`0..4`).
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ChannelDomain {
    /// Primary singleton/global storage channel domain (`0`, e.g. OHOS `AppStorage`).
    Domain0 = 0,
    /// Secondary handle/scoped storage channel domain (`1`, e.g. OHOS `LocalStorage`).
    Domain1 = 1,
    /// Tertiary framework event/storage channel domain (`2`, e.g. RN `DeviceEventEmitter`).
    Domain2 = 2,
    /// Quaternary handle/scoped storage channel domain (`3`, e.g. RN `MMKV`).
    Domain3 = 3,
}

impl ChannelDomain {
    /// Total number of pre-indexed disjoint channel domains (`4`).
    pub const COUNT: usize = 4;

    /// Primary singleton/global storage channel domain (`0`).
    pub const DOMAIN_0: Self = Self::Domain0;

    /// Secondary handle/scoped storage channel domain (`1`).
    pub const DOMAIN_1: Self = Self::Domain1;

    /// Tertiary framework event/storage channel domain (`2`).
    pub const DOMAIN_2: Self = Self::Domain2;

    /// Quaternary handle/scoped storage channel domain (`3`).
    pub const DOMAIN_3: Self = Self::Domain3;

    /// Ordered array of all pre-indexed channel domains.
    pub const ALL: [Self; 4] = [Self::Domain0, Self::Domain1, Self::Domain2, Self::Domain3];

    /// Zero-based dense array index (`0..ChannelDomain::COUNT`).
    #[must_use]
    #[inline]
    pub const fn idx(self) -> usize {
        self as usize
    }
}

/// Threshold policy controlling when Rung-2 PTA switches catch-all or dynamic-key
/// storage channel writes to O(1) lazy canary objects.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelCanaryPolicy {
    /// Maximum exact catch-all write sites per domain before activating the catch-all canary.
    pub max_exact_catchall_writes: usize,
    /// Maximum exact dynamic-key write pressure per domain before activating the wildcard canary.
    pub max_exact_wildcard_writes: usize,
}

impl Default for ChannelCanaryPolicy {
    fn default() -> Self {
        Self {
            max_exact_catchall_writes: 64,
            max_exact_wildcard_writes: 8,
        }
    }
}

/// Classification of a reactive wrapper cell constructed at a call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReactiveWrapperKind {
    /// Component-local reactive state wrapper cell.
    ObservedLocal,
    /// One-way parent-to-child synced reactive wrapper cell.
    SynchedOneWay,
    /// Two-way bidirectional parent-child reactive wrapper cell.
    SynchedTwoWay,
    /// Nested observed-object reference wrapper cell.
    SynchedObjectLink,
    /// Context-provided reactive wrapper cell bound to `alias`.
    ContextConsume {
        /// Interned provider/consumer alias symbol.
        alias: Sym,
    },
    /// Storage-channel-backed reactive wrapper cell.
    ChannelBacked,
}

/// Prototype getter/setter bridge forwarding `this.<prop>` to
/// `this.<backing_prop>.get()` / `this.<backing_prop>.set(v)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReactiveAccessorBridge {
    /// Defining `Op::DefineClass` / `Op::DefineSendableClass` site.
    pub class_site: InstId,
    /// Public property name.
    pub prop: Sym,
    /// Backing wrapper field on `this`.
    pub backing_prop: Sym,
    /// Getter function body.
    pub getter: FuncId,
    /// Optional setter function body.
    pub setter: Option<FuncId>,
    /// Whether the getter unwraps raw proxy objects on read.
    pub unwraps_observed: bool,
}

/// Indexed reactive wrapper creation call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WrapperCallSite {
    /// Enclosing function containing the call site.
    pub func: FuncId,
    /// Reactive wrapper category.
    pub kind: ReactiveWrapperKind,
    /// Optional initial value SSA operand.
    pub init_arg: Option<ValueId>,
    /// Optional backing [`ChannelDomain`] when `kind == ReactiveWrapperKind::ChannelBacked`.
    pub channel_domain: Option<ChannelDomain>,
    /// Optional raw key operand when backed by a storage channel.
    pub channel_key_val: Option<ValueId>,
    /// Optional resolved constant-string key symbol when backed by a storage channel.
    pub channel_key: Option<Sym>,
    /// Whether writes through the wrapper propagate back to its parent/channel.
    pub channel_two_way: bool,
}

/// Indexed context-channel provider registration site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ContextProvideSite {
    /// Call instruction site.
    pub call_inst: InstId,
    /// Enclosing function.
    pub func: FuncId,
    /// Resolved alias symbol (or [`DYNAMIC_CONTEXT_CHANNEL_SYM`] when dynamic).
    pub alias: Sym,
    /// Provided wrapper or value operand.
    pub value: ValueId,
}

/// Operation performed by a method call on a reactive wrapper cell (`w.get()`, `w.set(v)`, …).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WrapperMethodOp {
    /// Read the wrapped value (`get` / `getUnmonitored`).
    Get,
    /// Overwrite the wrapped value (`set(v)` / `reset(v)`).
    Set(ValueId),
    /// Pure bookkeeping lifecycle no-op returning `undefined`/primitive.
    LifecycleNoop,
}

/// Indexed candidate reactive wrapper method call (`recv.<op>(...)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WrapperMethodSite {
    /// Enclosing function.
    pub func: FuncId,
    /// Property-load instruction producing the callee.
    pub load_inst: InstId,
    /// Peeled receiver SSA value.
    pub recv: ValueId,
    /// Wrapper method operation.
    pub op: WrapperMethodOp,
}

/// Attached getter/setter record on a `DefineClass` / `DefineSendableClass` site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AttachedClassAccessor {
    /// Explicit `Op::DefineGetterSetterByValue` instruction (`None` for inline `DefineClass` members).
    pub attach_inst: Option<InstId>,
    /// Defining class instruction site.
    pub class_site: InstId,
    /// `true` when attached to the constructor (`static`), `false` when attached to `prototype`.
    pub is_static: bool,
    /// Property name symbol.
    pub prop: Sym,
    /// Optional getter function body.
    pub getter: Option<FuncId>,
    /// Optional setter function body.
    pub setter: Option<FuncId>,
}

/// Indexed data-source iteration call site (`dataSource` + item/key generator callbacks).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DataSourceIterCall {
    /// Data-source object operand.
    pub data_source: ValueId,
    /// Item/key generator callback operands.
    pub generators: Box<[ValueId]>,
}

/// Method role on a reactive data-source object consumed by [`DataSourceIterCall`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DataSourceMethodKind {
    /// Returns an element for a given index (`getData(idx)`).
    GetData,
    /// Returns an integer element count (`totalCount()`).
    TotalCount,
    /// Receives a framework data-change listener proxy (`registerDataChangeListener(listener)`).
    RegisterListener,
    /// Detaches a framework data-change listener proxy (`unregisterDataChangeListener(listener)`).
    UnregisterListener,
}

/// Indexed property-watch registration call (`recv.<watch>(prop, cb)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeclareWatchCall {
    /// Peeled component `this` receiver operand.
    pub recv: ValueId,
    /// Watch callback name or closure operand.
    pub cb: ValueId,
}

/// Indexed reactive component render-closure call site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ViewRenderCall {
    /// Component creation render closure (`cb(elmtId, isInitialRender)`) with optional child class.
    ObserveComponent {
        /// Render callback operand.
        cb: ValueId,
        /// Optional child component constructor operand.
        view_class: Option<ValueId>,
    },
    /// Conditional branch update closure (`cb()`).
    IfElseBranch {
        /// Branch callback operand.
        cb: ValueId,
    },
    /// Array iteration update call (`arr` elements passed to `generators`).
    ForEachUpdate {
        /// Source array operand.
        arr: ValueId,
        /// Item/key generator closures.
        generators: Box<[ValueId]>,
    },
}

/// Indexed reactive parameter synchronization call (`recv.initParam(prop, value)` / `updateParam`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ViewParamSyncCall {
    /// Component receiver operand.
    pub recv: ValueId,
    /// Resolved constant property symbol (`None` when dynamic).
    pub prop: Option<Sym>,
    /// Assigned parameter value operand.
    pub value: ValueId,
}

/// Statically classified storage-channel API call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChannelApiCall {
    /// Write `value` into `(domain, key)` (`None` = dynamic wildcard key).
    Write {
        /// Target storage channel domain.
        domain: ChannelDomain,
        /// Optional resolved constant key symbol.
        key: Option<Sym>,
        /// Written value operand.
        value: ValueId,
    },
    /// Read from `(domain, key)` (`None` = catch-all read across all keys in `domain`).
    Read {
        /// Source storage channel domain.
        domain: ChannelDomain,
        /// Optional resolved constant key symbol.
        key: Option<Sym>,
    },
    /// Obtain a shared storage-handle object bound to `domain`.
    SharedHandle {
        /// Bound storage channel domain.
        domain: ChannelDomain,
    },
    /// Allocate a storage-handle instance bound to `domain` with optional initial property bag.
    NewHandle {
        /// Bound storage channel domain.
        domain: ChannelDomain,
        /// Optional initial object operand whose properties seed `domain`.
        init_obj: Option<ValueId>,
    },
    /// Returns an iterator/array of string keys without yielding user heap objects.
    Keys,
    /// Pure boolean/number/void query or deletion (`has`, `delete`, `clear`, `size`).
    PrimitiveNoop,
}

/// Operation performed by a candidate dynamic storage-handle method call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CandChannelOp {
    /// Write `value` into `key` (`None` = dynamic wildcard key).
    Write {
        /// Optional resolved constant key symbol.
        key: Option<Sym>,
        /// Written value operand.
        value: ValueId,
    },
    /// Read from `key` (`None` = catch-all read).
    Read {
        /// Optional resolved constant key symbol.
        key: Option<Sym>,
    },
    /// Create a storage-backed reactive wrapper cell for `key`.
    Wrapper {
        /// Optional resolved constant key symbol.
        key: Option<Sym>,
        /// Optional default/initial value operand.
        init_arg: Option<ValueId>,
        /// Whether wrapper mutations write back to the channel.
        two_way: bool,
    },
    /// Returns string keys only.
    Keys,
    /// Returns a primitive/void result without escaping heap arguments.
    PrimitiveNoop,
}

/// Candidate `recv.<method>(...)` call site resolved dynamically when `recv`
/// flows a storage-handle object in Rung-2 PTA.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CandChannelHandleCall {
    /// Enclosing function.
    pub func: FuncId,
    /// Target storage channel domain when `recv` is a handle of this domain.
    pub domain: ChannelDomain,
    /// Property-load instruction producing the callee.
    pub load_inst: InstId,
    /// Peeled receiver SSA value.
    pub recv: ValueId,
    /// Invoked method symbol.
    pub method_sym: Sym,
    /// Storage operation kind.
    pub op: CandChannelOp,
}

/// Whole-module pre-indexed reactive model consumed monomorphically (`0` `dyn Trait`)
/// by call-graph, closed-dispatch, and Rung-2 pointer analysis (`ADR-26` §3).
#[derive(Clone, Debug, Default)]
pub struct ReactiveModelIndex {
    /// `DefineClass` / `DefineSendableClass` sites extending a reactive view base class.
    pub reactive_view_classes: HashSet<InstId>,
    /// `DefineClass` / `DefineSendableClass` sites extending an external host lifecycle base class.
    pub sdk_lifecycle_classes: HashSet<InstId>,
    /// `DefineClass` / `DefineSendableClass` sites decorated as reactive observed models.
    pub observed_classes: HashSet<InstId>,
    /// Constructors, methods, accessors, and nested closures belonging to `reactive_view_classes`.
    pub view_related_funcs: HashSet<FuncId>,
    /// Subset of `reactive_view_classes` whose constructor value escapes to unknown callers.
    pub escaped_view_classes: HashSet<InstId>,
    /// Constructor `FuncId` → defining `DefineClass` / `DefineSendableClass` site.
    pub ctor_to_class_site: HashMap<FuncId, InstId>,
    /// Internal subclass `DefineClass` site → internal superclass `DefineClass` site.
    pub class_super_site: HashMap<InstId, InstId>,
    /// `(class_site, public_prop)` → [`ReactiveAccessorBridge`].
    pub bridges_by_class_prop: HashMap<(InstId, Sym), ReactiveAccessorBridge>,
    /// `class_site` → ordered [`ReactiveAccessorBridge`] list.
    pub bridges_by_class: BTreeMap<InstId, Vec<ReactiveAccessorBridge>>,
    /// `(class_site, prop)` pairs defining an own non-bridge instance method or accessor.
    pub own_non_bridge_inst_members: HashSet<(InstId, Sym)>,
    /// All inline and prototype/static `DefineGetterSetterByValue` class accessors.
    pub class_accessors: Vec<AttachedClassAccessor>,
    /// `class_site` → slice of [`AttachedClassAccessor`] entries.
    pub accessors_by_class: HashMap<InstId, Box<[AttachedClassAccessor]>>,
    /// `(class_site, is_static, prop)` → non-bridge `(getter, setter)` pair.
    pub accessor_lookup: HashMap<AccessorKey, AccessorPair>,
    /// `DefineGetterSetterByValue` instructions proven to attach sealed class accessors.
    pub sealed_accessor_attach_insts: HashSet<InstId>,
    /// Call site → [`WrapperCallSite`].
    pub wrapper_calls: BTreeMap<InstId, WrapperCallSite>,
    /// Call site → statically resolved [`ChannelApiCall`].
    pub channel_api_calls: BTreeMap<InstId, ChannelApiCall>,
    /// Call site → candidate dynamic [`CandChannelHandleCall`].
    pub cand_channel_handle_calls: BTreeMap<InstId, CandChannelHandleCall>,
    /// `LoadProp` site → peeled receiver `ValueId` for candidate handle method calls.
    pub cand_channel_handle_loads: HashMap<InstId, ValueId>,
    /// Method name symbols belonging to storage-handle APIs.
    pub channel_handle_method_syms: HashSet<Sym>,
    /// `LoadProp` sites loading an instance-bound storage handle on a reactive view (`InstId -> ChannelDomain`).
    pub view_channel_handle_loads: HashMap<InstId, ChannelDomain>,
    /// Per-domain list of functions performing any write (static or dynamic key) to that domain.
    pub all_channel_writer_funcs: [Box<[FuncId]>; ChannelDomain::COUNT],
    /// Per-domain list of functions performing dynamic-key writes to that domain.
    pub dyn_channel_writer_funcs: [Box<[FuncId]>; ChannelDomain::COUNT],
    /// Per-domain map `key_sym -> writer functions` for constant-key channel writes.
    pub channel_writer_funcs_by_key: [HashMap<Sym, Box<[FuncId]>>; ChannelDomain::COUNT],
    /// Per-domain flag indicating at least one dynamic/catch-all read exists in the module.
    pub has_any_dyn_channel_read: [bool; ChannelDomain::COUNT],
    /// Per-domain total static + dynamic write site count.
    pub channel_write_site_count: [usize; ChannelDomain::COUNT],
    /// Per-domain dynamic-key write site count.
    pub dyn_channel_write_site_count: [usize; ChannelDomain::COUNT],
    /// `Op::LoadSuper` instructions targeting known external SDK base methods.
    pub sdk_super_method_loads: HashSet<InstId>,
    /// `super.<method>(...)` call sites on known external SDK bases (`true` = returns `this`/primitive).
    pub sdk_super_calls: HashMap<InstId, bool>,
    /// Call site → [`ContextProvideSite`].
    pub provide_calls_by_inst: BTreeMap<InstId, ContextProvideSite>,
    /// Provider alias `Sym` → [`ContextProvideSite`] list.
    pub providers_by_alias: BTreeMap<Sym, Vec<ContextProvideSite>>,
    /// Whether any context provider registration had a non-constant alias.
    pub has_dynamic_provide_alias: bool,
    /// Call site → [`WrapperMethodSite`].
    pub wrapper_method_calls: BTreeMap<InstId, WrapperMethodSite>,
    /// `LoadProp` site → peeled receiver `ValueId` for candidate wrapper method calls.
    pub wrapper_method_loads: HashMap<InstId, ValueId>,
    /// Call site → inner argument `ValueId` for raw-proxy unwrapping helpers.
    pub get_raw_object_calls: BTreeMap<InstId, ValueId>,
    /// Identity class-decorator call sites (`Cls2 = Decorator(Cls)`).
    pub observed_decorator_calls: HashSet<InstId>,
    /// Root component registration call sites (`loadDocument(new Page(...))`, …).
    pub root_registration_calls: HashSet<InstId>,
    /// Zero-arg route factory functions invoked by router registrations.
    pub route_factory_funcs: HashSet<FuncId>,
    /// Harmless compiler-emitted prototype polyfill `Reflect.set` call sites.
    pub polyfill_reflect_set_calls: HashSet<InstId>,
    /// Immediate callback-invoking animation/transition helpers (`call_inst -> (param_obj, cb)`).
    pub animate_to_calls: HashMap<InstId, (ValueId, ValueId)>,
    /// Data-source iteration call sites (`call_inst -> DataSourceIterCall`).
    pub data_source_calls: HashMap<InstId, DataSourceIterCall>,
    /// Property-watch registration call sites (`call_inst -> DeclareWatchCall`).
    pub declare_watch_calls: HashMap<InstId, DeclareWatchCall>,
    /// Reactive render-closure call sites (`call_inst -> ViewRenderCall`).
    pub view_render_calls: HashMap<InstId, ViewRenderCall>,
    /// Reactive parameter-sync call sites (`call_inst -> ViewParamSyncCall`).
    pub view_param_sync_calls: HashMap<InstId, ViewParamSyncCall>,
    /// Confirmed void/primitive bookkeeping calls on reactive component `this`.
    pub bookkeeping_calls: HashSet<InstId>,
    /// Candidate dynamic bookkeeping calls resolved when the receiver is a reactive component.
    pub cand_bookkeeping_calls: HashSet<InstId>,
    /// `LoadProp` site → peeled receiver `ValueId` for reactive view SDK method loads.
    pub view_method_loads: HashMap<InstId, ValueId>,
    /// Method symbols recognized as pure reactive component bookkeeping no-ops.
    pub bookkeeping_syms: HashSet<Sym>,
    /// `class_site` → `(method_sym, func_id, takes_params_obj)` lifecycle methods on reactive views.
    pub view_lifecycle_methods: HashMap<InstId, Vec<(Sym, FuncId, bool)>>,
    /// Call sites returning the singleton subscriber-registry object.
    pub subscriber_registry_get_calls: HashSet<InstId>,
    /// Pure no-op method symbols on the singleton subscriber-registry object.
    pub subscriber_registry_noop_syms: HashSet<Sym>,
    /// Interned `onFinish` callback property symbols for `animate_to_calls`.
    pub on_finish_syms: Box<[Sym]>,
    /// Interned `(method_sym, DataSourceMethodKind)` pairs for `data_source_calls`.
    pub data_source_method_syms: Box<[(Sym, DataSourceMethodKind)]>,
    /// Interned listener callback method symbols on data-change listener proxies.
    pub listener_method_syms: HashSet<Sym>,
    /// Host-injected instance property symbols excluded from closed-field provenance.
    pub host_injected_inst_props: HashSet<Sym>,
    /// Prototype/instance property symbols potentially defined by `sdk_lifecycle_classes` bases.
    pub host_lifecycle_base_props: HashSet<Sym>,
    /// Additional unharnessed component entry functions marked externally invocable when no harness is present.
    pub lifecycle_entry_funcs: Vec<FuncId>,
    /// Whole-module constant-string carrier table.
    pub const_strings: ConstStringAnalysis,
}

impl ReactiveModelIndex {
    /// Harvest standard ECMAScript `DefineClass` / `DefineSendableClass` inline
    /// getters/setters, `Cls.prototype` / `Cls` `DefineGetterSetterByValue`
    /// attachments, internal class inheritance, and [`ConstStringAnalysis`].
    #[must_use]
    pub fn from_es_accessors(module: &Module) -> Self {
        let links = ModuleLinkTable::build(module);
        let lex_env = StaticLexEnvIndex::build(module, &links);
        Self::from_es_accessors_with_links_and_lex_env(module, &links, &lex_env)
    }

    /// Harvest standard ECMAScript class inheritance, accessors, and
    /// [`ConstStringAnalysis`] reusing prebuilt `links` and `lex_env`.
    #[must_use]
    pub fn from_es_accessors_with_links_and_lex_env(
        module: &Module,
        links: &ModuleLinkTable,
        lex_env: &StaticLexEnvIndex,
    ) -> Self {
        let mut idx = Self::from_es_accessors_only(module, links, lex_env);
        idx.const_strings = ConstStringAnalysis::build_with_lex_env(
            module,
            links,
            lex_env,
            &idx.class_super_site,
            &idx.accessor_lookup,
            &idx.observed_decorator_calls,
        );
        idx
    }

    /// Harvest standard ECMAScript class inheritance and accessors without
    /// running [`ConstStringAnalysis`] (used by [`ConstStringAnalysis::build`]
    /// and external model builders before running constant-string analysis).
    #[must_use]
    pub fn from_es_accessors_only(
        module: &Module,
        links: &ModuleLinkTable,
        lex_env: &StaticLexEnvIndex,
    ) -> Self {
        let mut class_sites_ordered: Vec<(InstId, FuncId, FuncId, Option<ValueId>)> = Vec::new();
        let mut ctor_to_class_site: HashMap<FuncId, InstId> = HashMap::new();
        let mut val_cls: HashMap<ValueId, Vec<InstId>> = HashMap::new();
        let mut lex_cls: HashMap<(u32, u16), Vec<InstId>> = HashMap::new();
        let mut mod_cls: HashMap<ModuleSlotRef, Vec<InstId>> = HashMap::new();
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
                            ctor_to_class_site.entry(cls.ctor).or_insert(iid);
                            if let Some(r) = inst.result {
                                val_cls.insert(r, vec![iid]);
                            }
                        }
                        Op::Mov { .. }
                        | Op::ThrowUndefinedIfHole { .. }
                        | Op::ThrowUndefinedIfHoleWithName { .. }
                        | Op::Phi { .. }
                        | Op::PutLexVar { .. }
                        | Op::GetLexVar { .. }
                        | Op::StoreModuleVar { .. }
                        | Op::LoadModuleVar { .. } => {
                            carrier_insts.push((fd.class_id, iid));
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
                        _ => {}
                    }
                }
            }
        }

        let mut class_super_site: HashMap<InstId, InstId> = HashMap::new();
        for &(cls_site, _enc_fid, _ctor, heritage) in &class_sites_ordered {
            let Some(hv) = heritage else { continue };
            let phv = peel_movs_and_hole_checks(module, hv);
            if let Some(cs) = val_cls.get(&hv).or_else(|| val_cls.get(&phv))
                && let [sup_site] = cs.as_slice()
                && *sup_site != cls_site
            {
                class_super_site.insert(cls_site, *sup_site);
            }
        }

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

        for &(cls_site, _enc_fid, _ctor, _heritage) in &class_sites_ordered {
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
                        Op::DefineMethod { object, name, .. }
                        | Op::StoreProp { object, name, .. }
                        | Op::StoreOwnPropName { object, name, .. } => {
                            let pobj = peel_movs(module, *object);
                            if let Some(&cls_site) =
                                proto_to_cls.get(object).or_else(|| proto_to_cls.get(&pobj))
                            {
                                own_non_bridge_inst_members.insert((cls_site, *name));
                            }
                        }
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
                        _ => {}
                    }
                }
            }
        }

        let mut model = Self {
            ctor_to_class_site,
            class_super_site,
            own_non_bridge_inst_members,
            class_accessors,
            sealed_accessor_attach_insts,
            ..Self::default()
        };
        model.rebuild_derived_tables();
        model
    }

    /// Synchronize derived lookup tables (`bridges_by_class_prop` ↔ `bridges_by_class`,
    /// `accessors_by_class`, `accessor_lookup`, `own_non_bridge_inst_members`,
    /// `providers_by_alias`, `has_dynamic_provide_alias`, `wrapper_method_loads`,
    /// and `cand_channel_handle_loads`) after populating primary fields.
    pub fn rebuild_derived_tables(&mut self) {
        for list in self.bridges_by_class.values() {
            for &bridge in list {
                self.bridges_by_class_prop
                    .entry((bridge.class_site, bridge.prop))
                    .or_insert(bridge);
            }
        }
        for &bridge in self.bridges_by_class_prop.values() {
            let list = self.bridges_by_class.entry(bridge.class_site).or_default();
            if !list.iter().any(|b| b.prop == bridge.prop) {
                list.push(bridge);
            }
        }
        for list in self.bridges_by_class.values_mut() {
            list.sort_by_key(|b| b.prop);
        }

        let mut by_cls_tmp: HashMap<InstId, Vec<AttachedClassAccessor>> = HashMap::new();
        self.accessor_lookup.clear();
        for &acc in &self.class_accessors {
            by_cls_tmp.entry(acc.class_site).or_default().push(acc);
            if !acc.is_static
                && self
                    .bridges_by_class_prop
                    .contains_key(&(acc.class_site, acc.prop))
            {
                continue;
            }
            if !acc.is_static {
                self.own_non_bridge_inst_members
                    .insert((acc.class_site, acc.prop));
            }
            let entry = self
                .accessor_lookup
                .entry((acc.class_site, acc.is_static, acc.prop))
                .or_insert((None, None));
            if let Some(g) = acc.getter {
                entry.0 = Some(g);
            }
            if let Some(s) = acc.setter {
                entry.1 = Some(s);
            }
        }
        self.accessors_by_class = by_cls_tmp
            .into_iter()
            .map(|(k, v)| (k, v.into_boxed_slice()))
            .collect();

        if !self.provide_calls_by_inst.is_empty() {
            self.providers_by_alias.clear();
            self.has_dynamic_provide_alias = false;
            for &site in self.provide_calls_by_inst.values() {
                if site.alias == DYNAMIC_CONTEXT_CHANNEL_SYM {
                    self.has_dynamic_provide_alias = true;
                }
                self.providers_by_alias
                    .entry(site.alias)
                    .or_default()
                    .push(site);
            }
        }

        if !self.wrapper_method_calls.is_empty() {
            self.wrapper_method_loads.clear();
            for site in self.wrapper_method_calls.values() {
                self.wrapper_method_loads
                    .entry(site.load_inst)
                    .or_insert(site.recv);
            }
        }
        if !self.cand_channel_handle_calls.is_empty() {
            self.cand_channel_handle_loads.clear();
            for site in self.cand_channel_handle_calls.values() {
                self.cand_channel_handle_loads
                    .entry(site.load_inst)
                    .or_insert(site.recv);
                self.channel_handle_method_syms.insert(site.method_sym);
            }
        }

        let domain_needs_counts: [bool; ChannelDomain::COUNT] = std::array::from_fn(|di| {
            self.channel_write_site_count[di] == 0
                && self.dyn_channel_write_site_count[di] == 0
                && self.all_channel_writer_funcs[di].is_empty()
        });
        if domain_needs_counts.into_iter().any(|b| b)
            && (!self.channel_api_calls.is_empty()
                || !self.cand_channel_handle_calls.is_empty()
                || !self.wrapper_calls.is_empty())
        {
            for call in self.channel_api_calls.values() {
                match call {
                    ChannelApiCall::Write { domain, key, .. } => {
                        let di = domain.idx();
                        if domain_needs_counts[di] {
                            self.channel_write_site_count[di] += 1;
                            if key.is_none() {
                                self.dyn_channel_write_site_count[di] += 1;
                            }
                        }
                    }
                    ChannelApiCall::Read { domain, key: None } => {
                        let di = domain.idx();
                        if domain_needs_counts[di] {
                            self.has_any_dyn_channel_read[di] = true;
                        }
                    }
                    ChannelApiCall::NewHandle {
                        domain,
                        init_obj: Some(_),
                    } => {
                        let di = domain.idx();
                        if domain_needs_counts[di] {
                            self.channel_write_site_count[di] += 1;
                            self.dyn_channel_write_site_count[di] += 1;
                        }
                    }
                    _ => {}
                }
            }
            for cand in self.cand_channel_handle_calls.values() {
                let di = cand.domain.idx();
                if !domain_needs_counts[di] {
                    continue;
                }
                match cand.op {
                    CandChannelOp::Write { key, .. }
                    | CandChannelOp::Wrapper {
                        key,
                        init_arg: Some(_),
                        ..
                    } => {
                        self.channel_write_site_count[di] += 1;
                        if key.is_none() {
                            self.dyn_channel_write_site_count[di] += 1;
                        }
                    }
                    CandChannelOp::Read { key: None }
                    | CandChannelOp::Wrapper { key: None, .. } => {
                        self.has_any_dyn_channel_read[di] = true;
                    }
                    _ => {}
                }
            }
            for w in self.wrapper_calls.values() {
                if let Some(dom) = w.channel_domain {
                    let di = dom.idx();
                    if !domain_needs_counts[di] {
                        continue;
                    }
                    if w.init_arg.is_some() {
                        self.channel_write_site_count[di] += 1;
                        if w.channel_key.is_none() {
                            self.dyn_channel_write_site_count[di] += 1;
                        }
                    }
                    if w.channel_key.is_none() {
                        self.has_any_dyn_channel_read[di] = true;
                    }
                }
            }
        }
    }

    /// Synchronize derived lookup tables via [`Self::rebuild_derived_tables`] and,
    /// when per-domain channel writer tables are empty, derive
    /// `all_channel_writer_funcs`, `dyn_channel_writer_funcs`,
    /// `channel_writer_funcs_by_key`, `channel_write_site_count`,
    /// `dyn_channel_write_site_count`, and `has_any_dyn_channel_read` from
    /// `channel_api_calls` and `wrapper_calls` using `module` and `links`
    /// (matching the non-primitive writer semantics used by root-sliced PTA).
    pub fn rebuild_derived_tables_with_module(&mut self, module: &Module, links: &ModuleLinkTable) {
        let had_explicit_counts: [bool; ChannelDomain::COUNT] = std::array::from_fn(|di| {
            self.channel_write_site_count[di] != 0 || self.dyn_channel_write_site_count[di] != 0
        });
        let domain_needs_writers: [bool; ChannelDomain::COUNT] =
            std::array::from_fn(|di| self.all_channel_writer_funcs[di].is_empty());
        let pre_has_dyn_read = self.has_any_dyn_channel_read;
        self.rebuild_derived_tables();

        if domain_needs_writers.into_iter().any(|b| b)
            && (!self.channel_api_calls.is_empty() || !self.wrapper_calls.is_empty())
        {
            let mut all_writers: [Vec<FuncId>; ChannelDomain::COUNT] =
                std::array::from_fn(|_| Vec::new());
            let mut dyn_writers: [Vec<FuncId>; ChannelDomain::COUNT] =
                std::array::from_fn(|_| Vec::new());
            let mut by_key: [BTreeMap<Sym, Vec<FuncId>>; ChannelDomain::COUNT] =
                std::array::from_fn(|_| BTreeMap::new());
            let mut write_counts = [0usize; ChannelDomain::COUNT];
            let mut dyn_write_counts = [0usize; ChannelDomain::COUNT];
            let mut has_dyn_read = [false; ChannelDomain::COUNT];
            let mut saw_api_or_wrapper = [false; ChannelDomain::COUNT];

            let mut record_writer = |ch: ChannelDomain, fid: Option<FuncId>, key: Option<Sym>| {
                let ci = ch.idx();
                write_counts[ci] += 1;
                if key.is_none() {
                    dyn_write_counts[ci] += 1;
                }
                if let Some(f) = fid {
                    if !all_writers[ci].contains(&f) {
                        all_writers[ci].push(f);
                    }
                    match key {
                        Some(ksym) => {
                            let list = by_key[ci].entry(ksym).or_default();
                            if !list.contains(&f) {
                                list.push(f);
                            }
                        }
                        None => {
                            if !dyn_writers[ci].contains(&f) {
                                dyn_writers[ci].push(f);
                            }
                        }
                    }
                }
            };

            for (&iid, &call) in &self.channel_api_calls {
                match call {
                    ChannelApiCall::Write { domain, key, value } => {
                        saw_api_or_wrapper[domain.idx()] = true;
                        if !is_definitely_pure_primitive_val(module, value) {
                            record_writer(domain, links.inst_func(module, iid), key);
                        }
                    }
                    ChannelApiCall::NewHandle {
                        domain,
                        init_obj: Some(val),
                    } => {
                        saw_api_or_wrapper[domain.idx()] = true;
                        if !is_nullish_val(module, val)
                            && !is_definitely_pure_primitive_val(module, val)
                        {
                            record_writer(domain, links.inst_func(module, iid), None);
                        }
                    }
                    ChannelApiCall::Read { domain, key } => {
                        saw_api_or_wrapper[domain.idx()] = true;
                        if key.is_none() {
                            has_dyn_read[domain.idx()] = true;
                        }
                    }
                    ChannelApiCall::SharedHandle { domain }
                    | ChannelApiCall::NewHandle {
                        domain,
                        init_obj: None,
                    } => {
                        saw_api_or_wrapper[domain.idx()] = true;
                    }
                    _ => {}
                }
            }

            for (&iid, w) in &self.wrapper_calls {
                if let Some(ch) = w.channel_domain {
                    saw_api_or_wrapper[ch.idx()] = true;
                    if w.channel_two_way
                        || w.init_arg
                            .is_some_and(|iv| !is_definitely_pure_primitive_val(module, iv))
                    {
                        let wf = links.inst_func(module, iid).unwrap_or(w.func);
                        record_writer(ch, Some(wf), w.channel_key);
                    }
                    if w.channel_key.is_none() {
                        has_dyn_read[ch.idx()] = true;
                    }
                }
            }

            for di in 0..ChannelDomain::COUNT {
                if !domain_needs_writers[di] {
                    continue;
                }
                self.all_channel_writer_funcs[di] =
                    std::mem::take(&mut all_writers[di]).into_boxed_slice();
                self.dyn_channel_writer_funcs[di] =
                    std::mem::take(&mut dyn_writers[di]).into_boxed_slice();
                self.channel_writer_funcs_by_key[di] = std::mem::take(&mut by_key[di])
                    .into_iter()
                    .map(|(k, v)| (k, v.into_boxed_slice()))
                    .collect();
                if !had_explicit_counts[di] && saw_api_or_wrapper[di] {
                    self.channel_write_site_count[di] = write_counts[di];
                    self.dyn_channel_write_site_count[di] = dyn_write_counts[di];
                }
                if saw_api_or_wrapper[di] {
                    self.has_any_dyn_channel_read[di] = self.has_any_dyn_channel_read[di]
                        || pre_has_dyn_read[di]
                        || has_dyn_read[di];
                }
            }
        }
    }

    /// Whether no reactive component, wrapper, context provider, or storage channel
    /// facts are registered in this index (ignoring standard ES accessors).
    #[must_use]
    pub fn is_empty_reactive(&self) -> bool {
        self.reactive_view_classes.is_empty()
            && self.sdk_lifecycle_classes.is_empty()
            && self.observed_classes.is_empty()
            && self.bridges_by_class_prop.is_empty()
            && self.wrapper_calls.is_empty()
            && self.channel_api_calls.is_empty()
            && self.cand_channel_handle_calls.is_empty()
            && self.view_channel_handle_loads.is_empty()
            && self.sdk_super_method_loads.is_empty()
            && self.sdk_super_calls.is_empty()
            && self.provide_calls_by_inst.is_empty()
            && self.wrapper_method_calls.is_empty()
            && self.get_raw_object_calls.is_empty()
            && self.observed_decorator_calls.is_empty()
            && self.root_registration_calls.is_empty()
            && self.route_factory_funcs.is_empty()
            && self.polyfill_reflect_set_calls.is_empty()
            && self.animate_to_calls.is_empty()
            && self.data_source_calls.is_empty()
            && self.declare_watch_calls.is_empty()
            && self.view_render_calls.is_empty()
            && self.view_param_sync_calls.is_empty()
            && self.bookkeeping_calls.is_empty()
            && self.cand_bookkeeping_calls.is_empty()
            && self.subscriber_registry_get_calls.is_empty()
    }

    /// Resolve `value` to an interned constant string [`Sym`] via [`Self::const_strings`].
    #[must_use]
    #[inline]
    pub fn resolve_const_string_sym(&self, module: &Module, value: ValueId) -> Option<Sym> {
        self.const_strings.const_string_sym(module, value)
    }

    /// Whether `class_site` is a reactive view component class.
    #[must_use]
    #[inline]
    pub fn is_view_class(&self, class_site: InstId) -> bool {
        self.reactive_view_classes.contains(&class_site)
    }

    /// Whether `func` belongs to a reactive view component class (or nested closure).
    #[must_use]
    #[inline]
    pub fn is_view_related_func(&self, func: FuncId) -> bool {
        self.view_related_funcs.contains(&func)
    }

    /// Whether `class_site` is a reactive view class whose constructor value escaped.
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

    /// Look up a [`ReactiveAccessorBridge`] on `class_site` (walking internal
    /// superclasses, stopping if a subclass shadows `prop` with a non-bridge member).
    #[must_use]
    pub fn bridge_on(&self, class_site: InstId, prop: Sym) -> Option<ReactiveAccessorBridge> {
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

    /// Alias for [`Self::bridge_on`].
    #[must_use]
    #[inline]
    pub fn bridge_for(&self, class_site: InstId, prop: Sym) -> Option<ReactiveAccessorBridge> {
        self.bridge_on(class_site, prop)
    }

    /// All [`ReactiveAccessorBridge`]s declared directly on `class_site`.
    #[must_use]
    pub fn bridges_of_class(&self, class_site: InstId) -> &[ReactiveAccessorBridge] {
        self.bridges_by_class
            .get(&class_site)
            .map_or(&[], Vec::as_slice)
    }

    /// Look up the [`ReactiveWrapperKind`] constructed at `call_inst`.
    #[must_use]
    #[inline]
    pub fn wrapper_kind(&self, call_inst: InstId) -> Option<ReactiveWrapperKind> {
        self.wrapper_calls.get(&call_inst).map(|w| w.kind)
    }

    /// Look up the full [`WrapperCallSite`] at `call_inst`.
    #[must_use]
    #[inline]
    pub fn wrapper_call(&self, call_inst: InstId) -> Option<WrapperCallSite> {
        self.wrapper_calls.get(&call_inst).copied()
    }

    /// Iterate over all indexed `(call_inst, WrapperCallSite)` entries in `InstId` order.
    pub fn wrapper_calls_iter(&self) -> impl Iterator<Item = (InstId, WrapperCallSite)> + '_ {
        self.wrapper_calls.iter().map(|(&k, &v)| (k, v))
    }

    /// Look up a [`ContextProvideSite`] at `call_inst`.
    #[must_use]
    #[inline]
    pub fn provide_call(&self, call_inst: InstId) -> Option<ContextProvideSite> {
        self.provide_calls_by_inst.get(&call_inst).copied()
    }

    /// Borrow all [`ContextProvideSite`]s registered under `alias`.
    #[must_use]
    #[inline]
    pub fn providers_for(&self, alias: Sym) -> &[ContextProvideSite] {
        self.providers_by_alias
            .get(&alias)
            .map_or(&[], Vec::as_slice)
    }

    /// Borrow the full `alias -> Vec<ContextProvideSite>` map.
    #[must_use]
    #[inline]
    pub fn all_providers(&self) -> &BTreeMap<Sym, Vec<ContextProvideSite>> {
        &self.providers_by_alias
    }

    /// Whether at least one [`ContextProvideSite`] exists for `alias`.
    #[must_use]
    #[inline]
    pub fn has_provider_for(&self, alias: Sym) -> bool {
        self.providers_by_alias
            .get(&alias)
            .is_some_and(|v| !v.is_empty())
    }

    /// Whether any context provider registration used a non-constant alias.
    #[must_use]
    #[inline]
    pub fn has_dynamic_provide_alias(&self) -> bool {
        self.has_dynamic_provide_alias
    }

    /// Look up a [`WrapperMethodSite`] at `call_inst`.
    #[must_use]
    #[inline]
    pub fn wrapper_method_call(&self, call_inst: InstId) -> Option<WrapperMethodSite> {
        self.wrapper_method_calls.get(&call_inst).copied()
    }

    /// Iterate over all indexed `(call_inst, WrapperMethodSite)` entries in `InstId` order.
    pub fn wrapper_method_calls_iter(
        &self,
    ) -> impl Iterator<Item = (InstId, WrapperMethodSite)> + '_ {
        self.wrapper_method_calls.iter().map(|(&k, &v)| (k, v))
    }

    /// Receiver `ValueId` of a `LoadProp` feeding a candidate wrapper method call.
    #[must_use]
    #[inline]
    pub fn wrapper_method_load_recv(&self, load_inst: InstId) -> Option<ValueId> {
        self.wrapper_method_loads.get(&load_inst).copied()
    }

    /// Inner argument `ValueId` of a raw-proxy unwrap call at `call_inst`.
    #[must_use]
    #[inline]
    pub fn get_raw_object_arg(&self, call_inst: InstId) -> Option<ValueId> {
        self.get_raw_object_calls.get(&call_inst).copied()
    }

    /// All harvested class accessors in deterministic scan order.
    #[must_use]
    #[inline]
    pub fn class_accessors(&self) -> &[AttachedClassAccessor] {
        &self.class_accessors
    }

    /// Harvested class accessors declared on `class_site`.
    #[must_use]
    #[inline]
    pub fn accessors_of_class(&self, class_site: InstId) -> &[AttachedClassAccessor] {
        self.accessors_by_class
            .get(&class_site)
            .map_or(&[], Box::as_ref)
    }

    /// Look up a non-bridge `(getter, setter)` pair on `(class_site, is_static, prop)`.
    #[must_use]
    #[inline]
    pub fn non_bridge_accessor_on(
        &self,
        class_site: InstId,
        is_static: bool,
        prop: Sym,
    ) -> Option<(Option<FuncId>, Option<FuncId>)> {
        self.accessor_lookup
            .get(&(class_site, is_static, prop))
            .copied()
    }

    /// Whether `inst` is a sealed class `DefineGetterSetterByValue` attachment.
    #[must_use]
    #[inline]
    pub fn is_sealed_accessor_attach(&self, inst: InstId) -> bool {
        self.sealed_accessor_attach_insts.contains(&inst)
    }

    /// Whether `class_site` defines an own non-bridge instance member named `prop`.
    #[must_use]
    #[inline]
    pub fn has_own_non_bridge_inst_member(&self, class_site: InstId, prop: Sym) -> bool {
        self.own_non_bridge_inst_members
            .contains(&(class_site, prop))
    }

    /// Whether `call_inst` is an identity class-decorator call.
    #[must_use]
    #[inline]
    pub fn is_observed_decorator_call(&self, call_inst: InstId) -> bool {
        self.observed_decorator_calls.contains(&call_inst)
    }

    /// Whether `call_inst` is a root component registration call.
    #[must_use]
    #[inline]
    pub fn is_root_registration_call(&self, call_inst: InstId) -> bool {
        self.root_registration_calls.contains(&call_inst)
    }

    /// Whether `func` is a zero-arg route factory closure.
    #[must_use]
    #[inline]
    pub fn is_route_factory_func(&self, func: FuncId) -> bool {
        self.route_factory_funcs.contains(&func)
    }

    /// Whether `call_inst` is a benign prototype polyfill `Reflect.set` call.
    #[must_use]
    #[inline]
    pub fn is_polyfill_reflect_set(&self, call_inst: InstId) -> bool {
        self.polyfill_reflect_set_calls.contains(&call_inst)
    }

    /// Look up `(param_obj, callback)` for an immediate animation/transition helper call.
    #[must_use]
    #[inline]
    pub fn animate_to_call(&self, call_inst: InstId) -> Option<(ValueId, ValueId)> {
        self.animate_to_calls.get(&call_inst).copied()
    }

    /// Look up a [`DataSourceIterCall`] at `call_inst`.
    #[must_use]
    #[inline]
    pub fn data_source_call(&self, call_inst: InstId) -> Option<&DataSourceIterCall> {
        self.data_source_calls.get(&call_inst)
    }

    /// Interned `onFinish` callback property symbols.
    #[must_use]
    #[inline]
    pub fn on_finish_syms(&self) -> &[Sym] {
        &self.on_finish_syms
    }

    /// Interned `(method_sym, DataSourceMethodKind)` pairs.
    #[must_use]
    #[inline]
    pub fn data_source_method_syms(&self) -> &[(Sym, DataSourceMethodKind)] {
        &self.data_source_method_syms
    }

    /// Whether `sym` is a data-change listener callback method symbol.
    #[must_use]
    #[inline]
    pub fn is_listener_method_sym(&self, sym: Sym) -> bool {
        self.listener_method_syms.contains(&sym)
    }

    /// Whether `class_site` directly extends an external reactive view base class.
    #[must_use]
    #[inline]
    pub fn is_direct_sdk_view_class(&self, class_site: InstId) -> bool {
        self.reactive_view_classes.contains(&class_site)
            && !self.class_super_site.contains_key(&class_site)
    }

    /// Whether `class_site` directly extends an external host lifecycle base class.
    #[must_use]
    #[inline]
    pub fn is_direct_sdk_lifecycle_class(&self, class_site: InstId) -> bool {
        self.sdk_lifecycle_classes.contains(&class_site)
            && !self.class_super_site.contains_key(&class_site)
    }

    /// Whether `class_site` directly extends either an external reactive view or host lifecycle base.
    #[must_use]
    #[inline]
    pub fn is_direct_sdk_base_class(&self, class_site: InstId) -> bool {
        self.is_direct_sdk_view_class(class_site) || self.is_direct_sdk_lifecycle_class(class_site)
    }

    /// Whether `class_site` (directly or transitively) extends an external reactive view or host lifecycle base.
    #[must_use]
    #[inline]
    pub fn is_sdk_base_subclass(&self, class_site: InstId) -> bool {
        self.reactive_view_classes.contains(&class_site)
            || self.sdk_lifecycle_classes.contains(&class_site)
    }

    /// Whether `load_inst` is an `Op::LoadSuper` targeting a known external SDK base method.
    #[must_use]
    #[inline]
    pub fn is_sdk_super_method_load(&self, load_inst: InstId) -> bool {
        self.sdk_super_method_loads.contains(&load_inst)
    }

    /// Look up `Some(returns_this_or_primitive)` for a `super.<method>(...)` call on an external SDK base.
    #[must_use]
    #[inline]
    pub fn sdk_super_method_call(&self, call_inst: InstId) -> Option<bool> {
        self.sdk_super_calls.get(&call_inst).copied()
    }

    /// Look up a statically resolved [`ChannelApiCall`] at `call_inst`.
    #[must_use]
    #[inline]
    pub fn channel_api_call(&self, call_inst: InstId) -> Option<ChannelApiCall> {
        self.channel_api_calls.get(&call_inst).copied()
    }

    /// Whether `call_inst` is a statically resolved [`ChannelApiCall`].
    #[must_use]
    #[inline]
    pub fn is_channel_api_call(&self, call_inst: InstId) -> bool {
        self.channel_api_calls.contains_key(&call_inst)
    }

    /// Whether `call_inst` constructs a new storage-handle instance (`ChannelApiCall::NewHandle`).
    #[must_use]
    #[inline]
    pub fn is_new_channel_handle_call(&self, call_inst: InstId) -> bool {
        matches!(
            self.channel_api_calls.get(&call_inst),
            Some(ChannelApiCall::NewHandle { .. })
        )
    }

    /// Look up a candidate dynamic [`CandChannelHandleCall`] at `call_inst`.
    #[must_use]
    #[inline]
    pub fn cand_channel_handle_call(&self, call_inst: InstId) -> Option<CandChannelHandleCall> {
        self.cand_channel_handle_calls.get(&call_inst).copied()
    }

    /// Receiver `ValueId` of a `LoadProp` feeding a candidate storage-handle call.
    #[must_use]
    #[inline]
    pub fn cand_channel_handle_load_recv(&self, load_inst: InstId) -> Option<ValueId> {
        self.cand_channel_handle_loads.get(&load_inst).copied()
    }

    /// Whether `sym` is a storage-handle method symbol.
    #[must_use]
    #[inline]
    pub fn is_channel_handle_method_sym(&self, sym: Sym) -> bool {
        self.channel_handle_method_syms.contains(&sym)
    }

    /// Look up the [`ChannelDomain`] when `load_inst` loads a component's bound storage handle.
    #[must_use]
    #[inline]
    pub fn view_channel_handle_load(&self, load_inst: InstId) -> Option<ChannelDomain> {
        self.view_channel_handle_loads.get(&load_inst).copied()
    }

    /// All functions performing writes to `domain`.
    #[must_use]
    #[inline]
    pub fn all_channel_writer_funcs(&self, domain: ChannelDomain) -> &[FuncId] {
        &self.all_channel_writer_funcs[domain.idx()]
    }

    /// Functions performing dynamic-key writes to `domain`.
    #[must_use]
    #[inline]
    pub fn dyn_channel_writer_funcs(&self, domain: ChannelDomain) -> &[FuncId] {
        &self.dyn_channel_writer_funcs[domain.idx()]
    }

    /// Functions performing constant-key writes to `(domain, key)`.
    #[must_use]
    #[inline]
    pub fn channel_writer_funcs_for_key(&self, domain: ChannelDomain, key: Sym) -> &[FuncId] {
        self.channel_writer_funcs_by_key[domain.idx()]
            .get(&key)
            .map_or(&[], Box::as_ref)
    }

    /// Whether any dynamic/catch-all read exists on `domain`.
    #[must_use]
    #[inline]
    pub fn has_any_dyn_channel_read(&self, domain: ChannelDomain) -> bool {
        self.has_any_dyn_channel_read[domain.idx()]
    }

    /// Total write site count on `domain`.
    #[must_use]
    #[inline]
    pub fn channel_write_site_count(&self, domain: ChannelDomain) -> usize {
        self.channel_write_site_count[domain.idx()]
    }

    /// Dynamic-key write site count on `domain`.
    #[must_use]
    #[inline]
    pub fn dyn_channel_write_site_count(&self, domain: ChannelDomain) -> usize {
        self.dyn_channel_write_site_count[domain.idx()]
    }

    /// Caller-weighted dynamic-key write pressure on `domain` for [`ChannelCanaryPolicy`].
    #[must_use]
    pub fn dyn_channel_write_pressure(
        &self,
        domain: ChannelDomain,
        base: &crate::callgraph::CallGraph,
    ) -> usize {
        use crate::dataflow::ifds::CallGraphOracle;
        let caller_sum: usize = self
            .dyn_channel_writer_funcs(domain)
            .iter()
            .map(|&wf| base.callers_of(wf).len().max(1))
            .sum();
        caller_sum.saturating_add(self.dyn_channel_write_site_count(domain))
    }

    /// Look up the internal superclass `DefineClass` site of `class_site`.
    #[must_use]
    #[inline]
    pub fn class_super_of(&self, class_site: InstId) -> Option<InstId> {
        self.class_super_site.get(&class_site).copied()
    }

    /// Look up a [`DeclareWatchCall`] at `call_inst`.
    #[must_use]
    #[inline]
    pub fn declare_watch_call(&self, call_inst: InstId) -> Option<DeclareWatchCall> {
        self.declare_watch_calls.get(&call_inst).copied()
    }

    /// Look up a [`ViewRenderCall`] at `call_inst`.
    #[must_use]
    #[inline]
    pub fn view_render_call(&self, call_inst: InstId) -> Option<&ViewRenderCall> {
        self.view_render_calls.get(&call_inst)
    }

    /// Look up a [`ViewParamSyncCall`] at `call_inst`.
    #[must_use]
    #[inline]
    pub fn view_param_sync_call(&self, call_inst: InstId) -> Option<ViewParamSyncCall> {
        self.view_param_sync_calls.get(&call_inst).copied()
    }

    /// Whether `call_inst` is a confirmed void/primitive bookkeeping call on a reactive view.
    #[must_use]
    #[inline]
    pub fn is_view_this_bookkeeping_call(&self, call_inst: InstId) -> bool {
        self.bookkeeping_calls.contains(&call_inst)
    }

    /// Whether `call_inst` is a candidate dynamic bookkeeping call on a reactive view.
    #[must_use]
    #[inline]
    pub fn is_view_cand_bookkeeping_call(&self, call_inst: InstId) -> bool {
        self.cand_bookkeeping_calls.contains(&call_inst)
    }

    /// Whether `sym` is a reactive view bookkeeping method name symbol.
    #[must_use]
    #[inline]
    pub fn is_view_bookkeeping_sym(&self, sym: Sym) -> bool {
        self.bookkeeping_syms.contains(&sym)
    }

    /// Whether `class_site` or any internal superclass defines an instance member named `prop`.
    #[must_use]
    pub fn view_hierarchy_defines_member(&self, class_site: InstId, prop: Sym) -> bool {
        let mut cur = class_site;
        let mut visited = HashSet::new();
        while visited.len() < 64 && visited.insert(cur) {
            if self.own_non_bridge_inst_members.contains(&(cur, prop))
                || self.bridges_by_class_prop.contains_key(&(cur, prop))
                || self.accessor_lookup.contains_key(&(cur, false, prop))
            {
                return true;
            }
            match self.class_super_site.get(&cur) {
                Some(&sup) => cur = sup,
                None => break,
            }
        }
        false
    }

    /// Receiver `ValueId` of a `LoadProp` feeding a reactive view SDK method call.
    #[must_use]
    #[inline]
    pub fn view_method_load_recv(&self, load_inst: InstId) -> Option<ValueId> {
        self.view_method_loads.get(&load_inst).copied()
    }

    /// Whether `call_inst` returns the singleton subscriber-registry object.
    #[must_use]
    #[inline]
    pub fn is_subscriber_registry_get_call(&self, call_inst: InstId) -> bool {
        self.subscriber_registry_get_calls.contains(&call_inst)
    }

    /// Whether `sym` is a pure no-op method on the singleton subscriber-registry object.
    #[must_use]
    #[inline]
    pub fn is_subscriber_registry_noop_sym(&self, sym: Sym) -> bool {
        self.subscriber_registry_noop_syms.contains(&sym)
    }

    /// Whether `call_inst` invokes a callback indirectly via framework helpers
    /// (`animate_to_calls`, `data_source_calls`, `declare_watch_calls`, or `view_render_calls`).
    #[must_use]
    #[inline]
    pub fn is_indirect_callback_call(&self, call_inst: InstId) -> bool {
        self.animate_to_calls.contains_key(&call_inst)
            || self.data_source_calls.contains_key(&call_inst)
            || self.declare_watch_calls.contains_key(&call_inst)
            || self.view_render_calls.contains_key(&call_inst)
    }

    /// Unshadowed `(func_id, takes_params_obj)` lifecycle methods along `class_site`'s
    /// internal superclass chain.
    #[must_use]
    pub fn view_lifecycle_methods_of(&self, class_site: InstId) -> Vec<(FuncId, bool)> {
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

    /// Whether `prop` is registered as a host-injected instance property.
    #[must_use]
    #[inline]
    pub fn is_host_injected_inst_prop(&self, prop: Sym) -> bool {
        self.host_injected_inst_props.contains(&prop)
    }

    /// Whether `prop` may be defined on an external host lifecycle base class.
    #[must_use]
    #[inline]
    pub fn is_host_lifecycle_base_prop(&self, prop: Sym) -> bool {
        self.host_lifecycle_base_props.contains(&prop)
    }
}

/// Resolve a direct callable `ValueId` (`DefineFunc`, `AllocClosure`, `MethodRef`, …) to its [`FuncId`].
#[must_use]
pub fn peel_callable_func(module: &Module, mut cur: ValueId) -> Option<FuncId> {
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

/// Match `get <prop>() { return this.<backing_prop>.get(); }` (or `.getUnmonitored()`,
/// optionally wrapped in a `get_raw_object_calls` unwrap call), returning
/// `Some((backing_prop, unwraps_observed))`.
#[must_use]
pub fn recognize_reactive_getter_body(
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
/// optional nullish guards and `.reset(newValue)`).
#[must_use]
pub fn recognize_reactive_setter_body(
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
