//! Rung 2 — whole-module `k=1` context-sensitive Andersen-style subset
//! pointer analysis (`design/analysis.md`, `design/ir.md`,
//! `design/decisions.md` N20/N66).
//!
//! ## Core algorithmic model
//!
//! An Andersen-style, subset-based, **field-sensitive, 1-call-site
//! context-sensitive** pointer analysis (with optional adaptive `1-CFA -> 0-CFA`
//! collapsing above [`PtaConfig::context_collapse_threshold`] into
//! `PackedCtx::COLLAPSED`) over the whole module or a demand-driven root slice
//! ([`PtaSession`]):
//!
//! - **Abstract objects keyed by `(alloc InstId, context)`**: each allocation
//!   site has a unique, stable [`InstId`] paired with a **1-call-site**
//!   context (`None` = the module-wide base activation; `Some(call)` = the
//!   activation entered through `call`; `COLLAPSED` = shared recorded `0-CFA`
//!   activation for high-fan-in callees), `k`-limited to depth 1.
//! - **On-the-fly call-graph/PTA co-evolution**: a call
//!   site's callee value gaining a closure object wires the edge
//!   (arguments → parameters through the N66 frame-slot model, callee
//!   returns → the call result) and activates the callee body under
//!   `Some(call)` (or `COLLAPSED`); new edges feed propagation and new
//!   points-to feeds resolution in ONE worklist.
//! - **Per-object field sensitivity**: each abstract
//!   object has three field buckets — `Named(Sym)`, `Index`
//!   (integer-index stores), `Dynamic` (computed-key stores) — matching
//!   the [`crate::dataflow::heap::FieldKey`] vocabulary, plus slot-preserving
//!   property copies across `CopyDataProps`, `Object.assign`, and correlated
//!   `dst[k] = src[k]` dynamic loops (`#98`).
//! - **Two-half delta worklist propagation**: a new `(pointer, object)` fact
//!   replays down every existing out-edge (skipping already-known facts before
//!   worklist insertion), and a new edge `s → t` immediately emits `(t, o)` for
//!   every object in `s \ t`.

#[cfg(doc)]
use erek_ir::Op;
use erek_ir::{ClassId, FuncId, InstId, Module, Sym, ValueId};

use crate::callgraph::CallGraph;
use crate::callgraph::{ChannelCanaryPolicy, ChannelDomain, ReactiveModelIndex};
use crate::module_link::ModuleLinkTable;
#[cfg(doc)]
use crate::module_link::ModuleSlotRef;

mod bitset;
mod channel_canary;
mod channel_storage;
mod ctor_return;
mod env;
mod escape;
mod graph;
mod oracle;
mod reactive;
mod scan;
mod session;
mod solver;
#[cfg(test)]
mod tests;
mod this_filter;

pub use bitset::{DeltaScratch, HybridBitSet, HybridBitSetIter, WordAcc};
use channel_canary::StorageCanaryGroup;

pub use env::EnvAnswer;
pub use oracle::{Rung2AliasOracle, Rung2Tables};
pub use session::PtaSession;

#[cfg(test)]
use env::{EnvChain, join_chains};

/// Default propagation-step budget (worklist pops). Generous — corpus
/// modules are small; the cap exists so a pathological module degrades
/// loudly to rung 1 instead of hanging the driver.
pub const DEFAULT_STEP_BUDGET: usize = 25_000_000;

/// Default lexical-environment stack depth cap. Closure capture chains
/// in real bytecode are short (registration → wrapper → callback ≈ 3–4);
/// beyond the cap the outer environments are truncated (`truncated_outer`),
/// so deep `GetLexVar` levels answer unknown (sound).
pub const DEFAULT_MAX_ENV_DEPTH: usize = 32;

/// Default distinct-call-site fan-in threshold above which a callee's recorded
/// `1-CFA` activations collapse into a single shared `PackedCtx::COLLAPSED`
/// (`0-CFA`) activation (`#98`).
pub const DEFAULT_CONTEXT_COLLAPSE_THRESHOLD: usize = 16;

/// Whole-module function-count threshold above which any finite-threshold
/// whole-module PTA (`context_collapse_threshold.is_some()`) adaptively
/// collapses into `0-CFA` (`Some(0)`) up front (`#98`).
const WHOLE_MODULE_0CFA_FUNC_THRESHOLD: usize = 16_384;

/// Maximum static forward call-graph / module-import BFS hops in root-sliced PTA.
const MAX_SLICED_BASE_HOP: u8 = 3;

/// Maximum dynamic closure / module-init / lex-owner hops in root-sliced PTA.
const MAX_SLICED_DYN_HOP: u8 = 5;

/// Maximum non-root / non-harness-seed functions added by `compute_sliced_bfs`.
const MAX_SLICED_EXTRA_FUNCS: usize = 768;

/// The 1-call-site calling context: `None` is the module-wide base
/// activation, `Some(call)` the activation entered through `call`.
pub type Ctx = Option<InstId>;

/// Compact 4-byte calling-context representation (`#84.3a`, `#98`):
/// - `0` (`NONE`) encodes the unrecorded base context (`None`),
/// - `x + 1` (`1..=u32::MAX - 1`) encodes `Some(InstId(x))` (`x < u32::MAX - 1`),
/// - `u32::MAX` (`COLLAPSED`) encodes the shared recorded `0-CFA` context for
///   collapsed high-fan-in callees (`COLLAPSED.is_none() == false` so `#104`
///   unscanned-base soundness invariants remain exact).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct PackedCtx(u32);

impl PackedCtx {
    const NONE: Self = Self(0);
    const COLLAPSED: Self = Self(u32::MAX);

    #[inline]
    fn some(call: InstId) -> Option<Self> {
        let raw = call.raw();
        (raw < u32::MAX - 1).then_some(Self(raw + 1))
    }

    #[inline]
    const fn is_none(self) -> bool {
        self.0 == 0
    }

    #[inline]
    const fn is_some(self) -> bool {
        self.0 != 0
    }
}

/// Order-isomorphic 4-byte representation of `Option<FuncId>` (`0` = `None`,
/// `x + 1` = `Some(FuncId(x))`), shrinking [`Obj`] from 24 bytes to 16 bytes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct PackedFunc(u32);

impl PackedFunc {
    const NONE: Self = Self(0);

    #[inline]
    fn some(func: FuncId) -> Self {
        debug_assert!(func.raw() < u32::MAX);
        Self(func.raw() + 1)
    }

    #[inline]
    fn from_opt(opt: Option<FuncId>) -> Self {
        match opt {
            Some(f) => Self::some(f),
            None => Self::NONE,
        }
    }

    #[inline]
    const fn to_opt(self) -> Option<FuncId> {
        if self.0 == 0 {
            None
        } else {
            Some(FuncId::new(self.0 - 1))
        }
    }

    #[inline]
    const fn is_some(self) -> bool {
        self.0 != 0
    }
}

/// Abstract field-bearing object identity (`Site` instance/constructor vs
/// synthetic class/super prototype views).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ObjLoc {
    /// Concrete/constructor/literal site `(site, ctx)`.
    Site(InstId, PackedCtx),
    /// `Cls.prototype` object of a `DefineClass` / `DefineSendableClass` `(site, ctx)`.
    ClassProto(InstId, PackedCtx),
    /// Superclass prototype view for `super.prop` inside instance methods of `(site, ctx)`.
    SuperProto(InstId, PackedCtx),
    /// Superclass constructor view for `super.prop` inside static methods of `(site, ctx)`.
    SuperStatic(InstId, PackedCtx),
    /// Virtual ancestor provider channel for reactive `@Provide(alias)` / `@Consume(alias)`
    /// (`true` = recorded/entry activation, `false` = unrecorded `PackedCtx::NONE` activation).
    ContextChannel(Sym, bool),
    /// Imperative/reactive storage channel constant-key channel.
    NamedChannel(ChannelDomain, Sym, bool),
    /// Imperative/reactive storage channel dynamic-key write channel.
    WildcardChannel(ChannelDomain, bool),
    /// Imperative/reactive storage channel catch-all bucket for
    /// dynamic-key reads on `ChannelDomain` (exact bucket below threshold;
    /// top-level canary location above threshold).
    ChannelCatchAll(ChannelDomain, bool),
    /// Deeper (`Read::All` computed-key load) canary location derived from a
    /// mega [`ChannelDomain`] `All` bucket.
    ChannelCatchAllDeep(ChannelDomain),
    /// Deeper (`Read::All` computed-key load) canary location derived from a
    /// mega [`ChannelDomain`] `Dyn` (`key: None`) bucket.
    WildcardChannelDeep(ChannelDomain),
    /// Canonical module namespace object for internal record `ClassId`
    /// (`import * as ns` and `export * as ns`).
    ModuleNs(ClassId),
}

/// An abstract heap object.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Obj {
    /// Provenance the analysis cannot see (host bindings, unrecorded
    /// callers, partial resolution, inherited properties). Presence in a
    /// points-to set marks the answer incomplete (the rung-0 fallback
    /// trigger) — never a keyed site.
    Unknown,
    /// Dedicated singleton representing `globalThis` (`Op::LoadGlobalObject`),
    /// bridging `globalThis.x` property accesses with `Ptr::Global`.
    GlobalThis,
    /// An allocation-site object.
    Site {
        /// The allocating instruction (`InstId` — unique and stable across
        /// the module arena).
        site: InstId,
        /// The activation context the allocation ran in.
        ctx: PackedCtx,
        /// The function body, when this object is callable (closures,
        /// `DefineFunc` values, pooled method references).
        callable: PackedFunc,
        /// Whether the site is keyed in [`Rung2Tables`] (the four rung-0
        /// `Alloc*` kinds, `DefineClass` / `DefineSendableClass`, and
        /// synthetic `New` / `CopyRestArgs` / `GetUnmappedArgs` /
        /// `CreateObjectWithExcludedKeys` allocations).
        keyed: bool,
    },
    /// Synthetic non-keyed prototype / super-lookup object backed by an [`ObjLoc`].
    Proto(ObjLoc),
}

impl Obj {
    #[inline]
    fn loc(self) -> Option<ObjLoc> {
        match self {
            Obj::Site { site, ctx, .. } => Some(ObjLoc::Site(site, ctx)),
            Obj::Proto(loc) => Some(loc),
            Obj::Unknown | Obj::GlobalThis => None,
        }
    }
}

/// Ordered lexical-environment flavor for `Ptr` keys (`erek_ir::LexEnvKind`
/// does not implement `Ord`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum LexKindKey {
    Plain,
    Sendable,
    Patch,
}

impl From<erek_ir::LexEnvKind> for LexKindKey {
    fn from(k: erek_ir::LexEnvKind) -> Self {
        match k {
            erek_ir::LexEnvKind::Plain => Self::Plain,
            erek_ir::LexEnvKind::Sendable => Self::Sendable,
            erek_ir::LexEnvKind::Patch => Self::Patch,
        }
    }
}

/// A field bucket of an abstract object (the
/// [`super::heap::FieldKey`] vocabulary, per object, plus private fields).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Slot {
    /// A statically named property.
    Named(Sym),
    /// An integer-index element.
    Index,
    /// A computed-key property.
    Dynamic,
    /// An ECMAScript private field `(optional NewLexEnv site, slot)` (`StorePrivate` / `LoadPrivate`).
    Private((PackedCtx, u16)),
    /// Internal reactive value slot of an reactive wrapper cell (reactive state wrapper,
    /// synced property wrapper, `initializeConsume`, or [`ObjLoc::ContextChannel`]).
    ReactiveCellVal,
}

/// A pointer (a node of the pointer-flow graph).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Ptr {
    /// An SSA value in an activation.
    Local(ValueId, PackedCtx),
    /// A field bucket of one abstract object location.
    Field(ObjLoc, Slot),
    /// Dynamic superclass constructor pointer for `DefineClass` `(class_site, class_ctx)`.
    SuperCtor(InstId, PackedCtx),
    /// Dynamic `super` property receiver pointer for `(method_or_ctor_fn)`.
    SuperPropBase(FuncId),
    /// Custom non-`this` / non-`super()` object return of constructor `(func, ctx)`.
    CtorCustomRet(FuncId, PackedCtx),
    /// Custom non-`this` object return flowing out of a `super(...)` call `(call_site, caller_ctx)`.
    SuperCustomRet(InstId, PackedCtx),
    /// A named global binding (the module-global object's field — d4).
    Global(Sym),
    /// Computed/indexed stores on `globalThis`.
    GlobalDynamic,
    /// A per-record module-variable slot `(ClassId, local_slot)`.
    ModuleVar(ClassId, u32),
    /// Per-writer lexical-environment slot `(NewLexEnv InstId, writer FuncId, slot, is_recorded_ctx)`.
    LexVar(InstId, FuncId, u16, bool),
    /// Aggregated lexical-environment slot `(NewLexEnv InstId, slot)` for on-the-fly
    /// propagation during `pump`.
    LexVarAll(InstId, u16),
    /// Activation-local lexical-environment slot `(NewLexEnv InstId, ctx, slot)`
    /// for non-captured same-function reads.
    LexVarLocal(InstId, PackedCtx, u16),
    /// Conservative fallback slot for `PutLexVar`/`GetLexVar` on an `Unknown`
    /// or `truncated_outer` lexical frame, partitioned by `(record ClassId, kind, slot)`.
    UnknownLexVar(ClassId, LexKindKey, u16),
    /// Element-spread bridge pointer `(inst, ctx)` for `ArraySpread` and
    /// `CallKind::{Apply, NewSpread, SuperSpread}`.
    SpreadElem(InstId, PackedCtx),
}

/// Which buckets a load reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Read {
    /// `Named(name)` ∪ `Dynamic`.
    Named(Sym),
    /// `Index` ∪ `Dynamic`.
    Index,
    /// Every public bucket (re-armed when a new bucket appears).
    All,
    /// Private slot `(optional NewLexEnv site, slot)` only.
    Private((PackedCtx, u16)),
}

/// A statement-level handler, fired once per `(handler, object)`:
/// stores and loads indexed by their base pointer, calls by their
/// callee pointer.
#[derive(Clone, Copy, Debug)]
enum Handler {
    /// `object.slot = value`: on object `o`, edge `value → o.slot`
    /// (`is_own_define = true` skips prototype/own setter invocation).
    Store {
        value: Ptr,
        slot: Slot,
        is_own_define: bool,
    },
    /// `result = object[read]`: on object `o`, edges `o.bucket → result`.
    Load { result: Ptr, read: Read },
    /// `object(...)`: on callable object, wire the call edge.
    Call { call: InstId, caller_ctx: PackedCtx },
    /// Copy public properties from `src` (`base` of handler) onto `dst_base`
    /// (`CopyDataProps`, `CreateObjectWithExcludedKeys`, `Object.assign`, and
    /// correlated `dst[k] = src[k]`), skipping excluded constant property names
    /// stored in `Pta::copy_excluded[excl_idx]`.
    CopyProps {
        dst_base: Ptr,
        excl_idx: u32,
        invoke_accessors: bool,
    },
    /// Copy all public buckets written on `src_loc` onto `dst_obj` (skipping
    /// `copy_excluded[excl_idx]` and, when `respect_own_methods` is `true`, any
    /// method explicitly declared on `dst_obj` so subclass overrides shadow base
    /// methods cleanly).
    CopyFromSrc {
        src_loc: ObjLoc,
        excl_idx: u32,
        respect_own_methods: bool,
        invoke_accessors: bool,
    },
    /// Wire `DefineClass` / `DefineSendableClass` `(sub_site, sub_ctx)`
    /// prototype, static, and super-constructor inheritance from `heritage` (`base` of handler).
    InheritClass {
        sub_site: InstId,
        sub_ctx: PackedCtx,
    },
    /// Link `child_loc`'s prototype delegation to any object arriving on `base`
    /// (`LegacyFn.prototype` or `SetObjectWithProto`'s `proto` operand).
    LinkProtoFromBase { child_loc: ObjLoc },
    /// `SetObjectWithProto { proto, obj }`: fired on `obj` (`base`), registers
    /// `LinkProtoFromBase` on `proto_ptr`.
    SetObjProto { proto_ptr: Ptr },
    /// Seed `Obj::Unknown` into wildcard element/property slots (`Index`,
    /// `Dynamic`) of an object escaping into an incomplete/external call.
    TaintEscape,
    /// Seed `Obj::Unknown` into `Slot::Dynamic` (and `Ptr::GlobalDynamic` on
    /// `GlobalThis`) when copying properties from an `Obj::Unknown` /
    /// `Obj::GlobalThis` source (`#98`).
    TaintDynamic { from_global: bool },
    /// Seed `Obj::Unknown` into `Slot::Index` only on an `AllocArray` receiver
    /// of an inherited `Array.prototype` method call, preserving named slots.
    TaintEscapeIndex,
    /// Initialize or sync an reactive wrapper cell `cell_loc` from `base` (`initVal` or parent wrapper).
    ReactiveInitWrapper { cell_loc: ObjLoc, two_way: bool },
    /// Register `base` (`val` or wrapper) onto `@Provide(alias)`.
    ReactiveProvide { alias: Sym, is_recorded: bool },
    /// Unwrap `base` (either a reactive wrapper cell or raw object) into `dst`.
    ReactiveUnwrapVal { dst: Ptr },
    /// Write `value` through any reactive wrapper cell arriving on `base` (`this.<backing_prop>`).
    ReactiveWriteThroughWrapper { value: Ptr },
    /// `result = recv.get()` / `recv.getUnmonitored()` when `recv` is an reactive wrapper cell.
    ReactiveWrapperGet { result: Ptr },
    /// `recv.set(value)` / `recv.reset(value)` when `recv` is an reactive wrapper cell.
    ReactiveWrapperSet { value: Ptr },
    /// `DefineGetterSetterByValue` with constant property name `prop`.
    AttachAccessor {
        prop: Sym,
        getter: PackedFunc,
        setter: PackedFunc,
    },
    /// reactive `Context.animateTo` and `DataSourceIter.create` callback/datasource dispatch (`#98`).
    ReactiveCall(reactive::ReactiveCallHandler),
    /// Transitively activate callables, classes, and public fields of an escaped
    /// object at `PackedCtx::NONE` without seeding `Obj::Unknown` into `Index`/`Dynamic`.
    ActivateEscaped,
    /// Registered on `dst` of `CopyDataProps` / `Object.assign` / correlated
    /// dynamic copy: taints/activates `src_ptr` when `dst` receives `Unknown` or `GlobalThis`.
    EscapeSrcIfOpenDst { src_ptr: Ptr },
    /// Registered on `obj` of a syntactically sealed `DefineGetterSetterByValue`:
    /// activates `getter`/`setter` at `PackedCtx::NONE` if `obj` receives `Unknown` or `GlobalThis`.
    ActivateSealedAccessorIfOpen {
        getter_ptr: Ptr,
        setter_ptr: Ptr,
        getter_fn: PackedFunc,
        setter_fn: PackedFunc,
    },
    /// Receiver-class `this` filter on polymorphic instance method call `recv.<prop>(...)`.
    FilterThis { dst: Ptr, prop: Sym, callee: FuncId },
    /// Copy public properties of `new channel handle(initObj)`'s `initObj` into `NamedChannel` / `WildcardChannel`.
    ChannelInitObj {
        domain: ChannelDomain,
        is_recorded: bool,
    },
    /// Dynamic channel domain 1 instance method candidate (`s.get(k)`, `s.setOrCreate(k, v)`, …).
    DynamicChannelHandleCall {
        call_site: InstId,
        caller_ctx: PackedCtx,
        is_recorded: bool,
        next_dyn_hop: u8,
    },
    /// Traverse `arg0` (and nested public data/getter return objects) of an
    /// unshadowed 1-arg `JSON.stringify(arg0)` call without marking plain objects
    /// host-escaped (`tainted_locs`), while soundly firing any `toJSON` methods
    /// or own getters (`#98`).
    JsonStringifyVal {
        call_site: InstId,
        caller_ctx: PackedCtx,
    },
    /// Invoke a callable arriving on `recv_obj.toJSON` during `JSON.stringify`
    /// with `this = recv_obj` and traverse its return value via `stringify_hid`.
    JsonStringifyToJson {
        call_site: InstId,
        caller_ctx: PackedCtx,
        recv_obj: Obj,
        stringify_hid: u32,
    },
    /// Record an object written into a mega storage canary group (`All(ch)` or
    /// `Dyn(ch)`) without pouring concrete `Obj`s into reader `pts` sets.
    RecordMegaStorageObj {
        group: StorageCanaryGroup,
        is_recorded: bool,
    },
}

/// Engine configuration.
#[derive(Clone, Debug)]
pub struct PtaConfig {
    /// Propagation-step budget (worklist pops); a cut sets
    /// [`PtaStats::capped`] and the driver degrades to rung 1.
    pub step_budget: usize,
    /// Lexical-environment stack depth cap.
    pub max_env_depth: usize,
    /// Explicit synthesized lifecycle harness [`FuncId`] from
    /// [`crate::lifecycle::LifecycleHarness::func`], when present
    /// (`None` auto-detects [`erek_ir::FuncRole::SyntheticHarness`] or treats
    /// every function as a normal user function; `#75`).
    pub harness_func: Option<FuncId>,
    /// Optional distinct-call-site fan-in threshold above which a callee's
    /// recorded `1-CFA` activations collapse into `PackedCtx::COLLAPSED`
    /// (`None` disables collapsing; `Some(0)` collapses all callees; `#98`).
    pub context_collapse_threshold: Option<usize>,
    /// Optional pre-indexed [`ReactiveModelIndex`] (`None` builds
    /// [`ReactiveModelIndex::from_es_accessors`] automatically).
    pub reactive_model: Option<std::sync::Arc<ReactiveModelIndex>>,
    /// Canary activation thresholds for high-fan-out [`ChannelDomain`] buckets.
    pub canary_policy: ChannelCanaryPolicy,
}

impl Default for PtaConfig {
    fn default() -> Self {
        PtaConfig {
            step_budget: DEFAULT_STEP_BUDGET,
            max_env_depth: DEFAULT_MAX_ENV_DEPTH,
            harness_func: None,
            context_collapse_threshold: Some(DEFAULT_CONTEXT_COLLAPSE_THRESHOLD),
            reactive_model: None,
            canary_policy: ChannelCanaryPolicy::default(),
        }
    }
}

/// Engine counters (cost accounting + the cap-cut metric).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PtaStats {
    /// Function activations scanned (`(FuncId, context)` pairs).
    pub activations: usize,
    /// Points-to facts propagated (worklist inserts).
    pub facts: usize,
    /// Pointer-flow edges created.
    pub flow_edges: usize,
    /// Call edges the co-evolution resolved (PTA side, before the
    /// base-graph union).
    pub call_edges_resolved: usize,
    /// Call-site activations whose callee set contained `Unknown`.
    pub call_sites_partial: usize,
    /// Fixed-point rounds of the lexical-environment capture analysis.
    pub env_rounds: usize,
    /// Number of callees collapsed into `PackedCtx::COLLAPSED` (`0-CFA`; `#98`).
    pub collapsed_0cfa_funcs: usize,
    /// The step budget fired (the driver degrades to rung 1).
    pub capped: bool,
    /// `true` whenever `roots: Option<&[FuncId]>` excluded at least one
    /// internal module function.
    pub root_sliced: bool,
}

/// The outcome of [`analyze`]: the co-evolved call graph plus the
/// query tables and counters.
pub struct PtaOutcome {
    pub(super) graph: CallGraph,
    pub(super) tables: Rung2Tables,
    pub(super) stats: PtaStats,
}

impl PtaOutcome {
    /// The co-evolved call graph (base edges ∪ PTA-resolved edges).
    pub fn graph(&self) -> &CallGraph {
        &self.graph
    }

    /// The engine counters.
    pub fn stats(&self) -> &PtaStats {
        &self.stats
    }

    /// Split into the graph (for the solver), the tables (for the
    /// oracle), and the counters.
    pub fn into_parts(self) -> (CallGraph, Rung2Tables, PtaStats) {
        (self.graph, self.tables, self.stats)
    }
}

/// Run the whole-module PTA: the co-evolution fixed point, then the
/// graph assembly (base edges ∪ PTA edges), the stripped value answers,
/// and the lexical-environment tables.
///
/// # Note
///
/// Constructs an internal [`ModuleLinkTable`] with
/// [`crate::module_link::SpecifierPolicy::STANDARD`]. Platform-bundle callers
/// (`@bundle:`, `@normalized:`, Metro, etc.) should build a linkage table via
/// [`ModuleLinkTable::build_with_policy`] and call [`analyze_with_links_and_roots`]
/// (or [`PtaSession::new`]).
pub fn analyze(module: &Module, base: &CallGraph, config: &PtaConfig) -> PtaOutcome {
    let links = ModuleLinkTable::build_with_harness(module, config.harness_func);
    analyze_with_links_and_roots(module, &links, base, config, None)
}

/// Demand-driven / root-sliced `k=1` pointer analysis reusing a prebuilt
/// [`ModuleLinkTable`].
///
/// - When `roots` is `None`, runs whole-module PTA (identical to [`analyze`]).
/// - When `roots` is `Some(root_funcs)`, runs demand-driven expansion from
///   `root_funcs` via [`PtaSession`] without artificial root-count hop cliffs
///   (`#98`).
pub fn analyze_with_links_and_roots(
    module: &Module,
    links: &ModuleLinkTable,
    base: &CallGraph,
    config: &PtaConfig,
    roots: Option<&[FuncId]>,
) -> PtaOutcome {
    let mut session = PtaSession::new(module, links, base, config);
    session.expand_roots(roots);
    session.finish()
}
