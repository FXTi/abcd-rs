//! The taint IFDS problem: the four flow functions of
//! [`erek_analysis::dataflow::ifds::IfdsProblem`] specialized to
//! [`Fact`].
//!
//! ## Design rule (`design/analysis.md`)
//!
//! Flow functions are driven by `Op::operands()` + `Op::has_result()` —
//! the generic rule "a tainted operand taints the result" covers
//! `Mov`/binops/unops/compares/coercions/iterators — with explicit
//! per-family rules ONLY where semantics demand:
//!
//! - **LoadProp family** (`LoadProp`/`LoadPropIdx`/`LoadPropDyn`):
//!   access-path push/cut at the leading field key, matching heap facts by
//!   alloc-site intersection and local facts by positive-alias evidence.
//! - **StoreProp family** (incl. the `StoreOwnProp*` own-stores): the
//!   stored value's taint is re-keyed to a heap fact
//!   `(sites(object), key ++ fields)`; strong kills only under a single-site
//!   must-alias proof (`update_kind == Strong`), weak otherwise.
//! - **Calls** ([`erek_analysis::dataflow::ifds::IfdsProblem::call_flow`] /
//!   [`erek_analysis::dataflow::ifds::IfdsProblem::call_to_return_flow`]): N66 frame-slot arg→param
//!   mapping, summary application on the call-to-return edge, exclusive-kill
//!   of the call edge into the callee, and the fallback ladder.
//! - **Return wiring** ([`erek_analysis::dataflow::ifds::IfdsProblem::return_flow`]): return value →
//!   call result on the normal continuation; thrown value → the catch
//!   handler's `ExceptionParam` binding on handler return sites (T5).
//! - **Exception edges**: intraprocedural `Throw` → handler entry maps
//!   the thrown value's taint onto the catch binding
//!   ([`erek_ir::ValueDef::ExceptionParam`]) — "ExceptionParam taints the catch
//!   binding".
//!
//! Everything else is pass-through (facts survive) plus the generic
//! operand→result rule.

mod channel;
mod channel_index;
mod channel_subsumption;
mod classify;
mod cones;
mod cones_prop;
mod corridor;
mod corridor_harness;
mod dyn_key;
mod escape;
mod harness_escape;
mod ifds;
mod indexes;
mod lex_env;
mod liveness;
mod reactive_transfer;
mod reactive_wrappers;
mod sparse;
mod store_widen;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_arity_and_scaling;
#[cfg(test)]
mod tests_callee_param_relevance;
#[cfg(test)]
mod tests_channel_dispatch;
#[cfg(test)]
mod tests_channel_postings;
#[cfg(test)]
mod tests_deep_chain_convergence;
#[cfg(test)]
mod tests_fact_subsumption;
#[cfg(test)]
mod tests_fixpoint_convergence;
#[cfg(test)]
mod tests_local_sparse_flow;
#[cfg(test)]
mod tests_scaling;
#[cfg(test)]
mod tests_scc_widening;
#[cfg(test)]
mod tests_sparse;
#[cfg(test)]
mod tests_sparse_relevance;
#[cfg(test)]
mod tests_worklist_convergence;
mod transfer;
mod uncaught;

use std::borrow::Cow;
use std::cell::{Ref, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::hash::{BuildHasherDefault, Hasher};
use std::rc::Rc;
use std::sync::Arc;

use erek_analysis::callgraph::{CallGraph, ClosedDispatchIndex, ReactiveModelIndex};
use erek_analysis::control::CoroutineIndex;
use erek_analysis::dataflow::StaticLexEnvIndex;
use erek_analysis::dataflow::heap::{
    AllocSiteSet, FieldKey, Rung0AliasOracle, SingletonSiteClassifier,
};
use erek_analysis::dataflow::ifds::CallGraphOracle;
pub(crate) use erek_analysis::dataflow::{FuncBitSet, ParamBinding, param_binding};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::{BlockId, ClassId, FuncId, FuncRole, InstId, Module, Op, Sym, ValueId};

use crate::driver::{SinkSpec, SourceSpec, TaintConfig};
use crate::fact::Fact;
use crate::gap;
use crate::names::{
    ClassPropStores, callee_name_candidates_indexed_with_rules, normalize_specifier_with_rules,
    quick_callee_leaf_sym_with_rules,
};
use crate::oracle::Oracle;
use crate::platform::{PlatformNameRules, ReactiveTaintBuildCtx, ReactiveTaintViewCtx};
use crate::prototype::FamilyAnswer;
use crate::reactive::ReactiveTaintIndex;
use crate::summary::SummaryRegistry;

use self::cones::{GlobalReaderIndex, HeapSiteIndex, PropTouchIndex};
use self::corridor::CorridorState;
use self::dyn_key::DynKeyWriteIndex;
use self::harness_escape::HarnessHeapEscape;
#[cfg(test)]
use self::indexes::classify_dyn_prop_key;
use self::indexes::{
    HarnessGuard, build_exception_indexes, build_func_has_return,
    build_func_has_super_forward_args, build_func_is_main_0, build_global_stores_map,
    build_harness_guard, build_variadic_ops_index, const_string_sym, is_global_object,
    resolve_global_sources, resolve_module_import_sources, resolve_namespace_import_sources,
    resolve_require_module_info, resolve_require_module_sources,
};
pub(crate) use self::lex_env::is_synthetic_slot_sym;
use self::lex_env::{ExplicitLexEnvIndex, LexEnvReaderIndex, PrivateFieldIndex};
use self::liveness::{
    FuncAliasLoads, LocalLiveness, ValueAliasLoads, build_proxy_bridge_prop_index,
    collect_proxy_bridge_seeds,
};
use self::uncaught::UncaughtState;

/// How a call site is handled — the fallback ladder, memoized per site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum SiteClass {
    /// A summary applies (registry hit), caching hot-path primitive/JSON flags.
    Summary {
        name: Rc<str>,
        exclusive: bool,
        returns_primitive: bool,
        json_stringify_like: bool,
    },
    /// No summary; at least one resolved callee has a body — normal
    /// IFDS steps into it.
    BodyStep,
    /// No summary; callees are external or the callee is unknown but
    /// named (a global we have not summarized) — conservative keep.
    NativeKeep,
    /// No summary and no resolvable name — conservative keep.
    UnknownKeep,
}

type ModuleSlotUsers = HashMap<(ClassId, u32), Vec<FuncId>>;
type ProxyBridgePropIndex = HashMap<ValueId, Vec<(Sym, ValueId)>>;
type VariadicOpsMap = DetHashMap<FuncId, Box<[(InstId, Option<u16>)]>>;

/// Deterministic fixed-seed integer mixer for lookup-only internal memo tables
/// (`N20`-safe, zero `unsafe`, zero `RandomState` SipHash overhead).
#[derive(Default)]
pub(crate) struct DetIntHasher(u64);

impl DetIntHasher {
    const K: u64 = 0x517c_c1b7_2722_0a95;

    #[inline]
    fn mix(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(Self::K);
    }
}

impl Hasher for DetIntHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let (chunks, rem) = bytes.as_chunks::<8>();
        for &c in chunks {
            self.mix(u64::from_le_bytes(c));
        }
        if !rem.is_empty() {
            let mut buf = [0u8; 8];
            buf[..rem.len()].copy_from_slice(rem);
            self.mix(u64::from_le_bytes(buf));
        }
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.mix(u64::from(i));
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.mix(i);
    }

    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.mix(i as u64);
    }
}

pub(crate) type DetHashMap<K, V> = HashMap<K, V, BuildHasherDefault<DetIntHasher>>;
pub(crate) type DetHashSet<K> = HashSet<K, BuildHasherDefault<DetIntHasher>>;

/// The taint problem over a module + call graph + the rung-selected
/// alias oracle ([`Oracle`]: rung-0 baseline, rung-1 demand-driven
/// engine, or rung-2 whole-module PTA) + summary registry + source/sink config.
pub struct TaintProblem<'m> {
    module: &'m Module,
    callgraph: &'m CallGraph,
    links: Cow<'m, ModuleLinkTable>,
    prop_stores: ClassPropStores,
    global_stores: HashMap<Sym, Vec<ValueId>>,
    has_dyn_global_store: bool,
    /// Scoped `(FuncId, handler BlockId) -> exception ValueId` for intraprocedural
    /// and per-call exceptional dispatch.
    func_handler_exc: HashMap<(FuncId, BlockId), ValueId>,
    /// Protected-block -> handler-block pairs `(prot_block, handler_block)` (`T1`).
    protected_handler_edges: HashSet<(BlockId, BlockId)>,
    /// Packed `InstId::index() -> bool` bitset of `catch.handler` first instructions (`#99`).
    catch_entry_insts: FuncBitSet,
    /// Packed `BlockId::index() -> bool` bitset of blocks covered by at least one catch handler (`#99`).
    protected_blocks: FuncBitSet,
    /// Packed `BlockId::index() -> bool` bitset of blocks covered by an untyped catch-all handler (`#99`).
    catch_all_blocks: FuncBitSet,
    /// Concrete runtime singleton allocation-site classifier (`D5`); `None` when
    /// delegating directly to `Oracle::Rung2::singletons()`.
    singletons: Option<SingletonSiteClassifier>,
    /// Static lexical-environment scope table for Rung 0/1 `LexVar` `level` shift (`R10`).
    static_lex_env: StaticLexEnvIndex,
    /// Whole-module explicit SSA lexical-environment index (`EnvBase::Value` + `Op::GetEnv`; `#107`).
    explicit_lex_env: ExplicitLexEnvIndex,
    /// Pre-indexed synthetic symbols for `#private` class fields (`LoadPrivate`/`StorePrivate`/`DefinePrivate`).
    private_fields: PrivateFieldIndex,
    /// Retained whole-module [`ReactiveModelIndex`] reused by [`Self::ensure_closed_dispatch`]
    /// and released by [`Self::shrink_for_path_replay`].
    reactive_model: Option<Arc<ReactiveModelIndex>>,
    /// Pre-indexed monomorphic reactive property bridges, wrappers, and channel taint tables.
    reactive: ReactiveTaintIndex,
    /// Packed `FuncId::index() -> bool` bitset of functions containing at least one `Op::Return`.
    func_has_return: FuncBitSet,
    /// Packed `FuncId::index() -> bool` bitset of functions named `"func_main_0"`.
    func_is_main_0: FuncBitSet,
    /// Packed `FuncId::index() -> bool` bitset of functions containing `CallKind::SuperForwardAllArgs` (`#99`).
    func_has_super_forward_args: FuncBitSet,
    /// Per-function backward SSA local liveness for pruning dead `TaintBase::Local` facts.
    liveness: LocalLiveness,
    /// Lazy memo per `ValueId::index()`: `0 = unknown`, `1 = dead-prunable`,
    /// `2 = has aliasing property loads in its owning function`.
    value_keep_flag: RefCell<Vec<u8>>,
    /// Per-function lazy index of property loads with non-empty `site_info_at(object).sites`.
    func_alias_loads: RefCell<Vec<Option<Box<FuncAliasLoads>>>>,
    /// Cached `(func_idx, block_max_pos, word_masks)` for locals with `value_keep_flag == 2`.
    value_alias_loads: RefCell<DetHashMap<ValueId, ValueAliasLoads>>,
    oracle: RefCell<Oracle<'m>>,
    /// Compact `Op::Throw` operand site cache retained when `oracle` is dropped before path replay.
    throw_replay_sites: HashMap<(InstId, ValueId), AllocSiteSet>,
    registry: &'m SummaryRegistry,
    config: &'m TaintConfig,
    /// Final `.`-segment leaves of configured [`SinkSpec::Call`] targets.
    sink_leaves: HashSet<String>,
    /// Packed `InstId::index() -> bool` bitset of configured [`SinkSpec::Call`] sites (`#99`).
    sink_call_sites: FuncBitSet,
    /// Per-function `(InstId, Option<start_index>)` of `GetUnmappedArgs` (`None`)
    /// and `CopyRestArgs` (`Some(start_index)`) instructions.
    variadic_ops: VariadicOpsMap,
    /// `(func, param indices)` seeds, resolved from the config's
    /// function-name source specs, `CallbackParam` specs, and proxy bridge
    /// registrations at construction.
    param_seeds: Vec<(FuncId, Vec<ValueId>)>,
    /// Module-interned names whose `TryGetGlobal` / `globalThis.<name>` results are sources
    /// (`Sym -> wildcard_depth`).
    global_sources: HashMap<Sym, u8>,
    /// Call sites whose return values are tainted via `SourceSpec::CallReturn` (`N20` ordered).
    call_return_sources: BTreeSet<InstId>,
    /// Trailing `(err, data)` / `(data)` callback edges at `CallReturn` source sites.
    source_cb_edges: BTreeMap<InstId, Vec<FuncId>>,
    /// `(ClassId, ext_slot)` external imports tainted via `SourceSpec::ModuleImport`:
    /// `None` = whole-value taint, `Some(syms)` = field-sensitive namespace taint.
    module_import_sources: HashMap<(ClassId, u32), Option<Vec<Sym>>>,
    /// `(ClassId, req_idx)` `GetModuleNamespace` external imports tainted via `SourceSpec::ModuleImport`.
    namespace_import_sources: HashMap<(ClassId, u32), Option<Vec<Sym>>>,
    /// `Op::RequireModule` instructions tainted via `SourceSpec::ModuleImport` (`#107`).
    require_module_sources: HashMap<InstId, Option<Vec<Sym>>>,
    /// Resolved non-empty target module entry functions per `Op::RequireModule` instruction (`#107`).
    require_module_edges: BTreeMap<InstId, Vec<FuncId>>,
    /// Pre-indexed coroutine `ResumeGenerator` await pairings and synthetic rethrow sites (`#100`).
    coroutine_idx: CoroutineIndex,
    /// Per-site fallback-ladder classification (memo).
    site_class: RefCell<DetHashMap<InstId, SiteClass>>,
    /// Counter-free peek fallback-ladder classification memo (`#99`).
    pub(super) peek_site_class: std::cell::RefCell<DetHashMap<InstId, SiteClass>>,
    /// Sites already counted (counters are per-site, not per-fact).
    counted: RefCell<HashSet<InstId>>,
    /// The applied-summary log: `(call site, summary name)` in
    /// application order — reported by the driver.
    applied: RefCell<Vec<(InstId, String)>>,
    /// Fast dedup set accompanying `applied` so logging stays `O(1)` per fact.
    applied_seen: RefCell<HashSet<InstId>>,
    /// Receiver-family memo (one entry per queried receiver
    /// value; engine answers are point-independent at rung 1).
    proto_memo: RefCell<HashMap<ValueId, FamilyAnswer>>,
    /// Callback-gap edges (eager scan, [`crate::gap`]): summary call
    /// site → resolved callback bodies. The driver layers them onto
    /// the solver's call graph (`GapCallGraph`); the flow functions
    /// consult them to recognize gap edges.
    gap_edges: BTreeMap<InstId, Vec<FuncId>>,
    /// `O(1)` membership set of call sites present in `gap_edges` (`#99`).
    gap_call_sites: DetHashSet<InstId>,
    /// Fresh-result memo ([`TaintProblem::fresh_result_site`]).
    fresh_memo: RefCell<DetHashMap<ValueId, Option<InstId>>>,
    /// Callback-gap counters: call
    /// sites whose callback summary applied AND the callback value
    /// resolved to at least one user body.
    gap_resolved: usize,
    /// Callback-gap sites whose callback value did NOT resolve —
    /// the honest fallback (mini-gap tag only; gap.rs module docs).
    gap_unresolved: usize,
    /// Packed `FuncId::index() -> bool` set of non-empty functions that directly
    /// contain a `0 -> d` source trigger (`#99`).
    direct_zero_sources: FuncBitSet,
    /// Packed `FuncId::index() -> bool` backward-then-forward reachable function set
    /// from `initial_seeds` (`direct_zero_sources ∪ param_seeds ∪ harness.fid`; `#98`).
    active_funcs: FuncBitSet,
    /// Packed `FuncId::index() -> bool` backward caller cone of functions that
    /// can generate `0 -> d` taint facts across `callgraph ∪ gap_edges`.
    zero_needed: FuncBitSet,
    /// Call-site instructions across which `call_flow_out` has transferred at least
    /// one `Fact::Taint` (activates `EntryRoot::UserCall` roots in `ChannelObserverIndex`).
    pub(super) pending_user_call_insts: RefCell<DetHashSet<InstId>>,
    /// Precomputed synthetic lifecycle harness call and allocation-site guard.
    harness: HarnessGuard,
    /// Reverse callback-gap caller index (`callee FuncId -> caller FuncIds`).
    rev_gap_callers: HashMap<FuncId, Vec<FuncId>>,
    /// Reverse callback-gap call-site index (`callee FuncId -> call InstIds`).
    rev_gap_call_insts: HashMap<FuncId, Vec<InstId>>,
    /// One-time lazy index `(src_cid, src_slot) -> Vec<FuncId>` of functions
    /// reading `TaintBase::ModuleVar(src_cid, src_slot)` directly or via ES links.
    module_slot_users: RefCell<Option<ModuleSlotUsers>>,
    /// Lazily memoized `(src_cid, src_slot) -> FuncBitSet` of functions that can
    /// transitively reach a module-variable reader of `(src_cid, src_slot)`.
    module_var_readers: RefCell<DetHashMap<(ClassId, u32), FuncBitSet>>,
    /// One-time lazy index of functions reading named or dynamic globals (`#78`).
    global_reader_index: RefCell<Option<GlobalReaderIndex>>,
    /// Lazily memoized `sym -> FuncBitSet` of functions that can transitively
    /// reach a global reader of `sym`.
    global_readers: RefCell<DetHashMap<Sym, FuncBitSet>>,
    /// One-time lazy heap-site dereference index across all rungs (`0`/`1`/`2`),
    /// with precomputed `O(1)` `unknown_deref_cone` and `imprecise_lex_cone`.
    heap_site_index: RefCell<Option<HeapSiteIndex>>,
    /// Lazily memoized `site_iid -> FuncBitSet` backward caller cone of `HeapSiteIndex::by_site`.
    heap_site_cone: RefCell<DetHashMap<InstId, FuncBitSet>>,
    /// Lazily memoized `site_iid -> FuncBitSet` backward caller cone of `HeapSiteIndex::sink_or_sum_by_site`.
    sink_or_sum_site_cone: RefCell<DetHashMap<InstId, FuncBitSet>>,
    /// Lazily memoized `site_iid -> FuncBitSet` backward caller cone stopping at `inst_func(site)`.
    outside_site_cone: RefCell<DetHashMap<InstId, FuncBitSet>>,
    /// One-time lazy `Op::GetLexVar` reader index over `active_funcs` (`#99`).
    lex_env_reader_index: RefCell<Option<LexEnvReaderIndex>>,
    /// Memoized transitive lexical-descendant bitsets per `owner: FuncId` (`#99`).
    lex_descendants_memo: RefCell<HashMap<FuncId, FuncBitSet>>,
    /// Memoized non-outliving local lexical-env downward call scope per `owner: FuncId` (`#99`).
    owner_local_env_scope_memo: RefCell<HashMap<FuncId, Option<FuncBitSet>>>,
    /// Lazily memoized `(site_iid, slot_opt) -> FuncBitSet` slot-aware lexical-env reader cone (`#99`).
    outside_env_slot_cone: RefCell<HashMap<(InstId, Option<u16>), FuncBitSet>>,
    /// One-time lazy escape index for non-harness `Heap(sites)` facts crossing the lifecycle harness.
    harness_heap_escape: RefCell<Option<HarnessHeapEscape>>,
    /// Lazily memoized `FuncBitSet` backward caller cone of `Op::GetLexVar` readers.
    lex_var_readers: RefCell<Option<FuncBitSet>>,
    /// One-time lazy index of functions touching named/dynamic properties.
    prop_touch_index: RefCell<Option<PropTouchIndex>>,
    /// Lazily memoized `prop_sym -> FuncBitSet` backward caller cone of `prop_touch_index`.
    prop_touch_cone: RefCell<DetHashMap<Sym, FuncBitSet>>,
    /// Lazily memoized `prop_sym -> FuncBitSet` backward caller cone of property readers.
    prop_read_cone: RefCell<DetHashMap<Sym, FuncBitSet>>,
    /// Lazily memoized `prop_sym -> FuncBitSet` backward caller cone of unknown-receiver named readers.
    prop_unknown_cone: RefCell<DetHashMap<Sym, FuncBitSet>>,
    /// Lazily memoized `prop_sym -> FuncBitSet` backward caller cone of named property writers.
    prop_write_cone: RefCell<DetHashMap<Sym, FuncBitSet>>,
    /// One-time lazy `FuncId::index() -> u16` bitmask of `this` (bit `0`) and positional
    /// formals `0..15` (bits `1..16`) that may return or escape (`#98`, `#99`).
    param_ret_or_esc: RefCell<Option<Box<[u16]>>>,
    /// One-time lazy `(to_json_sites, object_proto_has_to_json)` cache for `JSON.stringify`.
    to_json_hazard: RefCell<Option<(HashSet<InstId>, bool)>>,
    /// Lazily memoized `caller_fid -> (backward_caller_ancestors, reaches_harness)`.
    caller_ancestors: RefCell<HashMap<FuncId, (FuncBitSet, bool)>>,
    /// Memoized `(caller_fid, owner_callee_or_max, source_fact_id) -> observable` answers.
    caller_obs_memo: RefCell<DetHashMap<(FuncId, u32, u32), bool>>,
    /// Memoized `(callee_fid, source_fact_id) -> bool` callee-owned `Heap` exit blocks (`#99`).
    state_leave_owner_memo: RefCell<DetHashMap<(FuncId, u32), bool>>,
    /// Dense `InstId::index() -> u8` memo of intraprocedural SSA escape classification
    /// (`0 = uncomputed`, `1 = DirectOnly`, `2 = ContainerOnly`, `3 = Escapes`; `#99`).
    site_local_escape_memo: RefCell<Vec<u8>>,
    /// Dense `InstId::index() -> u8` memo of `site_can_exit_to_harness`
    /// (`0 = uncomputed`, `1 = false`, `2 = true`; `#99`).
    pub(super) site_exit_harness_memo: RefCell<Vec<u8>>,
    /// Lazily memoized upward/global escape classification per heap site (`#78`, `#84`).
    site_upward_escape_memo: RefCell<HashMap<InstId, bool>>,
    /// One-time lazy map `param_vid -> (owning FuncId, param_index)`.
    param_owner: RefCell<Option<DetHashMap<ValueId, (FuncId, usize)>>>,
    /// Memoized closed caller-argument site set for formal parameters (`#78`, `#84`).
    closed_param_memo: RefCell<DetHashMap<ValueId, Option<AllocSiteSet>>>,
    /// Lazily memoized sorted candidate heap sites written to each reactive channel `Sym` (`#97`, `#99`).
    channel_write_sites_memo: RefCell<DetHashMap<Sym, Box<[InstId]>>>,
    /// Memoized closed-caller-aware dynamic property-key classification (`#98`),
    /// retained across [`Self::shrink_for_path_replay`] for witness-replay exactness.
    dyn_key_memo: RefCell<DetHashMap<ValueId, FieldKey>>,
    /// Lazy whole-module write/sealing pre-index backing `classify_dyn_prop_key_precise` (`#98`).
    dyn_key_writes: RefCell<Option<DynKeyWriteIndex>>,
    /// Lazy whole-module closed class/method/singleton dispatch index (`#84`, `#97`, `#98`).
    closed_dispatch: RefCell<Option<Arc<ClosedDispatchIndex>>>,
    /// Lazy `G_store_all` Tarjan SCC + per-`(c_all, prop_sym)` store-widening index (`#98`, `#99`).
    store_widen_index: RefCell<Option<store_widen::StoreWidenIndex>>,
    /// Sink-corridor (`S_corridor_safe`), Root-SCC `Zero` seeds, and continuation memos (`#99`).
    corridor_state: CorridorState,
    /// Precomputed uncaught-exception observer cone and coroutine pairing helpers (`#99`, `#100`).
    uncaught_state: UncaughtState,
    /// Pre-looked-up `Sym` for `"value"` (used by `Iterator.prototype.{next,return}`; `#99`).
    iter_value_sym: Option<Sym>,
    /// Packed `(checked_bits, result_bits)` memo for `cannot_be_user_heap_site(ValueId)` (`#99`).
    non_heap_val_memo: RefCell<(Vec<u64>, Vec<u64>)>,
    /// Packed `2`-bit-per-`InstId` memo (`0 = unchecked`, `1 = false`, `2 = true`,
    /// `3 = per_callee`) for [`Self::suppress_body_for_exclusive_summary`] (`#99`).
    excl_summary_memo: RefCell<Vec<u64>>,
    /// Lazy per-function sparse relevance index (`#99`).
    func_sparse_index: RefCell<Vec<Option<Box<sparse::FuncSparseIndex>>>>,
    /// Lazy index of `(singleton_site, prop_sym)` pairs with potential `D5` overwrites (`#99`).
    strong_kill_index: RefCell<Option<channel::StrongKillIndex>>,
    /// Lazy whole-module monotone global state channel observer index (`#99`).
    channel_observer_index: RefCell<Option<Box<channel::ChannelObserverIndex>>>,
    /// Test-only toggle disabling sparse intraprocedural jumps for dense-vs-sparse L1 checks.
    disable_sparse_for_test: bool,
    /// `true` after [`Self::shrink_for_path_replay`] drops heavy cone indexes.
    in_path_replay: bool,
}

impl<'m> TaintProblem<'m> {
    /// Build the problem over `module`. Source specs that name functions
    /// are resolved against [`erek_ir::FunctionData::name`]; global-load
    /// source names are interned into the module's symbol table copy —
    /// interning is by string equality, so a spec for a name the module
    /// never mentions simply never fires (the local table internment is
    /// keyed on the same strings via a side table below).
    pub fn new(
        module: &'m Module,
        callgraph: &'m CallGraph,
        oracle: Oracle<'m>,
        registry: &'m SummaryRegistry,
        config: &'m TaintConfig,
    ) -> Self {
        let links = ModuleLinkTable::build(module);
        Self::new_with_links(module, links, callgraph, oracle, registry, config)
    }

    /// Build the problem reusing a precomputed [`ModuleLinkTable`].
    pub fn new_with_links(
        module: &'m Module,
        links: ModuleLinkTable,
        callgraph: &'m CallGraph,
        oracle: Oracle<'m>,
        registry: &'m SummaryRegistry,
        config: &'m TaintConfig,
    ) -> Self {
        Self::new_with_harness(module, links, callgraph, oracle, registry, config, None)
    }

    /// Build the problem reusing a precomputed [`ModuleLinkTable`] and an explicit
    /// [`erek_analysis::lifecycle::LifecycleHarness::func`] (`D3`).
    pub fn new_with_harness(
        module: &'m Module,
        links: ModuleLinkTable,
        callgraph: &'m CallGraph,
        oracle: Oracle<'m>,
        registry: &'m SummaryRegistry,
        config: &'m TaintConfig,
        harness_func: Option<FuncId>,
    ) -> Self {
        let prop_stores = ClassPropStores::build(module);
        Self::new_with_indexed(
            module,
            Cow::Owned(links),
            prop_stores,
            callgraph,
            oracle,
            registry,
            config,
            harness_func,
        )
    }

    /// Build the problem reusing [`ModuleLinkTable`], [`ClassPropStores`], and
    /// explicit `harness_func` (`D3`).
    #[expect(
        clippy::too_many_arguments,
        reason = "internal constructor accepting prebuilt module indexes and harness handle"
    )]
    pub(crate) fn new_with_indexed(
        module: &'m Module,
        links: Cow<'m, ModuleLinkTable>,
        prop_stores: ClassPropStores,
        callgraph: &'m CallGraph,
        oracle: Oracle<'m>,
        registry: &'m SummaryRegistry,
        config: &'m TaintConfig,
        harness_func: Option<FuncId>,
    ) -> Self {
        Self::new_with_indexed_and_reactive(
            module,
            links,
            prop_stores,
            callgraph,
            oracle,
            registry,
            config,
            harness_func,
            None,
        )
    }

    /// Build the problem reusing [`ModuleLinkTable`], [`ClassPropStores`],
    /// `harness_func`, and an optional prebuilt [`ReactiveModelIndex`].
    #[expect(
        clippy::too_many_arguments,
        reason = "internal constructor accepting prebuilt module indexes, harness handle, and reactive model"
    )]
    pub(crate) fn new_with_indexed_and_reactive(
        module: &'m Module,
        links: Cow<'m, ModuleLinkTable>,
        prop_stores: ClassPropStores,
        callgraph: &'m CallGraph,
        oracle: Oracle<'m>,
        registry: &'m SummaryRegistry,
        config: &'m TaintConfig,
        harness_func: Option<FuncId>,
        reactive_model: Option<Arc<ReactiveModelIndex>>,
    ) -> Self {
        let harness_func = harness_func.or_else(|| {
            module
                .functions
                .iter()
                .position(|fd| fd.role == FuncRole::SyntheticHarness)
                .map(|i| FuncId::new(i as u32))
        });
        let name_rules = config.name_rules();
        let mut param_seeds = Vec::new();
        let global_sources = resolve_global_sources(module, config);
        for spec in &config.sources {
            if let SourceSpec::FunctionParams { name, params } = spec {
                for (fi, f) in module.functions.iter().enumerate() {
                    if name == "*" || module.sym.resolve(f.name) == Some(name.as_str()) {
                        let values: Vec<ValueId> = match params {
                            Some(indices) => indices
                                .iter()
                                .filter_map(|&i| f.params.get(i as usize).copied())
                                .collect(),
                            None => f.params.clone(),
                        };
                        if !values.is_empty() {
                            param_seeds.push((FuncId::new(fi as u32), values));
                        }
                    }
                }
            }
        }
        let (global_stores, has_dyn_global_store) = build_global_stores_map(module);
        let indexes::ExceptionIndexes {
            func_handler_exc,
            protected_handler_edges,
            catch_entry_insts,
            protected_blocks,
            catch_all_blocks,
        } = build_exception_indexes(module);
        let singletons = match &oracle {
            Oracle::Rung2(..) => None,
            Oracle::Rung0(_) | Oracle::Rung1(..) => Some(
                SingletonSiteClassifier::build_with_links(module, &links, callgraph, harness_func),
            ),
        };
        let static_lex_env = StaticLexEnvIndex::build(module, &links);
        let explicit_lex_env = ExplicitLexEnvIndex::build(module, &links);
        let private_fields =
            PrivateFieldIndex::build(module, &links, &static_lex_env, &explicit_lex_env);
        let reactive_model = reactive_model.unwrap_or_else(|| {
            Arc::new(match config.platform_model.as_deref() {
                Some(model) => model.build_reactive_model(module, &links),
                None => ReactiveModelIndex::from_es_accessors_with_links_and_lex_env(
                    module,
                    &links,
                    &static_lex_env,
                ),
            })
        });
        let reactive = match config.platform_model.as_deref() {
            Some(model) => model.build_reactive_taint(&ReactiveTaintBuildCtx {
                module,
                links: &links,
                prop_stores: &prop_stores,
                static_lex_env: &static_lex_env,
                reactive_model: &reactive_model,
                callgraph,
                oracle: &oracle,
                registry,
                global_stores: &global_stores,
                has_dyn_global_store,
                harness_func,
            }),
            None => ReactiveTaintIndex::from_reactive_model_bridges(module, &reactive_model),
        };
        let func_has_return = build_func_has_return(module);
        let func_is_main_0 = build_func_is_main_0(module);
        let func_has_super_forward_args = build_func_has_super_forward_args(module);
        let module_import_sources = resolve_module_import_sources(module, &links, config);
        let namespace_import_sources = resolve_namespace_import_sources(module, &links, config);
        let require_module_sources = resolve_require_module_sources(module, config);
        let sink_leaves: HashSet<String> = config
            .sinks
            .iter()
            .map(|s| match s {
                SinkSpec::Call { name } => name.rsplit('.').next().unwrap_or(name).to_owned(),
            })
            .collect();
        let variadic_ops = build_variadic_ops_index(module);

        let call_source_names: HashSet<&str> = config
            .sources
            .iter()
            .filter_map(|s| match s {
                SourceSpec::CallReturn { name } => Some(name.as_str()),
                _ => None,
            })
            .collect();

        let callback_param_specs: Vec<(&str, usize, &[u16])> = config
            .sources
            .iter()
            .filter_map(|s| match s {
                SourceSpec::CallbackParam {
                    name,
                    callback_arg,
                    tainted_params,
                } if !tainted_params.is_empty() => {
                    Some((name.as_str(), *callback_arg, tainted_params.as_slice()))
                }
                _ => None,
            })
            .collect();

        let registrars = if config.lifecycle_harness {
            name_rules.map_or(&[][..], PlatformNameRules::jsbridge_registrars)
        } else {
            &[][..]
        };

        let mut call_return_sources = BTreeSet::new();
        let mut source_cb_edges: BTreeMap<InstId, Vec<FuncId>> = BTreeMap::new();
        let mut proxy_bridge_props: Option<ProxyBridgePropIndex> = None;
        if !call_source_names.is_empty()
            || !callback_param_specs.is_empty()
            || !registrars.is_empty()
        {
            let mut wanted_leaves: HashSet<&str> = call_source_names
                .iter()
                .map(|s| s.rsplit('.').next().unwrap_or(s))
                .collect();
            for &(spec_name, _, _) in &callback_param_specs {
                wanted_leaves.insert(spec_name.rsplit('.').next().unwrap_or(spec_name));
            }
            for reg in registrars {
                wanted_leaves.insert(reg.leaf_name);
            }
            for (call, edge) in callgraph.sites() {
                let Some(inst) = module.inst(call) else {
                    continue;
                };
                let Op::Call { callee, args, .. } = &inst.op else {
                    continue;
                };
                if let Some(leaf_sym) = quick_callee_leaf_sym_with_rules(
                    module,
                    &links,
                    &prop_stores,
                    name_rules,
                    edge.caller,
                    *callee,
                ) {
                    let direct_match = module
                        .sym
                        .resolve(leaf_sym)
                        .map(|s| s.rsplit('.').next().unwrap_or(s))
                        .is_some_and(|l| wanted_leaves.contains(l));
                    let resolved_match = !direct_match
                        && callgraph.callees_of_call_at(call).iter().any(|f| {
                            module
                                .func(*f)
                                .and_then(|fd| module.sym.resolve(fd.name))
                                .map(|n| n.rsplit('.').next().unwrap_or(n))
                                .is_some_and(|l| wanted_leaves.contains(l))
                        });
                    if !direct_match && !resolved_match {
                        continue;
                    }
                }
                let mut cands = callee_name_candidates_indexed_with_rules(
                    module,
                    &links,
                    Some(&prop_stores),
                    name_rules,
                    edge.caller,
                    *callee,
                );
                for f in callgraph.callees_of_call_at(call) {
                    if let Some(fd) = module.func(*f)
                        && let Some(n) = module.sym.resolve(fd.name)
                        && !cands.iter().any(|x| x == n)
                    {
                        cands.push(n.to_owned());
                    }
                }
                if !call_source_names.is_empty()
                    && cands.iter().any(|c| call_source_names.contains(c.as_str()))
                {
                    call_return_sources.insert(call);
                    if let Some(&last_arg) = args.last() {
                        let cb_funcs = gap::resolve_callback_funcs(module, &oracle, last_arg, call);
                        if !cb_funcs.is_empty() {
                            source_cb_edges.insert(call, cb_funcs);
                        }
                    }
                }
                for &(spec_name, cb_arg_idx, tainted_params) in &callback_param_specs {
                    if !cands.iter().any(|c| c == spec_name) {
                        continue;
                    }
                    let Some(&cb_val) = args.get(cb_arg_idx) else {
                        continue;
                    };
                    let mut cb_funcs = gap::resolve_callback_funcs(module, &oracle, cb_val, call);
                    cb_funcs.sort();
                    cb_funcs.dedup();
                    for cb_fid in cb_funcs {
                        let Some(fd) = module.func(cb_fid) else {
                            continue;
                        };
                        let formals: Vec<ValueId> = match param_binding(module, cb_fid) {
                            ParamBinding::Precise { formal_base, .. } => tainted_params
                                .iter()
                                .filter_map(|&p| {
                                    fd.params.get(formal_base + usize::from(p)).copied()
                                })
                                .collect(),
                            ParamBinding::OverApproxAll => fd.params.clone(),
                        };
                        if !formals.is_empty() {
                            if let Some((_, existing)) =
                                param_seeds.iter_mut().find(|(f, _)| *f == cb_fid)
                            {
                                for v in formals {
                                    if !existing.contains(&v) {
                                        existing.push(v);
                                    }
                                }
                            } else {
                                let mut deduped = Vec::with_capacity(formals.len());
                                for v in formals {
                                    if !deduped.contains(&v) {
                                        deduped.push(v);
                                    }
                                }
                                param_seeds.push((cb_fid, deduped));
                            }
                        }
                    }
                }
                for reg in registrars {
                    if cands.iter().any(|c| c == reg.canonical_callee)
                        && let Some(&proxy_obj) = args.get(reg.proxy_obj_arg)
                    {
                        let prop_idx = proxy_bridge_props
                            .get_or_insert_with(|| build_proxy_bridge_prop_index(module));
                        collect_proxy_bridge_seeds(
                            module,
                            &oracle,
                            prop_idx,
                            proxy_obj,
                            reg.method_list_arg.and_then(|mi| args.get(mi).copied()),
                            call,
                            &mut param_seeds,
                        );
                    }
                }
            }
        }

        let mut require_module_edges: BTreeMap<InstId, Vec<FuncId>> = BTreeMap::new();
        for fd in &module.functions {
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    let Op::RequireModule { specifier } = &inst.op else {
                        continue;
                    };
                    let info = resolve_require_module_info(
                        module,
                        &links,
                        Some(callgraph),
                        iid,
                        *specifier,
                        name_rules,
                    );
                    let mut cals: Vec<FuncId> = info
                        .entry_funcs
                        .iter()
                        .copied()
                        .filter(|&f| {
                            module
                                .func(f)
                                .is_some_and(|efd| !efd.is_external && !efd.blocks.is_empty())
                        })
                        .collect();
                    cals.sort_unstable();
                    cals.dedup();
                    if !cals.is_empty() {
                        require_module_edges.insert(iid, cals);
                    }
                    if !call_source_names.is_empty() {
                        let matched_src = call_source_names.contains("require")
                            || info.spec_str.as_deref().is_some_and(|s| {
                                call_source_names.contains(s)
                                    || call_source_names.contains(
                                        normalize_specifier_with_rules(s, name_rules).as_ref(),
                                    )
                            })
                            || info.entry_funcs.iter().any(|&ef| {
                                module
                                    .func(ef)
                                    .and_then(|efd| module.sym.resolve(efd.name))
                                    .is_some_and(|n| call_source_names.contains(n))
                            });
                        if matched_src {
                            call_return_sources.insert(iid);
                        }
                    }
                }
            }
        }

        let coroutine_idx = CoroutineIndex::build(module);
        let liveness = LocalLiveness::new(module.functions.len());
        let value_keep_flag = RefCell::new(vec![0u8; module.values.len()]);
        let mut alias_loads_init = Vec::with_capacity(module.functions.len());
        alias_loads_init.resize_with(module.functions.len(), || None);
        let func_alias_loads = RefCell::new(alias_loads_init);
        let value_alias_loads = RefCell::new(DetHashMap::default());
        let mut sparse_index_init = Vec::with_capacity(module.functions.len());
        sparse_index_init.resize_with(module.functions.len(), || None);
        let func_sparse_index = RefCell::new(sparse_index_init);

        let mut problem = TaintProblem {
            module,
            callgraph,
            links,
            prop_stores,
            global_stores,
            has_dyn_global_store,
            func_handler_exc,
            protected_handler_edges,
            catch_entry_insts,
            protected_blocks,
            catch_all_blocks,
            singletons,
            static_lex_env,
            explicit_lex_env,
            private_fields,
            reactive_model: Some(reactive_model),
            reactive,
            func_has_return,
            func_is_main_0,
            func_has_super_forward_args,
            liveness,
            value_keep_flag,
            func_alias_loads,
            value_alias_loads,
            oracle: RefCell::new(oracle),
            throw_replay_sites: HashMap::new(),
            registry,
            config,
            sink_leaves,
            sink_call_sites: FuncBitSet::default(),
            variadic_ops,
            param_seeds,
            global_sources,
            call_return_sources,
            source_cb_edges: source_cb_edges.clone(),
            module_import_sources,
            namespace_import_sources,
            require_module_sources,
            require_module_edges,
            coroutine_idx,
            site_class: RefCell::new(DetHashMap::default()),
            peek_site_class: std::cell::RefCell::new(DetHashMap::default()),
            counted: RefCell::new(HashSet::new()),
            applied: RefCell::new(Vec::new()),
            applied_seen: RefCell::new(HashSet::new()),
            proto_memo: RefCell::new(HashMap::new()),
            gap_edges: BTreeMap::new(),
            gap_call_sites: DetHashSet::default(),
            fresh_memo: RefCell::new(DetHashMap::default()),
            gap_resolved: 0,
            gap_unresolved: 0,
            direct_zero_sources: FuncBitSet::default(),
            active_funcs: FuncBitSet::default(),
            zero_needed: FuncBitSet::default(),
            pending_user_call_insts: RefCell::new(DetHashSet::default()),
            harness: build_harness_guard(module, harness_func),
            rev_gap_callers: HashMap::new(),
            rev_gap_call_insts: HashMap::new(),
            module_slot_users: RefCell::new(None),
            module_var_readers: RefCell::new(DetHashMap::default()),
            global_reader_index: RefCell::new(None),
            global_readers: RefCell::new(DetHashMap::default()),
            heap_site_index: RefCell::new(None),
            heap_site_cone: RefCell::new(DetHashMap::default()),
            sink_or_sum_site_cone: RefCell::new(DetHashMap::default()),
            outside_site_cone: RefCell::new(DetHashMap::default()),
            lex_env_reader_index: RefCell::new(None),
            lex_descendants_memo: RefCell::new(HashMap::new()),
            owner_local_env_scope_memo: RefCell::new(HashMap::new()),
            outside_env_slot_cone: RefCell::new(HashMap::new()),
            harness_heap_escape: RefCell::new(None),
            lex_var_readers: RefCell::new(None),
            prop_touch_index: RefCell::new(None),
            prop_touch_cone: RefCell::new(DetHashMap::default()),
            prop_read_cone: RefCell::new(DetHashMap::default()),
            prop_unknown_cone: RefCell::new(DetHashMap::default()),
            prop_write_cone: RefCell::new(DetHashMap::default()),
            param_ret_or_esc: RefCell::new(None),
            to_json_hazard: RefCell::new(None),
            caller_ancestors: RefCell::new(HashMap::new()),
            caller_obs_memo: RefCell::new(DetHashMap::default()),
            state_leave_owner_memo: RefCell::new(DetHashMap::default()),
            site_local_escape_memo: RefCell::new(vec![0u8; module.insts.len()]),
            site_exit_harness_memo: RefCell::new(Vec::new()),
            site_upward_escape_memo: RefCell::new(HashMap::new()),
            param_owner: RefCell::new(None),
            closed_param_memo: RefCell::new(DetHashMap::default()),
            channel_write_sites_memo: RefCell::new(DetHashMap::default()),
            dyn_key_memo: RefCell::new(DetHashMap::default()),
            dyn_key_writes: RefCell::new(None),
            closed_dispatch: RefCell::new(None),
            store_widen_index: RefCell::new(None),
            corridor_state: CorridorState::default(),
            uncaught_state: UncaughtState::default(),
            iter_value_sym: module.sym.get("value"),
            non_heap_val_memo: RefCell::new((
                vec![0u64; module.values.len().div_ceil(64)],
                vec![0u64; module.values.len().div_ceil(64)],
            )),
            excl_summary_memo: RefCell::new(vec![0u64; module.insts.len().div_ceil(32)]),
            func_sparse_index,
            strong_kill_index: RefCell::new(None),
            channel_observer_index: RefCell::new(None),
            disable_sparse_for_test: false,
            in_path_replay: false,
        };
        // Eager gap scan (gap.rs): static edges, counter-free.
        let (mut edges, resolved, unresolved) = problem.scan_gap_edges();
        for (call, cb_funcs) in source_cb_edges {
            let entry = edges.entry(call).or_default();
            for f in cb_funcs {
                if !entry.contains(&f) {
                    entry.push(f);
                }
            }
            entry.sort();
        }
        let build_rev_gap = |edges_map: &BTreeMap<InstId, Vec<FuncId>>, links: &ModuleLinkTable| {
            let mut callers: HashMap<FuncId, Vec<FuncId>> = HashMap::new();
            let mut insts: HashMap<FuncId, Vec<InstId>> = HashMap::new();
            for (&call_iid, callees) in edges_map {
                if let Some(inst) = module.inst(call_iid)
                    && let Some(caller_fid) = links.func_of_block(inst.block)
                {
                    for &cb in callees {
                        callers.entry(cb).or_default().push(caller_fid);
                        insts.entry(cb).or_default().push(call_iid);
                    }
                }
            }
            (callers, insts)
        };
        {
            let mut reactive = std::mem::take(&mut problem.reactive);
            reactive.prune_body_resolved_calls(problem.reactive_model.as_deref(), |iid| {
                problem.call_has_body_callee(iid)
            });
            reactive.rebuild_derived_channel_tables();
            reactive.rebuild_call_bits(module.insts.len());
            problem.reactive = reactive;
        }
        if let Some(model) = config.platform_model.as_deref() {
            let (pre_callers, pre_insts) = build_rev_gap(&edges, &problem.links);
            problem.gap_call_sites = edges.keys().copied().collect();
            problem.rev_gap_callers = pre_callers;
            problem.rev_gap_call_insts = pre_insts;
            let mut next_reactive = problem.reactive.clone();
            let view_ctx = ReactiveTaintViewCtx::new(&problem);
            model.populate_reactive_view_edges(&view_ctx, &mut next_reactive, &mut edges);
            problem.reactive = next_reactive;
        }
        let (rev_gap_callers, rev_gap_call_insts) = build_rev_gap(&edges, &problem.links);
        problem
            .harness
            .finalize_call_routing(module, &problem.links, callgraph, &edges);
        problem.gap_call_sites = edges.keys().copied().collect();
        problem.gap_edges = edges;
        problem.rev_gap_callers = rev_gap_callers;
        problem.rev_gap_call_insts = rev_gap_call_insts;
        problem.gap_resolved = resolved;
        problem.gap_unresolved = unresolved;
        problem.direct_zero_sources = problem.compute_direct_zero_sources();
        problem.specialize_thin_channel_wrappers();
        problem.finalize_reactive_tables();
        {
            let mut nh_memo = problem.non_heap_val_memo.borrow_mut();
            nh_memo.0.fill(0);
            nh_memo.1.fill(0);
            let mut excl_memo = problem.excl_summary_memo.borrow_mut();
            excl_memo.fill(0);
            for &cs in &problem.reactive.specialized_thin_channel_calls {
                let idx = cs.index();
                if let Some(w) = excl_memo.get_mut(idx >> 5) {
                    let shift = (idx & 31) * 2;
                    *w = (*w & !(3u64 << shift)) | (2u64 << shift);
                }
            }
        }
        problem.active_funcs = problem.compute_active_funcs();
        problem.zero_needed = problem.compute_zero_needed();
        problem.sink_call_sites = problem.build_sink_call_sites();
        problem.init_uncaught_state();
        problem.init_corridor_and_root_seeds();
        problem
    }

    #[inline]
    pub(crate) fn module(&self) -> &'m Module {
        self.module
    }

    #[inline]
    pub(crate) fn static_lex_env(&self) -> &StaticLexEnvIndex {
        &self.static_lex_env
    }

    #[inline]
    pub(crate) fn reactive_model(&self) -> Option<&ReactiveModelIndex> {
        self.reactive_model.as_deref()
    }

    #[inline]
    pub(crate) fn callgraph(&self) -> &'m CallGraph {
        self.callgraph
    }

    #[inline]
    pub(crate) fn oracle_ref(&self) -> Ref<'_, Oracle<'m>> {
        self.oracle.borrow()
    }

    #[inline]
    pub(crate) fn registry(&self) -> &'m SummaryRegistry {
        self.registry
    }

    #[inline]
    pub(crate) fn global_stores(&self) -> &HashMap<Sym, Vec<ValueId>> {
        &self.global_stores
    }

    #[inline]
    pub(crate) fn harness_fid(&self) -> Option<FuncId> {
        self.harness.fid
    }

    #[inline]
    pub(super) fn name_rules(&self) -> Option<&'m dyn PlatformNameRules> {
        self.config.name_rules()
    }

    #[cfg(test)]
    pub(crate) fn set_disable_sparse_for_test(&mut self, disable: bool) {
        self.disable_sparse_for_test = disable;
    }

    #[inline]
    pub(crate) fn is_sink_call_site(&self, call: InstId) -> bool {
        self.sink_call_sites.get(call.index())
    }

    #[inline]
    pub(crate) fn is_modeled_reactive_call(&self, call: InstId) -> bool {
        self.reactive.is_modeled_reactive_call(call)
    }

    #[inline]
    pub(crate) fn require_module_edges(&self) -> &BTreeMap<InstId, Vec<FuncId>> {
        &self.require_module_edges
    }

    /// Release heavy points-to tables, liveness arrays, and cone caches prior to
    /// witness-path index construction (`#78`), retaining only compact replay state
    /// needed by [`Self::return_flow`] and [`Self::call_uncaught_exit_flow`].
    pub(crate) fn shrink_for_path_replay(
        &mut self,
        result: &erek_analysis::dataflow::ifds::IfdsResult<Fact>,
    ) {
        let mut reached = FuncBitSet::new(self.module.functions.len());
        let mut reached_list = Vec::new();
        for &(target_node, _) in result.reached_node_facts() {
            if let Some(inst) = self.module.inst(target_node)
                && let Some(fid) = self.links.func_of_block(inst.block)
                && reached.set(fid.index())
            {
                reached_list.push(fid);
            }
        }
        for &(_, origin) in result.global_origins() {
            if let Some(inst) = self.module.inst(origin.publisher)
                && let Some(fid) = self.links.func_of_block(inst.block)
                && reached.set(fid.index())
            {
                reached_list.push(fid);
            }
        }
        let zero = Fact::Zero;
        for fid in reached_list {
            let Some(fd) = self.module.func(fid) else {
                continue;
            };
            for &b in &fd.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    let Some(inst) = self.module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::Call { .. } | Op::RequireModule { .. } => {
                            if !self.site_class.borrow().contains_key(&iid) {
                                let cls = self
                                    .peek_site_class
                                    .borrow()
                                    .get(&iid)
                                    .cloned()
                                    .unwrap_or_else(|| self.compute_class(iid, true).0);
                                self.site_class.borrow_mut().insert(iid, cls);
                            }
                        }
                        Op::LoadPropDyn { key, .. }
                        | Op::StorePropDyn { key, .. }
                        | Op::StoreOwnPropDyn { key, .. } => {
                            let _ = self.classify_dyn_prop_key_precise(*key);
                        }
                        Op::Throw { value } if result.has_non_zero_fact_at(iid, &zero) => {
                            let mut union_sites = self.oracle.borrow().known_sites_at(*value, iid);
                            if let Some(fs) = self.fresh_result_site(*value) {
                                union_sites.insert(fs);
                            }
                            self.throw_replay_sites.insert((iid, *value), union_sites);
                        }
                        _ => {}
                    }
                }
            }
        }
        for (iid, val) in self.reactive.replay_operand_pairs() {
            if let Some(inst) = self.module.inst(iid)
                && self
                    .links
                    .func_of_block(inst.block)
                    .is_some_and(|f| reached.get(f.index()))
            {
                let mut union_sites = self.oracle.borrow().known_sites_at(val, iid);
                if let Some(fs) = self.fresh_result_site(val) {
                    union_sites.insert(fs);
                }
                if !union_sites.is_empty() {
                    self.throw_replay_sites.insert((iid, val), union_sites);
                }
            }
        }

        *self.oracle.borrow_mut() = Oracle::Rung0(Rung0AliasOracle::with_links_and_graph(
            self.module,
            &self.links,
            self.callgraph,
            self.harness.fid,
        ));
        self.singletons = None;
        self.prop_stores = ClassPropStores::default();
        self.global_stores = HashMap::new();
        self.static_lex_env = StaticLexEnvIndex::empty();
        self.private_fields = PrivateFieldIndex::empty();
        self.reactive_model = None;
        self.reactive.shrink_for_path_replay();
        self.coroutine_idx = CoroutineIndex::default();
        self.variadic_ops = DetHashMap::default();
        self.func_has_super_forward_args = FuncBitSet::default();
        self.liveness.clear();
        *self.value_keep_flag.borrow_mut() = Vec::new();
        *self.non_heap_val_memo.borrow_mut() = (Vec::new(), Vec::new());
        *self.excl_summary_memo.borrow_mut() = Vec::new();
        *self.func_alias_loads.borrow_mut() = Vec::new();
        *self.value_alias_loads.borrow_mut() = DetHashMap::default();
        *self.module_slot_users.borrow_mut() = None;
        *self.module_var_readers.borrow_mut() = DetHashMap::default();
        *self.global_reader_index.borrow_mut() = None;
        *self.global_readers.borrow_mut() = DetHashMap::default();
        *self.heap_site_index.borrow_mut() = None;
        *self.heap_site_cone.borrow_mut() = DetHashMap::default();
        *self.sink_or_sum_site_cone.borrow_mut() = DetHashMap::default();
        *self.outside_site_cone.borrow_mut() = DetHashMap::default();
        *self.lex_env_reader_index.borrow_mut() = None;
        *self.lex_descendants_memo.borrow_mut() = HashMap::new();
        *self.owner_local_env_scope_memo.borrow_mut() = HashMap::new();
        *self.outside_env_slot_cone.borrow_mut() = HashMap::new();
        *self.harness_heap_escape.borrow_mut() = None;
        *self.lex_var_readers.borrow_mut() = None;
        *self.prop_touch_index.borrow_mut() = None;
        *self.prop_touch_cone.borrow_mut() = DetHashMap::default();
        *self.prop_read_cone.borrow_mut() = DetHashMap::default();
        *self.prop_unknown_cone.borrow_mut() = DetHashMap::default();
        *self.prop_write_cone.borrow_mut() = DetHashMap::default();
        *self.param_ret_or_esc.borrow_mut() = None;
        *self.to_json_hazard.borrow_mut() = None;
        *self.caller_ancestors.borrow_mut() = HashMap::new();
        *self.caller_obs_memo.borrow_mut() = DetHashMap::default();
        *self.state_leave_owner_memo.borrow_mut() = DetHashMap::default();
        *self.site_local_escape_memo.borrow_mut() = Vec::new();
        *self.site_exit_harness_memo.borrow_mut() = Vec::new();
        *self.site_upward_escape_memo.borrow_mut() = HashMap::new();
        *self.param_owner.borrow_mut() = None;
        *self.closed_param_memo.borrow_mut() = DetHashMap::default();
        *self.channel_write_sites_memo.borrow_mut() = DetHashMap::default();
        *self.dyn_key_writes.borrow_mut() = None;
        *self.closed_dispatch.borrow_mut() = None;
        *self.store_widen_index.borrow_mut() = None;
        self.corridor_state.clear_for_replay();
        self.uncaught_state.clear_for_replay();
        self.sink_call_sites = FuncBitSet::default();
        *self.func_sparse_index.borrow_mut() = Vec::new();
        *self.strong_kill_index.borrow_mut() = None;
        *self.channel_observer_index.borrow_mut() = None;
        self.protected_blocks = FuncBitSet::default();
        self.catch_all_blocks = FuncBitSet::default();
        self.harness.clear_for_replay();
        self.in_path_replay = true;
        *self.peek_site_class.borrow_mut() = DetHashMap::default();
        *self.proto_memo.borrow_mut() = HashMap::new();
        *self.fresh_memo.borrow_mut() = DetHashMap::default();
        *self.counted.borrow_mut() = HashSet::new();
        *self.applied.borrow_mut() = Vec::new();
        *self.applied_seen.borrow_mut() = HashSet::new();
        self.rev_gap_callers = HashMap::new();
        self.direct_zero_sources = FuncBitSet::default();
        self.active_funcs = FuncBitSet::default();
        self.zero_needed = FuncBitSet::default();
        *self.pending_user_call_insts.borrow_mut() = DetHashSet::default();
    }

    /// Compute the sound `FuncBitSet` of functions reachable in `IfdsSolver` from
    /// `initial_seeds` (`direct_zero_sources ∪ param_seeds ∪ harness.fid`), walking
    /// backward callers first (when `follow_returns_past_seeds || seed_all_functions`)
    /// and then forward callees across `callgraph ∪ gap_edges ∪ source_cb_edges` (`#98`).
    fn compute_active_funcs(&self) -> FuncBitSet {
        let n_funcs = self.module.functions.len();
        if self.direct_zero_sources.is_empty() && self.param_seeds.is_empty() {
            return FuncBitSet::new_all_set(n_funcs);
        }
        let mut active = FuncBitSet::new(n_funcs);
        if self.config.seed_all_functions {
            active.or_with(&self.direct_zero_sources);
        }
        for &(fid, _) in &self.param_seeds {
            if let Some(f) = self.module.func(fid)
                && !f.blocks.is_empty()
            {
                let _ = active.set(fid.index());
            }
        }
        if active.is_empty() {
            return FuncBitSet::new_all_set(n_funcs);
        }
        if let Some(hfid) = self.harness.fid
            && let Some(hf) = self.module.func(hfid)
            && !hf.blocks.is_empty()
        {
            let _ = active.set(hfid.index());
        }

        if self.config.follow_returns_past_seeds || self.config.seed_all_functions {
            let mut back_q: VecDeque<FuncId> = VecDeque::new();
            for fi in 0..n_funcs {
                if active.get(fi) {
                    back_q.push_back(FuncId::new(fi as u32));
                }
            }
            let mark_back = |fid: FuncId, act: &mut FuncBitSet, q: &mut VecDeque<FuncId>| {
                if let Some(f) = self.module.func(fid)
                    && !f.blocks.is_empty()
                    && act.set(fid.index())
                {
                    q.push_back(fid);
                }
            };
            while let Some(curr) = back_q.pop_front() {
                for &call_iid in self.callgraph.callers_of(curr) {
                    if let Some(inst) = self.module.inst(call_iid)
                        && let Some(cf) = self.links.func_of_block(inst.block)
                    {
                        mark_back(cf, &mut active, &mut back_q);
                    }
                }
                if let Some(gap_callers) = self.rev_gap_callers.get(&curr) {
                    for &cf in gap_callers {
                        mark_back(cf, &mut active, &mut back_q);
                    }
                }
                for (&req_iid, req_cals) in &self.require_module_edges {
                    if req_cals.contains(&curr)
                        && let Some(inst) = self.module.inst(req_iid)
                        && let Some(cf) = self.links.func_of_block(inst.block)
                    {
                        mark_back(cf, &mut active, &mut back_q);
                    }
                }
            }
        }

        let mut fwd_q: VecDeque<FuncId> = VecDeque::new();
        for fi in 0..n_funcs {
            if active.get(fi) {
                fwd_q.push_back(FuncId::new(fi as u32));
            }
        }
        let mark_fwd = |fid: FuncId, act: &mut FuncBitSet, q: &mut VecDeque<FuncId>| {
            if fid.index() < n_funcs
                && self.module.func(fid).is_some_and(|f| !f.blocks.is_empty())
                && act.set(fid.index())
            {
                q.push_back(fid);
            }
        };
        while let Some(u) = fwd_q.pop_front() {
            let Some(fd) = self.module.func(u) else {
                continue;
            };
            for &b in &fd.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    if !matches!(
                        self.module.inst(iid).map(|i| &i.op),
                        Some(Op::Call { .. } | Op::RequireModule { .. })
                    ) {
                        continue;
                    }
                    for &v in self.callgraph.callees_of_call_at(iid) {
                        mark_fwd(v, &mut active, &mut fwd_q);
                    }
                    if let Some(r_cals) = self.require_module_edges.get(&iid) {
                        for &v in r_cals {
                            mark_fwd(v, &mut active, &mut fwd_q);
                        }
                    }
                    if let Some(g_cals) = self.gap_edges.get(&iid) {
                        for &v in g_cals {
                            mark_fwd(v, &mut active, &mut fwd_q);
                        }
                    }
                    if let Some(s_cals) = self.source_cb_edges.get(&iid) {
                        for &v in s_cals {
                            mark_fwd(v, &mut active, &mut fwd_q);
                        }
                    }
                }
            }
        }
        active
    }

    /// Compute the packed set of non-empty functions that directly contain an
    /// intraprocedural or call-site `0 -> d` (`d != Zero`) source trigger (`#99`).
    fn compute_direct_zero_sources(&self) -> FuncBitSet {
        let n_funcs = self.module.functions.len();
        let mut direct = FuncBitSet::new(n_funcs);
        let mut mark_func = |fid: FuncId| {
            if let Some(f) = self.module.func(fid)
                && !f.blocks.is_empty()
            {
                let _ = direct.set(fid.index());
            }
        };

        for &call_iid in &self.call_return_sources {
            if let Some(inst) = self.module.inst(call_iid)
                && let Some(fid) = self.links.func_of_block(inst.block)
            {
                mark_func(fid);
            }
        }
        for &call_iid in self.source_cb_edges.keys() {
            if let Some(inst) = self.module.inst(call_iid)
                && let Some(fid) = self.links.func_of_block(inst.block)
            {
                mark_func(fid);
            }
        }
        for (&req_iid, opt) in &self.require_module_sources {
            if opt.as_ref().is_none_or(|syms| !syms.is_empty())
                && let Some(inst) = self.module.inst(req_iid)
                && let Some(fid) = self.links.func_of_block(inst.block)
            {
                mark_func(fid);
            }
        }
        if !self.global_sources.is_empty()
            || !self.module_import_sources.is_empty()
            || !self.namespace_import_sources.is_empty()
        {
            for (fi, f) in self.module.functions.iter().enumerate() {
                if f.blocks.is_empty() || direct.get(fi) {
                    continue;
                }
                let fid = FuncId::new(fi as u32);
                'blocks: for &b in &f.blocks {
                    let Some(bb) = self.module.block(b) else {
                        continue;
                    };
                    for &iid in &bb.insts {
                        let Some(inst) = self.module.inst(iid) else {
                            continue;
                        };
                        let matched = match &inst.op {
                            Op::TryGetGlobal { name, .. } => {
                                inst.result.is_some() && self.global_sources.contains_key(name)
                            }
                            Op::LoadProp { object, name } => {
                                inst.result.is_some()
                                    && self.global_sources.contains_key(name)
                                    && is_global_object(self.module, *object)
                            }
                            Op::LoadPropDyn { object, key } => {
                                inst.result.is_some()
                                    && is_global_object(self.module, *object)
                                    && const_string_sym(self.module, *key)
                                        .is_some_and(|s| self.global_sources.contains_key(&s))
                            }
                            Op::LoadModuleVar { index, kind } => {
                                inst.result.is_some()
                                    && !kind.is_local()
                                    && self.links.inst_class(self.module, iid).is_some_and(|cid| {
                                        self.module_import_sources.get(&(cid, *index)).is_some_and(
                                            |opt| opt.as_ref().is_none_or(|syms| !syms.is_empty()),
                                        )
                                    })
                            }
                            Op::GetModuleNamespace { index } => {
                                inst.result.is_some()
                                    && self.links.inst_class(self.module, iid).is_some_and(|cid| {
                                        self.namespace_import_sources
                                            .get(&(cid, *index))
                                            .is_some_and(|opt| {
                                                opt.as_ref().is_none_or(|syms| !syms.is_empty())
                                            })
                                    })
                            }
                            _ => false,
                        };
                        if matched {
                            let _ = direct.set(fid.index());
                            break 'blocks;
                        }
                    }
                }
            }
        }

        direct
    }

    /// Compute the packed backward caller cone (`callgraph ∪ gap_edges`) of
    /// functions capable of generating `0 -> d` taint facts.
    fn compute_zero_needed(&self) -> FuncBitSet {
        let n_funcs = self.module.functions.len();
        if !self.config.seed_all_functions {
            return FuncBitSet::new_all_set(n_funcs);
        }
        let mut zero_needed = self.direct_zero_sources.clone();
        for &(fid, _) in &self.param_seeds {
            if let Some(f) = self.module.func(fid)
                && !f.blocks.is_empty()
            {
                let _ = zero_needed.set(fid.index());
            }
        }
        if self.config.follow_returns_past_seeds {
            return zero_needed;
        }

        let mut queue: VecDeque<FuncId> = VecDeque::new();
        for fi in 0..n_funcs {
            if zero_needed.get(fi) {
                queue.push_back(FuncId::new(fi as u32));
            }
        }
        let mark = |fid: FuncId, zn: &mut FuncBitSet, q: &mut VecDeque<FuncId>| {
            if let Some(f) = self.module.func(fid)
                && !f.blocks.is_empty()
                && zn.set(fid.index())
            {
                q.push_back(fid);
            }
        };

        while let Some(curr) = queue.pop_front() {
            for &call_iid in self.callgraph.callers_of(curr) {
                if let Some(inst) = self.module.inst(call_iid)
                    && let Some(caller_fid) = self.links.func_of_block(inst.block)
                {
                    mark(caller_fid, &mut zero_needed, &mut queue);
                }
            }
            if let Some(gap_callers) = self.rev_gap_callers.get(&curr) {
                for &caller_fid in gap_callers {
                    mark(caller_fid, &mut zero_needed, &mut queue);
                }
            }
            for (&req_iid, req_cals) in &self.require_module_edges {
                if req_cals.contains(&curr)
                    && let Some(inst) = self.module.inst(req_iid)
                    && let Some(caller_fid) = self.links.func_of_block(inst.block)
                {
                    mark(caller_fid, &mut zero_needed, &mut queue);
                }
            }
        }

        zero_needed
    }
}
