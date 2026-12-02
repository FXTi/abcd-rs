//! Lazy per-function supergraph slice materialization, compact sets, fast
//! deterministic integer hashing, and factored two-phase balanced/unbalanced
//! IFDS tabulation engine (`#78`, `#84`, `#96`, `#99`).

use std::collections::{HashMap, HashSet, VecDeque};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::OnceLock;

use erek_ir::cfg::ExceptionHandlerMap;
use erek_ir::{BlockId, FuncId, InstId, Module, Op};

use crate::dataflow::pta::{DeltaScratch, HybridBitSet, WordAcc};

use super::factored::{CompactU32Set, FactoredGraph, FuncAnchorTable, UncVId, VId};
use super::global_lane::GlobalLane;
use super::sparse::SparseJumpCache;
use super::summaries::{
    CACHE_EXIT_COALESCED_RET, CACHE_EXIT_COALESCED_UNC, CallSiteId, ExitVId, SummaryTable,
};
use super::{
    CallGraphOracle, FactId, FlowSink, IfdsConfig, IfdsProblem, IfdsResult, ZERO_ANCHOR_ID,
};

const FLAG_IS_CALL: u8 = 1 << 0;
const FLAG_CALL_MAY_THROW_UNCAUGHT: u8 = 1 << 1;
const FLAG_IS_EXIT: u8 = 1 << 2;
const FLAG_IS_RETURN: u8 = 1 << 3;
const FLAG_CALL_HAS_EXC_HANDLER: u8 = 1 << 4;

/// Fast deterministic 64-bit integer hasher for lookup-only solver tables (`#99`, `N20`).
#[derive(Default)]
pub(super) struct DetIntHasher(u64);

impl Hasher for DetIntHasher {
    #[inline(always)]
    fn finish(&self) -> u64 {
        let mut h = self.0;
        h ^= h >> 33;
        h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
        h ^ (h >> 33)
    }

    #[inline(always)]
    fn write(&mut self, bytes: &[u8]) {
        let mut h = self.0;
        for &b in bytes {
            h = (h ^ u64::from(b)).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
        self.0 = h;
    }

    #[inline(always)]
    fn write_u32(&mut self, i: u32) {
        self.0 = (self.0 ^ u64::from(i)).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    #[inline(always)]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0 ^ i).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    #[inline(always)]
    fn write_usize(&mut self, i: usize) {
        self.write_u64(i as u64);
    }
}

pub(super) type DetHashMap<K, V> = HashMap<K, V, BuildHasherDefault<DetIntHasher>>;
pub(super) type DetHashSet<K> = HashSet<K, BuildHasherDefault<DetIntHasher>>;

/// Compact per-function supergraph slice materialized lazily on first visit (`#78`).
#[derive(Default)]
pub(super) struct FuncSupergraph {
    /// Entry instruction of `func.entry()`, if present.
    start_point: Option<InstId>,
    /// Minimum instruction ID when `inst_ids` is empty (dense arithmetic indexing).
    base_iid: u32,
    /// Empty in dense mode (`off = iid.raw() - base_iid`); sorted raw `InstId`s
    /// when a function's instruction IDs span a wide range.
    inst_ids: Box<[u32]>,
    /// Bitflags (`FLAG_*`) per local instruction slot.
    flags: Box<[u8]>,
    /// CSR offsets (`len == flags.len() + 1` when `!flags.is_empty()`, else empty)
    /// into `succ_targets`.
    succ_offsets: Box<[u32]>,
    /// Flattened intraprocedural (normal + exceptional) successor `InstId`s.
    succ_targets: Box<[InstId]>,
}

impl FuncSupergraph {
    fn build(module: &Module, func_id: FuncId) -> Self {
        let Some(f) = module.func(func_id) else {
            return Self::default();
        };
        let first_inst = |b: BlockId| -> Option<InstId> {
            module.block(b).and_then(|bb| bb.insts.first().copied())
        };
        let start_point = f.entry().and_then(first_inst);

        let exc_map = (!f.try_regions.is_empty())
            .then(|| ExceptionHandlerMap::build(module, func_id))
            .flatten();
        let mut block_has_catch_all = vec![false; f.blocks.len()];
        if let Some(map) = &exc_map {
            for region in &f.try_regions {
                let region_catch_all = region
                    .catches
                    .iter()
                    .any(|c| c.type_class.is_none() && map.block_index(c.handler).is_some());
                if region_catch_all {
                    for &prot_block in &region.protected {
                        if let Some(bi) = map.block_index(prot_block) {
                            block_has_catch_all[bi] = true;
                        }
                    }
                }
            }
        }

        // Collect `(raw_iid, flags, succ_start, succ_end)` in block order.
        let mut raw_entries: Vec<(u32, u8, u32, u32)> = Vec::new();
        let mut all_succs: Vec<InstId> = Vec::new();
        let mut succs_buf: Vec<InstId> = Vec::new();
        let mut min_iid = u32::MAX;
        let mut max_iid = 0u32;

        for (bi, &b) in f.blocks.iter().enumerate() {
            let Some(bb) = module.block(b) else {
                continue;
            };
            let has_catch_all = block_has_catch_all.get(bi).copied().unwrap_or(false);
            let exc_handlers = exc_map
                .as_ref()
                .map_or(&[][..], |map| map.handlers_of_index(bi));
            let has_exc_handler = exc_handlers.iter().any(|&h| first_inst(h).is_some());
            for (pos, &iid) in bb.insts.iter().enumerate() {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                succs_buf.clear();
                if pos + 1 < bb.insts.len() {
                    succs_buf.push(bb.insts[pos + 1]);
                } else {
                    for s in crate::control::block_succs(module, b) {
                        if let Some(first) = first_inst(s) {
                            succs_buf.push(first);
                        }
                    }
                }
                if !exc_handlers.is_empty() && inst.op.effects_in(module).may_throw {
                    for &h in exc_handlers {
                        if let Some(first) = first_inst(h)
                            && !succs_buf.contains(&first)
                        {
                            succs_buf.push(first);
                        }
                    }
                }

                let mut fl = 0u8;
                match &inst.op {
                    Op::Call { .. } | Op::RequireModule { .. } => {
                        fl |= FLAG_IS_CALL;
                        if !has_catch_all {
                            fl |= FLAG_CALL_MAY_THROW_UNCAUGHT;
                        }
                        if has_exc_handler {
                            fl |= FLAG_CALL_HAS_EXC_HANDLER;
                        }
                    }
                    Op::Return { .. } => {
                        fl |= FLAG_IS_EXIT | FLAG_IS_RETURN;
                    }
                    Op::Throw { .. } if !has_catch_all => {
                        fl |= FLAG_IS_EXIT;
                    }
                    _ => {}
                }

                let s_start = all_succs.len() as u32;
                all_succs.extend_from_slice(&succs_buf);
                let s_end = all_succs.len() as u32;
                let raw = iid.raw();
                if raw < min_iid {
                    min_iid = raw;
                }
                if raw > max_iid {
                    max_iid = raw;
                }
                raw_entries.push((raw, fl, s_start, s_end));
            }
        }

        if raw_entries.is_empty() {
            return Self {
                start_point,
                ..Self::default()
            };
        }

        raw_entries.sort_unstable_by_key(|e| e.0);
        raw_entries.dedup_by_key(|e| e.0);

        let n_insts = raw_entries.len();
        let span = (max_iid - min_iid) as usize + 1;
        let use_dense = span <= n_insts.saturating_mul(4).saturating_add(16);

        if use_dense {
            let mut flags = vec![0u8; span];
            let mut succ_offsets = Vec::with_capacity(span + 1);
            let mut succ_targets = Vec::with_capacity(all_succs.len());
            let mut cur = 0usize;
            for (off, flag_slot) in flags.iter_mut().enumerate() {
                succ_offsets.push(succ_targets.len() as u32);
                let want_raw = min_iid + off as u32;
                if let Some(&(raw, fl, s_start, s_end)) = raw_entries.get(cur)
                    && raw == want_raw
                {
                    *flag_slot = fl;
                    succ_targets.extend_from_slice(&all_succs[s_start as usize..s_end as usize]);
                    cur += 1;
                }
            }
            succ_offsets.push(succ_targets.len() as u32);
            Self {
                start_point,
                base_iid: min_iid,
                inst_ids: Box::new([]),
                flags: flags.into_boxed_slice(),
                succ_offsets: succ_offsets.into_boxed_slice(),
                succ_targets: succ_targets.into_boxed_slice(),
            }
        } else {
            let mut inst_ids = Vec::with_capacity(n_insts);
            let mut flags = Vec::with_capacity(n_insts);
            let mut succ_offsets = Vec::with_capacity(n_insts + 1);
            let mut succ_targets = Vec::with_capacity(all_succs.len());
            for &(raw, fl, s_start, s_end) in &raw_entries {
                inst_ids.push(raw);
                flags.push(fl);
                succ_offsets.push(succ_targets.len() as u32);
                succ_targets.extend_from_slice(&all_succs[s_start as usize..s_end as usize]);
            }
            succ_offsets.push(succ_targets.len() as u32);
            Self {
                start_point,
                base_iid: 0,
                inst_ids: inst_ids.into_boxed_slice(),
                flags: flags.into_boxed_slice(),
                succ_offsets: succ_offsets.into_boxed_slice(),
                succ_targets: succ_targets.into_boxed_slice(),
            }
        }
    }

    #[inline]
    pub(super) fn slot_len(&self) -> usize {
        self.flags.len()
    }

    #[inline]
    pub(super) fn local_slot(&self, inst: InstId) -> Option<usize> {
        if self.flags.is_empty() {
            return None;
        }
        if self.inst_ids.is_empty() {
            let off = inst.raw().checked_sub(self.base_iid)? as usize;
            (off < self.flags.len()).then_some(off)
        } else {
            self.inst_ids.binary_search(&inst.raw()).ok()
        }
    }

    #[inline]
    pub(super) fn slot_is_exit(&self, slot: usize) -> bool {
        (self.flags[slot] & FLAG_IS_EXIT) != 0
    }

    #[inline]
    pub(super) fn slot_is_call(&self, slot: usize) -> bool {
        (self.flags[slot] & FLAG_IS_CALL) != 0
    }

    #[inline]
    pub(super) fn succs_of_slot(&self, slot: usize) -> &[InstId] {
        let start = self.succ_offsets[slot] as usize;
        let end = self.succ_offsets[slot + 1] as usize;
        &self.succ_targets[start..end]
    }

    #[inline]
    fn flag(&self, inst: InstId, mask: u8) -> bool {
        self.local_slot(inst)
            .is_some_and(|slot| (self.flags[slot] & mask) != 0)
    }

    #[inline]
    fn succs(&self, inst: InstId) -> &[InstId] {
        let Some(slot) = self.local_slot(inst) else {
            return &[];
        };
        self.succs_of_slot(slot)
    }
}

enum BlockFuncMap<'b> {
    Borrowed(&'b [Option<FuncId>]),
    Owned(Vec<Option<FuncId>>),
}

impl BlockFuncMap<'_> {
    #[inline]
    fn as_slice(&self) -> &[Option<FuncId>] {
        match self {
            Self::Borrowed(s) => s,
            Self::Owned(v) => v,
        }
    }
}

/// Lazy per-visited-function supergraph view (`#78`): avoids pre-building
/// `inst_succs` / `is_call` / `call_may_throw_uncaught` / `is_exit` across
/// hundreds of thousands of unvisited functions.
pub(super) struct Supergraph<'m, 'b> {
    module: &'m Module,
    /// Block arena index → owning function (shared from `ModuleLinkTable` when available).
    block_func: BlockFuncMap<'b>,
    /// Function arena index → lazily materialized per-function supergraph.
    funcs: Vec<Option<Box<FuncSupergraph>>>,
}

impl<'m, 'b> Supergraph<'m, 'b> {
    pub(super) fn new(module: &'m Module, shared_block_func: Option<&'b [Option<FuncId>]>) -> Self {
        let block_func = match shared_block_func {
            Some(bf) if bf.len() >= module.blocks.len() => BlockFuncMap::Borrowed(bf),
            _ => {
                let mut owned = vec![None; module.blocks.len()];
                for (fi, f) in module.functions.iter().enumerate() {
                    let func = FuncId::new(fi as u32);
                    for &b in &f.blocks {
                        if let Some(slot) = owned.get_mut(b.index()) {
                            *slot = Some(func);
                        }
                    }
                }
                BlockFuncMap::Owned(owned)
            }
        };
        let mut funcs = Vec::with_capacity(module.functions.len());
        funcs.resize_with(module.functions.len(), || None);
        Supergraph {
            module,
            block_func,
            funcs,
        }
    }

    #[inline(always)]
    fn func_of(&self, inst: InstId) -> Option<FuncId> {
        let inst = self.module.inst(inst)?;
        self.block_func
            .as_slice()
            .get(inst.block.index())
            .copied()
            .flatten()
    }

    #[cold]
    #[inline(never)]
    fn materialize_func_cold(&mut self, func: FuncId) {
        if let Some(slot) = self.funcs.get_mut(func.index())
            && slot.is_none()
        {
            *slot = Some(Box::new(FuncSupergraph::build(self.module, func)));
        }
    }

    #[inline(always)]
    pub(super) fn ensure_func(&mut self, func: FuncId) -> Option<&FuncSupergraph> {
        if self.funcs.get(func.index())?.is_none() {
            self.materialize_func_cold(func);
        }
        self.funcs[func.index()].as_deref()
    }

    #[inline(always)]
    fn ensure_for_inst(&mut self, inst: InstId) -> Option<&FuncSupergraph> {
        let func = self.func_of(inst)?;
        self.ensure_func(func)
    }

    #[inline(always)]
    fn classify_node(&mut self, inst: InstId) -> (u8, usize) {
        let Some(fg) = self.ensure_for_inst(inst) else {
            return (0, 0);
        };
        let Some(slot) = fg.local_slot(inst) else {
            return (0, 0);
        };
        let flags = fg.flags[slot];
        let succ_len = (fg.succ_offsets[slot + 1] - fg.succ_offsets[slot]) as usize;
        (flags, succ_len)
    }

    #[inline(always)]
    fn node_flags(&mut self, inst: InstId) -> u8 {
        let Some(fg) = self.ensure_for_inst(inst) else {
            return 0;
        };
        fg.local_slot(inst).map_or(0, |slot| fg.flags[slot])
    }

    #[inline]
    fn start_point(&mut self, func: FuncId) -> Option<InstId> {
        self.ensure_func(func).and_then(|fg| fg.start_point)
    }

    #[inline]
    fn is_return(&mut self, inst: InstId) -> bool {
        self.ensure_for_inst(inst)
            .is_some_and(|fg| fg.flag(inst, FLAG_IS_RETURN))
    }

    #[inline]
    fn call_has_exc_handler(&mut self, call: InstId) -> bool {
        self.ensure_for_inst(call)
            .is_some_and(|fg| fg.flag(call, FLAG_CALL_HAS_EXC_HANDLER))
    }

    #[inline]
    fn normal_succ_len(&mut self, inst: InstId) -> usize {
        self.ensure_for_inst(inst)
            .map_or(0, |fg| fg.succs(inst).len())
    }

    #[inline]
    fn normal_succ_at(&mut self, inst: InstId, idx: usize) -> InstId {
        self.ensure_for_inst(inst)
            .and_then(|fg| fg.succs(inst).get(idx).copied())
            .unwrap_or(inst)
    }

    #[inline]
    fn return_site_len(&mut self, call: InstId) -> usize {
        self.normal_succ_len(call)
    }

    #[inline]
    fn return_site_at(&mut self, call: InstId, idx: usize) -> InstId {
        self.normal_succ_at(call, idx)
    }
}

/// Anchor-independent (`d1`/`d3`/`d4`-invariant) sparse-resolved caller return
/// `VId`s and uncaught `UncVId`s per `(call_site, callee, cache_exit, d_exit)` (`#99`).
struct CachedReturnSite {
    ret_vids: Box<[u32]>,
    unc_vids: Box<[u32]>,
    had_emission: bool,
}

/// Zero-allocation cached outcome for `is_identity_uncaught_subsumed_by_ctr`
/// exits (`#99`), avoiding `UncVId(call_site, d_exit)` creation whenever
/// `call_uncaught_exit_flow_out` emits identity passthrough `d_unc == d_exit`.
#[derive(Clone, Copy)]
enum UncaughtOnlyCache {
    Empty,
    SelfPassthrough(ExitVId),
    Other {
        start: u32,
        len: u16,
        self_caller_ev: Option<ExitVId>,
    },
}

pub(super) struct TabulationState<'m, 'b, 'p, P: IfdsProblem, C: CallGraphOracle> {
    module: &'m Module,
    problem: &'p P,
    callgraph: &'p C,
    config: IfdsConfig,
    graph: Supergraph<'m, 'b>,
    facts: Vec<P::Fact>,
    fact_ids: DetHashMap<P::Fact, u32>,
    zero_id: u32,
    /// Per-function local `AnchorId` bijection (`AnchorId(0)` is always `zero_id`; `#99`).
    anchors: FuncAnchorTable,
    /// Factored `(InstId, FactId)` intraprocedural graph (`#99`).
    fg: FactoredGraph,
    /// Factored interprocedural exit summaries (`ExitVId`) and `(call_site, callee)`
    /// batched return-join state (`CallSiteId`; `#99`).
    summaries: SummaryTable,
    /// Intraprocedural sparse next-relevant jump resolver (`#99`).
    sparse: SparseJumpCache,
    /// Opt-in monotone global state-channel lane (`#99`).
    global_lane: GlobalLane,
    /// Arena of cached sparse-resolved return/uncaught vertex lists (`index 0` is empty; `#99`).
    return_arena: Vec<CachedReturnSite>,
    /// RHS95 per-`(call_site, callee, cache_exit, d_exit)` cache indexing `return_arena` (`#99`).
    cached_returns: DetHashMap<(InstId, FuncId, InstId, u32), u32>,
    /// Flat arena of non-identity (`d_unc != d_exit`) `UncVId`s referenced by [`UncaughtOnlyCache::Other`] (`#99`).
    uncaught_only_arena: Vec<u32>,
    /// Cached uncaught-only exit transition keyed by `(CallSiteId, cache_exit, d_exit)` (`#99`).
    cached_uncaught_only: DetHashMap<(CallSiteId, InstId, u32), UncaughtOnlyCache>,
    /// Functions eligible to emit Phase-2 unbalanced returns (`true` for seeded
    /// functions and functions reached via an earlier Phase-2 unbalanced return; `#99`).
    seeded_or_unbalanced: Vec<bool>,
    /// Deterministic FIFO queue of `(func, exit_inst, d2)` triples awaiting Phase-2
    /// unbalanced return propagation (`#99`).
    pending_unbalanced_exits: VecDeque<(FuncId, InstId, u32)>,
    /// Lookup-only one-time deduplication set for normal `enqueue_unbalanced_exit` (`#99`).
    enqueued_unbalanced_exits: DetHashSet<(FuncId, InstId, u32)>,
    /// Lookup-only membership set of items currently sitting in `pending_unbalanced_exits` (`#99`).
    queued_unbalanced_exits: DetHashSet<(FuncId, InstId, u32)>,
    /// Reusable zero-copy transfer sink avoiding per-edge heap allocations.
    scratch_sink: FlowSink<P::Fact>,
    /// Reusable interned target-ID scratch buffer for leaf flow evaluations (`#84.3a`).
    scratch_ids: Vec<u32>,
    /// Reusable interned target-ID scratch buffer for outer `call_flow_out` loops (`#84.3a`).
    scratch_call_ids: Vec<u32>,
    /// Reusable `(CallSiteId, d3_aid)` scratch buffer for `expand_call_vertex` (`#99`).
    scratch_call_regs: Vec<(CallSiteId, u32)>,
    /// Reusable leaf target deduplication set (`seen_d3` / `seen_d5` / `seen_d6`; `#99`).
    scratch_seen: CompactU32Set,
    /// Reusable `VId` scratch set for `eval_return_site`.
    scratch_ret_vids: CompactU32Set,
    /// Reusable `UncVId` scratch set for `eval_return_site`.
    scratch_unc_vids: CompactU32Set,
    /// Reusable representation-preserving scratch pool for `drain_vertex_delta`.
    scratch_v_delta: DeltaScratch,
    /// Reusable representation-preserving scratch pool for `ExitVId` deltas.
    scratch_e_delta: DeltaScratch,
    /// Reusable representation-preserving scratch pool for `CallSiteId` `pending_d3s`.
    scratch_site_d3s: DeltaScratch,
    /// Reusable `O(1)` dirty-word accumulator for multi-contributor caller-anchor joins (`#99`).
    scratch_ca_acc: WordAcc,
    /// Reusable representation-preserving scratch pool for multi-contributor caller-anchor joins (`#99`).
    scratch_ca_delta: DeltaScratch,
    /// Reusable matching `CallSiteId` buffer for `process_exit_vid` (`#99`).
    scratch_match_sids: Vec<CallSiteId>,
    /// Reusable `CallSiteId` deduplication bitset for `process_exit_vid` (`#99`).
    scratch_match_sid_seen: Vec<u64>,
    /// Reusable matching `ExitVId` buffer for `process_site_replay` (`#99`).
    scratch_replay_evs: Vec<ExitVId>,
    /// Reusable `ExitVId` deduplication bitset for `process_site_replay` (`#99`).
    scratch_replay_ev_seen: Vec<u64>,
    /// Reusable `(Fact, scope_key)` scratch buffer for `publish_global` projections (`#99`).
    scratch_global_projs: Vec<(P::Fact, u32)>,
    /// Reusable reopened-function scratch buffer for `take_reopened_unbalanced_funcs` (`#99`).
    scratch_reopened_funcs: Vec<FuncId>,
    /// Reusable `(rep_exit, d_exit)` scratch buffer for `zero_settled_exits_of` (`#99`).
    scratch_reopened_exits: Vec<(InstId, u32)>,
    /// Executed dispatch steps (`#99`).
    steps_taken: usize,
    /// `true` iff `config.step_budget` stopped tabulation with pending work (`#99`).
    capped: bool,
}

impl<'m, 'b, 'p, P: IfdsProblem, C: CallGraphOracle> TabulationState<'m, 'b, 'p, P, C> {
    #[expect(
        clippy::too_many_arguments,
        reason = "internal solver state constructor from pre-interned zero fact tables"
    )]
    pub(super) fn new(
        module: &'m Module,
        problem: &'p P,
        callgraph: &'p C,
        config: IfdsConfig,
        graph: Supergraph<'m, 'b>,
        facts: Vec<P::Fact>,
        fact_ids: DetHashMap<P::Fact, u32>,
        zero_id: u32,
    ) -> Self {
        let num_funcs = module.functions.len();
        let coalesce_unc = problem.coalesce_uncaught_call_exits();
        Self {
            module,
            problem,
            callgraph,
            config,
            graph,
            facts,
            fact_ids,
            zero_id,
            anchors: FuncAnchorTable::new(num_funcs, zero_id),
            fg: FactoredGraph::new(),
            summaries: SummaryTable::new(num_funcs, zero_id, coalesce_unc),
            sparse: SparseJumpCache::new(problem.sparse_enabled()),
            global_lane: GlobalLane::new(
                config.follow_returns_past_seeds && problem.sparse_enabled(),
            ),
            return_arena: vec![CachedReturnSite {
                ret_vids: Box::new([]),
                unc_vids: Box::new([]),
                had_emission: false,
            }],
            cached_returns: DetHashMap::default(),
            uncaught_only_arena: Vec::new(),
            cached_uncaught_only: DetHashMap::default(),
            seeded_or_unbalanced: vec![false; num_funcs],
            pending_unbalanced_exits: VecDeque::new(),
            enqueued_unbalanced_exits: DetHashSet::default(),
            queued_unbalanced_exits: DetHashSet::default(),
            scratch_sink: FlowSink::new(),
            scratch_ids: Vec::new(),
            scratch_call_ids: Vec::new(),
            scratch_call_regs: Vec::new(),
            scratch_seen: CompactU32Set::default(),
            scratch_ret_vids: CompactU32Set::default(),
            scratch_unc_vids: CompactU32Set::default(),
            scratch_v_delta: DeltaScratch::new(),
            scratch_e_delta: DeltaScratch::new(),
            scratch_site_d3s: DeltaScratch::new(),
            scratch_ca_acc: WordAcc::new(),
            scratch_ca_delta: DeltaScratch::new(),
            scratch_match_sids: Vec::new(),
            scratch_match_sid_seen: Vec::new(),
            scratch_replay_evs: Vec::new(),
            scratch_replay_ev_seen: Vec::new(),
            scratch_global_projs: Vec::new(),
            scratch_reopened_funcs: Vec::new(),
            scratch_reopened_exits: Vec::new(),
            steps_taken: 0,
            capped: false,
        }
    }

    #[inline]
    fn try_charge_step(&mut self) -> bool {
        if let Some(limit) = self.config.step_budget
            && self.steps_taken >= limit
        {
            self.capped = true;
            return false;
        }
        self.steps_taken += 1;
        true
    }

    #[inline]
    fn call_may_throw_uncaught(&mut self, call: InstId) -> bool {
        let Some(caller_func) = self.graph.func_of(call) else {
            return false;
        };
        self.problem.has_uncaught_exit_observers(caller_func)
            && self
                .graph
                .ensure_func(caller_func)
                .is_some_and(|fg| fg.flag(call, FLAG_CALL_MAY_THROW_UNCAUGHT))
    }

    #[inline]
    fn enqueue_unbalanced_exit(&mut self, func: FuncId, exit: InstId, d2: u32) {
        if !self.problem.can_unbalanced_exit_return(
            self.module,
            func,
            exit,
            FactId(d2),
            &self.facts[d2 as usize],
        ) {
            return;
        }
        let key = (func, exit, d2);
        if self.enqueued_unbalanced_exits.insert(key) {
            self.queued_unbalanced_exits.insert(key);
            self.pending_unbalanced_exits.push_back(key);
        }
    }

    fn drain_reopened_unbalanced_funcs(&mut self) {
        if !self.config.follow_returns_past_seeds {
            return;
        }
        let mut reopened = std::mem::take(&mut self.scratch_reopened_funcs);
        reopened.clear();
        self.problem.take_reopened_unbalanced_funcs(&mut reopened);
        if reopened.is_empty() {
            self.scratch_reopened_funcs = reopened;
            return;
        }
        let mut zero_exits = std::mem::take(&mut self.scratch_reopened_exits);
        for &f in &reopened {
            if let Some(flag) = self.seeded_or_unbalanced.get_mut(f.index()) {
                *flag = true;
            }
            self.summaries.zero_settled_exits_of(f, &mut zero_exits);
            for &(rep_exit, d_exit) in &zero_exits {
                if !self.problem.can_unbalanced_exit_return(
                    self.module,
                    f,
                    rep_exit,
                    FactId(d_exit),
                    &self.facts[d_exit as usize],
                ) {
                    continue;
                }
                let key = (f, rep_exit, d_exit);
                self.enqueued_unbalanced_exits.insert(key);
                if self.queued_unbalanced_exits.insert(key) {
                    self.pending_unbalanced_exits.push_back(key);
                }
            }
        }
        self.scratch_reopened_exits = zero_exits;
        self.scratch_reopened_funcs = reopened;
    }

    fn intern_fact(&mut self, fact: P::Fact) -> u32 {
        if let Some(&id) = self.fact_ids.get(&fact) {
            return id;
        }
        let id = self.facts.len() as u32;
        self.fact_ids.insert(fact.clone(), id);
        self.facts.push(fact);
        if self.global_lane.is_enabled() && id != self.zero_id {
            let is_glob = self
                .problem
                .is_global_channel_fact(FactId(id), &self.facts[id as usize]);
            self.global_lane.set_fact_global(id, is_glob);
        }
        id
    }

    #[inline(always)]
    fn is_global_channel(&self, fact_id: u32) -> bool {
        self.global_lane.is_global(fact_id)
    }

    fn publish_global(
        &mut self,
        fact_id: u32,
        publisher: InstId,
        pred_fact_id: u32,
        is_initial_seed: bool,
    ) {
        let Some(scope_key) = self.global_lane.publish(
            self.module,
            self.problem,
            &self.facts,
            fact_id,
            publisher,
            pred_fact_id,
            is_initial_seed,
        ) else {
            return;
        };
        let mut projs = std::mem::take(&mut self.scratch_global_projs);
        projs.clear();
        self.problem.collect_global_channel_projections(
            self.module,
            publisher,
            scope_key,
            FactId(fact_id),
            &self.facts[fact_id as usize],
            &mut projs,
        );
        let mut last_proj: Option<(P::Fact, u32)> = None;
        for (pf, p_scope) in projs.drain(..) {
            let pid = if let Some((ref prev_pf, prev_id)) = last_proj
                && *prev_pf == pf
            {
                prev_id
            } else {
                let id = self.intern_fact(pf.clone());
                last_proj = Some((pf, id));
                id
            };
            if self.is_global_channel(pid) {
                self.global_lane.publish_with_scope(
                    pid,
                    publisher,
                    pred_fact_id,
                    is_initial_seed,
                    p_scope,
                );
            }
        }
        self.scratch_global_projs = projs;
    }

    fn mark_func_seeded_or_unbalanced(&mut self, func: FuncId) {
        if let Some(flag) = self.seeded_or_unbalanced.get_mut(func.index())
            && !*flag
        {
            *flag = true;
            let fe_len = self.summaries.func_exits(func).len();
            for fei in 0..fe_len {
                let Some(&ev) = self.summaries.func_exits(func).get(fei) else {
                    break;
                };
                if self.summaries.exit_contains_zero(ev) {
                    let en = self.summaries.exit_node(ev);
                    self.enqueue_unbalanced_exit(func, en.rep_exit, en.d_exit);
                }
            }
        }
    }

    fn drain_one_global_publication(&mut self) {
        let Some((fact_id, len)) =
            self.global_lane
                .pop_and_collect_readers(self.module, self.problem, &self.facts)
        else {
            return;
        };
        for idx in 0..len {
            let reader_inst = self.global_lane.reader_at(idx);
            let Some(r_func) = self.graph.func_of(reader_inst) else {
                continue;
            };
            self.mark_func_seeded_or_unbalanced(r_func);
            self.fg.seed_normal(ZERO_ANCHOR_ID, reader_inst, fact_id);
        }
    }

    /// Resolve `(target_node, target_fact)` via `SparseJumpCache` (when enabled
    /// and `target_fact != zero_id`) and push target `VId`s to `fg`'s active `scratch_out`.
    #[inline]
    fn add_sparse_out_edges(
        &mut self,
        func: Option<FuncId>,
        target_node: InstId,
        target_fact: u32,
    ) {
        if !self.sparse.is_enabled() || target_fact == self.zero_id {
            let dst_vid = self.fg.intern_vid(target_node, target_fact);
            self.fg.push_out_edge(dst_vid);
            return;
        }
        let Some(f) = func.or_else(|| self.graph.func_of(target_node)) else {
            let dst_vid = self.fg.intern_vid(target_node, target_fact);
            self.fg.push_out_edge(dst_vid);
            return;
        };
        let span = self.sparse.resolve_at(
            &mut self.graph,
            self.module,
            self.problem,
            f,
            target_node,
            FactId(target_fact),
            &self.facts[target_fact as usize],
        );
        for idx in 0..span.len() {
            let dst = self.sparse.target_at(span, target_node, idx);
            let dst_vid = self.fg.intern_vid(dst, target_fact);
            self.fg.push_out_edge(dst_vid);
        }
    }

    /// Seed `anchor` onto the sparse-resolved target `VId`s of `(target_node, target_fact)`
    /// inside `func` (used by Phase-2 unbalanced returns).
    #[inline]
    fn seed_sparse_anchor(
        &mut self,
        anchor: u32,
        func: Option<FuncId>,
        target_node: InstId,
        target_fact: u32,
    ) {
        if !self.sparse.is_enabled() || target_fact == self.zero_id {
            self.fg.seed_normal(anchor, target_node, target_fact);
            return;
        }
        let Some(f) = func.or_else(|| self.graph.func_of(target_node)) else {
            self.fg.seed_normal(anchor, target_node, target_fact);
            return;
        };
        let span = self.sparse.resolve_at(
            &mut self.graph,
            self.module,
            self.problem,
            f,
            target_node,
            FactId(target_fact),
            &self.facts[target_fact as usize],
        );
        for idx in 0..span.len() {
            let dst = self.sparse.target_at(span, target_node, idx);
            self.fg.seed_normal(anchor, dst, target_fact);
        }
    }

    /// Drain `sink` into caller-provided `ids` scratch buffer without allocating
    /// a fresh `Vec` per edge (`#84` Part 3a).
    fn drain_sink_into(
        &mut self,
        source: u32,
        keep_zero: bool,
        mut sink: FlowSink<P::Fact>,
        ids: &mut Vec<u32>,
    ) {
        ids.clear();
        let extra_cap = usize::from(sink.pass_through) + usize::from(keep_zero);
        ids.reserve(sink.extra_ids.len() + sink.facts.len() + extra_cap);
        let mut saw_zero = false;
        if sink.pass_through {
            if source == self.zero_id {
                saw_zero = true;
            }
            ids.push(source);
        }
        for raw_id in sink.extra_ids.drain(..) {
            if (raw_id.0 as usize) < self.facts.len() {
                if raw_id.0 == self.zero_id {
                    saw_zero = true;
                }
                ids.push(raw_id.0);
            }
        }
        for fact in sink.facts.drain(..) {
            let id = self.intern_fact(fact);
            if id == self.zero_id {
                saw_zero = true;
            }
            ids.push(id);
        }
        self.scratch_sink = sink;
        if keep_zero && !saw_zero {
            ids.push(self.zero_id);
        }
    }

    /// Compute a leaf flow function's interned target fact IDs into `scratch_ids`.
    fn compute_targets(
        &mut self,
        source: u32,
        f: impl FnOnce(&P, &Module, FactId, &P::Fact, &mut FlowSink<P::Fact>),
    ) -> Vec<u32> {
        let keep_zero = source == self.zero_id;
        self.compute_targets_with_zero(source, keep_zero, f)
    }

    /// Compute a leaf flow function's interned target fact IDs into `scratch_ids`,
    /// auto-injecting `Λ` only when `keep_zero` is `true`.
    fn compute_targets_with_zero(
        &mut self,
        source: u32,
        keep_zero: bool,
        f: impl FnOnce(&P, &Module, FactId, &P::Fact, &mut FlowSink<P::Fact>),
    ) -> Vec<u32> {
        let mut sink = std::mem::take(&mut self.scratch_sink);
        sink.clear();
        f(
            self.problem,
            self.module,
            FactId(source),
            &self.facts[source as usize],
            &mut sink,
        );
        let mut ids = std::mem::take(&mut self.scratch_ids);
        self.drain_sink_into(source, keep_zero, sink, &mut ids);
        ids
    }

    /// Compute `call_uncaught_exit_flow_out` target fact IDs into `scratch_ids`
    /// without injecting `Λ`.
    fn compute_uncaught_targets(
        &mut self,
        call_site: InstId,
        callee: FuncId,
        callee_exit: InstId,
        source: u32,
    ) -> Vec<u32> {
        let mut sink = std::mem::take(&mut self.scratch_sink);
        sink.clear();
        self.problem.call_uncaught_exit_flow_out(
            self.module,
            call_site,
            callee,
            callee_exit,
            FactId(source),
            &self.facts[source as usize],
            &mut sink,
        );
        let mut ids = std::mem::take(&mut self.scratch_ids);
        self.drain_sink_into(source, false, sink, &mut ids);
        ids
    }

    /// Compute `call_flow_out` target fact IDs into `scratch_call_ids`.
    fn compute_call_targets(&mut self, call: InstId, callee: FuncId, source: u32) -> Vec<u32> {
        let mut sink = std::mem::take(&mut self.scratch_sink);
        sink.clear();
        self.problem.call_flow_out(
            self.module,
            call,
            callee,
            FactId(source),
            &self.facts[source as usize],
            &mut sink,
        );
        let keep_zero =
            source == self.zero_id && self.problem.propagate_zero_to_callee(call, callee);
        let mut ids = std::mem::take(&mut self.scratch_call_ids);
        self.drain_sink_into(source, keep_zero, sink, &mut ids);
        ids
    }

    pub(super) fn run(mut self) -> IfdsResult<P::Fact> {
        let zero_id = self.zero_id;
        for (func, fact) in self.problem.initial_seeds() {
            if let Some(flag) = self.seeded_or_unbalanced.get_mut(func.index()) {
                *flag = true;
            }
            let Some(sp) = self.graph.start_point(func) else {
                continue;
            };
            let fact_id = self.intern_fact(fact);
            self.fg.seed_normal(ZERO_ANCHOR_ID, sp, zero_id);
            if self.is_global_channel(fact_id) {
                self.publish_global(fact_id, sp, zero_id, true);
            } else {
                self.fg.seed_normal(ZERO_ANCHOR_ID, sp, fact_id);
            }
        }

        loop {
            // Phase 1: 4-stage batched fixed point:
            //   0) Drain pending monotone global channel publications (`GlobalLane`);
            //   1) Drain all intraprocedural `VId` anchor deltas so `CallSiteId`
            //      and `ExitVId` deltas coalesce in bulk;
            //   2) Drain `site_replay_worklist` (`ΔR ⋈ S_settled`);
            //   3) Drain `exit_worklist` (`R_new ⋈ ΔS`, advancing `S_settled`).
            loop {
                while self.global_lane.has_work() {
                    if !self.try_charge_step() {
                        break;
                    }
                    self.drain_one_global_publication();
                }
                if self.capped {
                    break;
                }

                while self.fg.has_work() {
                    if !self.try_charge_step() {
                        break;
                    }
                    let Some(vid) = self.fg.pop_work() else {
                        break;
                    };
                    let (n, _) = self.fg.node_of(vid);
                    let flags = if !self.fg.is_expanded(vid) {
                        self.expand_vertex_once(vid)
                    } else {
                        self.graph.node_flags(n)
                    };
                    self.drain_vid_delta(vid, flags);
                }
                if self.capped {
                    break;
                }

                while self.summaries.has_site_replay() {
                    if !self.try_charge_step() {
                        break;
                    }
                    let Some(sid) = self.summaries.pop_site_replay() else {
                        break;
                    };
                    self.process_site_replay(sid);
                    if self.capped {
                        break;
                    }
                }
                if self.capped {
                    break;
                }

                while self.summaries.has_exit_work() {
                    if !self.try_charge_step() {
                        break;
                    }
                    let Some(ev) = self.summaries.pop_exit_work() else {
                        break;
                    };
                    self.process_exit_vid(ev);
                    if self.capped {
                        break;
                    }
                }
                if self.capped
                    || (!self.global_lane.has_work()
                        && !self.fg.has_work()
                        && !self.summaries.has_site_replay()
                        && !self.summaries.has_exit_work())
                {
                    break;
                }
            }
            if self.capped {
                break;
            }

            // Phase 2: drain any newly reopened unbalanced functions, then pop one
            // pending `Zero`-anchored unbalanced exit and loop back to Phase 1 so
            // any balanced helper calls triggered in callers run to fixed point (`#99`).
            self.drain_reopened_unbalanced_funcs();
            if self.pending_unbalanced_exits.is_empty() {
                break;
            }
            if !self.try_charge_step() {
                break;
            }
            if let Some(unbal) = self.pending_unbalanced_exits.pop_front() {
                self.queued_unbalanced_exits.remove(&unbal);
                self.process_unbalanced_exit(unbal);
                if self.capped {
                    break;
                }
            }
        }

        let (node_facts, node_anchors, mut total_path_edges) = self.fg.into_settled();
        let node_funcs: Box<[u32]> = node_facts
            .iter()
            .map(|&(inst, _)| self.graph.func_of(inst).map_or(u32::MAX, FuncId::raw))
            .collect();
        let settled_global = self.global_lane.into_settled(&node_facts);
        total_path_edges += settled_global.unreached_count;
        let sparse_bypassed_calls = self.sparse.into_bypassed_calls();
        IfdsResult {
            facts: self.facts,
            fact_ids: self.fact_ids,
            anchors: self.anchors,
            node_funcs,
            node_facts,
            node_anchors,
            total_path_edges,
            sparse_bypassed_calls,
            global_origins: settled_global.origins,
            global_origin_lookup: settled_global.lookup,
            node_csr: OnceLock::new(),
            ordered_edges: OnceLock::new(),
            csr: OnceLock::new(),
            path_edges: OnceLock::new(),
            steps_taken: self.steps_taken,
            capped: self.capped,
        }
    }

    fn drain_vid_delta(&mut self, vid: VId, flags: u8) {
        let mut v_delta = std::mem::take(&mut self.scratch_v_delta);
        self.fg.drain_vertex_delta(vid, &mut v_delta);
        if v_delta.set.is_empty() {
            self.scratch_v_delta = v_delta;
            return;
        }
        if (flags & FLAG_IS_CALL) != 0 {
            self.summaries.notify_call_delta(vid, &v_delta.set);
        }
        if (flags & FLAG_IS_EXIT) != 0 {
            let (n, d2) = self.fg.node_of(vid);
            if let Some(func) = self.graph.func_of(n)
                && let Some(sp) = self.graph.start_point(func)
            {
                let is_ret_exit = (flags & FLAG_IS_RETURN) != 0;
                if let Some(ev) = self.summaries.resolve_exit_vid(
                    self.module,
                    self.problem,
                    &self.facts,
                    func,
                    sp,
                    n,
                    is_ret_exit,
                    false,
                    d2,
                ) {
                    let newly_added_zero = self.summaries.propagate_exit_anchors(ev, &v_delta.set);
                    if newly_added_zero
                        && self.config.follow_returns_past_seeds
                        && self
                            .seeded_or_unbalanced
                            .get(func.index())
                            .copied()
                            .unwrap_or(false)
                    {
                        let rep_exit = self.summaries.exit_node(ev).rep_exit;
                        self.enqueue_unbalanced_exit(func, rep_exit, d2);
                    }
                }
            }
        }
        self.scratch_v_delta = v_delta;
    }

    /// Execute the anchor-independent outgoing-edge expansion of `vid` (`VId(n, d2)`)
    /// at most once across the entire solve (`#99`).
    fn expand_vertex_once(&mut self, vid: VId) -> u8 {
        self.fg.begin_out_edges();
        let (n, d2) = self.fg.node_of(vid);
        let (flags, succ_len) = self.graph.classify_node(n);
        if self.sparse.is_enabled()
            && d2 != self.zero_id
            && !self.is_global_channel(d2)
            && (flags & FLAG_IS_EXIT) == 0
            && let Some(func) = self.graph.func_of(n)
            && self.graph.start_point(func) == Some(n)
            && !self.problem.is_sparse_relevant(
                self.module,
                func,
                n,
                FactId(d2),
                &self.facts[d2 as usize],
            )
        {
            let span = self.sparse.resolve_after_irrelevant(
                &mut self.graph,
                self.module,
                self.problem,
                func,
                n,
                FactId(d2),
                &self.facts[d2 as usize],
            );
            for idx in 0..span.len() {
                let dst = self.sparse.target_at(span, n, idx);
                let dst_vid = self.fg.intern_vid(dst, d2);
                self.fg.push_out_edge(dst_vid);
            }
            self.fg.finish_out_edges(vid);
            self.fg.mark_expanded(vid);
            return flags;
        }
        if (flags & FLAG_IS_CALL) != 0 {
            self.expand_call_vertex(vid, n, d2);
        } else if succ_len > 0 {
            self.expand_normal_vertex(n, d2, succ_len);
        }
        self.fg.finish_out_edges(vid);
        self.fg.mark_expanded(vid);
        flags
    }

    /// Normal flow over intraprocedural successors (including exceptional edges),
    /// evaluated once per `VId(n, d2)`.
    fn expand_normal_vertex(&mut self, n: InstId, d2: u32, succ_len: usize) {
        let func = self
            .sparse
            .is_enabled()
            .then(|| self.graph.func_of(n))
            .flatten();
        for i in 0..succ_len {
            let succ = self.graph.normal_succ_at(n, i);
            let targets = self.compute_targets(d2, |p, m, src_id, src, out| {
                p.normal_flow_out(m, n, succ, src_id, src, out);
            });
            for &t in &targets {
                if self.is_global_channel(t) {
                    if t != d2 {
                        self.publish_global(t, n, d2, false);
                    }
                } else {
                    self.add_sparse_out_edges(func, succ, t);
                }
            }
            self.scratch_ids = targets;
        }
    }

    /// Evaluate and memoize anchor-independent sparse-resolved caller `ret_vids`
    /// and `unc_vids` for `(call_site, callee, exit, d_exit)` (`#99`), returning
    /// the `return_arena` index (`0` when no facts were emitted).
    fn eval_return_site(
        &mut self,
        call_site: InstId,
        callee: FuncId,
        exit: InstId,
        d_exit: u32,
    ) -> u32 {
        let exit_flags = self.graph.node_flags(exit);
        let is_ret_exit = (exit_flags & FLAG_IS_RETURN) != 0;
        let cache_exit = if d_exit != self.zero_id
            && is_ret_exit
            && self.problem.is_exit_invariant_return(
                self.module,
                callee,
                exit,
                FactId(d_exit),
                &self.facts[d_exit as usize],
            ) {
            CACHE_EXIT_COALESCED_RET
        } else if (exit_flags & FLAG_IS_CALL) != 0 && self.problem.coalesce_uncaught_call_exits() {
            CACHE_EXIT_COALESCED_UNC
        } else {
            exit
        };
        self.eval_return_site_with_key(call_site, callee, exit, cache_exit, is_ret_exit, d_exit)
    }

    fn eval_return_site_with_key(
        &mut self,
        call_site: InstId,
        callee: FuncId,
        exit: InstId,
        cache_exit: InstId,
        is_ret_exit: bool,
        d_exit: u32,
    ) -> u32 {
        let key = (call_site, callee, cache_exit, d_exit);
        if let Some(&idx) = self.cached_returns.get(&key) {
            return idx;
        }

        let caller_func = self
            .sparse
            .is_enabled()
            .then(|| self.graph.func_of(call_site))
            .flatten();
        let mut ret_vids = std::mem::take(&mut self.scratch_ret_vids);
        ret_vids.clear();
        let mut had_emission = false;

        let skip_ret_flow = !is_ret_exit
            && self.problem.uncaught_exit_requires_handler_or_observer()
            && !self.graph.call_has_exc_handler(call_site);
        if !skip_ret_flow {
            let ret_len = self.graph.return_site_len(call_site);
            let keep_zero = d_exit == self.zero_id;
            for ri in 0..ret_len {
                let ret_site = self.graph.return_site_at(call_site, ri);
                let d5s =
                    self.compute_targets_with_zero(d_exit, keep_zero, |p, m, src_id, src, out| {
                        p.return_flow_out(
                            m,
                            Some(call_site),
                            callee,
                            exit,
                            Some(ret_site),
                            src_id,
                            src,
                            out,
                        );
                    });
                let mut seen_d5 = std::mem::take(&mut self.scratch_seen);
                seen_d5.clear();
                for &d5 in &d5s {
                    if !seen_d5.insert(d5) {
                        continue;
                    }
                    if d5 == self.zero_id
                        || self.problem.retain_returned_fact(
                            self.module,
                            call_site,
                            callee,
                            ret_site,
                            FactId(d5),
                            &self.facts[d5 as usize],
                        )
                    {
                        had_emission = true;
                        if self.is_global_channel(d5) {
                            if d5 != d_exit {
                                self.publish_global(d5, exit, d_exit, false);
                            }
                        } else if !self.sparse.is_enabled() || d5 == self.zero_id {
                            let dst_vid = self.fg.intern_vid(ret_site, d5);
                            ret_vids.insert(dst_vid.0);
                        } else if let Some(cf) = caller_func {
                            let span = self.sparse.resolve_at(
                                &mut self.graph,
                                self.module,
                                self.problem,
                                cf,
                                ret_site,
                                FactId(d5),
                                &self.facts[d5 as usize],
                            );
                            for idx in 0..span.len() {
                                let dst = self.sparse.target_at(span, ret_site, idx);
                                let dst_vid = self.fg.intern_vid(dst, d5);
                                ret_vids.insert(dst_vid.0);
                            }
                        } else {
                            let dst_vid = self.fg.intern_vid(ret_site, d5);
                            ret_vids.insert(dst_vid.0);
                        }
                    }
                }
                self.scratch_seen = seen_d5;
                self.scratch_ids = d5s;
            }
        }

        let mut unc_vids = std::mem::take(&mut self.scratch_unc_vids);
        unc_vids.clear();
        if self.call_may_throw_uncaught(call_site) {
            let d_uncaughts = self.compute_uncaught_targets(call_site, callee, exit, d_exit);
            for &d_unc in &d_uncaughts {
                had_emission = true;
                if self.is_global_channel(d_unc) {
                    if d_unc != d_exit {
                        self.publish_global(d_unc, exit, d_exit, false);
                    }
                } else {
                    let uv = self.fg.intern_unc_vid(call_site, d_unc);
                    unc_vids.insert(uv.0);
                }
            }
            self.scratch_ids = d_uncaughts;
        }

        let idx = if !had_emission && ret_vids.is_empty() && unc_vids.is_empty() {
            0
        } else {
            let idx = self.return_arena.len() as u32;
            self.return_arena.push(CachedReturnSite {
                ret_vids: ret_vids.items().into(),
                unc_vids: unc_vids.items().into(),
                had_emission,
            });
            idx
        };
        self.scratch_ret_vids = ret_vids;
        self.scratch_unc_vids = unc_vids;
        self.cached_returns.insert(key, idx);
        idx
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "evaluates and caches uncaught-only identity/other transitions keyed by (sid, cache_exit, d_exit)"
    )]
    fn eval_uncaught_only(
        &mut self,
        sid: CallSiteId,
        call_site: InstId,
        callee: FuncId,
        caller_func: Option<FuncId>,
        rep_exit: InstId,
        cache_exit: InstId,
        d_exit: u32,
    ) -> UncaughtOnlyCache {
        let key = (sid, cache_exit, d_exit);
        let mut other_uvs = std::mem::take(&mut self.scratch_unc_vids);
        other_uvs.clear();
        let mut saw_self = false;
        let d_uncaughts = self.compute_uncaught_targets(call_site, callee, rep_exit, d_exit);
        for &d_unc in &d_uncaughts {
            if d_unc == d_exit {
                saw_self = true;
            } else if self.is_global_channel(d_unc) {
                self.publish_global(d_unc, rep_exit, d_exit, false);
            } else {
                let uv = self.fg.intern_unc_vid(call_site, d_unc);
                other_uvs.insert(uv.0);
            }
        }
        self.scratch_ids = d_uncaughts;

        let self_caller_ev = if saw_self
            && let Some(cf) = caller_func
            && let Some(caller_sp) = self.graph.start_point(cf)
        {
            self.summaries.resolve_exit_vid(
                self.module,
                self.problem,
                &self.facts,
                cf,
                caller_sp,
                call_site,
                false,
                true,
                d_exit,
            )
        } else {
            None
        };

        let entry = if other_uvs.is_empty() {
            match self_caller_ev {
                Some(caller_ev) => UncaughtOnlyCache::SelfPassthrough(caller_ev),
                None => UncaughtOnlyCache::Empty,
            }
        } else {
            let start = self.uncaught_only_arena.len() as u32;
            let items = other_uvs.items();
            let len = u16::try_from(items.len()).unwrap_or(u16::MAX);
            self.uncaught_only_arena
                .extend_from_slice(&items[..len as usize]);
            UncaughtOnlyCache::Other {
                start,
                len,
                self_caller_ev,
            }
        };
        self.scratch_unc_vids = other_uvs;
        self.cached_uncaught_only.insert(key, entry);
        entry
    }

    #[inline]
    fn propagate_self_uncaught_to_caller_ev(
        &mut self,
        id_cv: VId,
        caller_ev: ExitVId,
        caller_func: Option<FuncId>,
        d_exit: u32,
    ) {
        let id_anchors = self.fg.anchors_of(id_cv);
        if id_anchors.is_empty()
            || id_anchors.is_subset_of(self.summaries.exit_settled_anchors(caller_ev))
        {
            return;
        }
        let newly_added_zero = self.summaries.propagate_exit_anchors(caller_ev, id_anchors);
        if newly_added_zero
            && self.config.follow_returns_past_seeds
            && let Some(cf) = caller_func
            && self
                .seeded_or_unbalanced
                .get(cf.index())
                .copied()
                .unwrap_or(false)
        {
            let r_exit = self.summaries.exit_node(caller_ev).rep_exit;
            self.enqueue_unbalanced_exit(cf, r_exit, d_exit);
        }
    }

    /// Propagate bulk caller anchors onto an `UncVId(call_site, d_unc)` and its
    /// owning caller `ExitVId` (`#99`).
    fn propagate_uncaught_anchors(
        &mut self,
        unc_vid: UncVId,
        caller_func: Option<FuncId>,
        anchors: &HybridBitSet,
    ) {
        if self.fg.union_unc_anchors(unc_vid, anchors) == 0 {
            return;
        }
        let Some(cf) = caller_func else {
            return;
        };
        let Some(caller_sp) = self.graph.start_point(cf) else {
            return;
        };
        let (call_site, d_unc) = self.fg.unc_node_of(unc_vid);
        if let Some(caller_ev) = self.summaries.resolve_exit_vid(
            self.module,
            self.problem,
            &self.facts,
            cf,
            caller_sp,
            call_site,
            false,
            true,
            d_unc,
        ) {
            let newly_added_zero = self.summaries.propagate_exit_anchors(caller_ev, anchors);
            if newly_added_zero
                && self.config.follow_returns_past_seeds
                && self
                    .seeded_or_unbalanced
                    .get(cf.index())
                    .copied()
                    .unwrap_or(false)
            {
                let rep_exit = self.summaries.exit_node(caller_ev).rep_exit;
                self.enqueue_unbalanced_exit(cf, rep_exit, d_unc);
            }
        }
    }

    /// Zero-copy single-contributor uncaught propagation from `src_vid` (`#99`).
    fn propagate_uncaught_from_vid(
        &mut self,
        unc_vid: UncVId,
        src_vid: VId,
        caller_func: Option<FuncId>,
    ) {
        if self.fg.union_unc_from_vid(unc_vid, src_vid) == 0 {
            return;
        }
        let Some(cf) = caller_func else {
            return;
        };
        let Some(caller_sp) = self.graph.start_point(cf) else {
            return;
        };
        let (call_site, d_unc) = self.fg.unc_node_of(unc_vid);
        if let Some(caller_ev) = self.summaries.resolve_exit_vid(
            self.module,
            self.problem,
            &self.facts,
            cf,
            caller_sp,
            call_site,
            false,
            true,
            d_unc,
        ) {
            let newly_added_zero = self
                .summaries
                .propagate_exit_anchors(caller_ev, self.fg.anchors_of(src_vid));
            if newly_added_zero
                && self.config.follow_returns_past_seeds
                && self
                    .seeded_or_unbalanced
                    .get(cf.index())
                    .copied()
                    .unwrap_or(false)
            {
                let rep_exit = self.summaries.exit_node(caller_ev).rep_exit;
                self.enqueue_unbalanced_exit(cf, rep_exit, d_unc);
            }
        }
    }

    /// Zero-copy `site.all_caller_anchors` uncaught propagation onto `unc_vid` (`#99`).
    fn propagate_uncaught_site_all_ca(
        &mut self,
        unc_vid: UncVId,
        sid: CallSiteId,
        caller_func: Option<FuncId>,
    ) {
        if self
            .fg
            .union_unc_anchors(unc_vid, &self.summaries.site(sid).all_caller_anchors)
            == 0
        {
            return;
        }
        let Some(cf) = caller_func else {
            return;
        };
        let Some(caller_sp) = self.graph.start_point(cf) else {
            return;
        };
        let (call_site, d_unc) = self.fg.unc_node_of(unc_vid);
        if let Some(caller_ev) = self.summaries.resolve_exit_vid(
            self.module,
            self.problem,
            &self.facts,
            cf,
            caller_sp,
            call_site,
            false,
            true,
            d_unc,
        ) {
            let newly_added_zero = self.summaries.propagate_site_all_ca_to_exit(sid, caller_ev);
            if newly_added_zero
                && self.config.follow_returns_past_seeds
                && self
                    .seeded_or_unbalanced
                    .get(cf.index())
                    .copied()
                    .unwrap_or(false)
            {
                let rep_exit = self.summaries.exit_node(caller_ev).rep_exit;
                self.enqueue_unbalanced_exit(cf, rep_exit, d_unc);
            }
        }
    }

    #[inline]
    fn propagate_join_all_ca(&mut self, sid: CallSiteId, r_idx: u32, caller_func: Option<FuncId>) {
        {
            let all_ca = &self.summaries.site(sid).all_caller_anchors;
            for &rv in &self.return_arena[r_idx as usize].ret_vids {
                self.fg.propagate_vid_anchors(VId(rv), all_ca);
            }
        }
        if !self.summaries.site(sid).all_caller_anchors.is_empty() {
            let unc_len = self.return_arena[r_idx as usize].unc_vids.len();
            for uti in 0..unc_len {
                let raw_uv = self.return_arena[r_idx as usize].unc_vids[uti];
                self.propagate_uncaught_site_all_ca(UncVId(raw_uv), sid, caller_func);
            }
        }
    }

    /// Seed a single `anchor` onto `unc_vid` and its caller `ExitVId` (Phase 2).
    fn seed_uncaught_anchor_to_caller(
        &mut self,
        anchor: u32,
        unc_vid: UncVId,
        caller_func: Option<FuncId>,
    ) {
        if !self.fg.insert_unc_anchor(unc_vid, anchor) {
            return;
        }
        let Some(cf) = caller_func else {
            return;
        };
        let Some(caller_sp) = self.graph.start_point(cf) else {
            return;
        };
        let (call_site, d_unc) = self.fg.unc_node_of(unc_vid);
        if let Some(caller_ev) = self.summaries.resolve_exit_vid(
            self.module,
            self.problem,
            &self.facts,
            cf,
            caller_sp,
            call_site,
            false,
            true,
            d_unc,
        ) {
            let newly_added_zero = self.summaries.seed_exit_anchor(caller_ev, anchor);
            if newly_added_zero
                && self.config.follow_returns_past_seeds
                && self
                    .seeded_or_unbalanced
                    .get(cf.index())
                    .copied()
                    .unwrap_or(false)
            {
                let rep_exit = self.summaries.exit_node(caller_ev).rep_exit;
                self.enqueue_unbalanced_exit(cf, rep_exit, d_unc);
            }
        }
    }

    /// Caller-side one-time expansion for `VId(n, d2)` (`#99`): callee entry
    /// self-loops + `(CallSiteId, d3)` registration + call-to-return bypass.
    fn expand_call_vertex(&mut self, vid: VId, n: InstId, d2: u32) {
        let caller_func = self.graph.func_of(n);
        let may_throw_uncaught = self.call_may_throw_uncaught(n);
        let has_exc_handler = self.graph.call_has_exc_handler(n);
        let skip_all_non_ret = !has_exc_handler
            && !may_throw_uncaught
            && self.problem.uncaught_exit_requires_handler_or_observer();

        let mut regs = std::mem::take(&mut self.scratch_call_regs);
        regs.clear();
        if !self.is_global_channel(d2)
            || self.problem.can_global_fact_derive_callee_entry(
                self.module,
                n,
                FactId(d2),
                &self.facts[d2 as usize],
            )
        {
            let callees = self.callgraph.callees_of_call_at(n);
            for &callee in callees {
                let Some(sp) = self.graph.start_point(callee) else {
                    continue;
                };
                let d3s = self.compute_call_targets(n, callee, d2);
                if d3s.is_empty() {
                    self.scratch_call_ids = d3s;
                    continue;
                }
                let mut opt_sid = None;
                let mut seen_d3 = std::mem::take(&mut self.scratch_seen);
                seen_d3.clear();
                for &d3 in &d3s {
                    if !seen_d3.insert(d3) {
                        continue;
                    }
                    if self.is_global_channel(d3) {
                        if d3 != d2 {
                            self.publish_global(d3, n, d2, false);
                        }
                        continue;
                    }
                    let sid = *opt_sid.get_or_insert_with(|| {
                        self.summaries.intern_call_site(
                            n,
                            callee,
                            caller_func,
                            may_throw_uncaught,
                            skip_all_non_ret,
                        )
                    });
                    let d3_aid = self.anchors.intern(Some(callee), d3);
                    let is_id = d2 == d3;
                    let (sub_ret, sub_non_ret) = if is_id {
                        self.problem.classify_identity_ctr_subsumption(
                            self.module,
                            n,
                            callee,
                            FactId(d3),
                            &self.facts[d3 as usize],
                        )
                    } else {
                        (false, false)
                    };
                    self.fg.seed_normal(d3_aid, sp, d3);
                    self.summaries
                        .register_call_d3(sid, d3_aid, vid, is_id, sub_ret, sub_non_ret);
                    regs.push((sid, d3_aid));
                }
                self.scratch_seen = seen_d3;
                self.scratch_call_ids = d3s;
            }
        }
        self.summaries.set_call_vid_regs(vid, &regs);
        self.scratch_call_regs = regs;

        // Call-to-return bypass: facts the callee cannot affect skip the call.
        let sparse_caller_func = self.sparse.is_enabled().then_some(caller_func).flatten();
        let ret_len = self.graph.return_site_len(n);
        for ri in 0..ret_len {
            let ret_site = self.graph.return_site_at(n, ri);
            let d6s = self.compute_targets(d2, |p, m, src_id, src, out| {
                p.call_to_return_flow_out(m, n, ret_site, src_id, src, out);
            });
            let mut seen_d6 = std::mem::take(&mut self.scratch_seen);
            seen_d6.clear();
            for &d6 in &d6s {
                if !seen_d6.insert(d6) {
                    continue;
                }
                if self.is_global_channel(d6) {
                    if d6 != d2 {
                        self.publish_global(d6, n, d2, false);
                    }
                } else {
                    self.add_sparse_out_edges(sparse_caller_func, ret_site, d6);
                }
            }
            self.scratch_seen = seen_d6;
            self.scratch_ids = d6s;
        }
    }

    /// Join one `(site_id, exit_vid)` pair over `cand_d3s ∩ site_filter_d3s`
    /// (`cand_d3s = e_delta, site_filter_d3s = site.d3_set` in Direction 1;
    /// `cand_d3s = pending_d3s, site_filter_d3s = e_settled` in Direction 2),
    /// returning `false` only if `step_budget` stopped mid-join.
    fn join_site_and_exit(
        &mut self,
        sid: CallSiteId,
        ev: ExitVId,
        cand_d3s: &HybridBitSet,
        is_exit_dir: bool,
        any_joined: &mut bool,
    ) -> bool {
        let en = self.summaries.exit_node(ev);
        let site = self.summaries.site(sid);
        if site.skip_all_non_ret && !en.is_ret_exit {
            return true;
        }
        let filter_set = if is_exit_dir {
            &site.d3_set
        } else {
            self.summaries.exit_settled_anchors(ev)
        };
        if !filter_set.intersects(cand_d3s) {
            return true;
        }

        let call_site = site.call_site;
        let callee = site.callee;
        let caller_func = site.caller_func;
        let may_throw_uncaught = site.may_throw_uncaught;
        let skip_all_non_ret = site.skip_all_non_ret;
        let d_exit = en.d_exit;
        let rep_exit = en.rep_exit;
        let cache_exit = en.cache_exit;
        let is_ret_exit = en.is_ret_exit;

        // Inspect the single optional identity bit `d3 == d_exit` (`d_call == d3 == d_exit`).
        let opt_d_exit_aid = self.anchors.lookup(Some(callee), d_exit);
        let d_exit_in_inter =
            opt_d_exit_aid.is_some_and(|aid| cand_d3s.contains(aid) && filter_set.contains(aid));
        let mut exclude_id_cv = false;
        let mut uncaught_only_id_cv: Option<VId> = None;
        let mut has_normal_contributors = !d_exit_in_inter;

        if let Some(d_exit_aid) = opt_d_exit_aid
            && d_exit_in_inter
        {
            let (has_non_id, has_id, id_sub_ret, id_sub_non_ret) = {
                let site_ref = self.summaries.site(sid);
                (
                    site_ref
                        .lookup_non_id(d_exit_aid)
                        .is_some_and(|s| !s.is_empty()),
                    site_ref.id_present.contains(d_exit_aid),
                    site_ref.id_sub_ret.contains(d_exit_aid),
                    site_ref.id_sub_non_ret.contains(d_exit_aid),
                )
            };
            if has_non_id {
                has_normal_contributors = true;
            }
            if has_id {
                let pre_sub = if is_ret_exit {
                    id_sub_ret
                } else {
                    id_sub_non_ret || skip_all_non_ret
                };
                let is_ret_sub = pre_sub
                    || self.problem.is_identity_return_subsumed_by_ctr(
                        self.module,
                        call_site,
                        callee,
                        rep_exit,
                        FactId(d_exit),
                        &self.facts[d_exit as usize],
                    );
                if is_ret_sub {
                    exclude_id_cv = true;
                } else if self.problem.is_identity_uncaught_subsumed_by_ctr(
                    self.module,
                    call_site,
                    callee,
                    rep_exit,
                    FactId(d_exit),
                    &self.facts[d_exit as usize],
                ) {
                    exclude_id_cv = true;
                    if may_throw_uncaught {
                        uncaught_only_id_cv = self.summaries.site(sid).lookup_id_vid(d_exit_aid);
                    }
                } else {
                    has_normal_contributors = true;
                }
            }
            if !has_normal_contributors {
                let filter_ref = if is_exit_dir {
                    &self.summaries.site(sid).d3_set
                } else {
                    self.summaries.exit_settled_anchors(ev)
                };
                if filter_ref.intersects_except(cand_d3s, d_exit_aid) {
                    has_normal_contributors = true;
                }
            }
        }

        if let Some(id_cv) = uncaught_only_id_cv {
            let resolved = match self
                .cached_uncaught_only
                .get(&(sid, cache_exit, d_exit))
                .copied()
            {
                Some(UncaughtOnlyCache::Empty) => UncaughtOnlyCache::Empty,
                Some(cached) => {
                    if *any_joined && !self.try_charge_step() {
                        return false;
                    }
                    *any_joined = true;
                    cached
                }
                None => {
                    if *any_joined && !self.try_charge_step() {
                        return false;
                    }
                    *any_joined = true;
                    self.eval_uncaught_only(
                        sid,
                        call_site,
                        callee,
                        caller_func,
                        rep_exit,
                        cache_exit,
                        d_exit,
                    )
                }
            };
            match resolved {
                UncaughtOnlyCache::Empty => {}
                UncaughtOnlyCache::SelfPassthrough(caller_ev) => {
                    self.propagate_self_uncaught_to_caller_ev(
                        id_cv,
                        caller_ev,
                        caller_func,
                        d_exit,
                    );
                }
                UncaughtOnlyCache::Other {
                    start,
                    len,
                    self_caller_ev,
                } => {
                    if let Some(caller_ev) = self_caller_ev {
                        self.propagate_self_uncaught_to_caller_ev(
                            id_cv,
                            caller_ev,
                            caller_func,
                            d_exit,
                        );
                    }
                    if !self.fg.anchors_of(id_cv).is_empty() {
                        let end = start as usize + usize::from(len);
                        for idx in (start as usize)..end {
                            let raw_uv = self.uncaught_only_arena[idx];
                            self.propagate_uncaught_from_vid(UncVId(raw_uv), id_cv, caller_func);
                        }
                    }
                }
            }
        }

        if !has_normal_contributors {
            return true;
        }
        if let Some(&0) = self
            .cached_returns
            .get(&(call_site, callee, cache_exit, d_exit))
        {
            return true;
        }
        if *any_joined && !self.try_charge_step() {
            return false;
        }
        *any_joined = true;

        let r_idx = self.eval_return_site_with_key(
            call_site,
            callee,
            rep_exit,
            cache_exit,
            is_ret_exit,
            d_exit,
        );
        if r_idx == 0 {
            return true;
        }

        // Saturation short-circuit: if every `rv` and `uv` already contains
        // `site.all_caller_anchors`, skip in `O(words)` without iterating `d3`!
        let saturated = {
            let all_ca = &self.summaries.site(sid).all_caller_anchors;
            let entry = &self.return_arena[r_idx as usize];
            entry
                .ret_vids
                .iter()
                .all(|&rv| all_ca.is_subset_of(self.fg.anchors_of(VId(rv))))
                && entry
                    .unc_vids
                    .iter()
                    .all(|&uv| all_ca.is_subset_of(self.fg.unc_anchors_of(UncVId(uv))))
        };
        if saturated {
            return true;
        }

        // Fast path when every `d3` of `site` is active and `id_cv` is not excluded:
        // propagate `site.all_caller_anchors` directly without iterating `d3`!
        let use_all_ca = {
            let site_ref = self.summaries.site(sid);
            !exclude_id_cv
                && if is_exit_dir {
                    site_ref.d3_set.is_subset_of(cand_d3s)
                } else {
                    site_ref.d3_set.is_subset_of(cand_d3s)
                        && site_ref
                            .d3_set
                            .is_subset_of(self.summaries.exit_settled_anchors(ev))
                }
        };

        if use_all_ca {
            self.propagate_join_all_ca(sid, r_idx, caller_func);
            return true;
        }

        // General path: sandwich short-circuit as soon as any contributor `cv`
        // covers `site.all_caller_anchors`, fast-path the single-contributor case
        // directly from `only_cv` with zero bitset materialization, and accumulate
        // multi-contributor unions via `WordAcc` (`O(dirty_words)`).
        let mut single_cv: Option<VId> = None;
        let mut multi_used = false;
        let mut reached_all_ca = false;
        {
            let site_ref = self.summaries.site(sid);
            let all_ca_ref = &site_ref.all_caller_anchors;
            let has_non_id = site_ref.has_non_id();
            let filter_ref = if is_exit_dir {
                &site_ref.d3_set
            } else {
                self.summaries.exit_settled_anchors(ev)
            };
            let fg_ref = &self.fg;
            let acc = &mut self.scratch_ca_acc;
            let mut add_cv = |cv: VId| -> bool {
                let cv_anchors = fg_ref.anchors_of(cv);
                if cv_anchors.is_empty() {
                    return false;
                }
                if all_ca_ref.is_subset_of(cv_anchors) {
                    reached_all_ca = true;
                    return true;
                }
                if !multi_used {
                    match single_cv {
                        None => single_cv = Some(cv),
                        Some(prev) if prev == cv => {}
                        Some(prev) => {
                            multi_used = true;
                            acc.clear();
                            acc.or_bitset(fg_ref.anchors_of(prev));
                            acc.or_bitset(cv_anchors);
                        }
                    }
                } else {
                    acc.or_bitset(cv_anchors);
                }
                false
            };
            let _ = filter_ref.for_each_intersection_until(cand_d3s, |d3_aid| {
                if !(Some(d3_aid) == opt_d_exit_aid && exclude_id_cv)
                    && let Some(id_cv) = site_ref.lookup_id_vid(d3_aid)
                    && add_cv(id_cv)
                {
                    return true;
                }
                if has_non_id && let Some(non_id_cvs) = site_ref.lookup_non_id(d3_aid) {
                    for &raw_cv in non_id_cvs.items() {
                        if add_cv(VId(raw_cv)) {
                            return true;
                        }
                    }
                }
                false
            });
        }
        if reached_all_ca {
            self.propagate_join_all_ca(sid, r_idx, caller_func);
            return true;
        }
        if !multi_used {
            let Some(only_cv) = single_cv else {
                return true;
            };
            for &rv in &self.return_arena[r_idx as usize].ret_vids {
                self.fg.propagate_vid_from_vid(VId(rv), only_cv);
            }
            let unc_len = self.return_arena[r_idx as usize].unc_vids.len();
            for uti in 0..unc_len {
                let raw_uv = self.return_arena[r_idx as usize].unc_vids[uti];
                self.propagate_uncaught_from_vid(UncVId(raw_uv), only_cv, caller_func);
            }
            return true;
        }

        if self.scratch_ca_acc.is_empty() {
            return true;
        }
        let mut ca_delta = std::mem::take(&mut self.scratch_ca_delta);
        self.scratch_ca_acc.drain_into_scratch(&mut ca_delta);
        if !ca_delta.set.is_empty() {
            for &rv in &self.return_arena[r_idx as usize].ret_vids {
                self.fg.propagate_vid_anchors(VId(rv), &ca_delta.set);
            }
            let unc_len = self.return_arena[r_idx as usize].unc_vids.len();
            for uti in 0..unc_len {
                let raw_uv = self.return_arena[r_idx as usize].unc_vids[uti];
                self.propagate_uncaught_anchors(UncVId(raw_uv), caller_func, &ca_delta.set);
            }
        }
        self.scratch_ca_delta = ca_delta;
        true
    }

    /// Direction 1: callee `ExitVId` delta joined against matching `(call_site, callee)` sites (`#99`).
    fn process_exit_vid(&mut self, ev: ExitVId) {
        let mut e_delta = std::mem::take(&mut self.scratch_e_delta);
        self.summaries.drain_and_settle_exit(ev, &mut e_delta);
        if e_delta.set.is_empty() {
            self.scratch_e_delta = e_delta;
            return;
        }
        let callee = self.summaries.exit_node(ev).func;
        let mut match_sids = std::mem::take(&mut self.scratch_match_sids);
        self.summaries.collect_matching_callee_sites(
            callee,
            &e_delta.set,
            &mut match_sids,
            &mut self.scratch_match_sid_seen,
        );
        let mut any_joined = false;
        for &sid in &match_sids {
            if !self.join_site_and_exit(sid, ev, &e_delta.set, true, &mut any_joined) {
                break;
            }
        }
        self.scratch_match_sids = match_sids;
        self.scratch_e_delta = e_delta;
    }

    /// Direction 2: caller `CallSiteId` `pending_d3s` joined against matching settled `ExitVId`s (`#99`).
    fn process_site_replay(&mut self, sid: CallSiteId) {
        let mut pending_d3s = std::mem::take(&mut self.scratch_site_d3s);
        self.summaries.drain_site_pending_d3s(sid, &mut pending_d3s);
        if pending_d3s.set.is_empty() {
            self.scratch_site_d3s = pending_d3s;
            return;
        }
        let callee = self.summaries.site(sid).callee;
        let mut replay_evs = std::mem::take(&mut self.scratch_replay_evs);
        self.summaries.collect_matching_settled_exits(
            callee,
            &pending_d3s.set,
            &mut replay_evs,
            &mut self.scratch_replay_ev_seen,
        );
        let mut any_joined = false;
        for &ev in &replay_evs {
            if !self.join_site_and_exit(sid, ev, &pending_d3s.set, false, &mut any_joined) {
                break;
            }
        }
        self.scratch_replay_evs = replay_evs;
        self.scratch_site_d3s = pending_d3s;
    }

    /// Phase-2 unbalanced return propagation for `(func, exit, d2)` (`#99`).
    fn process_unbalanced_exit(&mut self, item: (FuncId, InstId, u32)) {
        let (func, exit, d2) = item;
        if self.graph.start_point(func).is_none() {
            return;
        }
        let callgraph = self.callgraph;
        let callers = callgraph.callers_of(func);
        if callers.is_empty() {
            let incoming_empty = !self.summaries.has_zero_entry(func);
            if incoming_empty
                && self.problem.allow_unbalanced_return(
                    self.module,
                    None,
                    func,
                    exit,
                    FactId(d2),
                    &self.facts[d2 as usize],
                )
            {
                let ignored =
                    self.compute_targets_with_zero(d2, false, |p, m, src_id, src, out| {
                        p.return_flow_out(m, None, func, exit, None, src_id, src, out);
                    });
                for &d5 in &ignored {
                    if self.is_global_channel(d5) && d5 != d2 {
                        self.publish_global(d5, exit, d2, false);
                    }
                }
                self.scratch_ids = ignored;
            }
            return;
        }

        let is_ret_exit = self.graph.is_return(exit);
        let uncaught_needs_handler_or_obs =
            !is_ret_exit && self.problem.uncaught_exit_requires_handler_or_observer();

        for (ci_idx, &call_site) in callers.iter().enumerate() {
            if ci_idx > 0 && !self.try_charge_step() {
                return;
            }
            let call_has_handler = self.graph.call_has_exc_handler(call_site);
            if uncaught_needs_handler_or_obs
                && !call_has_handler
                && !self.call_may_throw_uncaught(call_site)
            {
                continue;
            }
            let caller_func = self.graph.func_of(call_site);
            let caller_already_unbalanced = caller_func.is_some_and(|cf| {
                self.seeded_or_unbalanced
                    .get(cf.index())
                    .copied()
                    .unwrap_or(false)
            });
            let already_balanced_from_zero = self
                .summaries
                .is_balanced_from_zero(call_site, func, &self.fg);
            if already_balanced_from_zero && caller_already_unbalanced {
                continue;
            }
            if !self.problem.allow_unbalanced_return(
                self.module,
                Some(call_site),
                func,
                exit,
                FactId(d2),
                &self.facts[d2 as usize],
            ) {
                continue;
            }

            let mut returned_to_caller = false;
            if d2 != self.zero_id {
                let r_idx = self.eval_return_site(call_site, func, exit, d2);
                if r_idx != 0 {
                    returned_to_caller = self.return_arena[r_idx as usize].had_emission;
                    if !already_balanced_from_zero {
                        let ret_len = self.return_arena[r_idx as usize].ret_vids.len();
                        for rti in 0..ret_len {
                            let dst_vid = VId(self.return_arena[r_idx as usize].ret_vids[rti]);
                            self.fg.seed_vid_anchor(dst_vid, ZERO_ANCHOR_ID);
                        }
                        let unc_len = self.return_arena[r_idx as usize].unc_vids.len();
                        for uti in 0..unc_len {
                            let unc_vid = UncVId(self.return_arena[r_idx as usize].unc_vids[uti]);
                            self.seed_uncaught_anchor_to_caller(
                                ZERO_ANCHOR_ID,
                                unc_vid,
                                caller_func,
                            );
                        }
                    }
                }
            } else {
                if !uncaught_needs_handler_or_obs || call_has_handler {
                    let ret_len = self.graph.return_site_len(call_site);
                    for ri in 0..ret_len {
                        let ret_site = self.graph.return_site_at(call_site, ri);
                        let d5s =
                            self.compute_targets_with_zero(d2, false, |p, m, src_id, src, out| {
                                p.return_flow_out(
                                    m,
                                    Some(call_site),
                                    func,
                                    exit,
                                    Some(ret_site),
                                    src_id,
                                    src,
                                    out,
                                );
                            });
                        for &d5 in &d5s {
                            if d5 == self.zero_id
                                || self.problem.retain_returned_fact(
                                    self.module,
                                    call_site,
                                    func,
                                    ret_site,
                                    FactId(d5),
                                    &self.facts[d5 as usize],
                                )
                            {
                                returned_to_caller = true;
                                if self.is_global_channel(d5) {
                                    if d5 != d2 {
                                        self.publish_global(d5, exit, d2, false);
                                    }
                                } else if !already_balanced_from_zero {
                                    self.seed_sparse_anchor(
                                        ZERO_ANCHOR_ID,
                                        caller_func,
                                        ret_site,
                                        d5,
                                    );
                                }
                            }
                        }
                        self.scratch_ids = d5s;
                    }
                }
                if self.call_may_throw_uncaught(call_site) {
                    let d_uncaughts = self.compute_uncaught_targets(call_site, func, exit, d2);
                    if !d_uncaughts.is_empty() {
                        returned_to_caller = true;
                        for &d_unc in &d_uncaughts {
                            if self.is_global_channel(d_unc) {
                                if d_unc != d2 {
                                    self.publish_global(d_unc, exit, d2, false);
                                }
                            } else if !already_balanced_from_zero {
                                let uv = self.fg.intern_unc_vid(call_site, d_unc);
                                self.seed_uncaught_anchor_to_caller(
                                    ZERO_ANCHOR_ID,
                                    uv,
                                    caller_func,
                                );
                            }
                        }
                    }
                    self.scratch_ids = d_uncaughts;
                }
            }

            if returned_to_caller && let Some(cf) = caller_func {
                self.mark_func_seeded_or_unbalanced(cf);
            }
        }
    }
}
