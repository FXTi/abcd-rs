//! Factored interprocedural exit summaries (`ExitVId`) and `(call_site, callee)`
//! batched return-join tables (`CallSiteId`) for `O(K + M)` IFDS summary
//! tabulation (`#99`, `N20`).

use std::collections::VecDeque;

use abcd_ir::{FuncId, InstId, Module};
use hashbrown::HashTable;

use crate::dataflow::pta::{DeltaScratch, HybridBitSet};

use super::factored::{CompactU32Set, FactoredGraph, VId};
use super::solver::DetHashMap;
use super::{FactId, IfdsProblem, ZERO_ANCHOR_ID};

const DEAD_EXIT_RAW: u32 = u32::MAX;

/// Canonical `cache_exit` sentinel for exit-invariant [`CanonExit::CoalescedReturn`]
/// nodes (`#99`), disjoint from all real `InstId`s and [`CACHE_EXIT_COALESCED_UNC`].
pub(super) const CACHE_EXIT_COALESCED_RET: InstId = InstId::new(u32::MAX - 1);

/// Canonical `cache_exit` sentinel for [`CanonExit::CoalescedUncaughtCall`]
/// nodes (`#99`), disjoint from all real `InstId`s and [`CACHE_EXIT_COALESCED_RET`].
pub(super) const CACHE_EXIT_COALESCED_UNC: InstId = InstId::new(u32::MAX);

/// Dense canonical live exit summary vertex `(func, canon_exit, d_exit)` (`#99`, `N20`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct ExitVId(pub(super) u32);

impl ExitVId {
    #[inline(always)]
    pub(super) const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Dense reachable `(call_site: InstId, callee: FuncId)` table entry (`#99`, `N20`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct CallSiteId(pub(super) u32);

impl CallSiteId {
    #[inline(always)]
    pub(super) const fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum CanonExit {
    ExactInst(u32),
    ExactUncaughtCall(u32),
    CoalescedReturn,
    CoalescedUncaughtCall,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct ExitKey {
    func: u32,
    canon: CanonExit,
    d_exit: u32,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ExitNode {
    pub(super) func: FuncId,
    pub(super) rep_exit: InstId,
    pub(super) cache_exit: InstId,
    pub(super) d_exit: u32,
    pub(super) is_ret_exit: bool,
}

enum CallVidRegs {
    Empty,
    One(CallSiteId, u32),
    Many(Box<[(CallSiteId, u32)]>),
}

pub(super) struct CallSiteEntry {
    pub(super) call_site: InstId,
    pub(super) callee: FuncId,
    pub(super) caller_func: Option<FuncId>,
    pub(super) may_throw_uncaught: bool,
    pub(super) skip_all_non_ret: bool,
    pub(super) d3_set: HybridBitSet,
    pub(super) all_caller_anchors: HybridBitSet,
    pub(super) pending_d3s: HybridBitSet,
    pub(super) id_present: HybridBitSet,
    pub(super) id_sub_ret: HybridBitSet,
    pub(super) id_sub_non_ret: HybridBitSet,
    id_bindings: Vec<(u32, VId)>,
    id_table: HashTable<u32>,
    non_id_bindings: Vec<(u32, CompactU32Set)>,
    non_id_table: HashTable<u32>,
}

#[inline]
fn hash_u32_id(v: u32) -> u64 {
    let mut h = u64::from(v).wrapping_mul(0x517c_c1b7_2722_0a95);
    h ^= h >> 33;
    h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
    h ^ (h >> 33)
}

#[inline]
fn set_bit(words: &mut Vec<u64>, id: u32) -> bool {
    let wi = (id as usize) >> 6;
    if wi >= words.len() {
        words.resize(wi + 1, 0);
    }
    let mask = 1u64 << (id & 63);
    let was_set = (words[wi] & mask) != 0;
    words[wi] |= mask;
    !was_set
}

#[inline]
fn clear_bit(words: &mut [u64], id: u32) {
    let wi = (id as usize) >> 6;
    if let Some(slot) = words.get_mut(wi) {
        *slot &= !(1u64 << (id & 63));
    }
}

impl CallSiteEntry {
    fn new(
        call_site: InstId,
        callee: FuncId,
        caller_func: Option<FuncId>,
        may_throw_uncaught: bool,
        skip_all_non_ret: bool,
    ) -> Self {
        Self {
            call_site,
            callee,
            caller_func,
            may_throw_uncaught,
            skip_all_non_ret,
            d3_set: HybridBitSet::new(),
            all_caller_anchors: HybridBitSet::new(),
            pending_d3s: HybridBitSet::new(),
            id_present: HybridBitSet::new(),
            id_sub_ret: HybridBitSet::new(),
            id_sub_non_ret: HybridBitSet::new(),
            id_bindings: Vec::new(),
            id_table: HashTable::new(),
            non_id_bindings: Vec::new(),
            non_id_table: HashTable::new(),
        }
    }

    #[inline]
    pub(super) fn lookup_id_vid(&self, d3_aid: u32) -> Option<VId> {
        if self.id_bindings.is_empty() {
            return None;
        }
        let hash = hash_u32_id(d3_aid);
        let bindings = &self.id_bindings;
        let idx = *self
            .id_table
            .find(hash, |&bi| bindings[bi as usize].0 == d3_aid)?;
        self.id_bindings.get(idx as usize).map(|&(_, vid)| vid)
    }

    fn insert_id_vid(&mut self, d3_aid: u32, call_vid: VId) {
        let hash = hash_u32_id(d3_aid);
        let bindings = &self.id_bindings;
        if self
            .id_table
            .find(hash, |&bi| bindings[bi as usize].0 == d3_aid)
            .is_some()
        {
            return;
        }
        let idx = self.id_bindings.len() as u32;
        self.id_bindings.push((d3_aid, call_vid));
        let bindings = &self.id_bindings;
        self.id_table
            .insert_unique(hash, idx, |&bi| hash_u32_id(bindings[bi as usize].0));
    }

    #[inline]
    pub(super) fn has_non_id(&self) -> bool {
        !self.non_id_bindings.is_empty()
    }

    #[inline]
    pub(super) fn lookup_non_id(&self, d3_aid: u32) -> Option<&CompactU32Set> {
        if self.non_id_bindings.is_empty() {
            return None;
        }
        let hash = hash_u32_id(d3_aid);
        let bindings = &self.non_id_bindings;
        let idx = *self
            .non_id_table
            .find(hash, |&bi| bindings[bi as usize].0 == d3_aid)?;
        self.non_id_bindings.get(idx as usize).map(|(_, s)| s)
    }

    fn non_id_mut(&mut self, d3_aid: u32) -> &mut CompactU32Set {
        let hash = hash_u32_id(d3_aid);
        let bindings = &self.non_id_bindings;
        if let Some(&idx) = self
            .non_id_table
            .find(hash, |&bi| bindings[bi as usize].0 == d3_aid)
        {
            return &mut self.non_id_bindings[idx as usize].1;
        }
        let idx = self.non_id_bindings.len() as u32;
        self.non_id_bindings
            .push((d3_aid, CompactU32Set::default()));
        let bindings = &self.non_id_bindings;
        self.non_id_table
            .insert_unique(hash, idx, |&bi| hash_u32_id(bindings[bi as usize].0));
        &mut self.non_id_bindings[idx as usize].1
    }
}

/// Factored interprocedural exit summary and `(call_site, callee)` join state (`#99`).
pub(super) struct SummaryTable {
    zero_fact_id: u32,
    coalesce_unc: bool,

    exits: Vec<ExitNode>,
    e_settled: Vec<HybridBitSet>,
    e_delta: Vec<HybridBitSet>,
    exit_lookup: DetHashMap<ExitKey, u32>,
    func_exits: Vec<Vec<ExitVId>>,
    settled_exits_by_anchor: Vec<DetHashMap<u32, CompactU32Set>>,
    in_exit_queue: Vec<u64>,
    exit_worklist: VecDeque<ExitVId>,

    sites: Vec<CallSiteEntry>,
    site_lookup: DetHashMap<(InstId, FuncId), CallSiteId>,
    callee_sites: Vec<Vec<CallSiteId>>,
    sites_by_anchor: Vec<DetHashMap<u32, CompactU32Set>>,
    has_zero_balanced_entry: Vec<bool>,
    call_vid_regs: Vec<CallVidRegs>,
    in_site_replay_queue: Vec<u64>,
    site_replay_worklist: VecDeque<CallSiteId>,
}

impl SummaryTable {
    pub(super) fn new(num_funcs: usize, zero_fact_id: u32, coalesce_unc: bool) -> Self {
        Self {
            zero_fact_id,
            coalesce_unc,
            exits: Vec::new(),
            e_settled: Vec::new(),
            e_delta: Vec::new(),
            exit_lookup: DetHashMap::default(),
            func_exits: vec![Vec::new(); num_funcs],
            settled_exits_by_anchor: vec![DetHashMap::default(); num_funcs],
            in_exit_queue: Vec::new(),
            exit_worklist: VecDeque::new(),
            sites: Vec::new(),
            site_lookup: DetHashMap::default(),
            callee_sites: vec![Vec::new(); num_funcs],
            sites_by_anchor: vec![DetHashMap::default(); num_funcs],
            has_zero_balanced_entry: vec![false; num_funcs],
            call_vid_regs: Vec::new(),
            in_site_replay_queue: Vec::new(),
            site_replay_worklist: VecDeque::new(),
        }
    }

    #[inline]
    pub(super) fn has_exit_work(&self) -> bool {
        !self.exit_worklist.is_empty()
    }

    #[inline]
    pub(super) fn pop_exit_work(&mut self) -> Option<ExitVId> {
        let ev = self.exit_worklist.pop_front()?;
        clear_bit(&mut self.in_exit_queue, ev.0);
        Some(ev)
    }

    #[inline]
    fn enqueue_exit(&mut self, ev: ExitVId) {
        if set_bit(&mut self.in_exit_queue, ev.0) {
            self.exit_worklist.push_back(ev);
        }
    }

    #[inline]
    pub(super) fn has_site_replay(&self) -> bool {
        !self.site_replay_worklist.is_empty()
    }

    #[inline]
    pub(super) fn pop_site_replay(&mut self) -> Option<CallSiteId> {
        let sid = self.site_replay_worklist.pop_front()?;
        clear_bit(&mut self.in_site_replay_queue, sid.0);
        Some(sid)
    }

    #[inline]
    pub(super) fn exit_node(&self, ev: ExitVId) -> ExitNode {
        self.exits[ev.index()]
    }

    #[inline]
    pub(super) fn exit_settled_anchors(&self, ev: ExitVId) -> &HybridBitSet {
        &self.e_settled[ev.index()]
    }

    #[inline]
    pub(super) fn exit_contains_zero(&self, ev: ExitVId) -> bool {
        self.e_settled[ev.index()].contains(ZERO_ANCHOR_ID)
            || self.e_delta[ev.index()].contains(ZERO_ANCHOR_ID)
    }

    #[inline]
    pub(super) fn func_exits(&self, func: FuncId) -> &[ExitVId] {
        self.func_exits.get(func.index()).map_or(&[], Vec::as_slice)
    }

    /// Append `(rep_exit, d_exit)` for every settled exit summary of `func`
    /// whose `e_settled` contains `ZERO_ANCHOR_ID`, in deterministic `func_exits`
    /// creation order (`#99`, `N20`).
    pub(super) fn zero_settled_exits_of(&self, func: FuncId, out: &mut Vec<(InstId, u32)>) {
        out.clear();
        for &ev in self.func_exits(func) {
            if self.e_settled[ev.index()].contains(ZERO_ANCHOR_ID) {
                let en = self.exits[ev.index()];
                out.push((en.rep_exit, en.d_exit));
            }
        }
    }

    #[inline]
    pub(super) fn callee_sites(&self, callee: FuncId) -> &[CallSiteId] {
        self.callee_sites
            .get(callee.index())
            .map_or(&[], Vec::as_slice)
    }

    #[inline]
    pub(super) fn site(&self, sid: CallSiteId) -> &CallSiteEntry {
        &self.sites[sid.index()]
    }

    #[inline]
    pub(super) fn has_zero_entry(&self, callee: FuncId) -> bool {
        self.has_zero_balanced_entry
            .get(callee.index())
            .copied()
            .unwrap_or(false)
    }

    #[inline]
    pub(super) fn is_balanced_from_zero(
        &self,
        call_site: InstId,
        callee: FuncId,
        fg: &FactoredGraph,
    ) -> bool {
        let Some(&sid) = self.site_lookup.get(&(call_site, callee)) else {
            return false;
        };
        if !self.sites[sid.index()].id_present.contains(ZERO_ANCHOR_ID) {
            return false;
        }
        fg.lookup_vid(call_site, self.zero_fact_id)
            .is_some_and(|cv| fg.anchors_of(cv).contains(ZERO_ANCHOR_ID))
    }

    fn alloc_exit_vid(
        &mut self,
        func: FuncId,
        rep_exit: InstId,
        cache_exit: InstId,
        d_exit: u32,
        is_ret_exit: bool,
    ) -> ExitVId {
        let id = self.exits.len() as u32;
        self.exits.push(ExitNode {
            func,
            rep_exit,
            cache_exit,
            d_exit,
            is_ret_exit,
        });
        self.e_settled.push(HybridBitSet::new());
        self.e_delta.push(HybridBitSet::new());
        let ev = ExitVId(id);
        if let Some(list) = self.func_exits.get_mut(func.index()) {
            list.push(ev);
        }
        ev
    }

    /// Canonicalize `(func, exit_inst, is_ret_exit, is_uncaught_call, d_exit)` to a
    /// live [`ExitVId`], memoizing dead exits (`can_exit_fact_affect_any_caller == false`)
    /// so dead exits allocate zero [`HybridBitSet`]s and never enter `exit_worklist`.
    #[expect(
        clippy::too_many_arguments,
        reason = "canonicalizes exit kind, return-invariance, and caller-relevance in one lookup"
    )]
    pub(super) fn resolve_exit_vid<P: IfdsProblem>(
        &mut self,
        module: &Module,
        problem: &P,
        facts: &[P::Fact],
        func: FuncId,
        _sp: InstId,
        exit_inst: InstId,
        is_ret_exit: bool,
        is_uncaught_call: bool,
        d_exit: u32,
    ) -> Option<ExitVId> {
        if is_uncaught_call {
            let canon = if self.coalesce_unc {
                CanonExit::CoalescedUncaughtCall
            } else {
                CanonExit::ExactUncaughtCall(exit_inst.raw())
            };
            let key = ExitKey {
                func: func.raw(),
                canon,
                d_exit,
            };
            if let Some(&raw) = self.exit_lookup.get(&key) {
                return (raw != DEAD_EXIT_RAW).then_some(ExitVId(raw));
            }
            let live = d_exit == self.zero_fact_id
                || problem.can_exit_fact_affect_any_caller(
                    module,
                    func,
                    exit_inst,
                    FactId(d_exit),
                    &facts[d_exit as usize],
                );
            if !live {
                self.exit_lookup.insert(key, DEAD_EXIT_RAW);
                return None;
            }
            let cache_exit = if self.coalesce_unc {
                CACHE_EXIT_COALESCED_UNC
            } else {
                exit_inst
            };
            let ev = self.alloc_exit_vid(func, exit_inst, cache_exit, d_exit, false);
            self.exit_lookup.insert(key, ev.0);
            return Some(ev);
        }

        let exact_key = ExitKey {
            func: func.raw(),
            canon: CanonExit::ExactInst(exit_inst.raw()),
            d_exit,
        };
        if let Some(&raw) = self.exit_lookup.get(&exact_key) {
            return (raw != DEAD_EXIT_RAW).then_some(ExitVId(raw));
        }

        let live = d_exit == self.zero_fact_id
            || problem.can_exit_fact_affect_any_caller(
                module,
                func,
                exit_inst,
                FactId(d_exit),
                &facts[d_exit as usize],
            );
        if !live {
            self.exit_lookup.insert(exact_key, DEAD_EXIT_RAW);
            return None;
        }

        if is_ret_exit
            && d_exit != self.zero_fact_id
            && problem.is_exit_invariant_return(
                module,
                func,
                exit_inst,
                FactId(d_exit),
                &facts[d_exit as usize],
            )
        {
            let coal_key = ExitKey {
                func: func.raw(),
                canon: CanonExit::CoalescedReturn,
                d_exit,
            };
            if let Some(&raw) = self.exit_lookup.get(&coal_key) {
                self.exit_lookup.insert(exact_key, raw);
                return (raw != DEAD_EXIT_RAW).then_some(ExitVId(raw));
            }
            let ev = self.alloc_exit_vid(func, exit_inst, CACHE_EXIT_COALESCED_RET, d_exit, true);
            self.exit_lookup.insert(coal_key, ev.0);
            self.exit_lookup.insert(exact_key, ev.0);
            return Some(ev);
        }

        let ev = self.alloc_exit_vid(func, exit_inst, exit_inst, d_exit, is_ret_exit);
        self.exit_lookup.insert(exact_key, ev.0);
        Some(ev)
    }

    /// Bulk-insert `src \ (e_settled ∪ e_delta)` into `e_delta[ev]`, returning `true`
    /// iff `ZERO_ANCHOR_ID` was newly added to `(e_settled ∪ e_delta)` on `ev`.
    pub(super) fn propagate_exit_anchors(&mut self, ev: ExitVId, src: &HybridBitSet) -> bool {
        if src.is_empty() {
            return false;
        }
        let idx = ev.index();
        let zero_new = src.contains(ZERO_ANCHOR_ID)
            && !self.e_settled[idx].contains(ZERO_ANCHOR_ID)
            && !self.e_delta[idx].contains(ZERO_ANCHOR_ID);
        let added =
            HybridBitSet::union_diff_into(src, &self.e_settled[idx], &mut self.e_delta[idx]);
        if added > 0 {
            self.enqueue_exit(ev);
        }
        added > 0 && zero_new
    }

    /// Zero-copy propagation of `sites[sid].all_caller_anchors` onto `ev`, returning `true`
    /// iff `ZERO_ANCHOR_ID` was newly added to `(e_settled ∪ e_delta)` on `ev` (`#99`).
    pub(super) fn propagate_site_all_ca_to_exit(&mut self, sid: CallSiteId, ev: ExitVId) -> bool {
        let src = &self.sites[sid.index()].all_caller_anchors;
        if src.is_empty() {
            return false;
        }
        let idx = ev.index();
        let zero_new = src.contains(ZERO_ANCHOR_ID)
            && !self.e_settled[idx].contains(ZERO_ANCHOR_ID)
            && !self.e_delta[idx].contains(ZERO_ANCHOR_ID);
        let added =
            HybridBitSet::union_diff_into(src, &self.e_settled[idx], &mut self.e_delta[idx]);
        if added > 0 && set_bit(&mut self.in_exit_queue, ev.0) {
            self.exit_worklist.push_back(ev);
        }
        added > 0 && zero_new
    }

    /// Insert a single `anchor_aid` into `e_delta[ev]` if absent from `e_settled ∪ e_delta`,
    /// returning `true` iff `anchor_aid == ZERO_ANCHOR_ID` was newly added.
    pub(super) fn seed_exit_anchor(&mut self, ev: ExitVId, anchor_aid: u32) -> bool {
        let idx = ev.index();
        if self.e_settled[idx].contains(anchor_aid) || !self.e_delta[idx].insert(anchor_aid) {
            return false;
        }
        self.enqueue_exit(ev);
        anchor_aid == ZERO_ANCHOR_ID
    }

    /// Drain `e_delta[ev]` into `dst`, record newly settled `(func, d3_aid) -> ev`
    /// inverted-index entries, and advance `e_settled[ev] ∪= dst` (`#99`).
    pub(super) fn drain_and_settle_exit(&mut self, ev: ExitVId, dst: &mut DeltaScratch) {
        let idx = ev.index();
        dst.drain_from(&mut self.e_delta[idx]);
        if dst.set.is_empty() {
            return;
        }
        let func = self.exits[idx].func;
        if let Some(by_anchor) = self.settled_exits_by_anchor.get_mut(func.index()) {
            let settled = &self.e_settled[idx];
            for d3_aid in dst.set.iter() {
                if !settled.contains(d3_aid) {
                    by_anchor.entry(d3_aid).or_default().insert(ev.0);
                }
            }
        }
        self.e_settled[idx].union_with(&dst.set);
    }

    /// Collect all settled `ExitVId`s of `callee` whose settled anchor set intersects
    /// `pending_d3s`, sorted in strictly ascending `ExitVId` order (`N20`, `#99`).
    pub(super) fn collect_matching_settled_exits(
        &self,
        callee: FuncId,
        pending_d3s: &HybridBitSet,
        out_evs: &mut Vec<ExitVId>,
        seen_words: &mut Vec<u64>,
    ) {
        out_evs.clear();
        let Some(by_anchor) = self.settled_exits_by_anchor.get(callee.index()) else {
            return;
        };
        if by_anchor.is_empty() || pending_d3s.is_empty() {
            return;
        }
        if pending_d3s.len() == 1 {
            if let Some(d3_aid) = pending_d3s.iter().next()
                && let Some(evs) = by_anchor.get(&d3_aid)
            {
                out_evs.extend(evs.items().iter().map(|&raw| ExitVId(raw)));
                if out_evs.len() > 1 {
                    out_evs.sort_unstable();
                }
            }
            return;
        }
        for d3_aid in pending_d3s.iter() {
            if let Some(evs) = by_anchor.get(&d3_aid) {
                for &raw in evs.items() {
                    if set_bit(seen_words, raw) {
                        out_evs.push(ExitVId(raw));
                    }
                }
            }
        }
        for &ev in out_evs.iter() {
            clear_bit(seen_words, ev.0);
        }
        if out_evs.len() > 1 {
            out_evs.sort_unstable();
        }
    }

    /// Collect candidate `CallSiteId`s calling `callee` whose `d3_set` may
    /// intersect `e_delta`, in strictly ascending `CallSiteId` order (`N20`, `#99`).
    pub(super) fn collect_matching_callee_sites(
        &self,
        callee: FuncId,
        e_delta: &HybridBitSet,
        out_sids: &mut Vec<CallSiteId>,
        seen_words: &mut Vec<u64>,
    ) {
        out_sids.clear();
        let all_sites = self.callee_sites(callee);
        if e_delta.is_empty() || all_sites.is_empty() {
            return;
        }
        if all_sites.len() <= 8 {
            out_sids.extend_from_slice(all_sites);
            return;
        }
        let Some(by_anchor) = self.sites_by_anchor.get(callee.index()) else {
            return;
        };
        if by_anchor.is_empty() {
            return;
        }
        if e_delta.len() == 1 {
            if let Some(d3_aid) = e_delta.iter().next()
                && let Some(sids) = by_anchor.get(&d3_aid)
            {
                out_sids.extend(sids.items().iter().map(|&raw| CallSiteId(raw)));
                if out_sids.len() > 1 {
                    out_sids.sort_unstable();
                }
            }
            return;
        }
        for d3_aid in e_delta.iter() {
            if let Some(sids) = by_anchor.get(&d3_aid) {
                for &raw in sids.items() {
                    if set_bit(seen_words, raw) {
                        out_sids.push(CallSiteId(raw));
                    }
                }
            }
        }
        for &sid in out_sids.iter() {
            clear_bit(seen_words, sid.0);
        }
        if out_sids.len() > 1 {
            out_sids.sort_unstable();
        }
    }

    pub(super) fn intern_call_site(
        &mut self,
        call_site: InstId,
        callee: FuncId,
        caller_func: Option<FuncId>,
        may_throw_uncaught: bool,
        skip_all_non_ret: bool,
    ) -> CallSiteId {
        if let Some(&sid) = self.site_lookup.get(&(call_site, callee)) {
            return sid;
        }
        let sid = CallSiteId(self.sites.len() as u32);
        self.sites.push(CallSiteEntry::new(
            call_site,
            callee,
            caller_func,
            may_throw_uncaught,
            skip_all_non_ret,
        ));
        self.site_lookup.insert((call_site, callee), sid);
        if let Some(list) = self.callee_sites.get_mut(callee.index()) {
            list.push(sid);
        }
        sid
    }

    pub(super) fn register_call_d3(
        &mut self,
        sid: CallSiteId,
        d3_aid: u32,
        call_vid: VId,
        is_identity: bool,
        sub_ret: bool,
        sub_non_ret: bool,
    ) {
        let callee = self.sites[sid.index()].callee;
        if d3_aid == ZERO_ANCHOR_ID
            && let Some(slot) = self.has_zero_balanced_entry.get_mut(callee.index())
        {
            *slot = true;
        }
        let site = &mut self.sites[sid.index()];
        let newly_added = site.d3_set.insert(d3_aid);
        if is_identity {
            site.id_present.insert(d3_aid);
            site.insert_id_vid(d3_aid, call_vid);
            if sub_ret {
                site.id_sub_ret.insert(d3_aid);
            }
            if sub_non_ret {
                site.id_sub_non_ret.insert(d3_aid);
            }
        } else {
            site.non_id_mut(d3_aid).insert(call_vid.0);
        }
        if newly_added && let Some(by_anchor) = self.sites_by_anchor.get_mut(callee.index()) {
            by_anchor.entry(d3_aid).or_default().insert(sid.0);
        }
    }

    #[inline]
    pub(super) fn set_call_vid_regs(&mut self, call_vid: VId, regs: &[(CallSiteId, u32)]) {
        if regs.is_empty() {
            return;
        }
        let idx = call_vid.index();
        if idx >= self.call_vid_regs.len() {
            self.call_vid_regs
                .resize_with(idx + 1, || CallVidRegs::Empty);
        }
        self.call_vid_regs[idx] = match regs {
            [] => CallVidRegs::Empty,
            &[(sid, d3_aid)] => CallVidRegs::One(sid, d3_aid),
            many => CallVidRegs::Many(many.into()),
        };
    }

    pub(super) fn notify_call_delta(&mut self, call_vid: VId, delta: &HybridBitSet) {
        if delta.is_empty() {
            return;
        }
        let call_vid_regs = &self.call_vid_regs;
        let Some(entry) = call_vid_regs.get(call_vid.index()) else {
            return;
        };
        let one_buf;
        let regs: &[(CallSiteId, u32)] = match entry {
            CallVidRegs::Empty => return,
            &CallVidRegs::One(sid, d3_aid) => {
                one_buf = [(sid, d3_aid)];
                &one_buf
            }
            CallVidRegs::Many(many) => many,
        };
        for &(sid, d3_aid) in regs {
            let callee = self.sites[sid.index()].callee;
            self.sites[sid.index()].all_caller_anchors.union_with(delta);
            let has_settled_for_d3 = self
                .settled_exits_by_anchor
                .get(callee.index())
                .is_some_and(|by_anchor| by_anchor.contains_key(&d3_aid));
            if has_settled_for_d3 {
                self.sites[sid.index()].pending_d3s.insert(d3_aid);
                if set_bit(&mut self.in_site_replay_queue, sid.0) {
                    self.site_replay_worklist.push_back(sid);
                }
            }
        }
    }

    #[inline]
    pub(super) fn drain_site_pending_d3s(&mut self, sid: CallSiteId, dst: &mut DeltaScratch) {
        dst.drain_from(&mut self.sites[sid.index()].pending_d3s);
    }
}
