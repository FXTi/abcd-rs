//! Factored `(InstId, FactId)` intraprocedural fact-graph state, separated
//! `VId` / `UncVId` domains (`D6`), `64`-bit word `HybridBitSet` anchor delta
//! propagation, and compact node-indexed CSR indices (`#96`, `#99`, `N20`).

use std::collections::VecDeque;

use abcd_ir::{FuncId, InstId};
use hashbrown::HashTable;

use crate::dataflow::pta::{DeltaScratch, HybridBitSet};

use super::ZERO_ANCHOR_ID;
use super::solver::{DetHashMap, DetHashSet};

const NO_DELTA_SLOT: u32 = u32::MAX;
const REACHED_UNC_BIT: u32 = 0x8000_0000;

/// Insertion-ordered compact set of interned IDs (`u32`), avoiding heap
/// `HashSet` allocation or `HashSet::clear()` overhead on `<= 8`-item sets.
#[derive(Clone, Debug, Default)]
pub(super) struct CompactU32Set {
    items: Vec<u32>,
    overflow: Option<DetHashSet<u32>>,
}

impl CompactU32Set {
    pub(super) fn insert(&mut self, item: u32) -> bool {
        if self.items.len() < 8 {
            if self.items.contains(&item) {
                return false;
            }
            self.items.push(item);
            return true;
        }
        if self.items.len() == 8 {
            if self.items.contains(&item) {
                return false;
            }
            let set = self.overflow.get_or_insert_with(DetHashSet::default);
            set.clear();
            set.extend(self.items.iter().copied());
            set.insert(item);
            self.items.push(item);
            return true;
        }
        if let Some(set) = self.overflow.as_mut()
            && !set.insert(item)
        {
            return false;
        }
        self.items.push(item);
        true
    }

    #[inline]
    pub(super) fn items(&self) -> &[u32] {
        &self.items
    }

    #[inline]
    pub(super) fn len(&self) -> usize {
        self.items.len()
    }

    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    pub(super) fn clear(&mut self) {
        if self.items.len() > 8
            && let Some(set) = &mut self.overflow
        {
            set.clear();
        }
        self.items.clear();
    }

    #[cfg(test)]
    pub(super) fn overflow_len(&self) -> Option<usize> {
        self.overflow.as_ref().map(DetHashSet::len)
    }
}

/// Dense first-touch normal-arrival vertex `(inst, fact)` (`N20`, `#99`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct VId(pub(super) u32);

impl VId {
    #[inline(always)]
    pub(super) const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Dense first-touch uncaught-call-exit vertex `(call_site, unc_fact)` (`D6`, `#99`).
///
/// Kept strictly separate from [`VId`] so normal arrival `(call_site, X)` and
/// uncaught exit `(call_site, X)` never mask each other or trigger `process_call`
/// on uncaught-only facts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct UncVId(pub(super) u32);

impl UncVId {
    #[inline(always)]
    pub(super) const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Deterministic 64-bit integer mixer for `(InstId, fact_id)` lookup-only tables (`N20`).
#[inline]
fn hash_inst_fact(inst: InstId, fact: u32) -> u64 {
    const K0: u64 = 0x517c_c1b7_2722_0a95;
    const K1: u64 = 0x9e37_79b9_7f4a_7c15;
    let packed = (u64::from(inst.raw()) << 32) | u64::from(fact);
    let mut h = packed.wrapping_mul(K0);
    h ^= h >> 32;
    h = h.wrapping_mul(K1);
    h ^ (h >> 32)
}

#[inline]
fn bit_is_set(words: &[u64], id: u32) -> bool {
    let wi = (id as usize) >> 6;
    words.get(wi).is_some_and(|&w| ((w >> (id & 63)) & 1) != 0)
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

/// Per-function local `AnchorId` bijection (`#99`, `N20`):
/// - Local `AnchorId(0)` (`ZERO_ANCHOR_ID`) always maps to `zero_id` in every function,
/// - Unvisited functions allocate zero heap bytes (`Vec::new()` / `DetHashMap::default()`),
/// - `slot == fallback_slot` (`num_funcs`) covers any instruction with `func_of(inst) == None`.
#[derive(Clone, Debug)]
pub(super) struct FuncAnchorTable {
    zero_id: u32,
    fallback_slot: usize,
    local_to_fact: Vec<Vec<u32>>,
    fact_to_local: Vec<DetHashMap<u32, u32>>,
}

impl FuncAnchorTable {
    pub(super) fn new(num_funcs: usize, zero_id: u32) -> Self {
        let total_slots = num_funcs + 1;
        Self {
            zero_id,
            fallback_slot: num_funcs,
            local_to_fact: vec![Vec::new(); total_slots],
            fact_to_local: vec![DetHashMap::default(); total_slots],
        }
    }

    #[inline(always)]
    fn slot_of(&self, func: Option<FuncId>) -> usize {
        match func {
            Some(f) if f.index() < self.fallback_slot => f.index(),
            _ => self.fallback_slot,
        }
    }

    #[inline]
    pub(super) fn intern(&mut self, func: Option<FuncId>, fact_id: u32) -> u32 {
        if fact_id == self.zero_id {
            return ZERO_ANCHOR_ID;
        }
        let slot = self.slot_of(func);
        if let Some(&aid) = self.fact_to_local[slot].get(&fact_id) {
            return aid;
        }
        let vec = &mut self.local_to_fact[slot];
        if vec.is_empty() {
            vec.push(self.zero_id);
        }
        let Ok(local_aid) = u32::try_from(vec.len()) else {
            panic!("FuncAnchorTable local AnchorId overflow");
        };
        vec.push(fact_id);
        self.fact_to_local[slot].insert(fact_id, local_aid);
        local_aid
    }

    #[inline]
    pub(super) fn lookup(&self, func: Option<FuncId>, fact_id: u32) -> Option<u32> {
        if fact_id == self.zero_id {
            return Some(ZERO_ANCHOR_ID);
        }
        let slot = self.slot_of(func);
        self.fact_to_local.get(slot)?.get(&fact_id).copied()
    }

    #[inline]
    pub(super) fn fact_of(&self, func: Option<FuncId>, local_aid: u32) -> u32 {
        if local_aid == ZERO_ANCHOR_ID {
            self.zero_id
        } else {
            let slot = self.slot_of(func);
            self.local_to_fact[slot][local_aid as usize]
        }
    }

    #[cfg(test)]
    pub(super) fn local_anchor_count(&self, func: Option<FuncId>) -> usize {
        let slot = self.slot_of(func);
        let len = self.local_to_fact[slot].len();
        if len == 0 { 1 } else { len }
    }
}

/// Factored intraprocedural `(InstId, u32)` graph with `64`-bit word `HybridBitSet`
/// anchor propagation (`#99`).
pub(super) struct FactoredGraph {
    v_nodes: Vec<(InstId, u32)>,
    v_table: HashTable<u32>,
    v_anchors: Vec<HybridBitSet>,
    v_delta_slot: Vec<u32>,
    delta_slab: Vec<HybridBitSet>,
    free_delta_slots: Vec<u32>,
    v_out_spans: Vec<(u32, u32)>,
    out_edge_arena: Vec<u32>,
    scratch_out: CompactU32Set,
    v_expanded: Vec<u64>,
    v_in_queue: Vec<u64>,
    worklist: VecDeque<VId>,

    unc_nodes: Vec<(InstId, u32)>,
    unc_table: HashTable<u32>,
    unc_anchors: Vec<HybridBitSet>,

    /// Deduplicated reached vertex tags (`vid.0` or `uv.0 | REACHED_UNC_BIT`) in
    /// exact first-arrival order (`N20`).
    reached_order: Vec<u32>,
}

impl FactoredGraph {
    pub(super) fn new() -> Self {
        Self {
            v_nodes: Vec::new(),
            v_table: HashTable::new(),
            v_anchors: Vec::new(),
            v_delta_slot: Vec::new(),
            delta_slab: Vec::new(),
            free_delta_slots: Vec::new(),
            v_out_spans: Vec::new(),
            out_edge_arena: Vec::new(),
            scratch_out: CompactU32Set::default(),
            v_expanded: Vec::new(),
            v_in_queue: Vec::new(),
            worklist: VecDeque::new(),
            unc_nodes: Vec::new(),
            unc_table: HashTable::new(),
            unc_anchors: Vec::new(),
            reached_order: Vec::new(),
        }
    }

    #[inline]
    pub(super) fn node_of(&self, vid: VId) -> (InstId, u32) {
        self.v_nodes[vid.index()]
    }

    #[inline]
    pub(super) fn anchors_of(&self, vid: VId) -> &HybridBitSet {
        &self.v_anchors[vid.index()]
    }

    #[inline]
    pub(super) fn unc_node_of(&self, uv: UncVId) -> (InstId, u32) {
        self.unc_nodes[uv.index()]
    }

    #[inline]
    pub(super) fn unc_anchors_of(&self, uv: UncVId) -> &HybridBitSet {
        &self.unc_anchors[uv.index()]
    }

    #[inline]
    pub(super) fn is_expanded(&self, vid: VId) -> bool {
        bit_is_set(&self.v_expanded, vid.0)
    }

    #[inline]
    pub(super) fn mark_expanded(&mut self, vid: VId) {
        set_bit(&mut self.v_expanded, vid.0);
    }

    #[inline]
    pub(super) fn has_work(&self) -> bool {
        !self.worklist.is_empty()
    }

    #[inline]
    pub(super) fn pop_work(&mut self) -> Option<VId> {
        let vid = self.worklist.pop_front()?;
        clear_bit(&mut self.v_in_queue, vid.0);
        Some(vid)
    }

    #[inline]
    fn enqueue_vid(&mut self, vid: VId) {
        if set_bit(&mut self.v_in_queue, vid.0) {
            self.worklist.push_back(vid);
        }
    }

    #[inline]
    pub(super) fn lookup_vid(&self, inst: InstId, fact: u32) -> Option<VId> {
        let hash = hash_inst_fact(inst, fact);
        let nodes = &self.v_nodes;
        self.v_table
            .find(hash, |&idx| nodes[idx as usize] == (inst, fact))
            .copied()
            .map(VId)
    }

    pub(super) fn intern_vid(&mut self, inst: InstId, fact: u32) -> VId {
        let hash = hash_inst_fact(inst, fact);
        let nodes = &self.v_nodes;
        if let Some(&idx) = self
            .v_table
            .find(hash, |&idx| nodes[idx as usize] == (inst, fact))
        {
            return VId(idx);
        }
        assert!(self.v_nodes.len() < 0x8000_0000, "VId arena overflow");
        let Ok(id) = u32::try_from(self.v_nodes.len()) else {
            unreachable!();
        };
        self.v_nodes.push((inst, fact));
        self.v_anchors.push(HybridBitSet::new());
        self.v_delta_slot.push(NO_DELTA_SLOT);
        self.v_out_spans.push((0, 0));
        let nodes = &self.v_nodes;
        self.v_table.insert_unique(hash, id, |&existing| {
            let (ei, ef) = nodes[existing as usize];
            hash_inst_fact(ei, ef)
        });
        VId(id)
    }

    #[inline]
    pub(super) fn lookup_unc_vid(&self, call_site: InstId, unc_fact: u32) -> Option<UncVId> {
        if self.unc_nodes.is_empty() {
            return None;
        }
        let hash = hash_inst_fact(call_site, unc_fact);
        let nodes = &self.unc_nodes;
        self.unc_table
            .find(hash, |&idx| nodes[idx as usize] == (call_site, unc_fact))
            .copied()
            .map(UncVId)
    }

    pub(super) fn intern_unc_vid(&mut self, call_site: InstId, unc_fact: u32) -> UncVId {
        let hash = hash_inst_fact(call_site, unc_fact);
        let nodes = &self.unc_nodes;
        if let Some(&idx) = self
            .unc_table
            .find(hash, |&idx| nodes[idx as usize] == (call_site, unc_fact))
        {
            return UncVId(idx);
        }
        assert!(self.unc_nodes.len() < 0x8000_0000, "UncVId arena overflow");
        let Ok(id) = u32::try_from(self.unc_nodes.len()) else {
            unreachable!();
        };
        self.unc_nodes.push((call_site, unc_fact));
        self.unc_anchors.push(HybridBitSet::new());
        let nodes = &self.unc_nodes;
        self.unc_table.insert_unique(hash, id, |&existing| {
            let (ei, ef) = nodes[existing as usize];
            hash_inst_fact(ei, ef)
        });
        UncVId(id)
    }

    #[inline]
    fn delta_mut(&mut self, vid_idx: usize) -> &mut HybridBitSet {
        let cur = self.v_delta_slot[vid_idx];
        if cur != NO_DELTA_SLOT {
            return &mut self.delta_slab[cur as usize];
        }
        let slot = match self.free_delta_slots.pop() {
            Some(s) => s,
            None => {
                let Ok(s) = u32::try_from(self.delta_slab.len()) else {
                    panic!("FactoredGraph delta_slab overflow");
                };
                assert_ne!(s, NO_DELTA_SLOT, "FactoredGraph delta_slab overflow");
                self.delta_slab.push(HybridBitSet::new());
                s
            }
        };
        self.v_delta_slot[vid_idx] = slot;
        &mut self.delta_slab[slot as usize]
    }

    #[inline]
    fn store_new_delta(&mut self, vid_idx: usize, delta: HybridBitSet) {
        debug_assert_eq!(self.v_delta_slot[vid_idx], NO_DELTA_SLOT);
        debug_assert!(!delta.is_empty());
        let slot = match self.free_delta_slots.pop() {
            Some(s) => {
                self.delta_slab[s as usize] = delta;
                s
            }
            None => {
                let Ok(s) = u32::try_from(self.delta_slab.len()) else {
                    panic!("FactoredGraph delta_slab overflow");
                };
                assert_ne!(s, NO_DELTA_SLOT, "FactoredGraph delta_slab overflow");
                self.delta_slab.push(delta);
                s
            }
        };
        self.v_delta_slot[vid_idx] = slot;
    }

    #[inline]
    fn note_normal_first_reach(&mut self, vid: VId, inst: InstId, fact: u32) {
        let already_in_unc = self
            .lookup_unc_vid(inst, fact)
            .is_some_and(|uv| !self.unc_anchors[uv.index()].is_empty());
        if !already_in_unc {
            debug_assert_eq!(vid.0 & REACHED_UNC_BIT, 0);
            self.reached_order.push(vid.0);
        }
    }

    #[inline]
    fn note_unc_first_reach(&mut self, uv: UncVId, call_site: InstId, unc_fact: u32) {
        let already_in_norm = self
            .lookup_vid(call_site, unc_fact)
            .is_some_and(|v| !self.v_anchors[v.index()].is_empty());
        if !already_in_norm {
            debug_assert_eq!(uv.0 & REACHED_UNC_BIT, 0);
            self.reached_order.push(uv.0 | REACHED_UNC_BIT);
        }
    }

    /// Seed a single normal-arrival anchor `anchor` onto `(inst, fact)`.
    pub(super) fn seed_normal(&mut self, anchor: u32, inst: InstId, fact: u32) -> bool {
        let vid = self.intern_vid(inst, fact);
        self.seed_vid_anchor(vid, anchor)
    }

    /// Seed a single normal-arrival anchor `anchor` onto `vid`.
    pub(super) fn seed_vid_anchor(&mut self, vid: VId, anchor: u32) -> bool {
        let idx = vid.index();
        let was_empty = self.v_anchors[idx].is_empty();
        if !self.v_anchors[idx].insert(anchor) {
            return false;
        }
        if was_empty {
            let (inst, fact) = self.v_nodes[idx];
            self.note_normal_first_reach(vid, inst, fact);
        }
        self.delta_mut(idx).insert(anchor);
        self.enqueue_vid(vid);
        true
    }

    #[inline]
    pub(super) fn begin_out_edges(&mut self) {
        self.scratch_out.clear();
    }

    #[inline]
    pub(super) fn push_out_edge(&mut self, dst: VId) -> bool {
        self.scratch_out.insert(dst.0)
    }

    #[inline]
    pub(super) fn finish_out_edges(&mut self, vid: VId) {
        debug_assert_eq!(self.v_out_spans[vid.index()], (0, 0));
        if !self.scratch_out.is_empty() {
            let Ok(len) = u32::try_from(self.scratch_out.len()) else {
                panic!("FactoredGraph out-edge span length overflow");
            };
            assert!(
                (self.out_edge_arena.len() as u64) + u64::from(len) <= u64::from(u32::MAX),
                "FactoredGraph out_edge_arena overflow"
            );
            let start = self.out_edge_arena.len() as u32;
            self.out_edge_arena
                .extend_from_slice(self.scratch_out.items());
            self.v_out_spans[vid.index()] = (start, len);
            self.scratch_out.clear();
        }
    }

    /// Bulk-propagate `src` anchors onto `dst_vid` without allocating a diff set (`#99`).
    pub(super) fn propagate_vid_anchors(&mut self, dst_vid: VId, src: &HybridBitSet) {
        if src.is_empty() {
            return;
        }
        let dst_idx = dst_vid.index();
        let was_empty = self.v_anchors[dst_idx].is_empty();
        let slot = self.v_delta_slot[dst_idx];
        let added = if slot != NO_DELTA_SLOT {
            HybridBitSet::propagate_into(
                src,
                &mut self.v_anchors[dst_idx],
                &mut self.delta_slab[slot as usize],
            )
        } else {
            let mut tmp_delta = HybridBitSet::new();
            let added =
                HybridBitSet::propagate_into(src, &mut self.v_anchors[dst_idx], &mut tmp_delta);
            if added > 0 {
                self.store_new_delta(dst_idx, tmp_delta);
            }
            added
        };
        if added > 0 {
            if was_empty {
                let (inst, fact) = self.v_nodes[dst_idx];
                self.note_normal_first_reach(dst_vid, inst, fact);
            }
            self.enqueue_vid(dst_vid);
        }
    }

    /// Zero-copy single-contributor propagation from `src_vid` directly onto `dst_vid` (`#99`).
    pub(super) fn propagate_vid_from_vid(&mut self, dst_vid: VId, src_vid: VId) {
        let dst_idx = dst_vid.index();
        let src_idx = src_vid.index();
        if dst_idx == src_idx || self.v_anchors[src_idx].is_empty() {
            return;
        }
        let was_empty = self.v_anchors[dst_idx].is_empty();
        let slot = self.v_delta_slot[dst_idx];
        let added = if slot != NO_DELTA_SLOT {
            let delta = &mut self.delta_slab[slot as usize];
            if dst_idx < src_idx {
                let (left, right) = self.v_anchors.split_at_mut(src_idx);
                HybridBitSet::propagate_into(&right[0], &mut left[dst_idx], delta)
            } else {
                let (left, right) = self.v_anchors.split_at_mut(dst_idx);
                HybridBitSet::propagate_into(&left[src_idx], &mut right[0], delta)
            }
        } else {
            let mut tmp_delta = HybridBitSet::new();
            let added = if dst_idx < src_idx {
                let (left, right) = self.v_anchors.split_at_mut(src_idx);
                HybridBitSet::propagate_into(&right[0], &mut left[dst_idx], &mut tmp_delta)
            } else {
                let (left, right) = self.v_anchors.split_at_mut(dst_idx);
                HybridBitSet::propagate_into(&left[src_idx], &mut right[0], &mut tmp_delta)
            };
            if added > 0 {
                self.store_new_delta(dst_idx, tmp_delta);
            }
            added
        };
        if added > 0 {
            if was_empty {
                let (inst, fact) = self.v_nodes[dst_idx];
                self.note_normal_first_reach(dst_vid, inst, fact);
            }
            self.enqueue_vid(dst_vid);
        }
    }

    /// Union `src` into `unc_anchors[unc_vid]` in place, returning newly added count.
    pub(super) fn union_unc_anchors(&mut self, unc_vid: UncVId, src: &HybridBitSet) -> usize {
        if src.is_empty() {
            return 0;
        }
        let was_empty = self.unc_anchors[unc_vid.index()].is_empty();
        let added = self.unc_anchors[unc_vid.index()].union_with(src);
        if added > 0 && was_empty {
            let (call_site, d_unc) = self.unc_nodes[unc_vid.index()];
            self.note_unc_first_reach(unc_vid, call_site, d_unc);
        }
        added
    }

    /// Zero-copy union of `v_anchors[src_vid]` directly into `unc_anchors[unc_vid]` (`#99`).
    pub(super) fn union_unc_from_vid(&mut self, unc_vid: UncVId, src_vid: VId) -> usize {
        let src = &self.v_anchors[src_vid.index()];
        if src.is_empty() {
            return 0;
        }
        let dst = &mut self.unc_anchors[unc_vid.index()];
        let was_empty = dst.is_empty();
        let added = dst.union_with(src);
        if added > 0 && was_empty {
            let (call_site, d_unc) = self.unc_nodes[unc_vid.index()];
            self.note_unc_first_reach(unc_vid, call_site, d_unc);
        }
        added
    }

    /// Insert a single `anchor` into `unc_anchors[unc_vid]` (Phase-2 unbalanced returns).
    pub(super) fn insert_unc_anchor(&mut self, unc_vid: UncVId, anchor: u32) -> bool {
        let was_empty = self.unc_anchors[unc_vid.index()].is_empty();
        if !self.unc_anchors[unc_vid.index()].insert(anchor) {
            return false;
        }
        if was_empty {
            let (call_site, d_unc) = self.unc_nodes[unc_vid.index()];
            self.note_unc_first_reach(unc_vid, call_site, d_unc);
        }
        true
    }

    /// Drain `v_delta[vid]` into `out_delta` and propagate it across `v_out_spans[vid]`
    /// using representation-preserving `DeltaScratch` and single-pass `propagate_into` (`#99`).
    pub(super) fn drain_vertex_delta(&mut self, vid: VId, out_delta: &mut DeltaScratch) {
        let v_idx = vid.index();
        let slot = self.v_delta_slot[v_idx];
        if slot == NO_DELTA_SLOT {
            out_delta.drain_from(&mut HybridBitSet::new());
            return;
        }
        self.v_delta_slot[v_idx] = NO_DELTA_SLOT;
        out_delta.drain_from(&mut self.delta_slab[slot as usize]);
        self.free_delta_slots.push(slot);
        if out_delta.set.is_empty() {
            return;
        }
        let (start, out_len) = self.v_out_spans[v_idx];
        for oi in 0..(out_len as usize) {
            let succ_vid = VId(self.out_edge_arena[start as usize + oi]);
            let s_idx = succ_vid.index();
            let was_empty = self.v_anchors[s_idx].is_empty();
            let s_slot = self.v_delta_slot[s_idx];
            let added = if s_slot != NO_DELTA_SLOT {
                HybridBitSet::propagate_into(
                    &out_delta.set,
                    &mut self.v_anchors[s_idx],
                    &mut self.delta_slab[s_slot as usize],
                )
            } else {
                let mut tmp_delta = HybridBitSet::new();
                let added = HybridBitSet::propagate_into(
                    &out_delta.set,
                    &mut self.v_anchors[s_idx],
                    &mut tmp_delta,
                );
                if added > 0 {
                    self.store_new_delta(s_idx, tmp_delta);
                }
                added
            };
            if added > 0 {
                if was_empty {
                    let (s_inst, s_fact) = self.v_nodes[s_idx];
                    self.note_normal_first_reach(succ_vid, s_inst, s_fact);
                }
                self.enqueue_vid(succ_vid);
            }
        }
    }

    /// Consume transient solver structures and build merged `(node_facts, node_anchors, total_path_edges)`
    /// in exact first-arrival `(InstId, u32)` order (`N20`).
    pub(super) fn into_settled(self) -> (Vec<(InstId, u32)>, Vec<HybridBitSet>, usize) {
        let Self {
            v_nodes,
            v_table,
            mut v_anchors,
            v_delta_slot,
            delta_slab,
            free_delta_slots,
            v_out_spans,
            out_edge_arena,
            scratch_out,
            v_expanded,
            v_in_queue,
            worklist,
            unc_nodes,
            unc_table,
            mut unc_anchors,
            reached_order,
        } = self;

        drop(unc_table);
        drop(v_delta_slot);
        drop(delta_slab);
        drop(free_delta_slots);
        drop(v_out_spans);
        drop(out_edge_arena);
        drop(scratch_out);
        drop(v_expanded);
        drop(v_in_queue);
        drop(worklist);

        let mut dual_uv_to_vid: DetHashMap<u32, u32> = DetHashMap::default();
        for (uv_idx, &(call_site, unc_fact)) in unc_nodes.iter().enumerate() {
            if unc_anchors[uv_idx].is_empty() {
                continue;
            }
            let hash = hash_inst_fact(call_site, unc_fact);
            if let Some(&vid_raw) =
                v_table.find(hash, |&idx| v_nodes[idx as usize] == (call_site, unc_fact))
                && !v_anchors[vid_raw as usize].is_empty()
            {
                let unc_set = std::mem::take(&mut unc_anchors[uv_idx]);
                v_anchors[vid_raw as usize].union_with(&unc_set);
                dual_uv_to_vid.insert(uv_idx as u32, vid_raw);
            }
        }
        drop(v_table);

        let mut node_facts = Vec::with_capacity(reached_order.len());
        let mut node_anchors = Vec::with_capacity(reached_order.len());
        let mut total_path_edges = 0usize;
        for &raw in &reached_order {
            let (nf, merged) = if (raw & REACHED_UNC_BIT) == 0 {
                let idx = raw as usize;
                (v_nodes[idx], std::mem::take(&mut v_anchors[idx]))
            } else {
                let uv_id = raw & !REACHED_UNC_BIT;
                let idx = uv_id as usize;
                let anchors = match dual_uv_to_vid.get(&uv_id) {
                    Some(&vid_raw) => std::mem::take(&mut v_anchors[vid_raw as usize]),
                    None => std::mem::take(&mut unc_anchors[idx]),
                };
                (unc_nodes[idx], anchors)
            };
            total_path_edges += merged.len();
            node_facts.push(nf);
            node_anchors.push(merged);
        }
        (node_facts, node_anchors, total_path_edges)
    }
}

/// Lazy node-indexed Compressed Sparse Row (CSR) index over `node_facts: &[(InstId, u32)]`
/// for non-materializing [`super::IfdsResult`] queries (`#99`).
///
/// Shares a single `offsets` array across:
/// - `indices`: `node_facts` indices per target `InstId` in exact deterministic
///   first-arrival order (`N20`), and
/// - `sorted_by_fact`: the same per-node buckets sorted by ascending
///   `(target_fact_id, ni)` for `O(log K)` binary-search point lookups.
#[derive(Clone, Debug, Default)]
pub(super) struct NodeCsr {
    offsets: Box<[u32]>,
    indices: Box<[u32]>,
    sorted_by_fact: Box<[u32]>,
}

impl NodeCsr {
    pub(super) fn build(node_facts: &[(InstId, u32)]) -> Self {
        let Some(max_target_idx) = node_facts.iter().map(|nf| nf.0.index()).max() else {
            return Self::default();
        };
        let mut offsets = vec![0u32; max_target_idx + 2];
        for &(target, _) in node_facts {
            offsets[target.index()] += 1;
        }
        let mut acc = 0u32;
        for slot in &mut offsets {
            let cnt = *slot;
            *slot = acc;
            acc += cnt;
        }
        let mut indices = vec![0u32; node_facts.len()];
        for (ni, &(target, _)) in node_facts.iter().enumerate() {
            let write_pos = &mut offsets[target.index()];
            indices[*write_pos as usize] = ni as u32;
            *write_pos += 1;
        }
        offsets.copy_within(0..=max_target_idx, 1);
        offsets[0] = 0;

        let mut sorted_by_fact = indices.clone();
        for bucket_idx in 0..=max_target_idx {
            let start = offsets[bucket_idx] as usize;
            let end = offsets[bucket_idx + 1] as usize;
            if end - start > 1 {
                sorted_by_fact[start..end]
                    .sort_unstable_by_key(|&ni| (node_facts[ni as usize].1, ni));
            }
        }
        Self {
            offsets: offsets.into_boxed_slice(),
            indices: indices.into_boxed_slice(),
            sorted_by_fact: sorted_by_fact.into_boxed_slice(),
        }
    }

    #[inline]
    pub(super) fn indices_at(&self, node: InstId) -> &[u32] {
        let idx = node.index();
        let Some(end_idx) = idx.checked_add(1) else {
            return &[];
        };
        let Some(&end) = self.offsets.get(end_idx) else {
            return &[];
        };
        let start = self.offsets[idx];
        &self.indices[start as usize..end as usize]
    }

    #[inline]
    pub(super) fn sorted_indices_at(&self, node: InstId) -> &[u32] {
        let idx = node.index();
        let Some(end_idx) = idx.checked_add(1) else {
            return &[];
        };
        let Some(&end) = self.offsets.get(end_idx) else {
            return &[];
        };
        let start = self.offsets[idx];
        &self.sorted_by_fact[start as usize..end as usize]
    }
}

/// Lazy node-indexed Compressed Sparse Row (CSR) index over `ordered_edges` (`#78`).
///
/// `offsets` has length `max_target_idx + 2` (or `0` when `ordered_edges` is
/// empty — never `module.insts.len() + 1` when only a subset of instructions
/// have propagated edges) and preserves exact `ordered_edges` order per target
/// node (`N20`).
#[derive(Clone, Debug, Default)]
pub(super) struct EdgeCsr {
    pub(super) offsets: Vec<u32>,
    edge_indices: Vec<u32>,
}

impl EdgeCsr {
    pub(super) fn build(ordered_edges: &[(u32, InstId, u32)]) -> Self {
        let Some(max_target_idx) = ordered_edges.iter().map(|e| e.1.index()).max() else {
            return Self::default();
        };
        let mut offsets = vec![0u32; max_target_idx + 2];
        for &(_, target, _) in ordered_edges {
            offsets[target.index()] += 1;
        }
        let mut acc = 0u32;
        for slot in &mut offsets {
            let cnt = *slot;
            *slot = acc;
            acc += cnt;
        }
        let mut edge_indices = vec![0u32; ordered_edges.len()];
        for (ei, &(_, target, _)) in ordered_edges.iter().enumerate() {
            let write_pos = &mut offsets[target.index()];
            edge_indices[*write_pos as usize] = ei as u32;
            *write_pos += 1;
        }
        offsets.copy_within(0..=max_target_idx, 1);
        offsets[0] = 0;
        Self {
            offsets,
            edge_indices,
        }
    }

    #[inline]
    pub(super) fn indices_at(&self, node: InstId) -> &[u32] {
        let idx = node.index();
        let Some(end_idx) = idx.checked_add(1) else {
            return &[];
        };
        let Some(&end) = self.offsets.get(end_idx) else {
            return &[];
        };
        let start = self.offsets[idx];
        &self.edge_indices[start as usize..end as usize]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn out_edge_arena_dedup_order_and_multi_round_delta_propagation() {
        let mut fg = FactoredGraph::new();
        let v_empty = fg.intern_vid(InstId::new(99), 0);
        fg.begin_out_edges();
        fg.finish_out_edges(v_empty);
        assert_eq!(fg.v_out_spans[v_empty.index()], (0, 0));
        assert!(fg.out_edge_arena.is_empty());

        // Build >8 distinct targets in deliberate non-monotonic order (`N20`) to exercise
        // `CompactU32Set` overflow transition plus subsequent `<= 8` reuse.
        let v_root = fg.intern_vid(InstId::new(50), 1);
        let raw_insts = [30u32, 10, 80, 20, 70, 40, 90, 60, 15, 25];
        let targets: Vec<VId> = raw_insts
            .iter()
            .enumerate()
            .map(|(i, &inst)| fg.intern_vid(InstId::new(inst), (i as u32) + 2))
            .collect();

        fg.begin_out_edges();
        for &t in &targets[..5] {
            assert!(fg.push_out_edge(t));
        }
        // Duplicates before overflow (>8) are rejected without disturbing order.
        assert!(!fg.push_out_edge(targets[2]));
        assert!(!fg.push_out_edge(targets[0]));
        for &t in &targets[5..] {
            assert!(fg.push_out_edge(t));
        }
        // Duplicates after overflow (>8) are also rejected.
        assert!(!fg.push_out_edge(targets[8]));
        assert!(!fg.push_out_edge(targets[1]));
        fg.finish_out_edges(v_root);

        assert_eq!(fg.v_out_spans[v_root.index()], (0, 10));
        let expected_root: Vec<u32> = targets.iter().map(|v| v.0).collect();
        assert_eq!(&fg.out_edge_arena[0..10], expected_root.as_slice());

        // Subsequent <=8 vertex reuses `scratch_out` cleanly and appends contiguously;
        // create a diamond `targets[0] -> v_join` and `targets[1] -> v_join`.
        let v_join = fg.intern_vid(InstId::new(5), 99);
        fg.begin_out_edges();
        assert!(fg.push_out_edge(v_join));
        assert!(fg.push_out_edge(v_empty));
        assert!(!fg.push_out_edge(v_join));
        fg.finish_out_edges(targets[0]);
        assert_eq!(fg.v_out_spans[targets[0].index()], (10, 2));
        assert_eq!(&fg.out_edge_arena[10..12], &[v_join.0, v_empty.0]);

        fg.begin_out_edges();
        assert!(fg.push_out_edge(v_join));
        fg.finish_out_edges(targets[1]);
        assert_eq!(fg.v_out_spans[targets[1].index()], (12, 1));

        // Round 1: seed `{1, 5}` onto `v_root` and drain to fixed point.
        let mut scratch = DeltaScratch::new();
        assert!(fg.seed_vid_anchor(v_root, 1));
        assert!(fg.seed_vid_anchor(v_root, 5));
        assert!(!fg.seed_vid_anchor(v_root, 1));
        assert_eq!(fg.pop_work(), Some(v_root));
        fg.drain_vertex_delta(v_root, &mut scratch);

        // Worklist pops `targets` in exact `out_edge_arena` insertion order (`N20`).
        let mut popped = Vec::new();
        while let Some(v) = fg.pop_work() {
            popped.push(v);
            fg.drain_vertex_delta(v, &mut scratch);
        }
        assert_eq!(&popped[..10], targets.as_slice());
        assert_eq!(&popped[10..], &[v_join, v_empty]);

        // Round 2: seed cross-word anchor `70` onto `v_root` and verify incremental delta.
        assert!(fg.seed_vid_anchor(v_root, 70));
        while let Some(v) = fg.pop_work() {
            fg.drain_vertex_delta(v, &mut scratch);
        }
        assert!(fg.anchors_of(v_join).contains(1));
        assert!(fg.anchors_of(v_join).contains(5));
        assert!(fg.anchors_of(v_join).contains(70));

        let (settled_nodes, settled_anchors, total_edges) = fg.into_settled();
        assert_eq!(settled_nodes.len(), 13);
        assert_eq!(settled_nodes[0], (InstId::new(50), 1));
        for (i, &inst) in raw_insts.iter().enumerate() {
            assert_eq!(settled_nodes[i + 1], (InstId::new(inst), (i as u32) + 2));
        }
        assert_eq!(settled_nodes[11], (InstId::new(5), 99));
        assert_eq!(settled_nodes[12], (InstId::new(99), 0));
        assert!(settled_anchors.iter().all(|a| a.len() == 3));
        assert_eq!(total_edges, 13 * 3);
    }
}
