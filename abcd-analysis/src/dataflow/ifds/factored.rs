//! Factored `(InstId, FactId)` intraprocedural fact-graph state, separated
//! `VId` / `UncVId` domains (`D6`), `64`-bit word `HybridBitSet` anchor delta
//! propagation, and compact node-indexed CSR indices (`#96`, `#99`, `N20`).

use std::collections::VecDeque;

use abcd_ir::InstId;
use hashbrown::HashTable;

use crate::dataflow::pta::{DeltaScratch, HybridBitSet};

use super::solver::CompactU32Set;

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

/// Factored intraprocedural `(InstId, u32)` graph with `64`-bit word `HybridBitSet`
/// anchor propagation (`#99`).
pub(super) struct FactoredGraph {
    v_nodes: Vec<(InstId, u32)>,
    v_table: HashTable<u32>,
    v_anchors: Vec<HybridBitSet>,
    v_delta: Vec<HybridBitSet>,
    v_out_edges: Vec<CompactU32Set>,
    v_expanded: Vec<u64>,
    v_in_queue: Vec<u64>,
    worklist: VecDeque<VId>,

    unc_nodes: Vec<(InstId, u32)>,
    unc_table: HashTable<u32>,
    unc_anchors: Vec<HybridBitSet>,

    /// Deduplicated reached `(InstId, u32)` pairs in exact first-arrival order (`N20`).
    reached_order: Vec<(InstId, u32)>,
}

impl FactoredGraph {
    pub(super) fn new() -> Self {
        Self {
            v_nodes: Vec::new(),
            v_table: HashTable::new(),
            v_anchors: Vec::new(),
            v_delta: Vec::new(),
            v_out_edges: Vec::new(),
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
        let id = self.v_nodes.len() as u32;
        self.v_nodes.push((inst, fact));
        self.v_anchors.push(HybridBitSet::new());
        self.v_delta.push(HybridBitSet::new());
        self.v_out_edges.push(CompactU32Set::default());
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
        let id = self.unc_nodes.len() as u32;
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
    fn note_normal_first_reach(&mut self, inst: InstId, fact: u32) {
        let already_in_unc = self
            .lookup_unc_vid(inst, fact)
            .is_some_and(|uv| !self.unc_anchors[uv.index()].is_empty());
        if !already_in_unc {
            self.reached_order.push((inst, fact));
        }
    }

    #[inline]
    fn note_unc_first_reach(&mut self, call_site: InstId, unc_fact: u32) {
        let already_in_norm = self
            .lookup_vid(call_site, unc_fact)
            .is_some_and(|v| !self.v_anchors[v.index()].is_empty());
        if !already_in_norm {
            self.reached_order.push((call_site, unc_fact));
        }
    }

    /// Seed a single normal-arrival anchor `anchor` onto `(inst, fact)`.
    pub(super) fn seed_normal(&mut self, anchor: u32, inst: InstId, fact: u32) -> bool {
        let vid = self.intern_vid(inst, fact);
        self.seed_vid_anchor(vid, anchor)
    }

    /// Seed a single normal-arrival anchor `anchor` onto `vid`.
    pub(super) fn seed_vid_anchor(&mut self, vid: VId, anchor: u32) -> bool {
        let was_empty = self.v_anchors[vid.index()].is_empty();
        if !self.v_anchors[vid.index()].insert(anchor) {
            return false;
        }
        if was_empty {
            let (inst, fact) = self.v_nodes[vid.index()];
            self.note_normal_first_reach(inst, fact);
        }
        self.v_delta[vid.index()].insert(anchor);
        self.enqueue_vid(vid);
        true
    }

    #[inline]
    pub(super) fn add_out_edge(&mut self, src: VId, dst: VId) -> bool {
        self.v_out_edges[src.index()].insert(dst.0)
    }

    /// Bulk-propagate `src` anchors onto `dst_vid` without allocating a diff set (`#99`).
    pub(super) fn propagate_vid_anchors(&mut self, dst_vid: VId, src: &HybridBitSet) {
        if src.is_empty() {
            return;
        }
        let was_empty = self.v_anchors[dst_vid.index()].is_empty();
        let added = HybridBitSet::propagate_into(
            src,
            &mut self.v_anchors[dst_vid.index()],
            &mut self.v_delta[dst_vid.index()],
        );
        if added > 0 {
            if was_empty {
                let (inst, fact) = self.v_nodes[dst_vid.index()];
                self.note_normal_first_reach(inst, fact);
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
        let added = if dst_idx < src_idx {
            let (left, right) = self.v_anchors.split_at_mut(src_idx);
            HybridBitSet::propagate_into(&right[0], &mut left[dst_idx], &mut self.v_delta[dst_idx])
        } else {
            let (left, right) = self.v_anchors.split_at_mut(dst_idx);
            HybridBitSet::propagate_into(&left[src_idx], &mut right[0], &mut self.v_delta[dst_idx])
        };
        if added > 0 {
            if was_empty {
                let (inst, fact) = self.v_nodes[dst_idx];
                self.note_normal_first_reach(inst, fact);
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
            self.note_unc_first_reach(call_site, d_unc);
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
            self.note_unc_first_reach(call_site, d_unc);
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
            self.note_unc_first_reach(call_site, d_unc);
        }
        true
    }

    /// Drain `v_delta[vid]` into `out_delta` and propagate it across `v_out_edges[vid]`
    /// using representation-preserving `DeltaScratch` and single-pass `propagate_into` (`#99`).
    pub(super) fn drain_vertex_delta(&mut self, vid: VId, out_delta: &mut DeltaScratch) {
        out_delta.drain_from(&mut self.v_delta[vid.index()]);
        if out_delta.set.is_empty() {
            return;
        }
        let out_len = self.v_out_edges[vid.index()].len();
        for oi in 0..out_len {
            let succ_vid = VId(self.v_out_edges[vid.index()].items()[oi]);
            let was_empty = self.v_anchors[succ_vid.index()].is_empty();
            let added = HybridBitSet::propagate_into(
                &out_delta.set,
                &mut self.v_anchors[succ_vid.index()],
                &mut self.v_delta[succ_vid.index()],
            );
            if added > 0 {
                if was_empty {
                    let (s_inst, s_fact) = self.v_nodes[succ_vid.index()];
                    self.note_normal_first_reach(s_inst, s_fact);
                }
                self.enqueue_vid(succ_vid);
            }
        }
    }

    /// Consume transient solver structures and build merged `(node_facts, node_anchors, total_path_edges)`
    /// in exact first-arrival `(InstId, u32)` order (`N20`).
    pub(super) fn into_settled(mut self) -> (Vec<(InstId, u32)>, Vec<HybridBitSet>, usize) {
        let mut node_anchors = Vec::with_capacity(self.reached_order.len());
        let mut total_path_edges = 0usize;
        for &(inst, fact) in &self.reached_order {
            let mut merged = match self.lookup_vid(inst, fact) {
                Some(vid) => std::mem::take(&mut self.v_anchors[vid.index()]),
                None => HybridBitSet::new(),
            };
            if let Some(uv) = self.lookup_unc_vid(inst, fact) {
                merged.union_with(&self.unc_anchors[uv.index()]);
            }
            total_path_edges += merged.len();
            node_anchors.push(merged);
        }
        (self.reached_order, node_anchors, total_path_edges)
    }
}

/// Lazy node-indexed Compressed Sparse Row (CSR) index over `node_facts: &[(InstId, u32)]`
/// for non-materializing [`super::IfdsResult`] queries (`#99`).
#[derive(Clone, Debug, Default)]
pub(super) struct NodeCsr {
    offsets: Vec<u32>,
    nf_indices: Vec<u32>,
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
        let mut nf_indices = vec![0u32; node_facts.len()];
        for (ni, &(target, _)) in node_facts.iter().enumerate() {
            let write_pos = &mut offsets[target.index()];
            nf_indices[*write_pos as usize] = ni as u32;
            *write_pos += 1;
        }
        offsets.copy_within(0..=max_target_idx, 1);
        offsets[0] = 0;
        Self {
            offsets,
            nf_indices,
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
        &self.nf_indices[start as usize..end as usize]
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
