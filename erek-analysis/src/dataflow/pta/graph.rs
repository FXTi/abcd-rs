//! Dense deterministic `PtrId` / `ObjId` interning and per-node delta worklist
//! graph core for Rung-2 PTA (`#98`, `N20`).

use std::collections::{HashMap, HashSet, VecDeque};
use std::hash::{BuildHasherDefault, Hash, Hasher};

use hashbrown::HashTable;

#[cfg(test)]
pub(super) use super::bitset::DeltaScratch;
pub(super) use super::bitset::HybridBitSet;
use super::solver::FireStep;
use super::{Obj, PackedCtx, Ptr};

/// Fast deterministic 64-bit integer mixer for lookup-only PTA tables (`N20`).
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
    fn write_u8(&mut self, i: u8) {
        self.0 = (self.0 ^ u64::from(i)).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    #[inline(always)]
    fn write_u16(&mut self, i: u16) {
        self.0 = (self.0 ^ u64::from(i)).wrapping_mul(0x517c_c1b7_2722_0a95);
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

    #[inline(always)]
    fn write_isize(&mut self, i: isize) {
        self.write_u64(i as u64);
    }
}

pub(super) type DetHashMap<K, V> = HashMap<K, V, BuildHasherDefault<DetIntHasher>>;
pub(super) type DetHashSet<K> = HashSet<K, BuildHasherDefault<DetIntHasher>>;

#[inline(always)]
fn det_hash<T: Hash>(val: &T) -> u64 {
    let mut h = DetIntHasher::default();
    val.hash(&mut h);
    h.finish()
}

/// Dense first-touch pointer node identifier (`N20`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct PtrId(pub(super) u32);

impl PtrId {
    #[inline(always)]
    pub(super) const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Dense first-touch abstract object identifier (`N20`).
///
/// [`Obj::Unknown`] is always pre-interned at `ObjId(0)` and [`Obj::GlobalThis`]
/// at `ObjId(1)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct ObjId(pub(super) u32);

impl ObjId {
    pub(super) const UNKNOWN: Self = Self(0);
    pub(super) const GLOBAL_THIS: Self = Self(1);

    #[inline(always)]
    pub(super) const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Compact post-solve points-to answer view retained after `PtaGraph::into_settled`
/// drops all transient delta/edge/worklist/handler structures (`#78`, `#98`).
pub(super) struct SettledPts {
    ptrs: Vec<Ptr>,
    objs: Vec<Obj>,
    ptr_table: HashTable<u32>,
    local_none: Vec<u32>,
    local_collapsed: Vec<u32>,
    pts_settled: Vec<HybridBitSet>,
}

impl SettledPts {
    #[inline]
    pub(super) fn ptr_len(&self) -> usize {
        self.ptrs.len()
    }

    #[inline(always)]
    pub(super) fn ptr(&self, pid: PtrId) -> Ptr {
        self.ptrs[pid.index()]
    }

    #[inline]
    pub(super) fn lookup_ptr(&self, p: &Ptr) -> Option<PtrId> {
        if let Ptr::Local(vid, ctx) = p {
            if *ctx == PackedCtx::NONE {
                if let Some(&raw) = self.local_none.get(vid.index()) {
                    return (raw != u32::MAX).then_some(PtrId(raw));
                }
            } else if *ctx == PackedCtx::COLLAPSED
                && let Some(&raw) = self.local_collapsed.get(vid.index())
            {
                return (raw != u32::MAX).then_some(PtrId(raw));
            }
        }
        let hash = det_hash(p);
        let ptrs = &self.ptrs;
        self.ptr_table
            .find(hash, |&idx| &ptrs[idx as usize] == p)
            .copied()
            .map(PtrId)
    }

    #[inline(always)]
    pub(super) fn is_empty_id(&self, pid: PtrId) -> bool {
        self.pts_settled[pid.index()].is_empty()
    }

    #[inline]
    pub(super) fn contains_unknown_or_global(&self, p: Ptr) -> bool {
        self.lookup_ptr(&p)
            .is_some_and(|pid| self.pts_settled[pid.index()].contains_unknown_or_global())
    }

    #[inline]
    pub(super) fn for_each_obj(&self, p: Ptr, mut f: impl FnMut(Obj)) {
        if let Some(pid) = self.lookup_ptr(&p) {
            for raw_oid in self.pts_settled[pid.index()].iter() {
                f(self.objs[raw_oid as usize]);
            }
        }
    }

    #[inline]
    pub(super) fn for_each_obj_id(&self, pid: PtrId, mut f: impl FnMut(Obj)) {
        for raw_oid in self.pts_settled[pid.index()].iter() {
            f(self.objs[raw_oid as usize]);
        }
    }
}

/// Dense interned pointer-flow graph, per-node delta worklist, and per-handler
/// fired-object bitsets (`#98`).
pub(super) struct PtaGraph {
    ptrs: Vec<Ptr>,
    objs: Vec<Obj>,
    ptr_table: HashTable<u32>,
    obj_table: HashTable<u32>,
    /// Whole-module `O(1)` lookup table for `Ptr::Local(vid, PackedCtx::NONE)` (`u32::MAX` = absent).
    local_none: Vec<u32>,
    /// Whole-module `O(1)` lookup table for `Ptr::Local(vid, PackedCtx::COLLAPSED)` (`u32::MAX` = absent).
    local_collapsed: Vec<u32>,
    pts_settled: Vec<HybridBitSet>,
    pts_delta: Vec<HybridBitSet>,
    out_edges: Vec<HybridBitSet>,
    handlers_by_base: Vec<Vec<u32>>,
    in_worklist: Vec<u64>,
    worklist: VecDeque<PtrId>,
    fired: Vec<HybridBitSet>,
}

impl PtaGraph {
    pub(super) fn new() -> Self {
        let mut g = Self {
            ptrs: Vec::new(),
            objs: Vec::new(),
            ptr_table: HashTable::new(),
            obj_table: HashTable::new(),
            local_none: Vec::new(),
            local_collapsed: Vec::new(),
            pts_settled: Vec::new(),
            pts_delta: Vec::new(),
            out_edges: Vec::new(),
            handlers_by_base: Vec::new(),
            in_worklist: Vec::new(),
            worklist: VecDeque::new(),
            fired: Vec::new(),
        };
        let unk = g.alloc_obj_slow(Obj::Unknown);
        let glob = g.alloc_obj_slow(Obj::GlobalThis);
        debug_assert_eq!(unk, ObjId::UNKNOWN);
        debug_assert_eq!(glob, ObjId::GLOBAL_THIS);
        g
    }

    /// Enable direct array indexing for `Ptr::Local(vid, NONE | COLLAPSED)` in
    /// whole-module mode, eliminating hash lookups on local SSA values (`#98`).
    pub(super) fn enable_whole_module_local_cache(&mut self, num_values: usize) {
        if !self.local_none.is_empty() || num_values == 0 {
            return;
        }
        self.local_none = vec![u32::MAX; num_values];
        self.local_collapsed = vec![u32::MAX; num_values];
        for (idx, p) in self.ptrs.iter().enumerate() {
            if let Ptr::Local(vid, ctx) = p {
                if *ctx == PackedCtx::NONE {
                    if let Some(slot) = self.local_none.get_mut(vid.index()) {
                        *slot = idx as u32;
                    }
                } else if *ctx == PackedCtx::COLLAPSED
                    && let Some(slot) = self.local_collapsed.get_mut(vid.index())
                {
                    *slot = idx as u32;
                }
            }
        }
    }

    #[inline(always)]
    pub(super) fn ptr_len(&self) -> usize {
        self.ptrs.len()
    }

    #[inline(always)]
    pub(super) fn ptr(&self, pid: PtrId) -> Ptr {
        self.ptrs[pid.index()]
    }

    #[inline(always)]
    pub(super) fn obj(&self, oid: ObjId) -> Obj {
        self.objs[oid.index()]
    }

    fn alloc_ptr_node(&mut self, p: Ptr) -> PtrId {
        let id = self.ptrs.len() as u32;
        self.ptrs.push(p);
        self.pts_settled.push(HybridBitSet::new());
        self.pts_delta.push(HybridBitSet::new());
        self.out_edges.push(HybridBitSet::new());
        self.handlers_by_base.push(Vec::new());
        let wi = (id as usize) >> 6;
        if wi >= self.in_worklist.len() {
            self.in_worklist.resize(wi + 1, 0);
        }
        PtrId(id)
    }

    #[inline]
    pub(super) fn lookup_ptr(&self, p: &Ptr) -> Option<PtrId> {
        if let Ptr::Local(vid, ctx) = p {
            if *ctx == PackedCtx::NONE {
                if let Some(&raw) = self.local_none.get(vid.index()) {
                    return (raw != u32::MAX).then_some(PtrId(raw));
                }
            } else if *ctx == PackedCtx::COLLAPSED
                && let Some(&raw) = self.local_collapsed.get(vid.index())
            {
                return (raw != u32::MAX).then_some(PtrId(raw));
            }
        }
        let hash = det_hash(p);
        let ptrs = &self.ptrs;
        self.ptr_table
            .find(hash, |&idx| &ptrs[idx as usize] == p)
            .copied()
            .map(PtrId)
    }

    #[inline]
    pub(super) fn intern_ptr(&mut self, p: Ptr) -> PtrId {
        if let Ptr::Local(vid, ctx) = p {
            if ctx == PackedCtx::NONE {
                if let Some(&raw) = self.local_none.get(vid.index()) {
                    if raw != u32::MAX {
                        return PtrId(raw);
                    }
                    let pid = self.alloc_ptr_node(p);
                    self.local_none[vid.index()] = pid.0;
                    return pid;
                }
            } else if ctx == PackedCtx::COLLAPSED
                && let Some(&raw) = self.local_collapsed.get(vid.index())
            {
                if raw != u32::MAX {
                    return PtrId(raw);
                }
                let pid = self.alloc_ptr_node(p);
                self.local_collapsed[vid.index()] = pid.0;
                return pid;
            }
        }
        let hash = det_hash(&p);
        let ptrs = &self.ptrs;
        if let Some(&idx) = self.ptr_table.find(hash, |&idx| ptrs[idx as usize] == p) {
            return PtrId(idx);
        }
        let pid = self.alloc_ptr_node(p);
        let ptrs = &self.ptrs;
        self.ptr_table
            .insert_unique(hash, pid.0, |&existing| det_hash(&ptrs[existing as usize]));
        pid
    }

    fn alloc_obj_slow(&mut self, o: Obj) -> ObjId {
        let hash = det_hash(&o);
        let objs = &self.objs;
        if let Some(&idx) = self.obj_table.find(hash, |&idx| objs[idx as usize] == o) {
            return ObjId(idx);
        }
        let id = self.objs.len() as u32;
        self.objs.push(o);
        let objs = &self.objs;
        self.obj_table
            .insert_unique(hash, id, |&existing| det_hash(&objs[existing as usize]));
        ObjId(id)
    }

    #[inline]
    pub(super) fn lookup_obj(&self, o: &Obj) -> Option<ObjId> {
        match o {
            Obj::Unknown => Some(ObjId::UNKNOWN),
            Obj::GlobalThis => Some(ObjId::GLOBAL_THIS),
            _ => {
                let hash = det_hash(o);
                let objs = &self.objs;
                self.obj_table
                    .find(hash, |&idx| &objs[idx as usize] == o)
                    .copied()
                    .map(ObjId)
            }
        }
    }

    #[inline]
    pub(super) fn intern_obj(&mut self, o: Obj) -> ObjId {
        match o {
            Obj::Unknown => ObjId::UNKNOWN,
            Obj::GlobalThis => ObjId::GLOBAL_THIS,
            _ => self.alloc_obj_slow(o),
        }
    }

    #[inline]
    fn enqueue_ptr(&mut self, pid: PtrId) {
        let wi = pid.index() >> 6;
        let bit = 1u64 << (pid.0 & 63);
        if (self.in_worklist[wi] & bit) == 0 {
            self.in_worklist[wi] |= bit;
            self.worklist.push_back(pid);
        }
    }

    /// Queue fact `o ∈ pts(p)`.
    #[inline]
    pub(super) fn add_fact(&mut self, p: Ptr, o: Obj) {
        let pid = self.intern_ptr(p);
        let oid = self.intern_obj(o);
        let idx = pid.index();
        if self.pts_settled[idx].contains(oid.0) {
            return;
        }
        if self.pts_delta[idx].insert(oid.0) {
            self.enqueue_ptr(pid);
        }
    }

    /// Add subset edge `s → t` and catch up `pts_settled[s]` into `pts_delta[t]`
    /// via bulk bitwise difference-union (`#98`). Returns `true` iff new.
    pub(super) fn add_edge(&mut self, s: Ptr, t: Ptr) -> bool {
        if s == t {
            return false;
        }
        let sid = self.intern_ptr(s);
        let tid = self.intern_ptr(t);
        if sid == tid || !self.out_edges[sid.index()].insert(tid.0) {
            return false;
        }
        let src_settled = &self.pts_settled[sid.index()];
        if !src_settled.is_empty() {
            let dst_settled = &self.pts_settled[tid.index()];
            let dst_delta = &mut self.pts_delta[tid.index()];
            let added = HybridBitSet::union_diff_into(src_settled, dst_settled, dst_delta);
            if added > 0 {
                self.enqueue_ptr(tid);
            }
        }
        true
    }

    /// Pop the next pointer node with a non-empty `pts_delta` from the FIFO worklist.
    #[inline]
    pub(super) fn pop_worklist(&mut self) -> Option<(PtrId, HybridBitSet)> {
        while let Some(pid) = self.worklist.pop_front() {
            let idx = pid.index();
            self.in_worklist[idx >> 6] &= !(1u64 << (pid.0 & 63));
            let delta = std::mem::take(&mut self.pts_delta[idx]);
            if !delta.is_empty() {
                return Some((pid, delta));
            }
        }
        None
    }

    /// Re-insert a remaining partial `delta` at the front of `worklist` (used only
    /// when `step_budget` expires mid-batch).
    pub(super) fn requeue_front(&mut self, pid: PtrId, rem_delta: HybridBitSet) {
        if rem_delta.is_empty() {
            return;
        }
        let idx = pid.index();
        self.pts_delta[idx].union_with(&rem_delta);
        let wi = idx >> 6;
        let bit = 1u64 << (pid.0 & 63);
        if (self.in_worklist[wi] & bit) == 0 {
            self.in_worklist[wi] |= bit;
            self.worklist.push_front(pid);
        }
    }

    /// Propagate a newly settled `delta` down every out-edge `pid -> tid` via
    /// word-level `union_diff_into` (`#98`).
    #[inline]
    pub(super) fn propagate_delta_to_edges(&mut self, pid: PtrId, delta: &HybridBitSet) {
        let edges = &self.out_edges[pid.index()];
        if edges.is_empty() {
            return;
        }
        let pts_settled = &self.pts_settled;
        let pts_delta = &mut self.pts_delta;
        let in_worklist = &mut self.in_worklist;
        let worklist = &mut self.worklist;
        for raw_tid in edges.iter() {
            let tidx = raw_tid as usize;
            let added =
                HybridBitSet::union_diff_into(delta, &pts_settled[tidx], &mut pts_delta[tidx]);
            if added > 0 {
                let wi = tidx >> 6;
                let bit = 1u64 << (raw_tid & 63);
                if (in_worklist[wi] & bit) == 0 {
                    in_worklist[wi] |= bit;
                    worklist.push_back(PtrId(raw_tid));
                }
            }
        }
    }

    #[inline]
    pub(super) fn merge_into_settled_owned(&mut self, pid: PtrId, delta: HybridBitSet) {
        let dst = &mut self.pts_settled[pid.index()];
        if dst.is_empty() {
            *dst = delta;
        } else {
            dst.union_with(&delta);
        }
    }

    #[inline]
    pub(super) fn merge_into_settled_ref(&mut self, pid: PtrId, delta: &HybridBitSet) {
        self.pts_settled[pid.index()].union_with(delta);
    }

    #[inline]
    pub(super) fn out_edges_is_empty_id(&self, pid: PtrId) -> bool {
        self.out_edges[pid.index()].is_empty()
    }

    #[inline]
    pub(super) fn pts_is_empty(&self, p: Ptr) -> bool {
        self.lookup_ptr(&p)
            .is_none_or(|pid| self.pts_settled[pid.index()].is_empty())
    }

    #[inline]
    pub(super) fn pts_is_empty_id(&self, pid: PtrId) -> bool {
        self.pts_settled[pid.index()].is_empty()
    }

    pub(super) fn pts_vec(&self, p: Ptr) -> Vec<Obj> {
        let Some(pid) = self.lookup_ptr(&p) else {
            return Vec::new();
        };
        let set = &self.pts_settled[pid.index()];
        let mut out = Vec::with_capacity(set.len());
        for raw_oid in set.iter() {
            out.push(self.objs[raw_oid as usize]);
        }
        out
    }

    pub(super) fn pts_diff_vec(&self, a: Ptr, b: Ptr) -> Vec<Obj> {
        let Some(aid) = self.lookup_ptr(&a) else {
            return Vec::new();
        };
        let a_set = &self.pts_settled[aid.index()];
        if a_set.is_empty() {
            return Vec::new();
        }
        let b_opt = self
            .lookup_ptr(&b)
            .map(|bid| &self.pts_settled[bid.index()]);
        let mut out = Vec::new();
        for raw_oid in a_set.iter() {
            if !b_opt.is_some_and(|bs| bs.contains(raw_oid)) {
                out.push(self.objs[raw_oid as usize]);
            }
        }
        out
    }

    #[inline]
    pub(super) fn pts_nonempty_all(&self, p: Ptr, mut pred: impl FnMut(Obj) -> bool) -> bool {
        let Some(pid) = self.lookup_ptr(&p) else {
            return false;
        };
        let set = &self.pts_settled[pid.index()];
        if set.is_empty() {
            return false;
        }
        for raw_oid in set.iter() {
            if !pred(self.objs[raw_oid as usize]) {
                return false;
            }
        }
        true
    }

    #[inline]
    pub(super) fn push_pts_objs(&self, p: Ptr, out: &mut Vec<Obj>) {
        if let Some(pid) = self.lookup_ptr(&p) {
            for raw_oid in self.pts_settled[pid.index()].iter() {
                out.push(self.objs[raw_oid as usize]);
            }
        }
    }

    #[inline]
    pub(super) fn push_pts_objs_id(&self, pid: PtrId, out: &mut Vec<Obj>) {
        for raw_oid in self.pts_settled[pid.index()].iter() {
            out.push(self.objs[raw_oid as usize]);
        }
    }

    #[inline(always)]
    pub(super) fn handlers_on(&self, pid: PtrId) -> &[u32] {
        &self.handlers_by_base[pid.index()]
    }

    pub(super) fn attach_handler_no_catchup(&mut self, hid: u32, base: Ptr) {
        let pid = self.intern_ptr(base);
        self.handlers_by_base[pid.index()].push(hid);
    }

    pub(super) fn attach_handler_and_catch_up(
        &mut self,
        hid: u32,
        base: Ptr,
        fire_stack: &mut Vec<FireStep>,
    ) {
        let pid = self.intern_ptr(base);
        let list = &mut self.handlers_by_base[pid.index()];
        if list.contains(&hid) {
            return;
        }
        list.push(hid);
        self.pts_settled[pid.index()].for_each_rev(|raw_oid| {
            fire_stack.push(FireStep::FireId(hid, ObjId(raw_oid)));
        });
    }

    pub(super) fn register_handler_and_catch_up(
        &mut self,
        hid: u32,
        base: Ptr,
        fire_stack: &mut Vec<FireStep>,
    ) {
        let pid = self.intern_ptr(base);
        self.handlers_by_base[pid.index()].push(hid);
        if (hid as usize) >= self.fired.len() {
            self.fired.resize_with(hid as usize + 1, HybridBitSet::new);
        }
        self.pts_settled[pid.index()].for_each_rev(|raw_oid| {
            fire_stack.push(FireStep::FireId(hid, ObjId(raw_oid)));
        });
    }

    #[inline]
    pub(super) fn mark_fired(&mut self, hid: u32, oid: ObjId) -> bool {
        let hidx = hid as usize;
        if hidx >= self.fired.len() {
            self.fired.resize_with(hidx + 1, HybridBitSet::new);
        }
        self.fired[hidx].insert(oid.0)
    }

    #[inline]
    pub(super) fn clear_fired(&mut self, hid: u32, o: Obj) {
        if let Some(oid) = self.lookup_obj(&o)
            && let Some(set) = self.fired.get_mut(hid as usize)
        {
            set.remove(oid.0);
        }
    }

    /// Release all delta, edge, worklist, and handler tables before assembling
    /// `CallGraph` and `Rung2Tables` (`#78`, `#98`).
    pub(super) fn into_settled(self) -> SettledPts {
        SettledPts {
            ptrs: self.ptrs,
            objs: self.objs,
            ptr_table: self.ptr_table,
            local_none: self.local_none,
            local_collapsed: self.local_collapsed,
            pts_settled: self.pts_settled,
        }
    }
}
