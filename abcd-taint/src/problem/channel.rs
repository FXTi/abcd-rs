//! Monotone global state channel (`StrongKillIndex` + `ChannelObserverIndex`
//! reachability & `IfdsProblem` hooks) for [`TaintProblem`] (`#98`, `#99`, `N20`):
//! - Keeps `D5`-killable concrete-singleton heap facts (`HeapKey::Site { weak: false }`
//!   with a potential concrete-singleton overwrite) on the flow-sensitive ICFG lane;
//! - Routes all monotone state facts (`Global`, `ModuleVar`, `LexVar`, `HeapKey::Unknown`,
//!   `HeapKey::Site { weak: true }`, and unkilled concrete singletons) directly from
//!   publishers to verified direct observer instructions, eliminating `O(|conduit_funcs|)`
//!   intermediate path-edge materializations while preserving 100% of OHOS harness,
//!   component, top-level root CFG call/instruction order, and site-owner escape isolation.

use std::collections::VecDeque;

use abcd_analysis::control::block_succs;
use abcd_analysis::dataflow::heap::FieldKey;
use abcd_analysis::dataflow::ifds::FactId;
use abcd_ir::op::SuperKey;
use abcd_ir::{BlockId, ClassId, FuncId, InstId, Module, Op, Sym, ValueId};

use crate::fact::{Fact, HeapKey, TaintBase, TaintFact};
use crate::names::call_base_value;
use crate::summary::Endpoint;

use super::arkui::{is_app_storage_sym, is_local_storage_sym, is_provide_sym};
use super::escape::LocalSiteEscape;
use super::lex_env::{LEX_ENV_WILDCARD_ID, extract_lex_slot, is_synthetic_slot_sym};
use super::sparse::{CALL_ARKUI, CALL_GAP, CALL_SPREAD, CALL_VARIADIC};
use super::{DetHashMap, DetHashSet, FuncBitSet, SiteClass, TaintProblem};

pub(super) const HARNESS_PUB_TAG: u32 = 1 << 31;
pub(super) const LEX_CLASS_PUB_TAG: u32 = 1 << 30;
pub(super) const USER_ROOT_PUB_TAG: u32 = 1 << 29;
pub(super) const DYNAMIC_USER_CALL_PUB_TAG: u32 = 1 << 28;
pub(super) const POST_ENTRY_POS: u32 = u32::MAX - 1;
pub(super) const ESCAPED_SITE_WILDCARD_ID: InstId = InstId::new(u32::MAX - 3);
pub(super) const HARNESS_ROOT_ENTER_TAG: u32 = 0xF000_0000;
pub(super) const ACTIVE_USER_CALL_ROOT_TAG: u32 = 0xE000_0000;
const HARNESS_ROOT_MASK: u32 = 0x0FFF_FFFF;
const PUB_INST_MASK: u32 = (1 << 28) - 1;

#[derive(Clone, Copy)]
pub(super) enum EntryRoot {
    Harness {
        h_call: InstId,
        h_idx: u32,
        callee: FuncId,
    },
    UserCall {
        root_func: FuncId,
        r_call: InstId,
        r_idx: u32,
    },
    UserSelf {
        root_func: FuncId,
    },
    Direct,
}

/// Compact intraprocedural instruction-precedence table (`inst_reaches`) for
/// `__abcd_ohos_harness__` and top-level non-recursive user root functions (`#99`).
pub(super) struct FuncInstCfg {
    inst_to_idx: DetHashMap<InstId, u32>,
    inst_block_pos: Box<[(u32, u32)]>,
    block_reaches_nonempty: Box<[FuncBitSet]>,
}

/// Precomputed `O(1)` multi-source instruction reachability state over a [`FuncInstCfg`].
pub(super) struct MultiSourceCfgReach {
    min_pos_in_block: Box<[u32]>,
    block_reached: FuncBitSet,
    has_unindexed: bool,
}

impl FuncInstCfg {
    pub(super) fn build(module: &Module, fid: FuncId, calls_only: bool) -> Self {
        let Some(fd) = module.func(fid) else {
            return Self {
                inst_to_idx: DetHashMap::default(),
                inst_block_pos: Box::new([]),
                block_reaches_nonempty: Box::new([]),
            };
        };
        let nb = fd.blocks.len();
        let mut block_to_dense: DetHashMap<BlockId, u32> =
            DetHashMap::with_capacity_and_hasher(nb, Default::default());
        for (bi, &bid) in fd.blocks.iter().enumerate() {
            block_to_dense.insert(bid, bi as u32);
        }

        let mut adj: Vec<Vec<u32>> = vec![Vec::new(); nb];
        for (bi, &bid) in fd.blocks.iter().enumerate() {
            for sb in block_succs(module, bid) {
                if let Some(&sbi) = block_to_dense.get(&sb)
                    && !adj[bi].contains(&sbi)
                {
                    adj[bi].push(sbi);
                }
            }
        }
        for tr in &fd.try_regions {
            for &pb in &tr.protected {
                let Some(&pbi) = block_to_dense.get(&pb) else {
                    continue;
                };
                for ch in &tr.catches {
                    if let Some(&hbi) = block_to_dense.get(&ch.handler)
                        && !adj[pbi as usize].contains(&hbi)
                    {
                        adj[pbi as usize].push(hbi);
                    }
                }
            }
        }

        let mut block_reaches: Vec<FuncBitSet> = Vec::with_capacity(nb);
        let mut q: VecDeque<u32> = VecDeque::new();
        for start in 0..nb {
            let mut vis = FuncBitSet::new(nb);
            for &nx in &adj[start] {
                if vis.set(nx as usize) {
                    q.push_back(nx);
                }
            }
            while let Some(u) = q.pop_front() {
                for &nx in &adj[u as usize] {
                    if vis.set(nx as usize) {
                        q.push_back(nx);
                    }
                }
            }
            block_reaches.push(vis);
        }

        let mut inst_to_idx: DetHashMap<InstId, u32> = DetHashMap::default();
        let mut inst_block_pos: Vec<(u32, u32)> = Vec::new();
        for (bi, &bid) in fd.blocks.iter().enumerate() {
            let Some(bb) = module.block(bid) else {
                continue;
            };
            for (pos, &iid) in bb.insts.iter().enumerate() {
                if !calls_only || matches!(module.inst(iid).map(|i| &i.op), Some(Op::Call { .. })) {
                    let idx = inst_block_pos.len() as u32;
                    inst_to_idx.insert(iid, idx);
                    inst_block_pos.push((bi as u32, pos as u32));
                }
            }
        }

        Self {
            inst_to_idx,
            inst_block_pos: inst_block_pos.into_boxed_slice(),
            block_reaches_nonempty: block_reaches.into_boxed_slice(),
        }
    }

    #[inline]
    pub(super) fn inst_idx(&self, iid: InstId) -> Option<u32> {
        self.inst_to_idx.get(&iid).copied()
    }

    #[inline]
    pub(super) fn inst_reaches_idx(&self, idx1: u32, idx2: u32) -> bool {
        let (Some(&(b1, p1)), Some(&(b2, p2))) = (
            self.inst_block_pos.get(idx1 as usize),
            self.inst_block_pos.get(idx2 as usize),
        ) else {
            return true;
        };
        (b1 == b2 && p2 > p1) || self.block_reaches_nonempty[b1 as usize].get(b2 as usize)
    }

    #[inline]
    pub(super) fn inst_reaches(&self, i1: InstId, i2: InstId) -> bool {
        let (Some(&idx1), Some(&idx2)) = (self.inst_to_idx.get(&i1), self.inst_to_idx.get(&i2))
        else {
            return true;
        };
        self.inst_reaches_idx(idx1, idx2)
    }

    pub(super) fn build_multi_reach(&self, src_indices: &[u32]) -> MultiSourceCfgReach {
        let nb = self.block_reaches_nonempty.len();
        let mut min_pos_in_block = vec![u32::MAX; nb];
        let mut block_reached = FuncBitSet::new(nb);
        let mut has_unindexed = false;
        for &idx1 in src_indices {
            if let Some(&(b1, p1)) = self.inst_block_pos.get(idx1 as usize) {
                let bi = b1 as usize;
                if min_pos_in_block[bi] == u32::MAX {
                    block_reached.or_with(&self.block_reaches_nonempty[bi]);
                }
                if p1 < min_pos_in_block[bi] {
                    min_pos_in_block[bi] = p1;
                }
            } else {
                has_unindexed = true;
            }
        }
        MultiSourceCfgReach {
            min_pos_in_block: min_pos_in_block.into_boxed_slice(),
            block_reached,
            has_unindexed,
        }
    }
}

impl MultiSourceCfgReach {
    #[inline]
    pub(super) fn reaches_idx(&self, idx2: u32, cfg: &FuncInstCfg) -> bool {
        if self.has_unindexed {
            return true;
        }
        let Some(&(b2, p2)) = cfg.inst_block_pos.get(idx2 as usize) else {
            return true;
        };
        p2 > self.min_pos_in_block[b2 as usize] || self.block_reached.get(b2 as usize)
    }
}

/// Pre-resolved observer instruction entry carrying its owning function and
/// root-reachability profile ID (`pid != u32::MAX`, `func != harness.fid`).
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct CandInst {
    pub(super) pid: u32,
    pub(super) func: FuncId,
    pub(super) iid: InstId,
}

/// Profile-grouped CSR posting list for multi-page / wildcard observer buckets,
/// enabling `O(|reachable_pids| log |bucket_pids|)` profile intersection without
/// scanning unreachable functions' instructions (`#99`, `N20`).
pub(super) struct PidGroupedPostings {
    pub(super) pids: Box<[u32]>,
    pub(super) offsets: Box<[u32]>,
    pub(super) items: Box<[(FuncId, InstId)]>,
}

impl PidGroupedPostings {
    pub(super) fn from_vec(mut raw: Vec<CandInst>) -> Self {
        if raw.is_empty() {
            return Self {
                pids: Box::new([]),
                offsets: Box::from([0]),
                items: Box::new([]),
            };
        }
        raw.sort_unstable();
        raw.dedup();
        let mut pids: Vec<u32> = Vec::new();
        let mut offsets: Vec<u32> = Vec::new();
        let mut items: Vec<(FuncId, InstId)> = Vec::with_capacity(raw.len());
        for cand in raw {
            if pids.last().copied() != Some(cand.pid) {
                offsets.push(items.len() as u32);
                pids.push(cand.pid);
            }
            items.push((cand.func, cand.iid));
        }
        offsets.push(items.len() as u32);
        Self {
            pids: pids.into_boxed_slice(),
            offsets: offsets.into_boxed_slice(),
            items: items.into_boxed_slice(),
        }
    }

    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    #[inline]
    pub(super) fn for_each_matching_pid(
        &self,
        reachable_sorted: &[u32],
        mut f: impl FnMut(&[(FuncId, InstId)]),
    ) {
        let a = reachable_sorted;
        let b = &self.pids;
        if a.is_empty() || b.is_empty() {
            return;
        }
        if a.len().saturating_mul(4) < b.len() {
            let mut ib = 0usize;
            for &target in a {
                ib = gallop_lower_bound(b, ib, target);
                if ib >= b.len() {
                    break;
                }
                if b[ib] == target {
                    let start = self.offsets[ib] as usize;
                    let end = self.offsets[ib + 1] as usize;
                    f(&self.items[start..end]);
                    ib += 1;
                }
            }
        } else if b.len().saturating_mul(4) < a.len() {
            let mut ia = 0usize;
            for (ib, &target) in b.iter().enumerate() {
                ia = gallop_lower_bound(a, ia, target);
                if ia >= a.len() {
                    break;
                }
                if a[ia] == target {
                    let start = self.offsets[ib] as usize;
                    let end = self.offsets[ib + 1] as usize;
                    f(&self.items[start..end]);
                    ia += 1;
                }
            }
        } else {
            let (mut ia, mut ib) = (0usize, 0usize);
            while ia < a.len() && ib < b.len() {
                match a[ia].cmp(&b[ib]) {
                    std::cmp::Ordering::Less => ia += 1,
                    std::cmp::Ordering::Equal => {
                        let start = self.offsets[ib] as usize;
                        let end = self.offsets[ib + 1] as usize;
                        f(&self.items[start..end]);
                        ia += 1;
                        ib += 1;
                    }
                    std::cmp::Ordering::Greater => ib += 1,
                }
            }
        }
    }
}

#[inline]
fn gallop_lower_bound(slice: &[u32], lo: usize, target: u32) -> usize {
    let len = slice.len();
    if lo >= len || slice[lo] >= target {
        return lo;
    }
    let mut step = 1usize;
    let mut prev = lo;
    let mut hi = lo + 1;
    while hi < len && slice[hi] < target {
        prev = hi;
        step <<= 1;
        hi = prev.saturating_add(step).min(len);
    }
    prev + 1 + slice[prev + 1..hi].partition_point(|&x| x < target)
}

/// One-time lazy index of `(concrete_singleton_site, prop_sym)` pairs that have
/// at least one potential `D5` overwrite in `active_funcs` (`#99`).
pub(super) struct StrongKillIndex {
    killable: DetHashSet<(InstId, Sym)>,
}

pub(super) type UserCallRootMap = DetHashMap<FuncId, Box<[(u32, InstId, u32)]>>;
pub(super) type EnterRootsSlice = std::rc::Rc<[(u32, u32)]>;
pub(super) type EnterRootsMemo<K> = std::cell::RefCell<DetHashMap<K, EnterRootsSlice>>;
pub(super) type PidReach3cMemo =
    std::cell::RefCell<DetHashMap<u32, Option<std::rc::Rc<MultiSourceCfgReach>>>>;
type DescFilter<'a> = Option<(FuncId, &'a FuncBitSet)>;

/// Incremental per-`FactId` channel profile delivery state (`#99`, `N20`).
pub(super) struct FactChannelDelivery {
    pub(super) delivered_pids: FuncBitSet,
    pub(super) observer_pids: FuncBitSet,
    pub(super) obs_pid_funcs: DetHashMap<u32, (u32, Box<[FuncId]>)>,
}

/// One-time lazy inverted observer index and root-reachability table for
/// monotone global channel facts (`#99`, `N20`).
pub(super) struct ChannelObserverIndex {
    #[cfg(debug_assertions)]
    pub(super) active_funcs_count: usize,
    #[cfg(debug_assertions)]
    pub(super) reachable_blocks: FuncBitSet,
    pub(super) roots: Box<[EntryRoot]>,
    pub(super) num_profiles: usize,
    pub(super) profile_of_func: Box<[u32]>,
    pub(super) profile_roots: Box<[Box<[u32]>]>,
    pub(super) pids_of_root_bits: Box<[FuncBitSet]>,
    pub(super) harness_roots: Box<[(u32, InstId, u32, FuncId)]>,
    pub(super) pid_harness_h_indices: Box<[Box<[u32]>]>,
    pub(super) user_call_roots_of_func: UserCallRootMap,
    pub(super) pid_user_call_roots: DetHashMap<u32, Box<[u32]>>,
    pub(super) is_user_root_func: FuncBitSet,
    pub(super) is_user_root_pid: FuncBitSet,
    pub(super) max_func_pos: Box<[u32]>,
    pub(super) min_seeded_pos: std::cell::RefCell<Box<[u32]>>,
    pub(super) user_call_root_by_inst: DetHashMap<InstId, u32>,
    pub(super) tainted_user_roots: std::cell::RefCell<FuncBitSet>,
    pub(super) harness_cfg: Option<FuncInstCfg>,
    pub(super) user_root_cfgs: DetHashMap<FuncId, FuncInstCfg>,
    pub(super) g_user_adj: Box<[Box<[FuncId]>]>,
    pub(super) downward_memo: std::cell::RefCell<DetHashMap<FuncId, FuncBitSet>>,
    pub(super) downward_pids_bits_memo:
        std::cell::RefCell<DetHashMap<FuncId, std::rc::Rc<FuncBitSet>>>,
    pub(super) fact_delivery: std::cell::RefCell<DetHashMap<u32, FactChannelDelivery>>,
    pub(super) enter_roots_by_site: EnterRootsMemo<InstId>,
    pub(super) enter_roots_by_env_site: EnterRootsMemo<(InstId, Option<u16>)>,
    pub(super) enter_roots_by_global: EnterRootsMemo<Sym>,
    pub(super) enter_roots_by_modvar: EnterRootsMemo<(ClassId, u32)>,
    pub(super) pid_reach3c_memo: PidReach3cMemo,
    pub(super) global_by_sym: DetHashMap<Sym, Box<[CandInst]>>,
    pub(super) dyn_global_insts: PidGroupedPostings,
    pub(super) arkui_provide_insts: PidGroupedPostings,
    pub(super) arkui_app_storage_insts: PidGroupedPostings,
    pub(super) arkui_local_storage_insts: PidGroupedPostings,
    pub(super) modvar_by_slot: DetHashMap<(ClassId, u32), Box<[CandInst]>>,
    pub(super) lexvar_by_slot: DetHashMap<u16, Box<[CandInst]>>,
    pub(super) heap_by_site: DetHashMap<InstId, Box<[CandInst]>>,
    pub(super) unknown_empty_by_prop: DetHashMap<Sym, Box<[CandInst]>>,
    pub(super) unknown_empty_dyn_wildcards: PidGroupedPostings,
    pub(super) unknown_empty_unfiltered: PidGroupedPostings,
    pub(super) unknown_empty_any_index_readers: PidGroupedPostings,
    pub(super) all_unknown_empty_readers: PidGroupedPostings,
    pub(super) unknown_escaped_by_prop: DetHashMap<Sym, Box<[CandInst]>>,
    pub(super) unknown_escaped_dyn_wildcards: PidGroupedPostings,
    pub(super) unknown_escaped_unfiltered: PidGroupedPostings,
    pub(super) unknown_escaped_any_index_readers: PidGroupedPostings,
    pub(super) all_unknown_escaped_readers: PidGroupedPostings,
    pub(super) unknown_lex_env_by_class_slot: DetHashMap<(Option<ClassId>, u16), Box<[CandInst]>>,
    pub(super) unknown_lex_env_by_class_any: DetHashMap<Option<ClassId>, Box<[CandInst]>>,
}

#[inline]
fn sorted_slices_intersect(a: &[u32], b: &[u32]) -> bool {
    let (mut ia, mut ib) = (0usize, 0usize);
    while ia < a.len() && ib < b.len() {
        match a[ia].cmp(&b[ib]) {
            std::cmp::Ordering::Less => ia += 1,
            std::cmp::Ordering::Equal => return true,
            std::cmp::Ordering::Greater => ib += 1,
        }
    }
    false
}

impl<'m> TaintProblem<'m> {
    fn ensure_strong_kill_index(&self) {
        if self.strong_kill_index.borrow().is_some() {
            return;
        }
        let mut killable: DetHashSet<(InstId, Sym)> = DetHashSet::default();
        let mut seen_once: DetHashMap<(InstId, Sym), InstId> = DetHashMap::default();
        let mut indirect_sites: DetHashSet<InstId> = DetHashSet::default();

        for (fi, fd) in self.module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == self.harness.fid || fd.blocks.is_empty() || !self.active_funcs.get(fi) {
                continue;
            }
            for &b in &fd.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    let Some(inst) = self.module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::CopyDataProps { dst, .. } | Op::ArraySpread { dst, .. } => {
                            let known = self.oracle.borrow().known_sites_at(*dst, iid);
                            for s in known.iter() {
                                indirect_sites.insert(s);
                            }
                            continue;
                        }
                        Op::CreateObjectWithExcludedKeys { .. } => {
                            if inst.result.is_some() {
                                indirect_sites.insert(iid);
                            }
                            continue;
                        }
                        Op::Call { args, .. } => {
                            if let SiteClass::Summary { name, .. } = self.compute_class(iid, true).0
                                && let Some(sum) = self.registry.peek(&name, args.len())
                            {
                                let mut mark_val = |v: ValueId| {
                                    let known = self.oracle.borrow().known_sites_at(v, iid);
                                    for s in known.iter() {
                                        indirect_sites.insert(s);
                                    }
                                };
                                for fl in &sum.flows {
                                    match &fl.to {
                                        Endpoint::Field(_) | Endpoint::Base => {
                                            if let Some(base) = call_base_value(self.module, inst) {
                                                mark_val(base);
                                            }
                                        }
                                        Endpoint::Param(idx) => {
                                            if let Some(&av) = args.get(*idx as usize) {
                                                mark_val(av);
                                            }
                                        }
                                        Endpoint::AnyParamFrom(start) => {
                                            if let Some(slice) = args.get(*start as usize..) {
                                                for &av in slice {
                                                    mark_val(av);
                                                }
                                            }
                                        }
                                        Endpoint::Return | Endpoint::ReturnField(_) => {
                                            if let Some(res) = inst.result {
                                                mark_val(res);
                                            }
                                        }
                                    }
                                }
                            }
                            continue;
                        }
                        _ => {}
                    }
                    let (obj, prop_opt) = match &inst.op {
                        Op::StoreProp { object, name, .. }
                        | Op::StoreOwnPropName { object, name, .. } => (*object, Some(*name)),
                        Op::StorePropDyn { object, key, .. }
                        | Op::StoreOwnPropDyn { object, key, .. } => (
                            *object,
                            match self.classify_dyn_prop_key_precise(*key) {
                                FieldKey::Named(k) => Some(k),
                                FieldKey::AnyIndex | FieldKey::AnyDynamic => None,
                            },
                        ),
                        Op::StorePrivate { obj, .. } | Op::DefinePrivate { obj, .. } => (
                            *obj,
                            match self.private_fields.syms_at(iid) {
                                [only_sym] => Some(*only_sym),
                                _ => None,
                            },
                        ),
                        Op::StoreSuper {
                            key: SuperKey::Name(s),
                            this_value,
                            ..
                        } => (*this_value, Some(*s)),
                        _ => continue,
                    };
                    let Some(prop) = prop_opt else {
                        continue;
                    };
                    let obj_info = self.oracle.borrow().site_info_at(obj, iid);
                    if let Some(s) = self.site_is_concrete_singleton(&obj_info)
                        && (!self.is_singleton_site(iid)
                            || seen_once.insert((s, prop), iid).is_some())
                    {
                        killable.insert((s, prop));
                    }
                }
            }
        }
        if !indirect_sites.is_empty() {
            for &(s, prop) in seen_once.keys() {
                if indirect_sites.contains(&s) {
                    killable.insert((s, prop));
                }
            }
        }
        *self.strong_kill_index.borrow_mut() = Some(StrongKillIndex { killable });
    }

    #[inline]
    pub(super) fn has_potential_strong_kill(&self, site: InstId, prop: Sym) -> bool {
        self.ensure_strong_kill_index();
        self.strong_kill_index
            .borrow()
            .as_ref()
            .is_some_and(|idx| idx.killable.contains(&(site, prop)))
    }

    pub(super) fn is_global_channel_fact_impl(&self, _fact_id: FactId, fact: &Fact) -> bool {
        if self.in_path_replay
            || self.disable_sparse_for_test
            || !self.config.follow_returns_past_seeds
        {
            return false;
        }
        let Fact::Taint(tf) = fact else {
            return false;
        };
        match tf.base {
            TaintBase::Local(_) => false,
            TaintBase::Heap(HeapKey::Site { site, weak: false }) => {
                if let Some(&FieldKey::Named(prop)) = tf.fields.elements().first()
                    && self.has_potential_strong_kill(site, prop)
                {
                    return false;
                }
                true
            }
            TaintBase::Global(_)
            | TaintBase::ModuleVar(..)
            | TaintBase::LexVar(..)
            | TaintBase::Heap(HeapKey::Unknown)
            | TaintBase::Heap(HeapKey::Site { weak: true, .. }) => true,
        }
    }

    fn ensure_channel_observer_index(&self, module: &Module) {
        if self.channel_observer_index.borrow().is_some() {
            return;
        }
        let built = self.build_channel_observer_index(module);
        *self.channel_observer_index.borrow_mut() = Some(Box::new(built));
    }

    pub(super) fn classify_global_publication_impl(
        &self,
        module: &Module,
        publisher: InstId,
        _fact_id: FactId,
        fact: &Fact,
    ) -> Option<u32> {
        let Fact::Taint(tf) = fact else {
            return None;
        };
        let pub_func = self.links.inst_func(module, publisher)?;
        self.ensure_channel_observer_index(module);
        let idx_borrow = self.channel_observer_index.borrow();
        let idx = idx_borrow.as_ref()?;
        if Some(pub_func) == self.harness.fid && publisher.raw() <= PUB_INST_MASK {
            return Some(HARNESS_PUB_TAG | publisher.raw());
        }
        let pid = *idx.profile_of_func.get(pub_func.index())?;
        if pid == u32::MAX {
            return None;
        }
        if idx.is_user_root_func.get(pub_func.index()) && publisher.raw() <= PUB_INST_MASK {
            return Some(USER_ROOT_PUB_TAG | publisher.raw());
        }
        if let TaintBase::LexVar(LEX_ENV_WILDCARD_ID, _) = tf.base
            && self.links.has_multi_record_esm()
            && let Some(cid) = self.links.func_class(pub_func)
            && pid < (1 << 15)
            && cid.raw() < (1 << 14)
        {
            return Some(LEX_CLASS_PUB_TAG | (pid << 14) | cid.raw());
        }
        let is_esm_wildcard = matches!(tf.base, TaintBase::LexVar(LEX_ENV_WILDCARD_ID, _))
            && self.links.has_multi_record_esm();
        if !is_esm_wildcard
            && pid < (1 << 20)
            && let Some(uc_roots) = idx.pid_user_call_roots.get(&pid)
        {
            let tainted = idx.tainted_user_roots.borrow();
            let active_cnt = uc_roots
                .iter()
                .filter(|&&ri| tainted.get(ri as usize))
                .count()
                .min(255) as u32;
            return Some(DYNAMIC_USER_CALL_PUB_TAG | (pid << 8) | active_cnt);
        }
        Some(pid)
    }

    #[inline]
    fn can_factor_site_unknown_escaped(
        &self,
        site: InstId,
        fact_id: FactId,
        tf: &TaintFact,
    ) -> bool {
        !self.in_path_replay
            && !self.disable_sparse_for_test
            && self.config.follow_returns_past_seeds
            && site != ESCAPED_SITE_WILDCARD_ID
            && !self.is_env_alloc_site(site)
            && self.site_may_reach_unknown(site)
            && self.links.inst_func(self.module, site).is_none_or(|owner| {
                Some(owner) == self.harness.fid
                    || (self.classify_local_site_escape(site) == LocalSiteEscape::Escapes
                        && !self.state_leave_owner_blocks(owner, fact_id, tf))
            })
    }

    fn passes_site_owner_confinement(
        &self,
        idx: &ChannelObserverIndex,
        read_func: FuncId,
        fact_id: FactId,
        tf: &TaintFact,
    ) -> bool {
        if let TaintBase::Heap(HeapKey::Site { site: s, .. }) = tf.base {
            if s == ESCAPED_SITE_WILDCARD_ID {
                return true;
            }
            if let Some(owner) = self.links.inst_func(self.module, s)
                && Some(owner) != self.harness.fid
            {
                if read_func == owner {
                    return true;
                }
                if self.classify_local_site_escape(s) != LocalSiteEscape::Escapes {
                    return false;
                }
                if self.state_leave_owner_blocks(owner, fact_id, tf) {
                    if !idx.func_in_downward_cone(owner, read_func, self.module.functions.len()) {
                        return false;
                    }
                    if self.is_env_alloc_site(s)
                        && !self.is_func_main_0_site(s)
                        && let Some(scope) = self.owner_local_env_call_scope(owner)
                        && !scope.get(read_func.index())
                    {
                        return false;
                    }
                }
            }
        }
        true
    }

    fn can_reach_observer(
        &self,
        idx: &ChannelObserverIndex,
        scope_key: u32,
        obs_iid: InstId,
        read_func: FuncId,
        fact_id: FactId,
        tf: &TaintFact,
    ) -> bool {
        let Some(&read_pid) = idx.profile_of_func.get(read_func.index()) else {
            return false;
        };
        if read_pid == u32::MAX {
            return false;
        }
        if !self.passes_site_owner_confinement(idx, read_func, fact_id, tf) {
            return false;
        }
        let read_roots = &idx.profile_roots[read_pid as usize];

        if (scope_key & 0xF000_0000) == HARNESS_ROOT_ENTER_TAG {
            let enter_root_idx = scope_key & HARNESS_ROOT_MASK;
            return !idx.is_user_root_func.get(read_func.index())
                && read_roots.binary_search(&enter_root_idx).is_ok();
        }
        if (scope_key & 0xF000_0000) == ACTIVE_USER_CALL_ROOT_TAG {
            let uc_root_idx = scope_key & HARNESS_ROOT_MASK;
            let Some(&EntryRoot::UserCall {
                root_func: rf1,
                r_idx: ri1,
                ..
            }) = idx.roots.get(uc_root_idx as usize)
            else {
                return false;
            };
            if let Some(rcfg) = idx.user_root_cfgs.get(&read_func) {
                let obs_idx = rcfg.inst_idx(obs_iid);
                return rf1 == read_func && obs_idx.is_none_or(|i2| rcfg.inst_reaches_idx(ri1, i2));
            }
            if read_roots.binary_search(&uc_root_idx).is_ok() {
                return true;
            }
            return idx.user_root_cfgs.get(&rf1).is_some_and(|rcfg| {
                read_roots.iter().any(|&r2| {
                    matches!(
                        idx.roots[r2 as usize],
                        EntryRoot::UserCall {
                            root_func: rf2,
                            r_idx: ri2,
                            ..
                        } if rf2 == rf1 && rcfg.inst_reaches_idx(ri1, ri2)
                    )
                })
            });
        }

        // Case 1: Publisher inside `__abcd_ohos_harness__`:
        if (scope_key & HARNESS_PUB_TAG) != 0 {
            let hc_pub = InstId::new(scope_key & PUB_INST_MASK);
            let Some(hcfg) = idx.harness_cfg.as_ref() else {
                return false;
            };
            let hc_pub_idx = hcfg.inst_idx(hc_pub);
            return read_roots.iter().any(|&r2| match idx.roots[r2 as usize] {
                EntryRoot::Harness {
                    h_call,
                    h_idx,
                    callee,
                } => {
                    (hc_pub == h_call
                        || hc_pub_idx.is_none_or(|i1| hcfg.inst_reaches_idx(i1, h_idx)))
                        && self.allow_state_across_harness(h_call, callee, tf, true)
                }
                EntryRoot::UserCall { .. } | EntryRoot::UserSelf { .. } | EntryRoot::Direct => {
                    false
                }
            });
        }

        // Case 2: Publisher directly inside a decomposed top-level `UserRoot` (`func_main_0`):
        if (scope_key & USER_ROOT_PUB_TAG) != 0 {
            let pub_iid = InstId::new(scope_key & PUB_INST_MASK);
            let Some(pub_func) = self.links.inst_func(self.module, pub_iid) else {
                return false;
            };
            if let TaintBase::LexVar(LEX_ENV_WILDCARD_ID, _) = tf.base
                && self.links.has_multi_record_esm()
                && let (Some(pcid), Some(rcid)) = (
                    self.links.func_class(pub_func),
                    self.links.func_class(read_func),
                )
                && pcid != rcid
            {
                return false;
            }
            let Some(rcfg) = idx.user_root_cfgs.get(&pub_func) else {
                return false;
            };
            if read_func == pub_func {
                return rcfg.inst_reaches(pub_iid, obs_iid);
            }
            let pub_idx = rcfg.inst_idx(pub_iid);
            return read_roots.iter().any(|&r2| match idx.roots[r2 as usize] {
                EntryRoot::UserCall {
                    root_func,
                    r_call,
                    r_idx,
                } => {
                    root_func == pub_func
                        && (pub_iid == r_call
                            || pub_idx.is_none_or(|i1| rcfg.inst_reaches_idx(i1, r_idx)))
                }
                EntryRoot::Harness { .. } | EntryRoot::UserSelf { .. } | EntryRoot::Direct => false,
            });
        }

        // Case 3: Profile-classified non-root publisher:
        let (pub_pid, req_cid) = if (scope_key & DYNAMIC_USER_CALL_PUB_TAG) != 0 {
            ((scope_key & !DYNAMIC_USER_CALL_PUB_TAG) >> 8, None)
        } else if (scope_key & LEX_CLASS_PUB_TAG) != 0 {
            let pid = (scope_key & !LEX_CLASS_PUB_TAG) >> 14;
            let cid = ClassId::new(scope_key & 0x3fff);
            (pid, Some(cid))
        } else {
            (scope_key, None)
        };
        if let Some(cid) = req_cid
            && let Some(rcid) = self.links.func_class(read_func)
            && rcid != cid
        {
            return false;
        }
        let Some(pub_roots) = idx.profile_roots.get(pub_pid as usize) else {
            return false;
        };

        // Reader directly inside a decomposed `UserRoot` (`r_call` must reach `obs_iid`):
        if let Some(rcfg) = idx.user_root_cfgs.get(&read_func) {
            let obs_idx = rcfg.inst_idx(obs_iid);
            return pub_roots.iter().any(|&r1| match idx.roots[r1 as usize] {
                EntryRoot::UserCall {
                    root_func, r_idx, ..
                } => {
                    root_func == read_func
                        && idx.is_root_active(r1)
                        && obs_idx.is_none_or(|i2| rcfg.inst_reaches_idx(r_idx, i2))
                }
                EntryRoot::Harness { .. } | EntryRoot::UserSelf { .. } | EntryRoot::Direct => false,
            });
        }

        // Subcase 3a: shared active `EntryRoot` subtree.
        if !idx.user_root_cfgs.is_empty() {
            if pub_roots
                .iter()
                .any(|&r1| idx.is_root_active(r1) && read_roots.binary_search(&r1).is_ok())
            {
                return true;
            }
        } else if sorted_slices_intersect(pub_roots, read_roots) {
            return true;
        }

        // Subcase 3b: sibling calls `rc1 -> rc2` inside the same decomposed `UserRoot`.
        for &r1 in pub_roots.iter() {
            if let EntryRoot::UserCall {
                root_func: rf1,
                r_idx: ri1,
                ..
            } = idx.roots[r1 as usize]
                && idx.is_root_active(r1)
                && let Some(rcfg) = idx.user_root_cfgs.get(&rf1)
                && read_roots.iter().any(|&r2| {
                    matches!(
                        idx.roots[r2 as usize],
                        EntryRoot::UserCall {
                            root_func: rf2,
                            r_idx: ri2,
                            ..
                        } if rf2 == rf1 && rcfg.inst_reaches_idx(ri1, ri2)
                    )
                })
            {
                return true;
            }
        }

        // Subcase 3c: cross-harness `ohos_lifecycle` path when `self.harness.fid.is_some()`.
        let Some(hcfg) = idx.harness_cfg.as_ref() else {
            return false;
        };
        if !self.can_state_exit_to_harness(tf) {
            return false;
        }
        let Some(reach3c) = self.idx_pid_reach3c(idx, hcfg, pub_pid) else {
            return false;
        };
        read_roots.iter().any(|&r2| match idx.roots[r2 as usize] {
            EntryRoot::Harness {
                h_call: hc2,
                h_idx: hi2,
                callee: cal2,
            } => {
                reach3c.reaches_idx(hi2, hcfg)
                    && self.allow_state_across_harness(hc2, cal2, tf, true)
            }
            EntryRoot::UserCall { .. } | EntryRoot::UserSelf { .. } | EntryRoot::Direct => false,
        })
    }

    fn idx_allowed_enter_harness_roots(
        &self,
        idx: &ChannelObserverIndex,
        tf: &TaintFact,
    ) -> EnterRootsSlice {
        let compute = || -> EnterRootsSlice {
            let mut out: Vec<(u32, u32)> = Vec::new();
            for &(r_idx, h_call, h_idx, callee) in idx.harness_roots.iter() {
                if self.allow_state_across_harness(h_call, callee, tf, true) {
                    out.push((r_idx, h_idx));
                }
            }
            std::rc::Rc::from(out)
        };
        match &tf.base {
            TaintBase::Heap(HeapKey::Site { site, .. }) => {
                if self.is_env_alloc_site(*site) {
                    let key = (*site, extract_lex_slot(tf));
                    if let Some(rc) = idx.enter_roots_by_env_site.borrow().get(&key) {
                        return std::rc::Rc::clone(rc);
                    }
                    let rc = compute();
                    idx.enter_roots_by_env_site
                        .borrow_mut()
                        .insert(key, std::rc::Rc::clone(&rc));
                    rc
                } else {
                    if let Some(rc) = idx.enter_roots_by_site.borrow().get(site) {
                        return std::rc::Rc::clone(rc);
                    }
                    let rc = compute();
                    idx.enter_roots_by_site
                        .borrow_mut()
                        .insert(*site, std::rc::Rc::clone(&rc));
                    rc
                }
            }
            TaintBase::Global(sym) => {
                if let Some(rc) = idx.enter_roots_by_global.borrow().get(sym) {
                    return std::rc::Rc::clone(rc);
                }
                let rc = compute();
                idx.enter_roots_by_global
                    .borrow_mut()
                    .insert(*sym, std::rc::Rc::clone(&rc));
                rc
            }
            TaintBase::ModuleVar(cid, slot) => {
                let key = (*cid, *slot);
                if let Some(rc) = idx.enter_roots_by_modvar.borrow().get(&key) {
                    return std::rc::Rc::clone(rc);
                }
                let rc = compute();
                idx.enter_roots_by_modvar
                    .borrow_mut()
                    .insert(key, std::rc::Rc::clone(&rc));
                rc
            }
            TaintBase::LexVar(_, _) | TaintBase::Heap(HeapKey::Unknown) => std::rc::Rc::from([]),
            TaintBase::Local(_) => compute(),
        }
    }

    fn idx_pid_reach3c(
        &self,
        idx: &ChannelObserverIndex,
        hcfg: &FuncInstCfg,
        pid: u32,
    ) -> Option<std::rc::Rc<MultiSourceCfgReach>> {
        if let Some(cached) = idx.pid_reach3c_memo.borrow().get(&pid) {
            return cached.clone();
        }
        let built = idx
            .pid_harness_h_indices
            .get(pid as usize)
            .filter(|s| !s.is_empty())
            .map(|s| std::rc::Rc::new(hcfg.build_multi_reach(s)));
        idx.pid_reach3c_memo.borrow_mut().insert(pid, built.clone());
        built
    }

    pub(super) fn collect_global_fact_readers_impl(
        &self,
        module: &Module,
        _publisher: InstId,
        scope_key: u32,
        fact_id: FactId,
        fact: &Fact,
        out: &mut Vec<InstId>,
    ) {
        let Fact::Taint(tf) = fact else {
            return;
        };
        if matches!(tf.base, TaintBase::Heap(HeapKey::Unknown))
            && self.suppress_empty_heap_wildcard()
        {
            return;
        }
        self.ensure_channel_observer_index(module);
        let idx_borrow = self.channel_observer_index.borrow();
        let Some(idx) = idx_borrow.as_ref() else {
            return;
        };

        let is_harness_root_enter = (scope_key & 0xF000_0000) == HARNESS_ROOT_ENTER_TAG;
        let is_uc_root_enter = (scope_key & 0xF000_0000) == ACTIVE_USER_CALL_ROOT_TAG;
        let enter_root_idx = scope_key & HARNESS_ROOT_MASK;
        let uc_root_idx = scope_key & HARNESS_ROOT_MASK;
        let is_harness_pub =
            !is_harness_root_enter && !is_uc_root_enter && (scope_key & HARNESS_PUB_TAG) != 0;
        let is_user_root_pub =
            !is_harness_root_enter && !is_uc_root_enter && (scope_key & USER_ROOT_PUB_TAG) != 0;
        let user_root_pub_iid = InstId::new(scope_key & PUB_INST_MASK);
        let user_root_pub_func = is_user_root_pub
            .then(|| self.links.inst_func(module, user_root_pub_iid))
            .flatten();
        let root_pos = |r: EntryRoot| -> u32 {
            match r {
                EntryRoot::Harness { h_call, .. } => self
                    .harness
                    .entry_call_pos
                    .get(&h_call)
                    .map_or(POST_ENTRY_POS, |&p| p as u32),
                EntryRoot::UserCall { .. } | EntryRoot::UserSelf { .. } | EntryRoot::Direct => {
                    POST_ENTRY_POS
                }
            }
        };
        let decode_non_root_pid = |sk: u32| -> u32 {
            if (sk & DYNAMIC_USER_CALL_PUB_TAG) != 0 {
                (sk & !DYNAMIC_USER_CALL_PUB_TAG) >> 8
            } else if (sk & LEX_CLASS_PUB_TAG) != 0 {
                (sk & !LEX_CLASS_PUB_TAG) >> 14
            } else {
                sk
            }
        };
        let non_root_pub_pid = decode_non_root_pid(scope_key);
        let req_cid: Option<ClassId> =
            if is_harness_root_enter || is_uc_root_enter || is_harness_pub {
                None
            } else if is_user_root_pub {
                if matches!(tf.base, TaintBase::LexVar(LEX_ENV_WILDCARD_ID, _))
                    && self.links.has_multi_record_esm()
                {
                    user_root_pub_func.and_then(|pf| self.links.func_class(pf))
                } else {
                    None
                }
            } else if (scope_key & LEX_CLASS_PUB_TAG) != 0 {
                Some(ClassId::new(scope_key & 0x3fff))
            } else {
                None
            };
        let pub_min_pos = if !self.harness.has_entry_order {
            0
        } else if is_harness_root_enter {
            idx.roots
                .get(enter_root_idx as usize)
                .copied()
                .map_or(POST_ENTRY_POS, root_pos)
        } else if is_uc_root_enter {
            POST_ENTRY_POS
        } else if is_harness_pub {
            self.harness
                .entry_call_pos
                .get(&user_root_pub_iid)
                .map_or(POST_ENTRY_POS, |&p| p as u32)
        } else if is_user_root_pub {
            user_root_pub_func
                .and_then(|pf| idx.profile_of_func.get(pf.index()).copied())
                .and_then(|pid| idx.profile_roots.get(pid as usize))
                .and_then(|rs| rs.iter().map(|&ri| root_pos(idx.roots[ri as usize])).min())
                .unwrap_or(0)
        } else {
            idx.profile_roots
                .get(non_root_pub_pid as usize)
                .and_then(|rs| rs.iter().map(|&ri| root_pos(idx.roots[ri as usize])).min())
                .unwrap_or(POST_ENTRY_POS)
        };
        let has_user_roots = !idx.user_root_cfgs.is_empty();
        let mut pub_user_triggers: Vec<(FuncId, InstId)> = Vec::new();
        if has_user_roots && !is_harness_root_enter {
            if is_uc_root_enter {
                if let Some(&EntryRoot::UserCall {
                    root_func, r_call, ..
                }) = idx.roots.get(uc_root_idx as usize)
                {
                    pub_user_triggers.push((root_func, r_call));
                }
            } else if is_user_root_pub {
                if let Some(pf) = user_root_pub_func {
                    pub_user_triggers.push((pf, user_root_pub_iid));
                }
            } else if !is_harness_pub
                && let Some(uc_roots) = idx.pid_user_call_roots.get(&non_root_pub_pid)
            {
                for &ri in uc_roots.iter() {
                    if idx.is_root_active(ri)
                        && let EntryRoot::UserCall {
                            root_func, r_call, ..
                        } = idx.roots[ri as usize]
                        && !pub_user_triggers.contains(&(root_func, r_call))
                    {
                        pub_user_triggers.push((root_func, r_call));
                    }
                }
            }
        }
        let mut cand_uc_roots: Vec<u32> = Vec::new();
        if !pub_user_triggers.is_empty() {
            let tainted = idx.tainted_user_roots.borrow();
            for &(rf1, tiid) in &pub_user_triggers {
                if let Some(rcfg) = idx.user_root_cfgs.get(&rf1)
                    && let Some(uc_list) = idx.user_call_roots_of_func.get(&rf1)
                {
                    let ti_opt = rcfg.inst_idx(tiid);
                    for &(r2, rc2, ri2) in uc_list.iter() {
                        if !tainted.get(r2 as usize)
                            && (tiid == rc2
                                || ti_opt.is_none_or(|ti| rcfg.inst_reaches_idx(ti, ri2)))
                            && !cand_uc_roots.contains(&r2)
                        {
                            cand_uc_roots.push(r2);
                        }
                    }
                }
            }
        }
        let track_user_seeded = !cand_uc_roots.is_empty();

        let owner_desc = if let TaintBase::Heap(HeapKey::Site { site, .. }) = tf.base
            && self.is_env_alloc_site(site)
        {
            self.links.inst_func(module, site).and_then(|owner| {
                (!self.is_func_main_0_site(site) && Some(owner) != self.harness.fid)
                    .then(|| (owner, self.lexical_descendants_of(owner)))
            })
        } else {
            None
        };
        let desc_ref = owner_desc.as_ref().map(|(o, d)| (*o, d));

        let mut flat_slices: Vec<(&[CandInst], DescFilter<'_>)> = Vec::with_capacity(2);
        let mut grouped_buckets: Vec<&PidGroupedPostings> = Vec::with_capacity(3);
        match &tf.base {
            TaintBase::Global(sym) => {
                if let Some(s) = idx.global_by_sym.get(sym)
                    && !s.is_empty()
                {
                    flat_slices.push((s, None));
                }
                if !idx.dyn_global_insts.is_empty() {
                    grouped_buckets.push(&idx.dyn_global_insts);
                }
                if is_provide_sym(*sym) {
                    if !idx.arkui_provide_insts.is_empty() {
                        grouped_buckets.push(&idx.arkui_provide_insts);
                    }
                } else if is_app_storage_sym(*sym) {
                    if !idx.arkui_app_storage_insts.is_empty() {
                        grouped_buckets.push(&idx.arkui_app_storage_insts);
                    }
                } else if is_local_storage_sym(*sym) && !idx.arkui_local_storage_insts.is_empty() {
                    grouped_buckets.push(&idx.arkui_local_storage_insts);
                }
            }
            TaintBase::ModuleVar(cid, slot) => {
                if let Some(s) = idx.modvar_by_slot.get(&(*cid, *slot))
                    && !s.is_empty()
                {
                    flat_slices.push((s, None));
                }
            }
            TaintBase::LexVar(_, slot) => {
                if let Some(s) = idx.lexvar_by_slot.get(slot)
                    && !s.is_empty()
                {
                    flat_slices.push((s, None));
                }
            }
            TaintBase::Heap(HeapKey::Unknown) => match tf.fields.elements().first() {
                Some(&FieldKey::Named(prop)) => {
                    if let Some(s) = idx.unknown_empty_by_prop.get(&prop)
                        && !s.is_empty()
                    {
                        flat_slices.push((s, None));
                    }
                    if !idx.unknown_empty_unfiltered.is_empty() {
                        grouped_buckets.push(&idx.unknown_empty_unfiltered);
                    }
                    if !is_synthetic_slot_sym(prop) && !idx.unknown_empty_dyn_wildcards.is_empty() {
                        grouped_buckets.push(&idx.unknown_empty_dyn_wildcards);
                    }
                }
                Some(FieldKey::AnyIndex) => {
                    if !idx.unknown_empty_any_index_readers.is_empty() {
                        grouped_buckets.push(&idx.unknown_empty_any_index_readers);
                    }
                }
                None | Some(FieldKey::AnyDynamic) => {
                    if !idx.all_unknown_empty_readers.is_empty() {
                        grouped_buckets.push(&idx.all_unknown_empty_readers);
                    }
                }
            },
            TaintBase::Heap(HeapKey::Site { site, .. }) => {
                let push_unk_esc = if *site == ESCAPED_SITE_WILDCARD_ID {
                    true
                } else {
                    if let Some(s) = idx.heap_by_site.get(site)
                        && !s.is_empty()
                    {
                        flat_slices.push((s, None));
                    }
                    if self.is_env_alloc_site(*site) {
                        let cls_key = if self.links.has_multi_record_esm() {
                            self.links.inst_class(module, *site)
                        } else {
                            None
                        };
                        let lex_slice = match extract_lex_slot(tf) {
                            Some(w) => idx.unknown_lex_env_by_class_slot.get(&(cls_key, w)),
                            None if tf.fields.is_empty() => {
                                idx.unknown_lex_env_by_class_any.get(&cls_key)
                            }
                            None => None,
                        };
                        if let Some(s) = lex_slice
                            && !s.is_empty()
                        {
                            flat_slices.push((s, desc_ref));
                        }
                        false
                    } else {
                        self.site_may_reach_unknown(*site)
                            && !self.can_factor_site_unknown_escaped(*site, fact_id, tf)
                    }
                };
                if push_unk_esc {
                    match tf.fields.elements().first() {
                        Some(&FieldKey::Named(prop)) => {
                            if let Some(s) = idx.unknown_escaped_by_prop.get(&prop)
                                && !s.is_empty()
                            {
                                flat_slices.push((s, None));
                            }
                            if !idx.unknown_escaped_unfiltered.is_empty() {
                                grouped_buckets.push(&idx.unknown_escaped_unfiltered);
                            }
                            if !is_synthetic_slot_sym(prop)
                                && !idx.unknown_escaped_dyn_wildcards.is_empty()
                            {
                                grouped_buckets.push(&idx.unknown_escaped_dyn_wildcards);
                            }
                        }
                        Some(FieldKey::AnyIndex) => {
                            if !idx.unknown_escaped_any_index_readers.is_empty() {
                                grouped_buckets.push(&idx.unknown_escaped_any_index_readers);
                            }
                        }
                        None | Some(FieldKey::AnyDynamic) => {
                            if !idx.all_unknown_escaped_readers.is_empty() {
                                grouped_buckets.push(&idx.all_unknown_escaped_readers);
                            }
                        }
                    }
                }
            }
            TaintBase::Local(_) => {}
        }
        let n_funcs = module.functions.len();
        let is_site_heap = matches!(tf.base, TaintBase::Heap(HeapKey::Site { .. }));
        let mut entry_seeded_new: Vec<FuncId> = Vec::new();
        let mut user_seeded_readers: Vec<FuncId> = Vec::new();
        let mut last_owner_func: Option<(FuncId, bool)> = None;
        let mut owner_bitsets: Option<(FuncBitSet, FuncBitSet)> = None;
        let mut check_owner_ok = |read_func: FuncId| -> bool {
            if !is_site_heap {
                return true;
            }
            if let Some((lf, lok)) = last_owner_func
                && lf == read_func
            {
                return lok;
            }
            if let Some((checked, ok_set)) = owner_bitsets.as_ref()
                && checked.get(read_func.index())
            {
                let ok = ok_set.get(read_func.index());
                last_owner_func = Some((read_func, ok));
                return ok;
            }
            let ok = self.passes_site_owner_confinement(idx, read_func, fact_id, tf);
            if last_owner_func.is_some() {
                let (checked, ok_set) = owner_bitsets.get_or_insert_with(|| {
                    let mut c = FuncBitSet::new(n_funcs);
                    let mut o = FuncBitSet::new(n_funcs);
                    if let Some((pf, pok)) = last_owner_func {
                        let _ = c.set(pf.index());
                        if pok {
                            let _ = o.set(pf.index());
                        }
                    }
                    (c, o)
                });
                let _ = checked.set(read_func.index());
                if ok {
                    let _ = ok_set.set(read_func.index());
                }
            }
            last_owner_func = Some((read_func, ok));
            ok
        };

        let use_wildcard_fast_obs = match tf.base {
            TaintBase::Heap(HeapKey::Site {
                site: ESCAPED_SITE_WILDCARD_ID,
                ..
            }) => true,
            TaintBase::Heap(HeapKey::Unknown) => {
                !self.suppress_empty_heap_wildcard()
                    && !matches!(*self.oracle.borrow(), crate::oracle::Oracle::Rung0(_))
            }
            _ => false,
        };
        let min_seeded_slice = idx.min_seeded_pos.borrow();
        let total_flat_cands: usize = flat_slices.iter().map(|(s, _)| s.len()).sum();
        let mut already_obs_uc_pids: Vec<u32> = Vec::new();
        #[cfg(debug_assertions)]
        let mut pre_delivered_pids: Option<FuncBitSet> = None;
        if total_flat_cands <= 32 && grouped_buckets.is_empty() {
            let mut pid_cache: Vec<(u32, bool)> = Vec::new();
            let mut reach3c_state: Option<Option<std::rc::Rc<MultiSourceCfgReach>>> = None;
            let mut enter_memo: Vec<(u32, bool)> = Vec::new();
            let mut check_root_enter = |r2: u32, hc: InstId, cal: FuncId| -> bool {
                if let Some(&(_, ent)) = enter_memo.iter().find(|&&(r, _)| r == r2) {
                    ent
                } else {
                    let ent = self.allow_state_across_harness(hc, cal, tf, true);
                    enter_memo.push((r2, ent));
                    ent
                }
            };
            for &(slice, desc_filter) in &flat_slices {
                for &cand in slice {
                    let (read_pid, read_func, iid) = (cand.pid, cand.func, cand.iid);
                    if let Some((owner, desc)) = desc_filter
                        && read_func != owner
                        && !desc.get(read_func.index())
                    {
                        continue;
                    }
                    let can_reach = if idx.is_user_root_func.get(read_func.index()) {
                        self.can_reach_observer(idx, scope_key, iid, read_func, fact_id, tf)
                    } else {
                        if let Some(cid) = req_cid
                            && let Some(rcid) = self.links.func_class(read_func)
                            && rcid != cid
                        {
                            continue;
                        }
                        if !check_owner_ok(read_func) {
                            continue;
                        }
                        if let Some(&(_, ok)) = pid_cache.iter().find(|&&(p, _)| p == read_pid) {
                            ok
                        } else {
                            let read_roots = &idx.profile_roots[read_pid as usize];
                            let ok = if is_harness_root_enter {
                                read_roots.binary_search(&enter_root_idx).is_ok()
                            } else if is_uc_root_enter {
                                if let Some(&EntryRoot::UserCall {
                                    root_func: rf1,
                                    r_idx: ri1,
                                    ..
                                }) = idx.roots.get(uc_root_idx as usize)
                                {
                                    read_roots.binary_search(&uc_root_idx).is_ok()
                                        || idx.user_root_cfgs.get(&rf1).is_some_and(|rcfg| {
                                            read_roots.iter().any(|&r2| {
                                                matches!(
                                                    idx.roots[r2 as usize],
                                                    EntryRoot::UserCall {
                                                        root_func: rf2,
                                                        r_idx: ri2,
                                                        ..
                                                    } if rf2 == rf1 && rcfg.inst_reaches_idx(ri1, ri2)
                                                )
                                            })
                                        })
                                } else {
                                    false
                                }
                            } else if is_harness_pub {
                                if let Some(hcfg) = idx.harness_cfg.as_ref() {
                                    let hc_pub_idx = hcfg.inst_idx(user_root_pub_iid);
                                    read_roots.iter().any(|&r2| match idx.roots[r2 as usize] {
                                        EntryRoot::Harness {
                                            h_call,
                                            h_idx,
                                            callee,
                                        } => {
                                            (user_root_pub_iid == h_call
                                                || hc_pub_idx.is_none_or(|i1| {
                                                    hcfg.inst_reaches_idx(i1, h_idx)
                                                }))
                                                && check_root_enter(r2, h_call, callee)
                                        }
                                        EntryRoot::UserCall { .. }
                                        | EntryRoot::UserSelf { .. }
                                        | EntryRoot::Direct => false,
                                    })
                                } else {
                                    false
                                }
                            } else if is_user_root_pub {
                                if let Some(pub_func) = user_root_pub_func
                                    && let Some(rcfg) = idx.user_root_cfgs.get(&pub_func)
                                {
                                    let pub_idx = rcfg.inst_idx(user_root_pub_iid);
                                    read_roots.iter().any(|&r2| match idx.roots[r2 as usize] {
                                        EntryRoot::UserCall {
                                            root_func,
                                            r_call,
                                            r_idx,
                                        } => {
                                            root_func == pub_func
                                                && (user_root_pub_iid == r_call
                                                    || pub_idx.is_none_or(|i1| {
                                                        rcfg.inst_reaches_idx(i1, r_idx)
                                                    }))
                                        }
                                        EntryRoot::Harness { .. }
                                        | EntryRoot::UserSelf { .. }
                                        | EntryRoot::Direct => false,
                                    })
                                } else {
                                    false
                                }
                            } else if let Some(pub_roots) =
                                idx.profile_roots.get(non_root_pub_pid as usize)
                            {
                                let shared_ok = if has_user_roots {
                                    pub_roots.iter().any(|&r1| {
                                        idx.is_root_active(r1)
                                            && read_roots.binary_search(&r1).is_ok()
                                    })
                                } else {
                                    sorted_slices_intersect(pub_roots, read_roots)
                                };
                                let sib_ok = !shared_ok
                                    && idx.pid_user_call_roots.get(&non_root_pub_pid).is_some_and(
                                        |uc_roots| {
                                            uc_roots.iter().any(|&r1| {
                                                if let EntryRoot::UserCall {
                                                    root_func: rf1,
                                                    r_idx: ri1,
                                                    ..
                                                } = idx.roots[r1 as usize]
                                                    && idx.is_root_active(r1)
                                                    && let Some(rcfg) = idx.user_root_cfgs.get(&rf1)
                                                {
                                                    read_roots.iter().any(|&r2| {
                                                        matches!(
                                                            idx.roots[r2 as usize],
                                                            EntryRoot::UserCall {
                                                                root_func: rf2,
                                                                r_idx: ri2,
                                                                ..
                                                            } if rf2 == rf1 && rcfg.inst_reaches_idx(ri1, ri2)
                                                        )
                                                    })
                                                } else {
                                                    false
                                                }
                                            })
                                        },
                                    );
                                if shared_ok || sib_ok {
                                    true
                                } else if let Some(hcfg) = idx.harness_cfg.as_ref() {
                                    let reach3c_opt = reach3c_state.get_or_insert_with(|| {
                                        self.can_state_exit_to_harness(tf)
                                            .then(|| {
                                                self.idx_pid_reach3c(idx, hcfg, non_root_pub_pid)
                                            })
                                            .flatten()
                                    });
                                    if let Some(reach3c) = reach3c_opt.as_ref() {
                                        read_roots.iter().any(|&r2| match idx.roots[r2 as usize] {
                                            EntryRoot::Harness {
                                                h_call: hc2,
                                                h_idx: hi2,
                                                callee: cal2,
                                            } => {
                                                reach3c.reaches_idx(hi2, hcfg)
                                                    && check_root_enter(r2, hc2, cal2)
                                            }
                                            EntryRoot::UserCall { .. }
                                            | EntryRoot::UserSelf { .. }
                                            | EntryRoot::Direct => false,
                                        })
                                    } else {
                                        false
                                    }
                                } else {
                                    false
                                }
                            } else {
                                false
                            };
                            pid_cache.push((read_pid, ok));
                            ok
                        }
                    };
                    let is_obs = can_reach
                        && if use_wildcard_fast_obs {
                            self.is_indexed_wildcard_heap_observer_fast(
                                module, read_func, iid, fact_id, tf,
                            )
                        } else {
                            self.is_direct_state_observer(module, read_func, iid, fact_id, tf)
                        };
                    if is_obs {
                        out.push(iid);
                        if self.harness.has_entry_order
                            && min_seeded_slice
                                .get(read_func.index())
                                .is_some_and(|&cur| pub_min_pos < cur)
                            && !entry_seeded_new.contains(&read_func)
                        {
                            entry_seeded_new.push(read_func);
                        }
                        if track_user_seeded
                            && !idx.is_user_root_func.get(read_func.index())
                            && !user_seeded_readers.contains(&read_func)
                        {
                            user_seeded_readers.push(read_func);
                        }
                    }
                }
            }
        } else {
            let mut reachable_pids = FuncBitSet::new(idx.num_profiles);
            let mut marked_roots = FuncBitSet::new(idx.roots.len());
            let mark_pid = |p: u32, pids: &mut FuncBitSet| {
                if (p as usize) < idx.num_profiles {
                    let _ = pids.set(p as usize);
                }
            };
            let mark_root = |r: u32, m_roots: &mut FuncBitSet, pids: &mut FuncBitSet| {
                if m_roots.set(r as usize)
                    && let Some(rb) = idx.pids_of_root_bits.get(r as usize)
                {
                    pids.or_with(rb);
                }
            };

            if is_harness_root_enter {
                mark_root(enter_root_idx, &mut marked_roots, &mut reachable_pids);
            } else if is_uc_root_enter {
                if let Some(&EntryRoot::UserCall {
                    root_func: rf1,
                    r_idx: ri1,
                    ..
                }) = idx.roots.get(uc_root_idx as usize)
                {
                    mark_root(uc_root_idx, &mut marked_roots, &mut reachable_pids);
                    if let Some(&rf_pid) = idx.profile_of_func.get(rf1.index()) {
                        mark_pid(rf_pid, &mut reachable_pids);
                    }
                    if let Some(rcfg) = idx.user_root_cfgs.get(&rf1)
                        && let Some(sibs) = idx.user_call_roots_of_func.get(&rf1)
                    {
                        for &(r2, _, ri2) in sibs.iter() {
                            if !marked_roots.get(r2 as usize) && rcfg.inst_reaches_idx(ri1, ri2) {
                                mark_root(r2, &mut marked_roots, &mut reachable_pids);
                            }
                        }
                    }
                }
            } else if is_harness_pub {
                if let Some(hcfg) = idx.harness_cfg.as_ref() {
                    let hc_pub_idx = hcfg.inst_idx(user_root_pub_iid);
                    let allowed = self.idx_allowed_enter_harness_roots(idx, tf);
                    for &(r2, h_idx) in allowed.iter() {
                        if hc_pub_idx == Some(h_idx)
                            || hc_pub_idx.is_none_or(|i1| hcfg.inst_reaches_idx(i1, h_idx))
                        {
                            mark_root(r2, &mut marked_roots, &mut reachable_pids);
                        }
                    }
                }
            } else if is_user_root_pub {
                if let Some(pub_func) = user_root_pub_func {
                    if let Some(&pf_pid) = idx.profile_of_func.get(pub_func.index()) {
                        mark_pid(pf_pid, &mut reachable_pids);
                    }
                    if let Some(rcfg) = idx.user_root_cfgs.get(&pub_func)
                        && let Some(uc_list) = idx.user_call_roots_of_func.get(&pub_func)
                    {
                        let pub_idx = rcfg.inst_idx(user_root_pub_iid);
                        for &(r2, r_call, r_idx) in uc_list.iter() {
                            if user_root_pub_iid == r_call
                                || pub_idx.is_none_or(|i1| rcfg.inst_reaches_idx(i1, r_idx))
                            {
                                mark_root(r2, &mut marked_roots, &mut reachable_pids);
                            }
                        }
                    }
                }
            } else if let Some(pub_roots) = idx.profile_roots.get(non_root_pub_pid as usize) {
                for &r1 in pub_roots.iter() {
                    if !has_user_roots || idx.is_root_active(r1) {
                        mark_root(r1, &mut marked_roots, &mut reachable_pids);
                    }
                }
                if let Some(uc_roots) = idx.pid_user_call_roots.get(&non_root_pub_pid) {
                    for &r1 in uc_roots.iter() {
                        if idx.is_root_active(r1)
                            && let EntryRoot::UserCall {
                                root_func: rf1,
                                r_idx: ri1,
                                ..
                            } = idx.roots[r1 as usize]
                        {
                            if let Some(&rf_pid) = idx.profile_of_func.get(rf1.index()) {
                                mark_pid(rf_pid, &mut reachable_pids);
                            }
                            if let Some(rcfg) = idx.user_root_cfgs.get(&rf1)
                                && let Some(sibs) = idx.user_call_roots_of_func.get(&rf1)
                            {
                                for &(r2, _, ri2) in sibs.iter() {
                                    if !marked_roots.get(r2 as usize)
                                        && rcfg.inst_reaches_idx(ri1, ri2)
                                    {
                                        mark_root(r2, &mut marked_roots, &mut reachable_pids);
                                    }
                                }
                            }
                        }
                    }
                }
                if let Some(hcfg) = idx.harness_cfg.as_ref()
                    && self.can_state_exit_to_harness(tf)
                    && let Some(reach3c) = self.idx_pid_reach3c(idx, hcfg, non_root_pub_pid)
                {
                    let allowed = self.idx_allowed_enter_harness_roots(idx, tf);
                    for &(r2, hi2) in allowed.iter() {
                        if !marked_roots.get(r2 as usize) && reach3c.reaches_idx(hi2, hcfg) {
                            mark_root(r2, &mut marked_roots, &mut reachable_pids);
                        }
                    }
                }
            }

            if !reachable_pids.is_empty()
                && let TaintBase::Heap(HeapKey::Site { site, .. }) = tf.base
                && site != ESCAPED_SITE_WILDCARD_ID
                && let Some(owner) = self.links.inst_func(module, site)
                && Some(owner) != self.harness.fid
            {
                if self.classify_local_site_escape(site) != LocalSiteEscape::Escapes {
                    let owner_pid = idx
                        .profile_of_func
                        .get(owner.index())
                        .copied()
                        .unwrap_or(u32::MAX);
                    let keep = (owner_pid as usize) < idx.num_profiles
                        && reachable_pids.get(owner_pid as usize);
                    reachable_pids = FuncBitSet::new(idx.num_profiles);
                    if keep {
                        let _ = reachable_pids.set(owner_pid as usize);
                    }
                } else if self.state_leave_owner_blocks(owner, fact_id, tf) {
                    reachable_pids.and_with(&idx.downward_pids_bits_of(owner, n_funcs));
                }
            }

            let mut entry_seeded_set: Option<FuncBitSet> = None;
            let push_entry_seeded =
                |rf: FuncId, list: &mut Vec<FuncId>, set: &mut Option<FuncBitSet>| {
                    let is_new = if let Some(bs) = set.as_mut() {
                        bs.set(rf.index())
                    } else if list.contains(&rf) {
                        false
                    } else if list.len() >= 16 {
                        let mut bs = FuncBitSet::new(n_funcs);
                        for &f in list.iter() {
                            let _ = bs.set(f.index());
                        }
                        let added = bs.set(rf.index());
                        *set = Some(bs);
                        added
                    } else {
                        true
                    };
                    if is_new {
                        list.push(rf);
                    }
                };

            if req_cid.is_none() && !reachable_pids.is_empty() {
                let mut deliv_map = idx.fact_delivery.borrow_mut();
                if let Some(st) = deliv_map.get_mut(&fact_id.0) {
                    #[cfg(debug_assertions)]
                    if idx.active_funcs_count <= 64 {
                        pre_delivered_pids = Some(st.delivered_pids.clone());
                    }
                    if self.harness.has_entry_order || track_user_seeded {
                        reachable_pids.for_each_in(&st.observer_pids, |pid| {
                            if self.harness.has_entry_order
                                && let Some((prev_pos, funcs)) =
                                    st.obs_pid_funcs.get_mut(&(pid as u32))
                                && pub_min_pos < *prev_pos
                            {
                                *prev_pos = pub_min_pos;
                                for &rf in funcs.iter() {
                                    if min_seeded_slice
                                        .get(rf.index())
                                        .is_some_and(|&cur| pub_min_pos < cur)
                                    {
                                        push_entry_seeded(
                                            rf,
                                            &mut entry_seeded_new,
                                            &mut entry_seeded_set,
                                        );
                                    }
                                }
                            }
                            if track_user_seeded {
                                already_obs_uc_pids.push(pid as u32);
                            }
                        });
                    }
                    reachable_pids.and_not_with(&st.delivered_pids);
                }
            }

            if !reachable_pids.is_empty() {
                let mut reachable_pid_list: Vec<u32> = Vec::new();
                reachable_pids.for_each_set(|pid| reachable_pid_list.push(pid as u32));
                let mut new_obs_pids: Option<FuncBitSet> =
                    req_cid.is_none().then(|| FuncBitSet::new(idx.num_profiles));
                let mut new_obs_funcs: DetHashMap<u32, Vec<FuncId>> = DetHashMap::default();
                let mut user_seeded_set: Option<FuncBitSet> = None;
                let mut visit_cand =
                    |read_func: FuncId, iid: InstId, desc_filter: Option<(FuncId, &FuncBitSet)>| {
                        if let Some((owner, desc)) = desc_filter
                            && read_func != owner
                            && !desc.get(read_func.index())
                        {
                            return;
                        }
                        if idx.is_user_root_func.get(read_func.index()) {
                            if !self.can_reach_observer(idx, scope_key, iid, read_func, fact_id, tf)
                            {
                                return;
                            }
                        } else {
                            if let Some(cid) = req_cid
                                && let Some(rcid) = self.links.func_class(read_func)
                                && rcid != cid
                            {
                                return;
                            }
                            if !check_owner_ok(read_func) {
                                return;
                            }
                        }
                        let is_obs = if use_wildcard_fast_obs {
                            self.is_indexed_wildcard_heap_observer_fast(
                                module, read_func, iid, fact_id, tf,
                            )
                        } else {
                            self.is_direct_state_observer(module, read_func, iid, fact_id, tf)
                        };
                        if is_obs {
                            out.push(iid);
                            if let Some(obs_bs) = new_obs_pids.as_mut()
                                && let Some(&rpid) = idx.profile_of_func.get(read_func.index())
                                && (rpid as usize) < idx.num_profiles
                                && !idx.is_user_root_pid.get(rpid as usize)
                            {
                                let _ = obs_bs.set(rpid as usize);
                                if self.harness.has_entry_order {
                                    let funcs = new_obs_funcs.entry(rpid).or_default();
                                    if funcs.last() != Some(&read_func) {
                                        funcs.push(read_func);
                                    }
                                }
                            }
                            if self.harness.has_entry_order
                                && min_seeded_slice
                                    .get(read_func.index())
                                    .is_some_and(|&cur| pub_min_pos < cur)
                            {
                                push_entry_seeded(
                                    read_func,
                                    &mut entry_seeded_new,
                                    &mut entry_seeded_set,
                                );
                            }
                            if track_user_seeded && !idx.is_user_root_func.get(read_func.index()) {
                                let is_new = if let Some(bs) = user_seeded_set.as_mut() {
                                    bs.set(read_func.index())
                                } else if user_seeded_readers.contains(&read_func) {
                                    false
                                } else if user_seeded_readers.len() >= 16 {
                                    let mut bs = FuncBitSet::new(n_funcs);
                                    for &f in &user_seeded_readers {
                                        let _ = bs.set(f.index());
                                    }
                                    let added = bs.set(read_func.index());
                                    user_seeded_set = Some(bs);
                                    added
                                } else {
                                    true
                                };
                                if is_new {
                                    user_seeded_readers.push(read_func);
                                }
                            }
                        }
                    };
                for &(slice, desc_filter) in &flat_slices {
                    for &cand in slice {
                        if reachable_pids.get(cand.pid as usize) {
                            visit_cand(cand.func, cand.iid, desc_filter);
                        }
                    }
                }
                for &bucket in &grouped_buckets {
                    bucket.for_each_matching_pid(&reachable_pid_list, |items| {
                        for &(func, iid) in items {
                            visit_cand(func, iid, None);
                        }
                    });
                }
                if let Some(obs_bs) = new_obs_pids {
                    let mut newly_delivered = reachable_pids;
                    newly_delivered.and_not_with(&idx.is_user_root_pid);
                    if !newly_delivered.is_empty() {
                        let mut deliv_map = idx.fact_delivery.borrow_mut();
                        let st =
                            deliv_map
                                .entry(fact_id.0)
                                .or_insert_with(|| FactChannelDelivery {
                                    delivered_pids: FuncBitSet::new(idx.num_profiles),
                                    observer_pids: FuncBitSet::new(idx.num_profiles),
                                    obs_pid_funcs: DetHashMap::default(),
                                });
                        st.delivered_pids.or_with(&newly_delivered);
                        st.observer_pids.or_with(&obs_bs);
                        if self.harness.has_entry_order && !new_obs_funcs.is_empty() {
                            obs_bs.for_each_set(|pid| {
                                if let Some(mut funcs) = new_obs_funcs.remove(&(pid as u32)) {
                                    funcs.sort_unstable();
                                    funcs.dedup();
                                    st.obs_pid_funcs.insert(
                                        pid as u32,
                                        (pub_min_pos, funcs.into_boxed_slice()),
                                    );
                                }
                            });
                        }
                    }
                }
            }
        }
        drop(min_seeded_slice);

        #[cfg(debug_assertions)]
        if idx.active_funcs_count <= 64 {
            out.sort_unstable();
            out.dedup();
            let factored_site_cands = match tf.base {
                TaintBase::Heap(HeapKey::Site { site, .. })
                    if self.can_factor_site_unknown_escaped(site, fact_id, tf) =>
                {
                    Some(idx.heap_by_site.get(&site))
                }
                _ => None,
            };
            for (fi, fd) in module.functions.iter().enumerate() {
                let read_func = FuncId::new(fi as u32);
                if Some(read_func) == self.harness.fid
                    || fd.is_external
                    || fd.blocks.is_empty()
                    || !self.active_funcs.get(fi)
                {
                    continue;
                }
                if let Some(prev_deliv) = pre_delivered_pids.as_ref()
                    && let Some(&rpid) = idx.profile_of_func.get(fi)
                    && (rpid as usize) < idx.num_profiles
                    && prev_deliv.get(rpid as usize)
                {
                    continue;
                }
                for &b in &fd.blocks {
                    if !idx.reachable_blocks.get(b.index()) {
                        continue;
                    }
                    let Some(bb) = module.block(b) else {
                        continue;
                    };
                    for &iid in &bb.insts {
                        if let Some(site_cands) = factored_site_cands
                            && !site_cands.is_some_and(|cs| cs.iter().any(|c| c.iid == iid))
                        {
                            continue;
                        }
                        if self.can_reach_observer(idx, scope_key, iid, read_func, fact_id, tf)
                            && self.is_direct_state_observer(module, read_func, iid, fact_id, tf)
                        {
                            debug_assert!(
                                out.binary_search(&iid).is_ok(),
                                "ChannelObserverIndex missed direct state observer {iid:?} in {read_func:?} for {tf:?}"
                            );
                        }
                    }
                }
            }
        }

        self.propagate_seeded_reader_order(
            module,
            idx,
            pub_min_pos,
            entry_seeded_new,
            &cand_uc_roots,
            user_seeded_readers,
            &already_obs_uc_pids,
        );
    }

    pub(super) fn collect_global_channel_projections_impl(
        &self,
        module: &Module,
        _publisher: InstId,
        scope_key: u32,
        fact_id: FactId,
        fact: &Fact,
        out: &mut Vec<(Fact, u32)>,
    ) {
        let Fact::Taint(tf) = fact else {
            return;
        };
        let TaintBase::Heap(HeapKey::Site { site, .. }) = tf.base else {
            return;
        };
        if !self.can_factor_site_unknown_escaped(site, fact_id, tf)
            || (scope_key & 0xF000_0000) == HARNESS_ROOT_ENTER_TAG
            || (scope_key & 0xF000_0000) == ACTIVE_USER_CALL_ROOT_TAG
        {
            return;
        }
        self.ensure_channel_observer_index(module);
        let idx_borrow = self.channel_observer_index.borrow();
        let Some(idx) = idx_borrow.as_ref() else {
            return;
        };
        let proj_fact = Fact::of(TaintFact {
            base: TaintBase::Heap(HeapKey::weak(ESCAPED_SITE_WILDCARD_ID)),
            fields: tf.fields.clone(),
        });
        if (scope_key & HARNESS_PUB_TAG) != 0 {
            if let Some(hcfg) = idx.harness_cfg.as_ref() {
                let hc_pub = InstId::new(scope_key & PUB_INST_MASK);
                let hc_pub_idx = hcfg.inst_idx(hc_pub);
                for &(r2, h_idx) in self.idx_allowed_enter_harness_roots(idx, tf).iter() {
                    if hc_pub_idx == Some(h_idx)
                        || hc_pub_idx.is_none_or(|i1| hcfg.inst_reaches_idx(i1, h_idx))
                    {
                        out.push((proj_fact.clone(), HARNESS_ROOT_ENTER_TAG | r2));
                    }
                }
            }
            return;
        }
        if (scope_key & USER_ROOT_PUB_TAG) != 0 {
            out.push((proj_fact, scope_key));
            return;
        }
        let non_root_pub_pid = if (scope_key & DYNAMIC_USER_CALL_PUB_TAG) != 0 {
            (scope_key & !DYNAMIC_USER_CALL_PUB_TAG) >> 8
        } else if (scope_key & LEX_CLASS_PUB_TAG) != 0 {
            (scope_key & !LEX_CLASS_PUB_TAG) >> 14
        } else {
            scope_key
        };
        let has_user_roots = !idx.user_root_cfgs.is_empty();
        if let Some(pub_roots) = idx.profile_roots.get(non_root_pub_pid as usize) {
            for &r1 in pub_roots.iter() {
                if !has_user_roots {
                    out.push((proj_fact.clone(), HARNESS_ROOT_ENTER_TAG | r1));
                } else if idx.is_root_active(r1) {
                    match idx.roots[r1 as usize] {
                        EntryRoot::UserCall { .. } => {
                            out.push((proj_fact.clone(), ACTIVE_USER_CALL_ROOT_TAG | r1));
                        }
                        EntryRoot::Harness { .. }
                        | EntryRoot::UserSelf { .. }
                        | EntryRoot::Direct => {
                            out.push((proj_fact.clone(), HARNESS_ROOT_ENTER_TAG | r1));
                        }
                    }
                }
            }
        }
        if let Some(hcfg) = idx.harness_cfg.as_ref()
            && self.can_state_exit_to_harness(tf)
            && let Some(reach3c) = self.idx_pid_reach3c(idx, hcfg, non_root_pub_pid)
        {
            for &(r2, hi2) in self.idx_allowed_enter_harness_roots(idx, tf).iter() {
                if reach3c.reaches_idx(hi2, hcfg) {
                    out.push((proj_fact.clone(), HARNESS_ROOT_ENTER_TAG | r2));
                }
            }
        }
    }

    pub(super) fn can_global_fact_derive_callee_entry_impl(
        &self,
        module: &Module,
        call_site: InstId,
        _fact_id: FactId,
        fact: &Fact,
    ) -> bool {
        let Fact::Taint(tf) = fact else {
            return false;
        };
        if !matches!(tf.base, TaintBase::Heap(_)) {
            return false;
        }
        let Some(caller_func) = self.links.inst_func(module, call_site) else {
            return false;
        };
        if Some(caller_func) == self.harness.fid {
            return true;
        }
        self.ensure_func_sparse_index(module, caller_func);
        let b = self.func_sparse_index.borrow();
        let Some(Some(fidx)) = b.get(caller_func.index()) else {
            return true;
        };
        fidx.call_info.get(&call_site).is_some_and(|ci| {
            (ci.flags & (CALL_SPREAD | CALL_VARIADIC | CALL_GAP)) != 0
                || ((ci.flags & CALL_ARKUI) != 0
                    && (self.arkui.declare_watch_at(call_site).is_some()
                        || self.arkui.foreach_update_at(call_site).is_some()
                        || self.arkui.lazy_create_at(call_site).is_some()))
        })
    }
}
