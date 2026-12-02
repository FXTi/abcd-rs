//! Monotone global state channel (`StrongKillIndex` + `ChannelObserverIndex`
//! reachability & `IfdsProblem` hooks) for [`TaintProblem`] (`#98`, `#99`, `N20`):
//! - Keeps `D5`-killable concrete-singleton heap facts (`HeapKey::Site { weak: false }`
//!   with a potential concrete-singleton overwrite) on the flow-sensitive ICFG lane;
//! - Routes all monotone state facts (`Global`, `ModuleVar`, `LexVar`, `HeapKey::Unknown`,
//!   `HeapKey::Site { weak: true }`, and unkilled concrete singletons) directly from
//!   publishers to verified direct observer instructions, eliminating `O(|conduit_funcs|)`
//!   intermediate path-edge materializations while preserving 100% of lifecycle harness,
//!   component, top-level root CFG call/instruction order, and site-owner escape isolation.

use std::collections::VecDeque;

use erek_analysis::control::block_succs;
use erek_analysis::dataflow::heap::{FieldChain, FieldKey};
use erek_analysis::dataflow::ifds::FactId;
use erek_ir::op::SuperKey;
use erek_ir::{BlockId, ClassId, FuncId, InstId, Module, Op, Sym, ValueId};

use crate::fact::{Fact, HeapKey, TaintBase, TaintFact};
use crate::names::call_base_value;
use crate::reactive::{is_context_sym, is_domain_0_sym, is_domain_1_sym};
use crate::summary::Endpoint;

use super::channel_index::{AllowedIdBySliceMemo, Batch3cMemo, BatchHpubMemo, ProjRootBatch};
use super::channel_subsumption::{
    CandUcMemo, ChannelBaseKey, StickyDeliveryMap, is_sticky_subsumer_chain,
};
use super::escape::LocalSiteEscape;
use super::lex_env::{LEX_ENV_WILDCARD_ID, extract_lex_slot, is_synthetic_slot_sym};
use super::sparse::{
    CALL_GAP, CALL_REACTIVE, CALL_SPREAD, CALL_VARIADIC, REACTIVE_DECLARE_WATCH,
    REACTIVE_FOREACH_UPDATE, REACTIVE_LAZY_CREATE,
};
use super::{DetHashMap, DetHashSet, FuncBitSet, SiteClass, TaintProblem};

pub(super) const HARNESS_PUB_TAG: u32 = 1 << 31;
pub(super) const LEX_CLASS_PUB_TAG: u32 = 1 << 30;
pub(super) const USER_ROOT_PUB_TAG: u32 = 1 << 29;
pub(super) const DYNAMIC_USER_CALL_PUB_TAG: u32 = 1 << 28;
pub(super) const POST_ENTRY_POS: u32 = u32::MAX - 1;
pub(super) const ESCAPED_SITE_WILDCARD_ID: InstId = InstId::new(u32::MAX - 3);
pub(super) const HARNESS_ROOT_ENTER_TAG: u32 = 0xF000_0000;
pub(super) const ACTIVE_USER_CALL_ROOT_TAG: u32 = 0xE000_0000;
pub(super) const ESCAPED_OWNER_WILDCARD_TAG: u32 = 0xD000_0000;
pub(super) const ESCAPED_OWNER_WILDCARD_MASK: u32 = 0x0FFF_FFFF;
pub(super) const PROJ_CASE3_BASE_TAG: u32 = 0xC000_0000;
pub(super) const PROJ_ROOT_BATCH_TAG: u32 = 0xB000_0000;
pub(super) const OVERFLOW_CASE3_PUB_TAG: u32 = 0x9000_0000;
pub(super) const HARNESS_ROOT_MASK: u32 = 0x0FFF_FFFF;
pub(super) const PUB_INST_MASK: u32 = (1 << 28) - 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum DecodedScopeKey {
    HarnessRootEnter {
        enter_root_idx: u32,
    },
    ActiveUserCallRoot {
        uc_root_idx: u32,
    },
    ProjCase3Base {
        pub_pid: u32,
    },
    ProjRootBatch {
        batch_id: usize,
    },
    HarnessPub {
        hc_pub: InstId,
    },
    UserRootPub {
        pub_iid: InstId,
    },
    Case3Profile {
        pub_pid: u32,
        req_cid: Option<ClassId>,
    },
}

#[inline]
pub(super) fn escaped_wildcard_owner(site: InstId) -> Option<FuncId> {
    ((site.raw() & 0xF000_0000) == ESCAPED_OWNER_WILDCARD_TAG)
        .then(|| FuncId::new(site.raw() & ESCAPED_OWNER_WILDCARD_MASK))
}

#[inline]
pub(super) fn is_escaped_wildcard_site(site: InstId) -> bool {
    site == ESCAPED_SITE_WILDCARD_ID || escaped_wildcard_owner(site).is_some()
}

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
/// the synthetic lifecycle harness and top-level non-recursive user root functions (`#99`).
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
        for start_adj in &adj {
            let mut vis = FuncBitSet::new(nb);
            for &nx in start_adj {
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

const DIRECT_BITSET_PID_THRESHOLD: usize = 256;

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
    pub(super) fn for_each_in_bitset(
        &self,
        bits: &FuncBitSet,
        mut f: impl FnMut(&[(FuncId, InstId)]),
    ) {
        for (ib, &p) in self.pids.iter().enumerate() {
            if bits.get(p as usize) {
                let start = self.offsets[ib] as usize;
                let end = self.offsets[ib + 1] as usize;
                f(&self.items[start..end]);
            }
        }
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

/// Property-partitioned CSR observer postings for a concrete allocation `site`
/// (`#99`, `N20`), avoiding `O(total_site_ops)` scans on `(site, [Named(prop)])`.
pub(super) struct SiteObserverPostings {
    pub(super) by_prop: DetHashMap<Sym, PidGroupedPostings>,
    pub(super) dyn_wildcards: PidGroupedPostings,
    pub(super) any_index_readers: PidGroupedPostings,
    pub(super) unfiltered: PidGroupedPostings,
    pub(super) all_readers: PidGroupedPostings,
    #[cfg(debug_assertions)]
    pub(super) all_iids: Box<[InstId]>,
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
pub(super) type ProjKey = (InstId, FieldChain);
pub(super) type OverflowCase3PubEntry = (u32, Option<ClassId>, bool);
pub(super) type OverflowCase3PubMap =
    std::cell::RefCell<DetHashMap<(u32, Option<ClassId>, u32, bool), u32>>;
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
    pub(super) root_entry_pos: Box<[u32]>,
    pub(super) num_profiles: usize,
    pub(super) profile_of_func: Box<[u32]>,
    pub(super) funcs_of_profile: Box<[Box<[FuncId]>]>,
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
    pub(super) tainted_uc_epoch: std::cell::Cell<u32>,
    pub(super) pid_pub_scope_memo: std::cell::RefCell<Vec<(u32, Option<u32>)>>,
    pub(super) all_pids_bits: FuncBitSet,
    pub(super) pid_subset_scratch: std::cell::RefCell<FuncBitSet>,
    pub(super) cand_uc_memo: CandUcMemo,
    pub(super) reopened_unbalanced: std::cell::RefCell<Vec<FuncId>>,
    pub(super) reopened_bits: std::cell::RefCell<FuncBitSet>,
    pub(super) overflow_case3_pubs: std::cell::RefCell<Vec<OverflowCase3PubEntry>>,
    pub(super) overflow_case3_by_key: OverflowCase3PubMap,
    pub(super) harness_cfg: Option<FuncInstCfg>,
    pub(super) user_root_cfgs: DetHashMap<FuncId, FuncInstCfg>,
    pub(super) g_user_adj: Box<[Box<[FuncId]>]>,
    pub(super) downward_memo: std::cell::RefCell<DetHashMap<FuncId, FuncBitSet>>,
    pub(super) downward_pids_bits_memo:
        std::cell::RefCell<DetHashMap<FuncId, std::rc::Rc<FuncBitSet>>>,
    pub(super) fact_delivery: std::cell::RefCell<DetHashMap<u32, FactChannelDelivery>>,
    pub(super) sticky_bases: std::cell::RefCell<DetHashSet<ChannelBaseKey>>,
    pub(super) sticky_delivery: StickyDeliveryMap,
    pub(super) enter_roots_by_site: EnterRootsMemo<InstId>,
    pub(super) enter_roots_by_env_site: EnterRootsMemo<(InstId, Option<u16>)>,
    pub(super) enter_roots_by_global: EnterRootsMemo<Sym>,
    pub(super) enter_roots_by_modvar: EnterRootsMemo<(ClassId, u32)>,
    pub(super) pid_reach3c_memo: PidReach3cMemo,
    pub(super) case3_base_pids_memo:
        std::cell::RefCell<DetHashMap<(u32, u32), std::rc::Rc<FuncBitSet>>>,
    pub(super) allowed_slice_by_id: std::cell::RefCell<Vec<EnterRootsSlice>>,
    pub(super) allowed_id_by_slice: AllowedIdBySliceMemo,
    pub(super) allowed_id_by_site: std::cell::RefCell<DetHashMap<InstId, u32>>,
    pub(super) allowed_id_by_env_site: std::cell::RefCell<DetHashMap<(InstId, Option<u16>), u32>>,
    pub(super) allowed_id_by_global: std::cell::RefCell<DetHashMap<Sym, u32>>,
    pub(super) allowed_id_by_modvar: std::cell::RefCell<DetHashMap<(ClassId, u32), u32>>,
    pub(super) proj_root_batches: std::cell::RefCell<Vec<ProjRootBatch>>,
    pub(super) batch_id_by_roots: std::cell::RefCell<DetHashMap<Box<[u32]>, u32>>,
    pub(super) batch_3c_memo: Batch3cMemo,
    pub(super) batch_hpub_memo: BatchHpubMemo,
    pub(super) proj_emitted_scopes: std::cell::RefCell<DetHashSet<(ProjKey, u32)>>,
    pub(super) proj_emitted_roots: std::cell::RefCell<DetHashMap<ProjKey, FuncBitSet>>,
    pub(super) global_by_sym: DetHashMap<Sym, PidGroupedPostings>,
    pub(super) dyn_global_insts: PidGroupedPostings,
    pub(super) reactive_context_insts: PidGroupedPostings,
    pub(super) reactive_domain_0_insts: PidGroupedPostings,
    pub(super) reactive_domain_1_insts: PidGroupedPostings,
    pub(super) modvar_by_slot: DetHashMap<(ClassId, u32), PidGroupedPostings>,
    pub(super) lexvar_by_slot: DetHashMap<u16, PidGroupedPostings>,
    pub(super) heap_by_site: DetHashMap<InstId, SiteObserverPostings>,
    pub(super) unknown_empty_by_prop: DetHashMap<Sym, PidGroupedPostings>,
    pub(super) unknown_empty_dyn_wildcards: PidGroupedPostings,
    pub(super) unknown_empty_unfiltered: PidGroupedPostings,
    pub(super) unknown_empty_any_index_readers: PidGroupedPostings,
    pub(super) all_unknown_empty_readers: PidGroupedPostings,
    pub(super) unknown_escaped_by_prop: DetHashMap<Sym, PidGroupedPostings>,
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
        if Some(pub_func) == self.harness.fid {
            return (publisher.raw() <= PUB_INST_MASK).then_some(HARNESS_PUB_TAG | publisher.raw());
        }
        let pid = *idx.profile_of_func.get(pub_func.index())?;
        if pid == u32::MAX {
            return None;
        }
        if idx.is_user_root_func.get(pub_func.index()) {
            return (publisher.raw() <= PUB_INST_MASK)
                .then_some(USER_ROOT_PUB_TAG | publisher.raw());
        }
        let is_esm_wildcard = matches!(tf.base, TaintBase::LexVar(LEX_ENV_WILDCARD_ID, _))
            && self.links.has_multi_record_esm();
        if is_esm_wildcard && let Some(cid) = self.links.func_class(pub_func) {
            if pid < (1 << 14) && cid.raw() < (1 << 14) {
                return Some(LEX_CLASS_PUB_TAG | (pid << 14) | cid.raw());
            }
            return idx.intern_overflow_case3_pub(pid, Some(cid), 0, false);
        }
        if !is_esm_wildcard && (pid as usize) < idx.num_profiles {
            let cur_epoch = idx.tainted_uc_epoch.get();
            if let Some(&(ep, cached)) = idx.pid_pub_scope_memo.borrow().get(pid as usize)
                && ep == cur_epoch
            {
                return cached;
            }
            let ans = if let Some(uc_roots) = idx.pid_user_call_roots.get(&pid) {
                let tainted = idx.tainted_user_roots.borrow();
                let active_cnt = uc_roots
                    .iter()
                    .filter(|&&ri| tainted.get(ri as usize))
                    .count() as u32;
                drop(tainted);
                if pid < (1 << 20) && uc_roots.len() <= 255 {
                    Some(DYNAMIC_USER_CALL_PUB_TAG | (pid << 8) | active_cnt)
                } else {
                    // Intern `(pid, None, active_cnt, false)` under disjoint `0x9000_0000` so `GlobalLane`
                    // neither saturates/deduplicates across the `255 -> 256` boundary nor drops
                    // publications (`GlobalLane::publish` treats `None` as zero valid readers).
                    idx.intern_overflow_case3_pub(pid, None, active_cnt, false)
                }
            } else if pid < 0x1000_0000 {
                Some(pid)
            } else {
                idx.intern_overflow_case3_pub(pid, None, 0, false)
            };
            if let Some(slot) = idx.pid_pub_scope_memo.borrow_mut().get_mut(pid as usize) {
                *slot = (cur_epoch, ans);
            }
            return ans;
        }
        if pid < 0x1000_0000 {
            Some(pid)
        } else {
            idx.intern_overflow_case3_pub(pid, None, 0, false)
        }
    }

    #[inline]
    pub(super) fn projected_escaped_wildcard_site(
        &self,
        site: InstId,
        fact_id: FactId,
        tf: &TaintFact,
    ) -> Option<InstId> {
        if self.in_path_replay
            || self.disable_sparse_for_test
            || !self.config.follow_returns_past_seeds
            || is_escaped_wildcard_site(site)
            || self.is_env_alloc_site(site)
            || self.is_variadic_args_site(site)
            || !self.site_may_reach_unknown(site)
        {
            return None;
        }
        match self.links.inst_func(self.module, site) {
            None => Some(ESCAPED_SITE_WILDCARD_ID),
            Some(owner) if Some(owner) == self.harness.fid => Some(ESCAPED_SITE_WILDCARD_ID),
            Some(owner) if self.classify_local_site_escape(site) == LocalSiteEscape::Escapes => {
                if !self.state_leave_owner_blocks(owner, fact_id, tf) {
                    Some(ESCAPED_SITE_WILDCARD_ID)
                } else if owner.raw() <= ESCAPED_OWNER_WILDCARD_MASK {
                    Some(InstId::new(ESCAPED_OWNER_WILDCARD_TAG | owner.raw()))
                } else {
                    None
                }
            }
            _ => None,
        }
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
            if let Some(owner) = escaped_wildcard_owner(s) {
                return Some(owner) == self.harness.fid
                    || read_func == owner
                    || idx.func_in_downward_cone(owner, read_func, self.module.functions.len());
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
        let Some(decoded) = idx.decode_scope_key(scope_key) else {
            return false;
        };

        let (pub_pid, req_cid, is_proj_case3_base) = match decoded {
            DecodedScopeKey::HarnessRootEnter { enter_root_idx } => {
                return !idx.is_user_root_func.get(read_func.index())
                    && read_roots.binary_search(&enter_root_idx).is_ok();
            }
            DecodedScopeKey::ActiveUserCallRoot { uc_root_idx } => {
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
                    return rf1 == read_func
                        && obs_idx.is_none_or(|i2| rcfg.inst_reaches_idx(ri1, i2));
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
            DecodedScopeKey::ProjRootBatch { batch_id } => {
                return !idx.is_user_root_func.get(read_func.index())
                    && idx.batch_contains_any_root(batch_id, read_roots);
            }
            DecodedScopeKey::HarnessPub { hc_pub } => {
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
            DecodedScopeKey::UserRootPub { pub_iid } => {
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
                    EntryRoot::Harness { .. } | EntryRoot::UserSelf { .. } | EntryRoot::Direct => {
                        false
                    }
                });
            }
            DecodedScopeKey::ProjCase3Base { pub_pid } => (pub_pid, None, true),
            DecodedScopeKey::Case3Profile { pub_pid, req_cid } => (pub_pid, req_cid, false),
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

        if is_proj_case3_base {
            return false;
        }

        // Subcase 3c: cross-harness `lifecycle_harness` path when `self.harness.fid.is_some()`.
        let Some(hcfg) = idx.harness_cfg.as_ref() else {
            return false;
        };
        if !self.can_state_exit_to_harness(tf) {
            return false;
        }
        let Some(reach3c) = idx.pid_reach3c(hcfg, pub_pid) else {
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

    pub(super) fn idx_allowed_enter_harness_roots(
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

        let Some(decoded) = idx.decode_scope_key(scope_key) else {
            return;
        };
        let is_harness_root_enter = matches!(decoded, DecodedScopeKey::HarnessRootEnter { .. });
        let is_uc_root_enter = matches!(decoded, DecodedScopeKey::ActiveUserCallRoot { .. });
        let is_proj_case3_base = matches!(decoded, DecodedScopeKey::ProjCase3Base { .. });
        let is_proj_root_batch = matches!(decoded, DecodedScopeKey::ProjRootBatch { .. });
        let is_harness_pub = matches!(decoded, DecodedScopeKey::HarnessPub { .. });
        let is_user_root_pub = matches!(decoded, DecodedScopeKey::UserRootPub { .. });
        let enter_root_idx = match decoded {
            DecodedScopeKey::HarnessRootEnter { enter_root_idx } => enter_root_idx,
            _ => 0,
        };
        let uc_root_idx = match decoded {
            DecodedScopeKey::ActiveUserCallRoot { uc_root_idx } => uc_root_idx,
            _ => 0,
        };
        let batch_id = match decoded {
            DecodedScopeKey::ProjRootBatch { batch_id } => batch_id,
            _ => 0,
        };
        let user_root_pub_iid = match decoded {
            DecodedScopeKey::HarnessPub { hc_pub } => hc_pub,
            DecodedScopeKey::UserRootPub { pub_iid } => pub_iid,
            _ => InstId::new(0),
        };
        let user_root_pub_func = is_user_root_pub
            .then(|| self.links.inst_func(module, user_root_pub_iid))
            .flatten();
        let non_root_pub_pid = match decoded {
            DecodedScopeKey::ProjCase3Base { pub_pid }
            | DecodedScopeKey::Case3Profile { pub_pid, .. } => pub_pid,
            _ => u32::MAX,
        };
        let req_cid: Option<ClassId> = match decoded {
            DecodedScopeKey::UserRootPub { .. }
                if matches!(tf.base, TaintBase::LexVar(LEX_ENV_WILDCARD_ID, _))
                    && self.links.has_multi_record_esm() =>
            {
                user_root_pub_func.and_then(|pf| self.links.func_class(pf))
            }
            DecodedScopeKey::Case3Profile { req_cid, .. } => req_cid,
            _ => None,
        };
        let pub_min_pos = if !self.harness.has_entry_order {
            0
        } else if is_harness_root_enter {
            idx.root_entry_pos
                .get(enter_root_idx as usize)
                .copied()
                .unwrap_or(POST_ENTRY_POS)
        } else if is_uc_root_enter {
            POST_ENTRY_POS
        } else if is_proj_root_batch {
            idx.batch_min_pos(batch_id)
        } else if is_harness_pub {
            self.harness
                .entry_call_pos
                .get(&user_root_pub_iid)
                .map_or(POST_ENTRY_POS, |&p| p as u32)
        } else if is_user_root_pub {
            user_root_pub_func
                .and_then(|pf| idx.profile_of_func.get(pf.index()).copied())
                .and_then(|pid| idx.profile_roots.get(pid as usize))
                .and_then(|rs| rs.iter().map(|&ri| idx.root_entry_pos[ri as usize]).min())
                .unwrap_or(0)
        } else {
            idx.profile_roots
                .get(non_root_pub_pid as usize)
                .and_then(|rs| rs.iter().map(|&ri| idx.root_entry_pos[ri as usize]).min())
                .unwrap_or(POST_ENTRY_POS)
        };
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

        let mut flat_slices: Vec<(&[CandInst], DescFilter<'_>)> = Vec::with_capacity(1);
        let mut grouped_buckets: Vec<&PidGroupedPostings> = Vec::with_capacity(6);
        match &tf.base {
            TaintBase::Global(sym) => {
                if let Some(p) = idx.global_by_sym.get(sym)
                    && !p.is_empty()
                {
                    grouped_buckets.push(p);
                }
                if !idx.dyn_global_insts.is_empty() {
                    grouped_buckets.push(&idx.dyn_global_insts);
                }
                if is_context_sym(*sym) {
                    if !idx.reactive_context_insts.is_empty() {
                        grouped_buckets.push(&idx.reactive_context_insts);
                    }
                } else if is_domain_0_sym(*sym) {
                    if !idx.reactive_domain_0_insts.is_empty() {
                        grouped_buckets.push(&idx.reactive_domain_0_insts);
                    }
                } else if is_domain_1_sym(*sym) && !idx.reactive_domain_1_insts.is_empty() {
                    grouped_buckets.push(&idx.reactive_domain_1_insts);
                }
            }
            TaintBase::ModuleVar(cid, slot) => {
                if let Some(p) = idx.modvar_by_slot.get(&(*cid, *slot))
                    && !p.is_empty()
                {
                    grouped_buckets.push(p);
                }
            }
            TaintBase::LexVar(_, slot) => {
                if let Some(p) = idx.lexvar_by_slot.get(slot)
                    && !p.is_empty()
                {
                    grouped_buckets.push(p);
                }
            }
            TaintBase::Heap(HeapKey::Unknown) => match tf.fields.elements().first() {
                Some(&FieldKey::Named(prop)) => {
                    if let Some(p) = idx.unknown_empty_by_prop.get(&prop)
                        && !p.is_empty()
                    {
                        grouped_buckets.push(p);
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
                let push_unk_esc = if is_escaped_wildcard_site(*site) {
                    true
                } else {
                    if let Some(sp) = idx.heap_by_site.get(site) {
                        match tf.fields.elements().first() {
                            Some(&FieldKey::Named(prop)) => {
                                if let Some(p) = sp.by_prop.get(&prop)
                                    && !p.is_empty()
                                {
                                    grouped_buckets.push(p);
                                }
                                if !sp.unfiltered.is_empty() {
                                    grouped_buckets.push(&sp.unfiltered);
                                }
                                if !is_synthetic_slot_sym(prop) && !sp.dyn_wildcards.is_empty() {
                                    grouped_buckets.push(&sp.dyn_wildcards);
                                }
                            }
                            Some(FieldKey::AnyIndex) => {
                                if !sp.any_index_readers.is_empty() {
                                    grouped_buckets.push(&sp.any_index_readers);
                                }
                            }
                            None | Some(FieldKey::AnyDynamic) => {
                                if !sp.all_readers.is_empty() {
                                    grouped_buckets.push(&sp.all_readers);
                                }
                            }
                        }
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
                            && self
                                .projected_escaped_wildcard_site(*site, fact_id, tf)
                                .is_none()
                    }
                };
                if push_unk_esc {
                    match tf.fields.elements().first() {
                        Some(&FieldKey::Named(prop)) => {
                            if let Some(p) = idx.unknown_escaped_by_prop.get(&prop)
                                && !p.is_empty()
                            {
                                grouped_buckets.push(p);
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
        if flat_slices.is_empty() && grouped_buckets.is_empty() {
            #[cfg(not(debug_assertions))]
            return;
            #[cfg(debug_assertions)]
            if idx.active_funcs_count > 64 {
                return;
            }
        }
        let cand_uc = self.resolve_cand_uc_set(idx, decoded, user_root_pub_func);
        let track_user_seeded = cand_uc.as_ref().is_some_and(|c| c.count > 0);
        let n_funcs = module.functions.len();
        let is_site_heap = matches!(tf.base, TaintBase::Heap(HeapKey::Site { .. }));
        let mut entry_seeded_new: Vec<(FuncId, u32)> = Vec::new();
        let mut user_seeded_readers: Vec<FuncId> = Vec::new();
        let eff_pos_for_pid = |rpid: u32| -> u32 {
            if !self.harness.has_entry_order {
                0
            } else if is_proj_root_batch {
                idx.batch_eff_pos_for_pid(batch_id, rpid)
            } else {
                pub_min_pos
            }
        };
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
            TaintBase::Heap(HeapKey::Site { site, .. }) if is_escaped_wildcard_site(site) => true,
            TaintBase::Heap(HeapKey::Unknown) => {
                !self.suppress_empty_heap_wildcard()
                    && !matches!(*self.oracle.borrow(), crate::oracle::Oracle::Rung0(_))
            }
            _ => false,
        };
        let min_seeded_slice = idx.min_seeded_pos.borrow();
        let mut already_obs_uc_pids: Vec<u32> = Vec::new();
        #[cfg(debug_assertions)]
        let mut pre_delivered_pids: Option<FuncBitSet> = None;
        if !flat_slices.is_empty() || !grouped_buckets.is_empty() {
            let local_only_owner: Option<FuncId> = match tf.base {
                TaintBase::Heap(HeapKey::Site { site, .. }) if !is_escaped_wildcard_site(site) => {
                    self.links.inst_func(module, site).filter(|&owner| {
                        Some(owner) != self.harness.fid
                            && self.classify_local_site_escape(site) != LocalSiteEscape::Escapes
                    })
                }
                _ => None,
            };

            let mut reachable_pids = if let Some(owner) = local_only_owner {
                let mut pids = FuncBitSet::new(idx.num_profiles);
                if let Some(&owner_pid) = idx.profile_of_func.get(owner.index())
                    && (owner_pid as usize) < idx.num_profiles
                {
                    let owner_reachable = if idx.is_user_root_func.get(owner.index()) {
                        if is_harness_root_enter || is_proj_root_batch || is_harness_pub {
                            false
                        } else if is_uc_root_enter {
                            matches!(
                                idx.roots.get(uc_root_idx as usize),
                                Some(&EntryRoot::UserCall { root_func, .. }) if root_func == owner
                            )
                        } else if is_user_root_pub {
                            user_root_pub_func == Some(owner)
                        } else {
                            let o_roots = &idx.profile_roots[owner_pid as usize];
                            idx.profile_roots
                                .get(non_root_pub_pid as usize)
                                .is_some_and(|pub_roots| {
                                    pub_roots.iter().any(|&r1| {
                                        idx.is_root_active(r1) && o_roots.binary_search(&r1).is_ok()
                                    })
                                })
                                || idx.pid_user_call_roots.get(&non_root_pub_pid).is_some_and(
                                    |uc_roots| {
                                        uc_roots.iter().any(|&r1| {
                                            idx.is_root_active(r1)
                                                && matches!(
                                                    idx.roots[r1 as usize],
                                                    EntryRoot::UserCall { root_func, .. } if root_func == owner
                                                )
                                        })
                                    },
                                )
                        }
                    } else {
                        self.can_reach_observer(idx, scope_key, InstId::new(0), owner, fact_id, tf)
                    };
                    if owner_reachable {
                        let _ = pids.set(owner_pid as usize);
                    }
                }
                pids
            } else if is_harness_root_enter {
                idx.pids_of_root_bits
                    .get(enter_root_idx as usize)
                    .cloned()
                    .unwrap_or_else(|| FuncBitSet::new(idx.num_profiles))
            } else if is_proj_case3_base {
                idx.case3_base_pids(non_root_pub_pid)
                    .map_or_else(|| FuncBitSet::new(idx.num_profiles), |rc| (*rc).clone())
            } else if is_proj_root_batch {
                idx.batch_pids_bits(batch_id)
            } else if is_harness_pub {
                if let Some(hcfg) = idx.harness_cfg.as_ref() {
                    let allowed_id = self.fact_allowed_enter_roots_id(idx, tf);
                    if let Some(b_id) = self.resolve_hpub_proj_batch(
                        idx,
                        hcfg,
                        user_root_pub_iid,
                        allowed_id,
                        None,
                        n_funcs,
                    ) {
                        idx.batch_pids_bits(b_id as usize)
                    } else {
                        FuncBitSet::new(idx.num_profiles)
                    }
                } else {
                    FuncBitSet::new(idx.num_profiles)
                }
            } else if is_uc_root_enter || is_user_root_pub {
                let mut pids = FuncBitSet::new(idx.num_profiles);
                let mut marked_roots = FuncBitSet::new(idx.roots.len());
                let mark_pid = |p: u32, bs: &mut FuncBitSet| {
                    if (p as usize) < idx.num_profiles {
                        let _ = bs.set(p as usize);
                    }
                };
                let mark_root = |r: u32, m_roots: &mut FuncBitSet, bs: &mut FuncBitSet| {
                    if m_roots.set(r as usize)
                        && let Some(rb) = idx.pids_of_root_bits.get(r as usize)
                    {
                        bs.or_with(rb);
                    }
                };
                if is_uc_root_enter {
                    if let Some(&EntryRoot::UserCall {
                        root_func: rf1,
                        r_idx: ri1,
                        ..
                    }) = idx.roots.get(uc_root_idx as usize)
                    {
                        mark_root(uc_root_idx, &mut marked_roots, &mut pids);
                        if let Some(&rf_pid) = idx.profile_of_func.get(rf1.index()) {
                            mark_pid(rf_pid, &mut pids);
                        }
                        if let Some(rcfg) = idx.user_root_cfgs.get(&rf1)
                            && let Some(sibs) = idx.user_call_roots_of_func.get(&rf1)
                        {
                            for &(r2, _, ri2) in sibs.iter() {
                                if !marked_roots.get(r2 as usize) && rcfg.inst_reaches_idx(ri1, ri2)
                                {
                                    mark_root(r2, &mut marked_roots, &mut pids);
                                }
                            }
                        }
                    }
                } else if let Some(pub_func) = user_root_pub_func {
                    if let Some(&pf_pid) = idx.profile_of_func.get(pub_func.index()) {
                        mark_pid(pf_pid, &mut pids);
                    }
                    if let Some(rcfg) = idx.user_root_cfgs.get(&pub_func)
                        && let Some(uc_list) = idx.user_call_roots_of_func.get(&pub_func)
                    {
                        let pub_idx = rcfg.inst_idx(user_root_pub_iid);
                        for &(r2, r_call, r_idx) in uc_list.iter() {
                            if user_root_pub_iid == r_call
                                || pub_idx.is_none_or(|i1| rcfg.inst_reaches_idx(i1, r_idx))
                            {
                                mark_root(r2, &mut marked_roots, &mut pids);
                            }
                        }
                    }
                }
                pids
            } else {
                let mut pids = idx
                    .case3_base_pids(non_root_pub_pid)
                    .map_or_else(|| FuncBitSet::new(idx.num_profiles), |rc| (*rc).clone());
                if let Some(hcfg) = idx.harness_cfg.as_ref()
                    && idx
                        .pid_harness_h_indices
                        .get(non_root_pub_pid as usize)
                        .is_some_and(|s| !s.is_empty())
                    && self.can_state_exit_to_harness(tf)
                {
                    let allowed_id = self.fact_allowed_enter_roots_id(idx, tf);
                    if let Some(b_id) = self.resolve_3c_proj_batch(
                        idx,
                        hcfg,
                        allowed_id,
                        non_root_pub_pid,
                        None,
                        n_funcs,
                    ) {
                        idx.or_batch_pids_into(b_id as usize, &mut pids);
                    }
                }
                pids
            };

            if local_only_owner.is_none()
                && !reachable_pids.is_empty()
                && let TaintBase::Heap(HeapKey::Site { site, .. }) = tf.base
                && site != ESCAPED_SITE_WILDCARD_ID
            {
                if let Some(owner) = escaped_wildcard_owner(site) {
                    if Some(owner) != self.harness.fid {
                        reachable_pids.and_with(&idx.downward_pids_bits_of(owner, n_funcs));
                    }
                } else if let Some(owner) = self.links.inst_func(module, site)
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
            }

            let mut entry_seeded_idx: Option<DetHashMap<FuncId, usize>> = None;
            let push_entry_seeded =
                |rf: FuncId,
                 eff_pos: u32,
                 list: &mut Vec<(FuncId, u32)>,
                 map: &mut Option<DetHashMap<FuncId, usize>>| {
                    if let Some(m) = map.as_mut() {
                        if let Some(&pos) = m.get(&rf) {
                            list[pos].1 = list[pos].1.min(eff_pos);
                        } else {
                            let pos = list.len();
                            m.insert(rf, pos);
                            list.push((rf, eff_pos));
                        }
                    } else if let Some(slot) = list.iter_mut().find(|(f, _)| *f == rf) {
                        slot.1 = slot.1.min(eff_pos);
                    } else if list.len() >= 16 {
                        let mut m = DetHashMap::default();
                        for (idx_i, &(f, _)) in list.iter().enumerate() {
                            m.insert(f, idx_i);
                        }
                        m.insert(rf, list.len());
                        list.push((rf, eff_pos));
                        *map = Some(m);
                    } else {
                        list.push((rf, eff_pos));
                    }
                };

            if req_cid.is_none() && !reachable_pids.is_empty() {
                let is_sticky = is_sticky_subsumer_chain(&tf.fields);
                let mut lowered_sticky_pids: Vec<(u32, u32, usize)> = Vec::new();
                let mut deliv_map = idx.fact_delivery.borrow_mut();
                if let Some(st) = deliv_map.get_mut(&fact_id.0) {
                    #[cfg(debug_assertions)]
                    if idx.active_funcs_count <= 64 {
                        pre_delivered_pids = Some(st.delivered_pids.clone());
                    }
                    let need_entry_order_check = self.harness.has_entry_order
                        && pub_min_pos < POST_ENTRY_POS
                        && !st.obs_pid_funcs.is_empty();
                    if !st.observer_pids.is_empty() && (need_entry_order_check || track_user_seeded)
                    {
                        reachable_pids.for_each_in(&st.observer_pids, |pid| {
                            if need_entry_order_check
                                && let Some((prev_pos, funcs)) =
                                    st.obs_pid_funcs.get_mut(&(pid as u32))
                                && pub_min_pos < *prev_pos
                            {
                                let eff_pos = eff_pos_for_pid(pid as u32);
                                if eff_pos < *prev_pos {
                                    *prev_pos = eff_pos;
                                    if is_sticky {
                                        lowered_sticky_pids.push((
                                            pid as u32,
                                            eff_pos,
                                            funcs.len(),
                                        ));
                                    }
                                    for &rf in funcs.iter() {
                                        if min_seeded_slice
                                            .get(rf.index())
                                            .is_some_and(|&cur| eff_pos < cur)
                                        {
                                            push_entry_seeded(
                                                rf,
                                                eff_pos,
                                                &mut entry_seeded_new,
                                                &mut entry_seeded_idx,
                                            );
                                        }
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
                drop(deliv_map);
                if !lowered_sticky_pids.is_empty() {
                    self.lower_sticky_obs_pos(idx, tf, &lowered_sticky_pids);
                }
                if !reachable_pids.is_empty() {
                    #[cfg(debug_assertions)]
                    let pre_deliv_arg =
                        (idx.active_funcs_count <= 64).then_some(&mut pre_delivered_pids);
                    #[cfg(not(debug_assertions))]
                    let pre_deliv_arg: Option<&mut Option<FuncBitSet>> = None;
                    self.apply_sticky_subsumption(
                        idx,
                        tf,
                        pub_min_pos,
                        eff_pos_for_pid,
                        &min_seeded_slice,
                        |rf, ep| {
                            push_entry_seeded(rf, ep, &mut entry_seeded_new, &mut entry_seeded_idx);
                        },
                        track_user_seeded.then_some(&mut already_obs_uc_pids),
                        &mut reachable_pids,
                        pre_deliv_arg,
                    );
                }
            }

            if !reachable_pids.is_empty() {
                let mut reachable_pid_list: Vec<u32> = Vec::new();
                if grouped_buckets
                    .iter()
                    .any(|b| b.pids.len() > DIRECT_BITSET_PID_THRESHOLD)
                {
                    reachable_pids.for_each_set(|pid| reachable_pid_list.push(pid as u32));
                }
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
                            let cand_pid = idx
                                .profile_of_func
                                .get(read_func.index())
                                .copied()
                                .unwrap_or(u32::MAX);
                            if let Some(obs_bs) = new_obs_pids.as_mut()
                                && (cand_pid as usize) < idx.num_profiles
                                && !idx.is_user_root_pid.get(cand_pid as usize)
                            {
                                let _ = obs_bs.set(cand_pid as usize);
                                if self.harness.has_entry_order {
                                    let funcs = new_obs_funcs.entry(cand_pid).or_default();
                                    if funcs.last() != Some(&read_func) {
                                        funcs.push(read_func);
                                    }
                                }
                            }
                            if self.harness.has_entry_order {
                                let eff_pos = eff_pos_for_pid(cand_pid);
                                if min_seeded_slice
                                    .get(read_func.index())
                                    .is_some_and(|&cur| eff_pos < cur)
                                {
                                    push_entry_seeded(
                                        read_func,
                                        eff_pos,
                                        &mut entry_seeded_new,
                                        &mut entry_seeded_idx,
                                    );
                                }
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
                    if bucket.pids.len() <= DIRECT_BITSET_PID_THRESHOLD {
                        bucket.for_each_in_bitset(&reachable_pids, |items| {
                            for &(func, iid) in items {
                                visit_cand(func, iid, None);
                            }
                        });
                    } else {
                        bucket.for_each_matching_pid(&reachable_pid_list, |items| {
                            for &(func, iid) in items {
                                visit_cand(func, iid, None);
                            }
                        });
                    }
                }
                if let Some(obs_bs) = new_obs_pids {
                    let mut newly_delivered = reachable_pids;
                    newly_delivered.and_not_with(&idx.is_user_root_pid);
                    if !newly_delivered.is_empty() {
                        let record_sticky = is_sticky_subsumer_chain(&tf.fields);
                        let mut sticky_obs_entries: Vec<(u32, u32, Box<[FuncId]>)> = Vec::new();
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
                                    let ep = eff_pos_for_pid(pid as u32);
                                    let boxed = funcs.into_boxed_slice();
                                    if record_sticky {
                                        sticky_obs_entries.push((pid as u32, ep, boxed.clone()));
                                    }
                                    st.obs_pid_funcs.insert(pid as u32, (ep, boxed));
                                }
                            });
                        }
                        drop(deliv_map);
                        if record_sticky {
                            self.record_sticky_delivery(
                                idx,
                                tf,
                                &newly_delivered,
                                &obs_bs,
                                &sticky_obs_entries,
                            );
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
                    if self
                        .projected_escaped_wildcard_site(site, fact_id, tf)
                        .is_some() =>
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
                            && site_cands.is_none_or(|cs| cs.all_iids.binary_search(&iid).is_err())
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
            entry_seeded_new,
            cand_uc.as_deref(),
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
        let Some(wild_site) = self.projected_escaped_wildcard_site(site, fact_id, tf) else {
            return;
        };
        self.ensure_channel_observer_index(module);
        let idx_borrow = self.channel_observer_index.borrow();
        let Some(idx) = idx_borrow.as_ref() else {
            return;
        };
        let Some(decoded) = idx.decode_scope_key(scope_key) else {
            return;
        };
        let n_funcs = module.functions.len();
        let owner_opt = escaped_wildcard_owner(wild_site);
        let proj_key = (wild_site, tf.fields.clone());
        let mk_proj_fact = || {
            Fact::of(TaintFact {
                base: TaintBase::Heap(HeapKey::weak(wild_site)),
                fields: tf.fields.clone(),
            })
        };
        let non_root_pub_pid = match decoded {
            DecodedScopeKey::HarnessRootEnter { .. }
            | DecodedScopeKey::ActiveUserCallRoot { .. }
            | DecodedScopeKey::ProjCase3Base { .. }
            | DecodedScopeKey::ProjRootBatch { .. } => return,
            DecodedScopeKey::HarnessPub { hc_pub } => {
                if let Some(hcfg) = idx.harness_cfg.as_ref() {
                    let allowed_id = self.fact_allowed_enter_roots_id(idx, tf);
                    if let Some(batch_id) = self
                        .resolve_hpub_proj_batch(idx, hcfg, hc_pub, allowed_id, owner_opt, n_funcs)
                        && batch_id <= 0x0FFF_FFFF
                    {
                        let b_scope = PROJ_ROOT_BATCH_TAG | batch_id;
                        if !idx.is_proj_scope_subsumed(wild_site, &tf.fields, b_scope)
                            && idx.mark_proj_scope(proj_key, b_scope)
                        {
                            out.push((mk_proj_fact(), b_scope));
                        }
                    }
                }
                return;
            }
            DecodedScopeKey::UserRootPub { .. } => {
                if !idx.is_proj_scope_subsumed(wild_site, &tf.fields, scope_key)
                    && idx.mark_proj_scope(proj_key, scope_key)
                {
                    out.push((mk_proj_fact(), scope_key));
                }
                return;
            }
            DecodedScopeKey::Case3Profile { pub_pid, .. } => pub_pid,
        };
        let has_user_roots = !idx.user_root_cfgs.is_empty();
        if let Some(c3_scope) = idx.case3_proj_scope_for_pid(non_root_pub_pid, has_user_roots) {
            if !idx.is_proj_scope_emitted(&proj_key, c3_scope)
                && !idx.is_proj_scope_subsumed(wild_site, &tf.fields, c3_scope)
            {
                let owner_ok = owner_opt.is_none_or(|owner| {
                    let down_pids = idx.downward_pids_bits_of(owner, n_funcs);
                    idx.case3_base_pids(non_root_pub_pid)
                        .is_some_and(|bp| idx.case3_base_reaches_owner(&bp, owner, &down_pids))
                });
                if owner_ok && idx.mark_proj_scope(proj_key.clone(), c3_scope) {
                    out.push((mk_proj_fact(), c3_scope));
                }
            }
        } else if let Some(pub_roots) = idx.profile_roots.get(non_root_pub_pid as usize) {
            let owner_down = owner_opt.map(|o| (o, idx.downward_pids_bits_of(o, n_funcs)));
            for &r1 in pub_roots.iter() {
                if r1 <= HARNESS_ROOT_MASK
                    && (!has_user_roots || idx.is_root_active(r1))
                    && !idx.is_proj_root_emitted(&proj_key, r1)
                    && !idx.is_proj_root_subsumed(wild_site, &tf.fields, r1)
                    && idx.root_reaches_owner(r1, owner_down.as_ref(), n_funcs)
                    && idx.mark_proj_root(&proj_key, r1)
                {
                    let tag = if has_user_roots
                        && matches!(idx.roots[r1 as usize], EntryRoot::UserCall { .. })
                    {
                        ACTIVE_USER_CALL_ROOT_TAG
                    } else {
                        HARNESS_ROOT_ENTER_TAG
                    };
                    out.push((mk_proj_fact(), tag | r1));
                }
            }
        }
        if let Some(hcfg) = idx.harness_cfg.as_ref()
            && idx
                .pid_harness_h_indices
                .get(non_root_pub_pid as usize)
                .is_some_and(|s| !s.is_empty())
            && self.can_state_exit_to_harness(tf)
        {
            let allowed_id = self.fact_allowed_enter_roots_id(idx, tf);
            if let Some(batch_id) = self.resolve_3c_proj_batch(
                idx,
                hcfg,
                allowed_id,
                non_root_pub_pid,
                owner_opt,
                n_funcs,
            ) && batch_id <= 0x0FFF_FFFF
            {
                let b_scope = PROJ_ROOT_BATCH_TAG | batch_id;
                if !idx.is_proj_scope_subsumed(wild_site, &tf.fields, b_scope)
                    && idx.mark_proj_scope(proj_key, b_scope)
                {
                    out.push((mk_proj_fact(), b_scope));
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
                || ((ci.flags & CALL_REACTIVE) != 0
                    && (ci.reactive_mask
                        & (REACTIVE_DECLARE_WATCH
                            | REACTIVE_FOREACH_UPDATE
                            | REACTIVE_LAZY_CREATE))
                        != 0)
        })
    }
}
