//! Sound monotone global-channel sticky-prefix subsumption (`StickyPrefixDelivery`
//! and wildcard projection scope/root subsumption) plus epoch-memoized `UserCall`
//! candidate root bitsets (`CandUcSet`) for [`ChannelObserverIndex`] (`#99`, `N20`).

use std::cell::RefCell;
use std::rc::Rc;

use abcd_analysis::dataflow::heap::{FieldChain, FieldKey};
use abcd_ir::{ClassId, FuncId, InstId, Sym};

use crate::fact::{HeapKey, TaintBase, TaintFact};

use super::channel::{
    ChannelObserverIndex, DecodedScopeKey, EntryRoot, POST_ENTRY_POS, is_escaped_wildcard_site,
};
use super::lex_env::is_synthetic_slot_sym;
use super::{DetHashMap, DetHashSet, FuncBitSet, TaintProblem};

/// Compact hashable key for monotone global channel bases (`req_cid.is_none()`),
/// normalizing `HeapKey::Site { site, weak: _ }` to `site` because every fact
/// admitted to `GlobalLane` is certified free of `D5` strong kills (`#99`, `N20`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum ChannelBaseKey {
    Global(Sym),
    ModuleVar(ClassId, u32),
    LexVar(u32, u16),
    HeapUnknown,
    HeapSite(InstId),
}

impl ChannelBaseKey {
    #[inline]
    pub(super) fn from_taint_base(base: &TaintBase) -> Option<Self> {
        match *base {
            TaintBase::Local(_) => None,
            TaintBase::Global(sym) => Some(Self::Global(sym)),
            TaintBase::ModuleVar(cid, slot) => Some(Self::ModuleVar(cid, slot)),
            TaintBase::LexVar(eid, slot) => Some(Self::LexVar(eid, slot)),
            TaintBase::Heap(HeapKey::Unknown) => Some(Self::HeapUnknown),
            TaintBase::Heap(HeapKey::Site { site, .. }) => Some(Self::HeapSite(site)),
        }
    }
}

/// Whether `base` is a synthetic wildcard heap base (`HeapKey::Unknown`,
/// `ESCAPED_SITE_WILDCARD_ID`, or `ESCAPED_OWNER_WILDCARD_TAG`) that never matches
/// `operand_matches_fact` directly as `SinkHit.fact`.
#[inline]
pub(super) fn is_wildcard_heap_base(base: ChannelBaseKey) -> bool {
    matches!(base, ChannelBaseKey::HeapUnknown)
        || matches!(base, ChannelBaseKey::HeapSite(s) if is_escaped_wildcard_site(s))
}

/// Whether `fields` is a non-empty chain ending with sticky Kleene-plus
/// [`FieldKey::AnyDynamic`].
#[inline]
pub(super) fn is_sticky_subsumer_chain(fields: &FieldChain) -> bool {
    !fields.is_empty() && fields.elements().last() == Some(&FieldKey::AnyDynamic)
}

/// Smallest index `k` (`0..=elems.len()`) such that every element in `&elems[k..]`
/// is NOT a synthetic slot (`$lexN` or `#private`). Returns `elems.len()` when
/// `elems.last()` is synthetic, ensuring synthetic-slot tails are never subsumed.
#[inline]
pub(super) fn earliest_non_synthetic_tail_idx(elems: &[FieldKey]) -> usize {
    let mut k = elems.len();
    while k > 0 {
        if matches!(elems[k - 1], FieldKey::Named(s) if is_synthetic_slot_sym(s)) {
            break;
        }
        k -= 1;
    }
    k
}

#[inline]
fn build_sticky_prefix(elems: &[FieldKey], m: usize) -> FieldChain {
    let mut cp = FieldChain::new();
    for &fk in &elems[..m] {
        cp = cp.pushed(fk, usize::MAX);
    }
    cp.pushed(FieldKey::AnyDynamic, usize::MAX)
}

/// Per-`(ChannelBaseKey, sticky_prefix)` non-`UserRoot` profile delivery state (`#99`).
pub(super) struct StickyPrefixDelivery {
    /// Non-`UserRoot` profiles delivered at any entry-order position.
    pub(super) any_pos_pids: FuncBitSet,
    /// Non-`UserRoot` profiles that had `>= 1` direct observer.
    pub(super) observer_pids: FuncBitSet,
    /// Maximum guaranteed entry-order position across `obs_pid_funcs` (`0` when empty
    /// or `!has_entry_order`), enabling `O(1)` skip when `pub_min_pos >= max_obs_pos`.
    pub(super) max_obs_pos: u32,
    /// Per-observer-profile `(guaranteed_eff_pos, observer_funcs)` table matching
    /// `FactChannelDelivery::obs_pid_funcs` so later subsumed publications at earlier
    /// `eff_pos < POST_ENTRY_POS` lower `min_seeded_pos` and reopen unbalanced exits.
    pub(super) obs_pid_funcs: DetHashMap<u32, (u32, Box<[FuncId]>)>,
}

pub(super) type StickyDeliveryMap =
    RefCell<DetHashMap<(ChannelBaseKey, FieldChain), StickyPrefixDelivery>>;

/// Precomputed bitset of untainted `EntryRoot::UserCall` roots reachable from a
/// global-channel publisher at a fixed `tainted_uc_epoch` (`#99`, `N20`).
pub(super) struct CandUcSet {
    pub(super) bits: FuncBitSet,
    pub(super) count: usize,
}

pub(super) type CandUcMemo = RefCell<DetHashMap<(u8, u32, u32), Rc<CandUcSet>>>;

impl ChannelObserverIndex {
    #[inline]
    pub(super) fn bump_tainted_uc_epoch(&self) {
        let next = self.tainted_uc_epoch.get().wrapping_add(1);
        if next == u32::MAX {
            self.pid_pub_scope_memo.borrow_mut().fill((u32::MAX, None));
            self.tainted_uc_epoch.set(0);
        } else {
            self.tainted_uc_epoch.set(next);
        }
    }

    #[inline]
    pub(super) fn is_pid_bitset_subset(&self, sub: &FuncBitSet, sup: &FuncBitSet) -> bool {
        let mut scratch = self.pid_subset_scratch.borrow_mut();
        scratch.or_with(&self.all_pids_bits);
        scratch.and_with(sub);
        scratch.and_not_with(sup);
        scratch.is_empty()
    }

    pub(super) fn is_proj_scope_subsumed(
        &self,
        wild_site: InstId,
        fields: &FieldChain,
        target_scope: u32,
    ) -> bool {
        let elems = fields.elements();
        let n = elems.len();
        if n == 0 {
            return false;
        }
        let sticky_batch_id = if self.user_root_cfgs.is_empty()
            && self
                .sticky_bases
                .borrow()
                .contains(&ChannelBaseKey::HeapSite(wild_site))
            && let Some(DecodedScopeKey::ProjRootBatch { batch_id }) =
                self.decode_scope_key(target_scope)
        {
            Some(batch_id)
        } else {
            None
        };
        let first_non_synth_tail = earliest_non_synthetic_tail_idx(elems);
        for m in first_non_synth_tail..n {
            if m + 1 == n && elems[m] == FieldKey::AnyDynamic {
                continue;
            }
            let cp = build_sticky_prefix(elems, m);
            if cp == *fields {
                continue;
            }
            if self.is_proj_scope_emitted(&(wild_site, cp.clone()), target_scope) {
                return true;
            }
            if let Some(batch_id) = sticky_batch_id
                && let Some(sub) = self
                    .sticky_delivery
                    .borrow()
                    .get(&(ChannelBaseKey::HeapSite(wild_site), cp))
                && let Some(batch) = self.proj_root_batches.borrow().get(batch_id)
                && (batch.min_pos >= POST_ENTRY_POS || batch.min_pos >= sub.max_obs_pos)
                && self.is_pid_bitset_subset(&batch.pids_bits, &sub.any_pos_pids)
            {
                return true;
            }
        }
        false
    }

    pub(super) fn is_proj_root_subsumed(
        &self,
        wild_site: InstId,
        fields: &FieldChain,
        root_idx: u32,
    ) -> bool {
        let elems = fields.elements();
        let n = elems.len();
        if n == 0 {
            return false;
        }
        let first_non_synth_tail = earliest_non_synthetic_tail_idx(elems);
        for m in first_non_synth_tail..n {
            if m + 1 == n && elems[m] == FieldKey::AnyDynamic {
                continue;
            }
            let cp = build_sticky_prefix(elems, m);
            if cp != *fields && self.is_proj_root_emitted(&(wild_site, cp), root_idx) {
                return true;
            }
        }
        false
    }
}

impl<'m> TaintProblem<'m> {
    pub(super) fn record_sticky_delivery(
        &self,
        idx: &ChannelObserverIndex,
        tf: &TaintFact,
        newly_delivered: &FuncBitSet,
        obs_bs: &FuncBitSet,
        new_obs_entries: &[(u32, u32, Box<[FuncId]>)],
    ) {
        if newly_delivered.is_empty() || !is_sticky_subsumer_chain(&tf.fields) {
            return;
        }
        let Some(base_key) = ChannelBaseKey::from_taint_base(&tf.base) else {
            return;
        };
        idx.sticky_bases.borrow_mut().insert(base_key);
        let mut map = idx.sticky_delivery.borrow_mut();
        let entry =
            map.entry((base_key, tf.fields.clone()))
                .or_insert_with(|| StickyPrefixDelivery {
                    any_pos_pids: FuncBitSet::new(idx.num_profiles),
                    observer_pids: FuncBitSet::new(idx.num_profiles),
                    max_obs_pos: 0,
                    obs_pid_funcs: DetHashMap::default(),
                });
        entry.any_pos_pids.or_with(newly_delivered);
        entry.observer_pids.or_with(obs_bs);
        if self.harness.has_entry_order && !new_obs_entries.is_empty() {
            for (pid, ep, funcs) in new_obs_entries {
                match entry.obs_pid_funcs.get_mut(pid) {
                    None => {
                        entry.max_obs_pos = entry.max_obs_pos.max(*ep);
                        entry.obs_pid_funcs.insert(*pid, (*ep, funcs.clone()));
                    }
                    Some((prev_ep, prev_funcs)) => {
                        if **prev_funcs == **funcs {
                            if *ep < *prev_ep {
                                *prev_ep = *ep;
                            }
                        } else if funcs.iter().all(|f| prev_funcs.binary_search(f).is_ok()) {
                            // Existing superset keeps its guaranteed bound.
                        } else {
                            let mut merged = Vec::with_capacity(prev_funcs.len() + funcs.len());
                            merged.extend_from_slice(prev_funcs);
                            merged.extend_from_slice(funcs);
                            merged.sort_unstable();
                            merged.dedup();
                            *prev_ep = (*prev_ep).max(*ep);
                            *prev_funcs = merged.into_boxed_slice();
                            entry.max_obs_pos = entry.max_obs_pos.max(*prev_ep);
                        }
                    }
                }
            }
            entry.max_obs_pos = entry
                .obs_pid_funcs
                .values()
                .map(|&(gp, _)| gp)
                .max()
                .unwrap_or(0);
        }
    }

    pub(super) fn lower_sticky_obs_pos(
        &self,
        idx: &ChannelObserverIndex,
        tf: &TaintFact,
        lowered_pids: &[(u32, u32, usize)],
    ) {
        if lowered_pids.is_empty() || !is_sticky_subsumer_chain(&tf.fields) {
            return;
        }
        let Some(base_key) = ChannelBaseKey::from_taint_base(&tf.base) else {
            return;
        };
        let mut map = idx.sticky_delivery.borrow_mut();
        let Some(sub) = map.get_mut(&(base_key, tf.fields.clone())) else {
            return;
        };
        let mut changed = false;
        for &(pid, new_pos, fn_len) in lowered_pids {
            if let Some((gp, funcs)) = sub.obs_pid_funcs.get_mut(&pid)
                && funcs.len() == fn_len
                && new_pos < *gp
            {
                *gp = new_pos;
                changed = true;
            }
        }
        if changed {
            sub.max_obs_pos = sub
                .obs_pid_funcs
                .values()
                .map(|&(gp, _)| gp)
                .max()
                .unwrap_or(0);
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "borrows hot channel reader buffers in place without wrapper allocation"
    )]
    pub(super) fn apply_sticky_subsumption(
        &self,
        idx: &ChannelObserverIndex,
        tf: &TaintFact,
        pub_min_pos: u32,
        eff_pos_for_pid: impl Fn(u32) -> u32,
        min_seeded_slice: &[u32],
        mut push_entry_seeded: impl FnMut(FuncId, u32),
        mut user_uc_out: Option<&mut Vec<u32>>,
        reachable_pids: &mut FuncBitSet,
        mut pre_delivered_pids: Option<&mut Option<FuncBitSet>>,
    ) {
        let Some(base_key) = ChannelBaseKey::from_taint_base(&tf.base) else {
            return;
        };
        if !idx.sticky_bases.borrow().contains(&base_key) {
            return;
        }
        let elems = tf.fields.elements();
        let n = elems.len();
        if n == 0 {
            return;
        }
        let first_non_synth_tail = earliest_non_synthetic_tail_idx(elems);
        if first_non_synth_tail == n {
            return;
        }
        let is_wild = is_wildcard_heap_base(base_key);
        let check_entry_order = self.harness.has_entry_order && pub_min_pos < POST_ENTRY_POS;
        let mut map = idx.sticky_delivery.borrow_mut();
        for m in first_non_synth_tail..n {
            let universal_ok = m + 1 < n && elems[m] == FieldKey::AnyDynamic;
            let wild_ok = is_wild && !(m + 1 == n && elems[m] == FieldKey::AnyDynamic);
            if !universal_ok && !wild_ok {
                continue;
            }
            let cp = build_sticky_prefix(elems, m);
            if cp == tf.fields {
                continue;
            }
            let Some(sub) = map.get_mut(&(base_key, cp)) else {
                continue;
            };
            if check_entry_order && pub_min_pos < sub.max_obs_pos {
                let mut any_lowered = false;
                reachable_pids.for_each_in(&sub.observer_pids, |pid| {
                    if let Some((gp, funcs)) = sub.obs_pid_funcs.get_mut(&(pid as u32))
                        && pub_min_pos < *gp
                    {
                        let eff_pos = eff_pos_for_pid(pid as u32);
                        if eff_pos < *gp {
                            *gp = eff_pos;
                            any_lowered = true;
                            if eff_pos < POST_ENTRY_POS {
                                for &rf in funcs.iter() {
                                    if min_seeded_slice
                                        .get(rf.index())
                                        .is_some_and(|&cur| eff_pos < cur)
                                    {
                                        push_entry_seeded(rf, eff_pos);
                                    }
                                }
                            }
                        }
                    }
                    if let Some(uc_out) = user_uc_out.as_deref_mut() {
                        uc_out.push(pid as u32);
                    }
                });
                if any_lowered {
                    sub.max_obs_pos = sub
                        .obs_pid_funcs
                        .values()
                        .map(|&(gp, _)| gp)
                        .max()
                        .unwrap_or(0);
                }
            } else if let Some(uc_out) = user_uc_out.as_deref_mut() {
                reachable_pids.for_each_in(&sub.observer_pids, |pid| {
                    uc_out.push(pid as u32);
                });
            }
            if let Some(pre_slot) = pre_delivered_pids.as_deref_mut() {
                pre_slot
                    .get_or_insert_with(|| FuncBitSet::new(idx.num_profiles))
                    .or_with(&sub.any_pos_pids);
            }
            reachable_pids.and_not_with(&sub.any_pos_pids);
            if reachable_pids.is_empty() {
                break;
            }
        }
        if let Some(uc_out) = user_uc_out
            && uc_out.len() > 1
        {
            uc_out.sort_unstable();
            uc_out.dedup();
        }
    }

    pub(super) fn resolve_cand_uc_set(
        &self,
        idx: &ChannelObserverIndex,
        decoded: DecodedScopeKey,
        user_root_pub_func: Option<FuncId>,
    ) -> Option<Rc<CandUcSet>> {
        if idx.user_root_cfgs.is_empty() {
            return None;
        }
        let (kind_tag, key_u32) = match decoded {
            DecodedScopeKey::HarnessRootEnter { .. }
            | DecodedScopeKey::ProjRootBatch { .. }
            | DecodedScopeKey::HarnessPub { .. } => return None,
            DecodedScopeKey::ActiveUserCallRoot { uc_root_idx } => (1u8, uc_root_idx),
            DecodedScopeKey::UserRootPub { pub_iid } => {
                let pf = user_root_pub_func?;
                if !idx.user_call_roots_of_func.contains_key(&pf) {
                    return None;
                }
                (2u8, pub_iid.raw())
            }
            DecodedScopeKey::ProjCase3Base { pub_pid }
            | DecodedScopeKey::Case3Profile { pub_pid, .. } => {
                if !idx.pid_user_call_roots.contains_key(&pub_pid) {
                    return None;
                }
                (3u8, pub_pid)
            }
        };
        let epoch = idx.tainted_uc_epoch.get();
        let memo_key = (kind_tag, key_u32, epoch);
        if let Some(cached) = idx.cand_uc_memo.borrow().get(&memo_key) {
            return Some(Rc::clone(cached));
        }

        let mut triggers: Vec<(FuncId, InstId)> = Vec::new();
        match decoded {
            DecodedScopeKey::ActiveUserCallRoot { uc_root_idx } => {
                if let Some(&EntryRoot::UserCall {
                    root_func, r_call, ..
                }) = idx.roots.get(uc_root_idx as usize)
                {
                    triggers.push((root_func, r_call));
                }
            }
            DecodedScopeKey::UserRootPub { pub_iid } => {
                if let Some(pf) = user_root_pub_func {
                    triggers.push((pf, pub_iid));
                }
            }
            DecodedScopeKey::ProjCase3Base { pub_pid }
            | DecodedScopeKey::Case3Profile { pub_pid, .. } => {
                if let Some(uc_roots) = idx.pid_user_call_roots.get(&pub_pid) {
                    let mut seen: DetHashSet<(FuncId, InstId)> =
                        DetHashSet::with_capacity_and_hasher(uc_roots.len(), Default::default());
                    for &ri in uc_roots.iter() {
                        if idx.is_root_active(ri)
                            && let EntryRoot::UserCall {
                                root_func, r_call, ..
                            } = idx.roots[ri as usize]
                            && seen.insert((root_func, r_call))
                        {
                            triggers.push((root_func, r_call));
                        }
                    }
                }
            }
            DecodedScopeKey::HarnessRootEnter { .. }
            | DecodedScopeKey::ProjRootBatch { .. }
            | DecodedScopeKey::HarnessPub { .. } => {}
        }

        let mut bits = FuncBitSet::new(idx.roots.len());
        let mut count = 0usize;
        if !triggers.is_empty() {
            let tainted = idx.tainted_user_roots.borrow();
            for (rf1, tiid) in triggers {
                if let Some(rcfg) = idx.user_root_cfgs.get(&rf1)
                    && let Some(uc_list) = idx.user_call_roots_of_func.get(&rf1)
                {
                    let ti_opt = rcfg.inst_idx(tiid);
                    for &(r2, rc2, ri2) in uc_list.iter() {
                        if !tainted.get(r2 as usize)
                            && (tiid == rc2
                                || ti_opt.is_none_or(|ti| rcfg.inst_reaches_idx(ti, ri2)))
                            && bits.set(r2 as usize)
                        {
                            count += 1;
                        }
                    }
                }
            }
        }

        let rc = Rc::new(CandUcSet { bits, count });
        idx.cand_uc_memo
            .borrow_mut()
            .insert(memo_key, Rc::clone(&rc));
        Some(rc)
    }
}
