//! Sink-corridor precomputation (`S_corridor_safe`), iterative Tarjan Root-SCC
//! `Zero` seeding, Phase-2 unbalanced-return gating, and continuation-observer
//! return pruning (`#99`).

use std::cell::RefCell;
use std::collections::{HashMap, HashSet, VecDeque};
use std::rc::Rc;

use erek_analysis::dataflow::call_base_value;
use erek_analysis::dataflow::heap::{AllocSiteSet, FieldChain, FieldKey};
use erek_analysis::dataflow::ifds::{CallGraphOracle, FactId};
use erek_ir::cfg::{ExceptionHandlerMap, augmented_succs_throwing};
use erek_ir::{BlockId, CallKind, FuncId, InstId, Module, Op, ValueId};

use crate::fact::{Fact, HeapKey, TaintBase, TaintFact, UNCAUGHT_EXCEPTION_VALUE};
use crate::oracle::Oracle;

use super::escape::LocalSiteEscape;
use super::lex_env::{extract_lex_slot, is_synthetic_slot_sym};
use super::{DetHashMap, FuncBitSet, TaintProblem};

/// Precomputed whole-module sink corridor (`S_corridor_safe`) when `!config.sinks.is_empty()`.
struct SinkCorridor {
    corridor_safe: FuncBitSet,
    harness_reaches_sink: bool,
}

/// Memoized continuation reachability summary for `R(return_site)` inside `caller_fid`.
struct ContinuationSummary {
    direct_sites: AllocSiteSet,
    has_unknown_deref: bool,
    has_imprecise_lex_read: bool,
    calls: Rc<[(InstId, FuncId)]>,
}

/// Canonical `(site, first_field_or_lex_slot)` memo key for `TaintBase::Heap`
/// corridor, reader-cone, and harness-acceptance queries (`#99`, `N20`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) struct HeapConeKey {
    pub(super) site: InstId,
    pub(super) subkey: u32,
}

/// Compact 12-byte memo key collapsing `TaintBase::Heap` across arbitrary tail
/// `FieldChain`s while keeping `FactId` keying for non-heap facts (`#99`, `N20`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum StateMemoKey {
    Heap(HeapConeKey),
    OtherFact(u32),
}

/// Bundled `#99` corridor, Root-SCC `Zero`-seed, and continuation-observer state.
#[derive(Default)]
pub(super) struct CorridorState {
    corridor: Option<SinkCorridor>,
    root_zero_seeds: Vec<FuncId>,
    strict_ancestors: RefCell<HashMap<FuncId, (FuncBitSet, bool)>>,
    continuation_memo: RefCell<HashMap<InstId, ContinuationSummary>>,
    retain_memo: RefCell<DetHashMap<(InstId, StateMemoKey), bool>>,
    upward_obs_memo: RefCell<DetHashMap<(FuncId, StateMemoKey), bool>>,
    /// Sparse `HeapConeKey -> bool` memo for `can_harness_observe_returned_heap`.
    pub(super) harness_obs_memo: RefCell<DetHashMap<HeapConeKey, bool>>,
    /// Sparse `HeapConeKey -> Rc<FuncBitSet>` non-empty `Heap` reader cone (`#99`).
    pub(super) heap_fact_reader_cone: RefCell<DetHashMap<HeapConeKey, Rc<FuncBitSet>>>,
    /// Lazy `HeapConeKey -> Rc<[InstId]>` Rung-2 accepted harness calls (`#99`).
    pub(super) comp_accepted_calls: RefCell<DetHashMap<HeapConeKey, Rc<[InstId]>>>,
    site_allowed_harness_calls: RefCell<DetHashMap<InstId, Rc<[InstId]>>>,
    harness_branch_memo: RefCell<DetHashMap<(BlockId, StateMemoKey), bool>>,
}

impl CorridorState {
    pub(super) fn clear_for_replay(&mut self) {
        self.corridor = None;
        self.root_zero_seeds = Vec::new();
        *self.strict_ancestors.borrow_mut() = HashMap::new();
        *self.continuation_memo.borrow_mut() = HashMap::new();
        *self.retain_memo.borrow_mut() = DetHashMap::default();
        *self.upward_obs_memo.borrow_mut() = DetHashMap::default();
        *self.harness_obs_memo.borrow_mut() = DetHashMap::default();
        *self.heap_fact_reader_cone.borrow_mut() = DetHashMap::default();
        *self.comp_accepted_calls.borrow_mut() = DetHashMap::default();
        *self.site_allowed_harness_calls.borrow_mut() = DetHashMap::default();
        *self.harness_branch_memo.borrow_mut() = DetHashMap::default();
    }
}

impl<'m> TaintProblem<'m> {
    #[inline]
    pub(super) fn heap_cone_key(&self, fact: &TaintFact, sites: HeapKey) -> HeapConeKey {
        let field_subkey = |f: &TaintFact| -> u32 {
            match f.fields.elements().first() {
                None | Some(FieldKey::AnyDynamic) => 0,
                Some(FieldKey::AnyIndex) => 1,
                Some(FieldKey::Named(p)) => 2u32.saturating_add(p.raw()),
            }
        };
        let Some(s) = sites.site() else {
            return HeapConeKey {
                site: InstId::new(u32::MAX),
                subkey: field_subkey(fact),
            };
        };
        let subkey = if self.is_env_alloc_site(s) {
            match extract_lex_slot(fact) {
                None => 0,
                Some(slot) => u32::from(slot) + 1,
            }
        } else {
            field_subkey(fact)
        };
        HeapConeKey { site: s, subkey }
    }

    #[inline]
    pub(super) fn state_memo_key(&self, fact_id: FactId, tf: &TaintFact) -> Option<StateMemoKey> {
        if self.in_path_replay {
            return None;
        }
        match tf.base {
            TaintBase::Heap(hk) => Some(StateMemoKey::Heap(self.heap_cone_key(tf, hk))),
            _ => (fact_id.0 != 0).then_some(StateMemoKey::OtherFact(fact_id.0)),
        }
    }
    /// Initialize `S_corridor_safe` and Root-SCC `Zero` seeds after `zero_needed`
    /// and `gap_edges` are constructed (`#99`).
    pub(super) fn init_corridor_and_root_seeds(&mut self) {
        let corridor = self.compute_sink_corridor();
        self.corridor_state.corridor = corridor;
        self.corridor_state.root_zero_seeds = self.compute_root_zero_seeds();
    }

    #[inline]
    pub(super) fn root_zero_seeds(&self) -> &[FuncId] {
        &self.corridor_state.root_zero_seeds
    }

    #[inline]
    pub(super) fn in_sink_corridor(&self, func: FuncId) -> bool {
        self.corridor_state
            .corridor
            .as_ref()
            .is_none_or(|c| c.corridor_safe.get(func.index()))
    }

    /// `IfdsProblem::can_unbalanced_exit_return` implementation (`#99`).
    pub(super) fn can_unbalanced_exit_return_impl(
        &self,
        module: &Module,
        callee: FuncId,
        exit: InstId,
        source_id: FactId,
        source: &Fact,
    ) -> bool {
        if self.in_path_replay {
            return true;
        }
        if self.callgraph.callers_of(callee).is_empty()
            && !self.rev_gap_callers.contains_key(&callee)
            && !self
                .require_module_edges
                .values()
                .any(|fs| fs.contains(&callee))
        {
            return false;
        }
        let Fact::Taint(fact) = source else {
            return false;
        };
        let Some(exit_inst) = module.inst(exit) else {
            return false;
        };
        if matches!(
            exit_inst.op,
            Op::Throw { .. } | Op::Call { .. } | Op::RequireModule { .. }
        ) && !self.has_uncaught_observers_for(callee)
        {
            return false;
        }
        if !self.config.sinks.is_empty()
            && let Some(corr) = &self.corridor_state.corridor
            && !corr.corridor_safe.get(callee.index())
        {
            return false;
        }
        if fact.is_state_base() {
            if let Op::Throw { value } = &exit_inst.op
                && self.operand_matches_fact(*value, fact, exit)
            {
                true
            } else {
                self.state_can_leave_callee(None, callee, source_id, fact)
            }
        } else if let Some(v) = fact.local_base() {
            match &exit_inst.op {
                Op::Return { value } => {
                    *value == Some(v)
                        || (!fact.fields.is_empty()
                            && (self.ctor_this_of(callee) == Some(v)
                                || module.func(callee).is_some_and(|fd| fd.params.contains(&v))))
                }
                Op::Throw { value } => v == *value || self.operand_matches_fact(*value, fact, exit),
                Op::Call { .. } | Op::RequireModule { .. } => v == UNCAUGHT_EXCEPTION_VALUE,
                _ => false,
            }
        } else {
            false
        }
    }

    /// Corridor-only `allow_unbalanced_return` check (`#99`).
    pub(super) fn allow_unbalanced_return_impl(
        &self,
        call_site: Option<InstId>,
        callee: FuncId,
    ) -> bool {
        if self.in_path_replay || self.config.sinks.is_empty() {
            return true;
        }
        let Some(corr) = &self.corridor_state.corridor else {
            return true;
        };
        match call_site {
            None => corr.corridor_safe.get(callee.index()),
            Some(cs) => {
                if self.is_harness_call(cs) {
                    corr.harness_reaches_sink
                } else {
                    self.links
                        .inst_func(self.module, cs)
                        .is_none_or(|cf| corr.corridor_safe.get(cf.index()))
                }
            }
        }
    }

    /// Full `IfdsProblem::allow_unbalanced_return` gate (`#99`): combines
    /// `S_corridor_safe` with per-caller `state_can_leave_callee` pruning.
    pub(super) fn allow_unbalanced_return_full(
        &self,
        module: &Module,
        call_site: Option<InstId>,
        callee: FuncId,
        exit: InstId,
        source_id: FactId,
        source: &Fact,
    ) -> bool {
        if call_site.is_some_and(|cs| self.arkui.is_specialized_thin_storage_call(cs)) {
            return false;
        }
        if !self.in_path_replay
            && let Some(exit_inst) = module.inst(exit)
            && matches!(
                exit_inst.op,
                Op::Throw { .. } | Op::Call { .. } | Op::RequireModule { .. }
            )
            && !self.has_uncaught_observers_for(callee)
        {
            return false;
        }
        if !self.allow_unbalanced_return_impl(call_site, callee) {
            return false;
        }
        if !self.in_path_replay
            && let Some(cs) = call_site
        {
            if self.gap_at(cs, callee).is_none()
                && self.suppress_body_for_exclusive_summary(cs, callee)
            {
                return false;
            }
            if let Some(idx) = self.channel_observer_index.borrow().as_ref() {
                if self.harness.has_entry_order {
                    let caller_max_pos = if self.is_harness_call(cs) {
                        self.harness
                            .entry_call_pos
                            .get(&cs)
                            .map_or(super::channel::POST_ENTRY_POS, |&p| p as u32)
                    } else {
                        self.links
                            .inst_func(self.module, cs)
                            .and_then(|cf| idx.max_func_pos.get(cf.index()).copied())
                            .unwrap_or(super::channel::POST_ENTRY_POS)
                    };
                    let callee_min_pos = idx
                        .min_seeded_pos
                        .borrow()
                        .get(callee.index())
                        .copied()
                        .unwrap_or(0);
                    if caller_max_pos < callee_min_pos {
                        return false;
                    }
                }
                if !idx.user_root_cfgs.is_empty()
                    && !self.is_harness_call(cs)
                    && let Some(caller_fid) = self.links.inst_func(self.module, cs)
                    && idx.user_root_cfgs.contains_key(&caller_fid)
                    && !idx.is_user_call_inst_active(cs)
                {
                    return false;
                }
            }
            if let (Fact::Taint(fact), Some(exit_inst)) = (source, module.inst(exit))
                && fact.is_state_base()
                && !matches!(
                    &exit_inst.op,
                    Op::Throw { value } if self.operand_matches_fact(*value, fact, exit)
                )
            {
                return self.state_can_leave_callee(Some(cs), callee, source_id, fact);
            }
        }
        true
    }

    /// `IfdsProblem::retain_returned_fact` implementation (`#99`).
    pub(super) fn retain_returned_fact_impl(
        &self,
        return_site: InstId,
        fact_id: FactId,
        fact: &Fact,
    ) -> bool {
        if self.in_path_replay {
            return true;
        }
        let Fact::Taint(tf) = fact else {
            return true;
        };
        let Some(caller_fid) = self.links.inst_func(self.module, return_site) else {
            return true;
        };
        let is_harness_caller = Some(caller_fid) == self.harness.fid;
        if !is_harness_caller && !matches!(tf.base, TaintBase::Heap(_)) {
            if let TaintBase::Local(v) = tf.base
                && v != crate::fact::UNCAUGHT_EXCEPTION_VALUE
                && !self.keep_param_field_to_exit(v, tf)
                && !self.should_retain_local_at(v, return_site)
            {
                return false;
            }
            return true;
        }
        if let TaintBase::Heap(sites) = tf.base
            && sites.is_empty()
        {
            if is_harness_caller || self.suppress_empty_heap_wildcard() {
                return false;
            }
            if matches!(*self.oracle.borrow(), Oracle::Rung0(_)) {
                return true;
            }
        }
        if is_harness_caller
            && !matches!(
                tf.base,
                TaintBase::Heap(_) | TaintBase::ModuleVar(_, _) | TaintBase::Global(_)
            )
        {
            return true;
        }
        let memo_key = self.state_memo_key(fact_id, tf);
        if let Some(mk) = memo_key
            && let Some(&cached) = self
                .corridor_state
                .retain_memo
                .borrow()
                .get(&(return_site, mk))
        {
            return cached;
        }

        let ans = match &tf.base {
            TaintBase::ModuleVar(cid, slot) => {
                let _ = self.can_callee_read_module_var(*cid, *slot, FuncId::new(0));
                let readers = self.module_var_readers.borrow();
                self.can_harness_continuation_read_cone(return_site, readers.get(&(*cid, *slot)))
            }
            TaintBase::Global(sym) => {
                let _ = self.can_callee_read_global(*sym, FuncId::new(0));
                let readers = self.global_readers.borrow();
                self.can_harness_continuation_read_cone(return_site, readers.get(sym))
            }
            TaintBase::Heap(sites) => {
                if sites.is_empty() {
                    self.can_retain_empty_heap_return(caller_fid, return_site, fact_id, tf)
                } else if is_harness_caller {
                    self.can_harness_observe_returned_heap(fact_id, tf, *sites)
                } else if self.is_heap_upward_observable(caller_fid, fact_id, tf, *sites) {
                    true
                } else {
                    if !self
                        .corridor_state
                        .continuation_memo
                        .borrow()
                        .contains_key(&return_site)
                    {
                        let built = self.build_continuation_summary(caller_fid, return_site);
                        self.corridor_state
                            .continuation_memo
                            .borrow_mut()
                            .insert(return_site, built);
                    }

                    // Pre-warm lazy heap/prop indexes outside the `continuation_memo` RefCell borrow.
                    let any_may_unk = sites
                        .iter()
                        .any(|s| !self.is_env_alloc_site(s) && self.site_may_reach_unknown(s));
                    let caller_cid = self.links.func_class(caller_fid);
                    let any_matching_env = sites.iter().any(|s| {
                        self.is_env_alloc_site(s)
                            && (!self.links.has_multi_record_esm()
                                || self.links.inst_class(self.module, s) == caller_cid)
                    });
                    let calls_opt: Option<Rc<[(InstId, FuncId)]>> = {
                        let memo_borrow = self.corridor_state.continuation_memo.borrow();
                        match memo_borrow.get(&return_site) {
                            None => None,
                            Some(cont) => {
                                if sites.intersects(&cont.direct_sites)
                                    || (cont.has_unknown_deref && any_may_unk)
                                    || (cont.has_imprecise_lex_read && any_matching_env)
                                {
                                    None
                                } else {
                                    Some(Rc::clone(&cont.calls))
                                }
                            }
                        }
                    };
                    match calls_opt {
                        None => true,
                        Some(calls_rc) => calls_rc.iter().any(|&(c2, sub)| {
                            self.allow_state_into_callee_id(c2, sub, fact_id, tf)
                        }),
                    }
                }
            }
            _ => true,
        };

        if let Some(mk) = memo_key {
            self.corridor_state
                .retain_memo
                .borrow_mut()
                .insert((return_site, mk), ans);
        }
        ans
    }

    fn can_retain_empty_heap_return(
        &self,
        caller_fid: FuncId,
        return_site: InstId,
        fact_id: FactId,
        tf: &TaintFact,
    ) -> bool {
        if !self.callgraph.callers_of(caller_fid).is_empty()
            || self.rev_gap_callers.contains_key(&caller_fid)
            || self
                .require_module_edges
                .values()
                .any(|fs| fs.contains(&caller_fid))
        {
            self.ensure_strict_caller_ancestors(caller_fid);
            let up_obs = match tf.fields.elements().first() {
                Some(&FieldKey::Named(prop)) => {
                    let strict_borrow = self.corridor_state.strict_ancestors.borrow();
                    strict_borrow
                        .get(&caller_fid)
                        .is_none_or(|(strict_anc, _)| {
                            self.with_prop_unknown_cone(prop, |r| r.intersects(strict_anc))
                        })
                }
                Some(&FieldKey::AnyIndex) => {
                    self.ensure_heap_site_index();
                    let strict_borrow = self.corridor_state.strict_ancestors.borrow();
                    strict_borrow
                        .get(&caller_fid)
                        .is_none_or(|(strict_anc, _)| {
                            self.heap_site_index.borrow().as_ref().is_none_or(|idx| {
                                idx.unknown_index_deref_cone.intersects(strict_anc)
                            })
                        })
                }
                None | Some(&FieldKey::AnyDynamic) => {
                    self.ensure_heap_site_index();
                    let strict_borrow = self.corridor_state.strict_ancestors.borrow();
                    strict_borrow
                        .get(&caller_fid)
                        .is_none_or(|(strict_anc, _)| {
                            self.heap_site_index
                                .borrow()
                                .as_ref()
                                .is_none_or(|idx| idx.unknown_deref_cone.intersects(strict_anc))
                        })
                }
            };
            if up_obs {
                return true;
            }
        }

        if !self
            .corridor_state
            .continuation_memo
            .borrow()
            .contains_key(&return_site)
        {
            let built = self.build_continuation_summary(caller_fid, return_site);
            self.corridor_state
                .continuation_memo
                .borrow_mut()
                .insert(return_site, built);
        }

        let calls_opt: Option<Rc<[(InstId, FuncId)]>> = {
            let memo_borrow = self.corridor_state.continuation_memo.borrow();
            match memo_borrow.get(&return_site) {
                None => None,
                Some(cont) => {
                    if cont.has_unknown_deref {
                        None
                    } else {
                        Some(Rc::clone(&cont.calls))
                    }
                }
            }
        };
        match calls_opt {
            None => true,
            Some(calls_rc) => calls_rc
                .iter()
                .any(|&(c2, sub)| self.allow_state_into_callee_id(c2, sub, fact_id, tf)),
        }
    }

    fn can_harness_continuation_read_cone(
        &self,
        return_site: InstId,
        cone_opt: Option<&FuncBitSet>,
    ) -> bool {
        let Some(r) = cone_opt else {
            return true;
        };
        if r.is_empty() {
            return false;
        }
        if !self.harness.has_entry_order {
            return r.intersects(&self.harness.callee_set);
        }
        if r.intersects(&self.harness.post_entry_callees) {
            return true;
        }
        if let Some(&next_pos) = self.harness.entry_call_pos.get(&return_site) {
            self.harness.entry_call_callees[next_pos..]
                .iter()
                .any(|cals| cals.iter().any(|&f| r.get(f.index())))
        } else {
            false
        }
    }

    /// Subtree pruning across `__erek_ohos_harness__`'s balanced binary dispatch
    /// tree and teardown block (`hfd.blocks[2..]`; `#99`).
    pub(super) fn can_harness_branch_observe_fact(
        &self,
        module: &Module,
        succ_block: BlockId,
        sub_calls: &[InstId],
        source_id: FactId,
        fact: &TaintFact,
    ) -> bool {
        let memo_key = self.state_memo_key(source_id, fact);
        if let Some(mk) = memo_key
            && let Some(&cached) = self
                .corridor_state
                .harness_branch_memo
                .borrow()
                .get(&(succ_block, mk))
        {
            return cached;
        }

        let ans =
            if sub_calls.is_empty() {
                false
            } else {
                match &fact.base {
                    TaintBase::Local(v) => sub_calls
                        .iter()
                        .any(|&hc| module.inst(hc).is_some_and(|i| i.op.has_operand(*v))),
                    TaintBase::ModuleVar(cid, slot) => {
                        let _ = self.can_callee_read_module_var(*cid, *slot, FuncId::new(0));
                        match (
                            self.module_var_readers.borrow().get(&(*cid, *slot)),
                            self.harness.branch_callees.get(&succ_block),
                        ) {
                            (Some(readers), Some(b_cals)) => readers.intersects(b_cals),
                            _ => true,
                        }
                    }
                    TaintBase::Global(sym) => {
                        let _ = self.can_callee_read_global(*sym, FuncId::new(0));
                        match (
                            self.global_readers.borrow().get(sym),
                            self.harness.branch_callees.get(&succ_block),
                        ) {
                            (Some(readers), Some(b_cals)) => readers.intersects(b_cals),
                            _ => true,
                        }
                    }
                    TaintBase::LexVar(_, _) => false,
                    TaintBase::Heap(sites) => {
                        if sites.is_empty()
                            || !self.can_harness_observe_returned_heap(source_id, fact, *sites)
                            || (!self.in_path_replay
                                && self.harness.empty_callee_calls.is_empty()
                                && self.harness.branch_callees.get(&succ_block).is_some_and(
                                    |b_cals| {
                                        !self
                                            .heap_fact_reader_cone(source_id, fact, *sites)
                                            .intersects(b_cals)
                                    },
                                ))
                        {
                            false
                        } else if let Some(comp_calls) =
                            self.ensure_comp_accepted_calls(source_id, fact, *sites)
                        {
                            if comp_calls.len() <= sub_calls.len() {
                                comp_calls
                                    .iter()
                                    .any(|hc| sub_calls.binary_search(hc).is_ok())
                            } else {
                                sub_calls
                                    .iter()
                                    .any(|hc| comp_calls.binary_search(hc).is_ok())
                            }
                        } else {
                            sub_calls
                                .iter()
                                .any(|&hc| self.harness_call_accepts_state(hc, source_id, fact))
                        }
                    }
                }
            };

        if let Some(mk) = memo_key {
            self.corridor_state
                .harness_branch_memo
                .borrow_mut()
                .insert((succ_block, mk), ans);
        }
        ans
    }

    /// Precompute and memoize per [`HeapConeKey`] the exact `FuncBitSet` of callees
    /// for which non-empty `TaintBase::Heap(sites)` passes `allow_state_into_callee_id`
    /// (`#99`), replacing `O(|callees| * |facts|)` lookups with `O(1)` bit tests.
    pub(super) fn heap_fact_reader_cone(
        &self,
        _fact_id: FactId,
        fact: &TaintFact,
        sites: HeapKey,
    ) -> Rc<FuncBitSet> {
        let cone_key = (!self.in_path_replay).then(|| self.heap_cone_key(fact, sites));
        if let Some(ck) = cone_key
            && let Some(rc) = self
                .corridor_state
                .heap_fact_reader_cone
                .borrow()
                .get(&ck)
                .cloned()
        {
            return rc;
        }

        let finish = |bs: FuncBitSet| -> Rc<FuncBitSet> {
            let rc = Rc::new(bs);
            if let Some(ck) = cone_key {
                self.corridor_state
                    .heap_fact_reader_cone
                    .borrow_mut()
                    .insert(ck, Rc::clone(&rc));
            }
            rc
        };

        let n_funcs = self.module.functions.len();
        if n_funcs == 0 {
            return finish(FuncBitSet::new(0));
        }
        let escaping_sites: Vec<InstId> = sites
            .iter()
            .filter(|&s| self.classify_local_site_escape(s) == LocalSiteEscape::Escapes)
            .collect();
        if escaping_sites.is_empty() {
            return finish(FuncBitSet::new(n_funcs));
        }

        let probe = FuncId::new(0);
        let first = fact.fields.elements().first().copied();
        let has_env = sites.iter().any(|s| self.is_env_alloc_site(s));
        if !has_env && let Some(FieldKey::Named(prop)) = first {
            let mut exp_union = FuncBitSet::new(n_funcs);
            for &s in &escaping_sites {
                let _ = self.explicit_callee_uses_heap_site(s, probe);
                if let Some(r) = self.heap_site_cone.borrow().get(&s) {
                    exp_union.or_with(r);
                }
            }
            self.with_prop_read_cone(prop, |pr| exp_union.and_with(pr));
            let mut out = exp_union;
            if !is_synthetic_slot_sym(prop) {
                for &s in &escaping_sites {
                    let _ = self.callee_passes_site_to_sink_or_summary(s, probe);
                    if let Some(r) = self.sink_or_sum_site_cone.borrow().get(&s) {
                        out.or_with(r);
                    }
                }
            }
            if escaping_sites
                .iter()
                .any(|&s| self.site_may_reach_unknown(s))
            {
                self.with_prop_unknown_cone(prop, |ur| out.or_with(ur));
            }
            finish(out)
        } else {
            let lex_slot = extract_lex_slot(fact);
            let first_is_any_index = first == Some(FieldKey::AnyIndex);
            let is_r2 = !self.in_path_replay && matches!(*self.oracle.borrow(), Oracle::Rung2(..));
            let mut out = FuncBitSet::new(n_funcs);
            let mut need_unk_deref = false;

            for &s in &escaping_sites {
                if self.is_env_alloc_site(s) {
                    if self.in_path_replay {
                        out = FuncBitSet::new_all_set(n_funcs);
                        break;
                    }
                    self.ensure_outside_env_slot_cone(s, lex_slot);
                    if let Some(ec) = self.outside_env_slot_cone.borrow().get(&(s, lex_slot)) {
                        out.or_with(ec);
                    }
                    continue;
                }
                let _ = self.explicit_callee_uses_heap_site(s, probe);
                if let Some(r) = self.heap_site_cone.borrow().get(&s) {
                    out.or_with(r);
                }
                if is_r2 && self.is_variadic_args_site(s) {
                    continue;
                }
                if self.site_may_reach_unknown(s) {
                    need_unk_deref = true;
                }
            }
            if need_unk_deref {
                self.ensure_heap_site_index();
                if let Some(idx) = self.heap_site_index.borrow().as_ref() {
                    let cone = if first_is_any_index {
                        &idx.unknown_index_deref_cone
                    } else {
                        &idx.unknown_deref_cone
                    };
                    out.or_with(cone);
                }
            }
            finish(out)
        }
    }

    /// Fast single-callee acceptance check for a Rung-2 `h_call` already drawn
    /// from [`Self::site_allowed_harness_calls_rung2`] of an exiting site (`#99`).
    #[inline]
    pub(super) fn rung2_allowed_harness_call_accepts(
        &self,
        h_call: InstId,
        fact_id: FactId,
        tf: &TaintFact,
        reader_cone: Option<&FuncBitSet>,
    ) -> bool {
        if let Some(rc) = reader_cone {
            let callees = self.callgraph.callees_of_call_at(h_call);
            if callees.len() == 1 && !self.gap_call_sites.contains(&h_call) {
                let sub = callees[0];
                return rc.get(sub.index())
                    && self.in_sink_corridor(sub)
                    && self
                        .module
                        .func(sub)
                        .is_some_and(|sfd| !sfd.is_external && !sfd.blocks.is_empty())
                    && !self.suppress_body_for_exclusive_summary(h_call, sub);
            }
        }
        self.harness_call_accepts_state(h_call, fact_id, tf)
    }

    /// Lazily build and cache the sorted set of accepted `__erek_ohos_harness__`
    /// calls for Rung-2 `Heap(sites)` (`HeapConeKey`; `#99`).
    pub(super) fn ensure_comp_accepted_calls(
        &self,
        source_id: FactId,
        fact: &TaintFact,
        sites: HeapKey,
    ) -> Option<Rc<[InstId]>> {
        if self.in_path_replay {
            return None;
        }
        let cone_key = self.heap_cone_key(fact, sites);
        if let Some(rc) = self
            .corridor_state
            .comp_accepted_calls
            .borrow()
            .get(&cone_key)
            .cloned()
        {
            return Some(rc);
        }
        self.ensure_harness_heap_escape();
        let is_rung2 = self
            .harness_heap_escape
            .borrow()
            .as_ref()
            .is_some_and(|e| e.is_rung2);
        if !is_rung2 {
            return None;
        }
        let reader_cone = self.heap_fact_reader_cone(source_id, fact, sites);
        let mut accepted: Vec<InstId> = Vec::new();
        for s in sites.iter() {
            if !self.site_can_exit_to_harness(s) {
                continue;
            }
            for &h_call in self.site_allowed_harness_calls_rung2(s).iter() {
                if self.rung2_allowed_harness_call_accepts(
                    h_call,
                    source_id,
                    fact,
                    Some(&reader_cone),
                ) {
                    accepted.push(h_call);
                }
            }
        }
        accepted.sort_unstable();
        accepted.dedup();
        let rc: Rc<[InstId]> = accepted.into();
        self.corridor_state
            .comp_accepted_calls
            .borrow_mut()
            .insert(cone_key, Rc::clone(&rc));
        Some(rc)
    }

    /// Compute and memoize the exact sorted set of `__erek_ohos_harness__` call
    /// instructions across which Rung-2 exiting site `site` may enter a callee
    /// under [`Self::allow_state_across_harness`] (`#99`).
    pub(super) fn site_allowed_harness_calls_rung2(&self, site: InstId) -> Rc<[InstId]> {
        if let Some(cached) = self
            .corridor_state
            .site_allowed_harness_calls
            .borrow()
            .get(&site)
            .cloned()
        {
            return cached;
        }

        let mut h_calls: Vec<InstId> = Vec::new();
        if !self.harness.empty_callee_calls.is_empty() {
            let probe = TaintFact {
                base: TaintBase::Heap(HeapKey::weak(site)),
                fields: FieldChain::new(),
            };
            for &hc in &self.harness.empty_callee_calls {
                if self.module.inst(hc).is_some_and(|i| {
                    let mut matched = false;
                    i.op.for_each_operand(|v| {
                        if self.operand_matches_fact(v, &probe, hc) {
                            matched = true;
                        }
                    });
                    matched
                }) {
                    h_calls.push(hc);
                }
            }
        }

        if self.harness.alloc_sites.contains(&site) {
            if let Some(cs) = self.harness.site_to_calls.get(&site) {
                h_calls.extend_from_slice(cs);
            }
        } else {
            self.ensure_harness_heap_escape();
            let is_env = self.is_env_alloc_site(site);
            let inst_cid = self.links.inst_class(self.module, site);
            let esc_borrow = self.harness_heap_escape.borrow();
            if let Some(e) = esc_borrow.as_ref()
                && e.is_rung2
            {
                let push_callee = |sub: FuncId, out: &mut Vec<InstId>| {
                    if let Some(cs) = self.harness.callee_to_calls.get(&sub) {
                        out.extend_from_slice(cs);
                    }
                };
                let push_cone = |cone: &FuncBitSet, out: &mut Vec<InstId>| {
                    cone.for_each_in(&self.harness.callee_set, |fi| {
                        push_callee(FuncId::new(fi as u32), out);
                    });
                };

                let has_hr = e.has_hr(site);
                let has_ms = e.has_ms(site);
                let has_gl = e.has_gl(site);
                let has_mc = e.has_mc(site);
                let cls_slots = inst_cid.and_then(|cid| e.class_container_slots.get(&cid));
                let may_unk = (has_hr || cls_slots.is_some()) && self.site_may_reach_unknown(site);

                let mut pushed_heap_cone = false;
                let mut push_heap_site_cone = |out: &mut Vec<InstId>| {
                    if !pushed_heap_cone {
                        pushed_heap_cone = true;
                        let _ = self.explicit_callee_uses_heap_site(site, FuncId::new(0));
                        if let Some(cone) = self.heap_site_cone.borrow().get(&site) {
                            push_cone(cone, out);
                        }
                    }
                };

                if is_env {
                    drop(esc_borrow);
                    if self.site_can_exit_to_harness(site) {
                        self.ensure_outside_env_slot_cone(site, None);
                        if let Some(cone) = self.outside_env_slot_cone.borrow().get(&(site, None)) {
                            push_cone(cone, &mut h_calls);
                        }
                    }
                } else {
                    if has_hr || has_ms || has_gl || has_mc {
                        let labels = e.labels_for(site);
                        if has_hr {
                            for &hr in labels.hr_roots.iter() {
                                if let Some(cs) = self.harness.site_to_calls.get(&hr) {
                                    h_calls.extend_from_slice(cs);
                                    if may_unk {
                                        for &hc in cs {
                                            for &c in self.callgraph.callees_of_call_at(hc) {
                                                push_callee(c, &mut h_calls);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if has_ms {
                            for &(cid, slot) in labels.module_slots.iter() {
                                let _ = self.can_callee_read_module_var(cid, slot, FuncId::new(0));
                                if let Some(cone) =
                                    self.module_var_readers.borrow().get(&(cid, slot))
                                {
                                    push_cone(cone, &mut h_calls);
                                } else {
                                    h_calls.extend_from_slice(&self.harness.sorted_calls);
                                }
                            }
                        }
                        if has_gl {
                            for &sym in labels.globals.iter() {
                                let _ = self.can_callee_read_global(sym, FuncId::new(0));
                                if let Some(cone) = self.global_readers.borrow().get(&sym) {
                                    push_cone(cone, &mut h_calls);
                                } else {
                                    h_calls.extend_from_slice(&self.harness.sorted_calls);
                                }
                            }
                        }
                        if has_mc && !labels.main_classes.is_empty() {
                            for &mc in labels.main_classes.iter() {
                                if let Some(cs) = self.harness.class_to_calls.get(&mc) {
                                    h_calls.extend_from_slice(cs);
                                }
                            }
                            push_heap_site_cone(&mut h_calls);
                        }
                    }

                    if may_unk && let (Some(src_cid), Some(slots)) = (inst_cid, cls_slots) {
                        for &slot in slots {
                            let _ = self.can_callee_read_module_var(src_cid, slot, FuncId::new(0));
                            if let Some(cone) =
                                self.module_var_readers.borrow().get(&(src_cid, slot))
                            {
                                push_cone(cone, &mut h_calls);
                            } else {
                                h_calls.extend_from_slice(&self.harness.sorted_calls);
                            }
                        }
                    }
                }
            } else {
                let hr_roots = match esc_borrow.as_ref() {
                    Some(e) if !is_env && e.has_hr(site) => e.labels_for(site).hr_roots.to_vec(),
                    _ => Vec::new(),
                };
                drop(esc_borrow);
                for hr in hr_roots {
                    if let Some(cs) = self.harness.site_to_calls.get(&hr) {
                        h_calls.extend_from_slice(cs);
                    }
                }

                let callee_ok = |sub: FuncId| -> bool {
                    if is_env {
                        self.site_can_exit_to_harness(site)
                            && self.can_callee_read_env_site(site, None, sub)
                    } else {
                        self.site_escapes_across_harness_to(site, sub)
                    }
                };
                for &hc in &self.harness.sorted_calls {
                    let cg_hit = self
                        .callgraph
                        .callees_of_call_at(hc)
                        .iter()
                        .copied()
                        .any(&callee_ok);
                    if cg_hit
                        || self
                            .gap_edges
                            .get(&hc)
                            .is_some_and(|cbs| cbs.iter().copied().any(&callee_ok))
                    {
                        h_calls.push(hc);
                    }
                }
            }
        }

        h_calls.sort_unstable();
        h_calls.dedup();
        let rc: Rc<[InstId]> = h_calls.into();
        self.corridor_state
            .site_allowed_harness_calls
            .borrow_mut()
            .insert(site, Rc::clone(&rc));
        rc
    }

    fn is_heap_upward_observable(
        &self,
        caller_fid: FuncId,
        fact_id: FactId,
        tf: &TaintFact,
        sites: HeapKey,
    ) -> bool {
        let memo_key =
            (!self.in_path_replay).then(|| StateMemoKey::Heap(self.heap_cone_key(tf, sites)));
        if let Some(mk) = memo_key
            && let Some(&cached) = self
                .corridor_state
                .upward_obs_memo
                .borrow()
                .get(&(caller_fid, mk))
        {
            return cached;
        }

        let ans = if !self.state_can_leave_callee(None, caller_fid, fact_id, tf)
            || (self.callgraph.callers_of(caller_fid).is_empty()
                && !self.rev_gap_callers.contains_key(&caller_fid)
                && !self
                    .require_module_edges
                    .values()
                    .any(|fs| fs.contains(&caller_fid)))
        {
            false
        } else {
            self.ensure_strict_caller_ancestors(caller_fid);
            let (missing_entry, strict_non_empty, reaches_harness) = {
                let strict_borrow = self.corridor_state.strict_ancestors.borrow();
                match strict_borrow.get(&caller_fid) {
                    None => (true, false, false),
                    Some((strict_anc, reaches_h)) => (false, !strict_anc.is_empty(), *reaches_h),
                }
            };
            if missing_entry {
                true
            } else {
                let obs_in_strict = if strict_non_empty {
                    self.ensure_heap_site_index();
                    let lex_slot = extract_lex_slot(tf);
                    let mut has_non_env = false;
                    for s in sites.iter() {
                        if self.is_env_alloc_site(s) {
                            self.ensure_outside_env_slot_cone(s, lex_slot);
                            if self.links.inst_func(self.module, s) != Some(caller_fid) {
                                self.ensure_lex_env_reader_index();
                            }
                        } else {
                            let _ = self.explicit_callee_uses_heap_site(s, caller_fid);
                            has_non_env = true;
                        }
                    }

                    let first_named = match tf.fields.elements().first() {
                        Some(&FieldKey::Named(prop)) if has_non_env => {
                            let _ = self.can_callee_read_prop(prop, caller_fid);
                            let _ = self.can_callee_unknown_read_named_prop(prop, caller_fid);
                            if !is_synthetic_slot_sym(prop) {
                                for s in sites.iter() {
                                    if !self.is_env_alloc_site(s) {
                                        let _ = self
                                            .callee_passes_site_to_sink_or_summary(s, caller_fid);
                                    }
                                }
                            }
                            Some(prop)
                        }
                        _ => None,
                    };
                    let first_is_any_index =
                        tf.fields.elements().first() == Some(&FieldKey::AnyIndex);

                    let strict_borrow = self.corridor_state.strict_ancestors.borrow();
                    match strict_borrow.get(&caller_fid) {
                        None => true,
                        Some((strict_anc, _)) => sites.iter().any(|s| {
                            if self.is_env_alloc_site(s) {
                                if self.outside_env_slot_cone_intersects(s, lex_slot, strict_anc) {
                                    return true;
                                }
                                if let Some(owner) = self.links.inst_func(self.module, s)
                                    && owner != caller_fid
                                    && strict_anc.get(owner.index())
                                    && (self.func_directly_reads_env_site(owner, s, lex_slot)
                                        || !self.is_outside_env_slot_cone_empty(s, lex_slot))
                                {
                                    return true;
                                }
                                return false;
                            }
                            let exp_anc = self
                                .heap_site_cone
                                .borrow()
                                .get(&s)
                                .is_some_and(|r| r.intersects(strict_anc));
                            let may_unk = self.site_may_reach_unknown(s);
                            if may_unk {
                                if let Some(prop) = first_named {
                                    if self
                                        .with_prop_unknown_cone(prop, |r| r.intersects(strict_anc))
                                    {
                                        return true;
                                    }
                                } else if let Some(idx) = self.heap_site_index.borrow().as_ref() {
                                    let cone = if first_is_any_index {
                                        &idx.unknown_index_deref_cone
                                    } else {
                                        &idx.unknown_deref_cone
                                    };
                                    if cone.intersects(strict_anc) {
                                        return true;
                                    }
                                }
                            }
                            if let Some(prop) = first_named {
                                if !is_synthetic_slot_sym(prop)
                                    && self
                                        .sink_or_sum_site_cone
                                        .borrow()
                                        .get(&s)
                                        .is_some_and(|r| r.intersects(strict_anc))
                                {
                                    return true;
                                }
                                exp_anc
                                    && self
                                        .with_prop_read_cone(prop, |pr| pr.intersects(strict_anc))
                            } else {
                                exp_anc
                            }
                        }),
                    }
                } else {
                    false
                };
                obs_in_strict
                    || (reaches_harness
                        && self.can_harness_observe_returned_heap(fact_id, tf, sites))
            }
        };

        if let Some(mk) = memo_key {
            self.corridor_state
                .upward_obs_memo
                .borrow_mut()
                .insert((caller_fid, mk), ans);
        }
        ans
    }

    fn ensure_strict_caller_ancestors(&self, caller: FuncId) {
        if self
            .corridor_state
            .strict_ancestors
            .borrow()
            .contains_key(&caller)
        {
            return;
        }
        let n_funcs = self.module.functions.len();
        let mut reach = FuncBitSet::new(n_funcs);
        let mut queue = VecDeque::new();
        let mut reaches_harness = false;

        let mut push_caller = |cf: FuncId| {
            if Some(cf) == self.harness.fid {
                reaches_harness = true;
            } else if cf.index() < n_funcs && reach.set(cf.index()) {
                queue.push_back(cf);
            }
        };

        for &call_iid in self.callgraph.callers_of(caller) {
            if let Some(inst) = self.module.inst(call_iid)
                && let Some(cf) = self.links.func_of_block(inst.block)
            {
                push_caller(cf);
            }
        }
        if let Some(gap_callers) = self.rev_gap_callers.get(&caller) {
            for &cf in gap_callers {
                push_caller(cf);
            }
        }
        for (&req_iid, req_cals) in &self.require_module_edges {
            if req_cals.contains(&caller)
                && let Some(inst) = self.module.inst(req_iid)
                && let Some(cf) = self.links.func_of_block(inst.block)
            {
                push_caller(cf);
            }
        }

        while let Some(curr) = queue.pop_front() {
            for &call_iid in self.callgraph.callers_of(curr) {
                if let Some(inst) = self.module.inst(call_iid)
                    && let Some(cf) = self.links.func_of_block(inst.block)
                {
                    if Some(cf) == self.harness.fid {
                        reaches_harness = true;
                    } else if cf.index() < n_funcs && reach.set(cf.index()) {
                        queue.push_back(cf);
                    }
                }
            }
            if let Some(gap_callers) = self.rev_gap_callers.get(&curr) {
                for &cf in gap_callers {
                    if Some(cf) == self.harness.fid {
                        reaches_harness = true;
                    } else if cf.index() < n_funcs && reach.set(cf.index()) {
                        queue.push_back(cf);
                    }
                }
            }
            for (&req_iid, req_cals) in &self.require_module_edges {
                if req_cals.contains(&curr)
                    && let Some(inst) = self.module.inst(req_iid)
                    && let Some(cf) = self.links.func_of_block(inst.block)
                {
                    if Some(cf) == self.harness.fid {
                        reaches_harness = true;
                    } else if cf.index() < n_funcs && reach.set(cf.index()) {
                        queue.push_back(cf);
                    }
                }
            }
        }

        self.corridor_state
            .strict_ancestors
            .borrow_mut()
            .insert(caller, (reach, reaches_harness));
    }

    fn build_continuation_summary(
        &self,
        caller_fid: FuncId,
        return_site: InstId,
    ) -> ContinuationSummary {
        let mut direct_sites = AllocSiteSet::new();
        let mut has_unknown_deref = false;
        let mut has_imprecise_lex_read = false;
        let mut calls: Vec<(InstId, FuncId)> = Vec::new();

        let Some(rs_inst) = self.module.inst(return_site) else {
            return ContinuationSummary {
                direct_sites,
                has_unknown_deref: true,
                has_imprecise_lex_read: true,
                calls: Rc::from([]),
            };
        };
        let start_block = rs_inst.block;
        let Some(start_bb) = self.module.block(start_block) else {
            return ContinuationSummary {
                direct_sites,
                has_unknown_deref: true,
                has_imprecise_lex_read: true,
                calls: Rc::from([]),
            };
        };
        let start_pos = start_bb
            .insts
            .iter()
            .position(|&x| x == return_site)
            .unwrap_or(0);
        let exc_map = ExceptionHandlerMap::build(self.module, caller_fid);

        let mut scan_inst = |iid: InstId| {
            let Some(inst) = self.module.inst(iid) else {
                return;
            };
            if matches!(inst.op, Op::GetUnmappedArgs | Op::CopyRestArgs { .. }) {
                direct_sites.insert(iid);
            }
            let mut record_val = |v: ValueId| {
                let (known, may, info) = {
                    let oracle = self.oracle.borrow();
                    (
                        oracle.known_sites_at(v, iid),
                        oracle.may_sites_at(v, iid),
                        oracle.site_info_at(v, iid).sites,
                    )
                };
                direct_sites.union_with(&known);
                direct_sites.union_with(&may);
                direct_sites.union_with(&info);
                if let Some(fs) = self.fresh_result_site(v) {
                    direct_sites.insert(fs);
                }
                if let Some(cs) = self.closed_param_sites(v) {
                    direct_sites.union_with(&cs);
                }
            };
            inst.op.for_each_operand(&mut record_val);
            if matches!(inst.op, Op::Call { .. })
                && let Some(bv) = call_base_value(self.module, inst)
            {
                record_val(bv);
            }

            let mut check_unk_recv = |recv: ValueId| {
                if !has_unknown_deref
                    && self.oracle.borrow().site_info_at(recv, iid).has_unknown
                    && !self.cannot_be_user_heap_site(recv)
                    && self.fresh_result_site(recv).is_none()
                    && !self.has_closed_non_unknown_param_sites(recv)
                {
                    has_unknown_deref = true;
                }
            };
            match &inst.op {
                Op::LoadProp { object: recv, .. }
                | Op::LoadPropIdx { object: recv, .. }
                | Op::LoadPropDyn { object: recv, .. }
                | Op::LoadPrivate { obj: recv, .. }
                | Op::LoadSuper {
                    this_value: recv, ..
                }
                | Op::GetIterator { obj: recv }
                | Op::ArraySpread { src: recv, .. }
                | Op::CopyDataProps { src: recv, .. }
                | Op::CreateObjectWithExcludedKeys { obj: recv, .. } => {
                    check_unk_recv(*recv);
                }
                Op::GetLexVar { env, level, .. } => {
                    if self.explicit_lex_env.has_explicit_ssa() || env.as_value().is_some() {
                        let resolved = self.resolve_lex_env_sites(iid, *env, *level);
                        direct_sites.union_with(&resolved.sites);
                        if resolved.has_unknown || resolved.sites.is_empty() {
                            has_imprecise_lex_read = true;
                        }
                    } else if let Some(env_info) = self.oracle.borrow().lex_env_at(iid, *level) {
                        direct_sites.union_with(&env_info.sites);
                        if env_info.has_unknown || env_info.sites.is_empty() {
                            let st = self.static_lex_env.explicit_sites_at(iid);
                            if st.is_empty() {
                                has_imprecise_lex_read = true;
                            } else {
                                for &s in st {
                                    direct_sites.insert(s);
                                }
                            }
                        }
                    } else {
                        has_imprecise_lex_read = true;
                    }
                }
                Op::RequireModule { .. } => {
                    if let Some(r_subs) = self.require_module_edges.get(&iid) {
                        for &sub in r_subs {
                            if let Some(sfd) = self.module.func(sub)
                                && !sfd.is_external
                                && !sfd.blocks.is_empty()
                                && !self.suppress_body_for_exclusive_summary(iid, sub)
                                && !calls.contains(&(iid, sub))
                            {
                                calls.push((iid, sub));
                            }
                        }
                    }
                }
                Op::Call { args, kind, .. } => {
                    if matches!(
                        kind,
                        CallKind::Apply | CallKind::NewSpread | CallKind::SuperSpread
                    ) && let Some(&arr) = args.first()
                    {
                        check_unk_recv(arr);
                    }
                    for &sub in self.callgraph.callees_of_call_at(iid) {
                        if let Some(sfd) = self.module.func(sub)
                            && !sfd.is_external
                            && !sfd.blocks.is_empty()
                            && !self.suppress_body_for_exclusive_summary(iid, sub)
                            && !calls.contains(&(iid, sub))
                        {
                            calls.push((iid, sub));
                        }
                    }
                    if let Some(g_subs) = self.gap_edges.get(&iid) {
                        for &sub in g_subs {
                            if !calls.contains(&(iid, sub)) {
                                calls.push((iid, sub));
                            }
                        }
                    }
                }
                _ => {}
            }
        };

        for &iid in &start_bb.insts[start_pos..] {
            scan_inst(iid);
        }

        let succs_of = |b: BlockId| -> Vec<BlockId> {
            match &exc_map {
                Some(em) => augmented_succs_throwing(self.module, em, b),
                None => erek_analysis::control::block_succs(self.module, b),
            }
        };

        let mut visited_full: HashSet<BlockId> = HashSet::new();
        let mut queue: VecDeque<BlockId> = VecDeque::new();
        for sb in succs_of(start_block) {
            if visited_full.insert(sb) {
                queue.push_back(sb);
            }
        }
        while let Some(b) = queue.pop_front() {
            if let Some(bb) = self.module.block(b) {
                let slice = if b == start_block {
                    &bb.insts[..start_pos]
                } else {
                    bb.insts.as_slice()
                };
                for &iid in slice {
                    scan_inst(iid);
                }
            }
            for sb in succs_of(b) {
                if visited_full.insert(sb) {
                    queue.push_back(sb);
                }
            }
        }

        ContinuationSummary {
            direct_sites,
            has_unknown_deref,
            has_imprecise_lex_read,
            calls: Rc::from(calls.into_boxed_slice()),
        }
    }

    fn compute_sink_corridor(&self) -> Option<SinkCorridor> {
        if self.config.sinks.is_empty() {
            return None;
        }
        let n_funcs = self.module.functions.len();
        let mut down = FuncBitSet::new(n_funcs);
        let mut back_q = VecDeque::new();

        for (call_iid, edge) in self.callgraph.sites() {
            if Some(edge.caller) != self.harness.fid
                && !down.get(edge.caller.index())
                && self.is_sink_call_site(call_iid)
                && down.set(edge.caller.index())
            {
                back_q.push_back(edge.caller);
            }
        }
        for (fi, fd) in self.module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == self.harness.fid || down.get(fi) || fd.is_external {
                continue;
            }
            for &b in &fd.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                if bb.insts.iter().any(|&iid| {
                    matches!(
                        self.module.inst(iid).map(|i| &i.op),
                        Some(Op::RequireModule { .. })
                    ) && self.is_sink_call_site(iid)
                }) && down.set(fi)
                {
                    back_q.push_back(fid);
                    break;
                }
            }
        }
        self.expand_backward_callers(&mut down, &mut back_q);

        let forward_closure = |seed_down: &FuncBitSet| -> FuncBitSet {
            let mut corr = seed_down.clone();
            let mut fwd_q = VecDeque::new();
            for fi in 0..n_funcs {
                if corr.get(fi) {
                    fwd_q.push_back(FuncId::new(fi as u32));
                }
            }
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
                            if Some(v) != self.harness.fid
                                && v.index() < n_funcs
                                && corr.set(v.index())
                            {
                                fwd_q.push_back(v);
                            }
                        }
                        if let Some(g_cals) = self.gap_edges.get(&iid) {
                            for &v in g_cals {
                                if Some(v) != self.harness.fid
                                    && v.index() < n_funcs
                                    && corr.set(v.index())
                                {
                                    fwd_q.push_back(v);
                                }
                            }
                        }
                        if let Some(r_cals) = self.require_module_edges.get(&iid) {
                            for &v in r_cals {
                                if Some(v) != self.harness.fid
                                    && v.index() < n_funcs
                                    && corr.set(v.index())
                                {
                                    fwd_q.push_back(v);
                                }
                            }
                        }
                    }
                }
            }
            corr
        };

        let harness_reaches_sink =
            self.harness.fid.is_some() && down.intersects(&self.harness.callee_set);
        let corr = if harness_reaches_sink {
            self.expand_corridor_across_harness(&mut down, &forward_closure)
        } else {
            forward_closure(&down)
        };
        Some(SinkCorridor {
            corridor_safe: corr,
            harness_reaches_sink,
        })
    }

    /// Compute minimal `Zero` seeds (`#99`): direct-source-only seeding when
    /// `follow_returns_past_seeds` is enabled (`incoming[(sp, 0)] = ∅`), and
    /// iterative Tarjan's Root-SCC seeding when `follow_returns_past_seeds` is disabled.
    fn compute_root_zero_seeds(&self) -> Vec<FuncId> {
        if !self.config.seed_all_functions {
            return Vec::new();
        }
        if self.config.follow_returns_past_seeds {
            let mut seeds = Vec::new();
            for (fi, f) in self.module.functions.iter().enumerate() {
                let has_start = f
                    .entry()
                    .and_then(|b| self.module.block(b))
                    .is_some_and(|bb| !bb.insts.is_empty());
                if !has_start || !self.direct_zero_sources.get(fi) {
                    continue;
                }
                let fid = FuncId::new(fi as u32);
                if Some(fid) == self.harness.fid || self.in_sink_corridor(fid) {
                    seeds.push(fid);
                }
            }
            return seeds;
        }
        let n_funcs = self.module.functions.len();
        let mut nodes: Vec<FuncId> = Vec::new();
        let mut node_idx_of: Vec<u32> = vec![u32::MAX; n_funcs];

        for (fi, f) in self.module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            let has_start = f
                .entry()
                .and_then(|b| self.module.block(b))
                .is_some_and(|bb| !bb.insts.is_empty());
            if !has_start || !self.zero_needed.get(fi) {
                continue;
            }
            let in_corridor = Some(fid) == self.harness.fid || self.in_sink_corridor(fid);
            if !in_corridor {
                continue;
            }
            node_idx_of[fi] = nodes.len() as u32;
            nodes.push(fid);
        }

        let k = nodes.len();
        if k == 0 {
            return Vec::new();
        }

        // Build `G_Z`: `u -> v` iff `u` has a CFG-reachable call `c` from `u.entry()`
        // where `propagate_zero_to_callee(c, v)` holds.
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); k];
        let mut gz_call_edges: HashSet<(InstId, FuncId)> = HashSet::new();

        for (ui, &u) in nodes.iter().enumerate() {
            if self.config.follow_returns_past_seeds && Some(u) == self.harness.fid {
                continue;
            }
            let Some(fd) = self.module.func(u) else {
                continue;
            };
            let Some(entry_b) = fd.entry() else {
                continue;
            };
            let exc_map = (!fd.try_regions.is_empty())
                .then(|| ExceptionHandlerMap::build(self.module, u))
                .flatten();

            let mut reach_blocks: Vec<BlockId> = Vec::new();
            let mut seen_blocks: HashSet<BlockId> = HashSet::new();
            let mut bq = VecDeque::new();
            if self
                .module
                .block(entry_b)
                .is_some_and(|bb| !bb.insts.is_empty())
            {
                seen_blocks.insert(entry_b);
                bq.push_back(entry_b);
            }
            while let Some(b) = bq.pop_front() {
                reach_blocks.push(b);
                let succs = match &exc_map {
                    Some(em) => augmented_succs_throwing(self.module, em, b),
                    None => erek_analysis::control::block_succs(self.module, b),
                };
                for sb in succs {
                    if self.module.block(sb).is_some_and(|bb| !bb.insts.is_empty())
                        && seen_blocks.insert(sb)
                    {
                        bq.push_back(sb);
                    }
                }
            }

            for b in reach_blocks {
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
                    let mut visit_callee = |v: FuncId| {
                        let Some(&vi) = node_idx_of.get(v.index()) else {
                            return;
                        };
                        if vi == u32::MAX {
                            return;
                        }
                        if !self.should_propagate_zero_to_callee(iid, v) {
                            return;
                        }
                        gz_call_edges.insert((iid, v));
                        let vi_usize = vi as usize;
                        if vi_usize != ui && !adj[ui].contains(&vi_usize) {
                            adj[ui].push(vi_usize);
                        }
                    };
                    for &v in self.callgraph.callees_of_call_at(iid) {
                        visit_callee(v);
                    }
                    if let Some(g_cals) = self.gap_edges.get(&iid) {
                        for &v in g_cals {
                            visit_callee(v);
                        }
                    }
                    if let Some(r_cals) = self.require_module_edges.get(&iid) {
                        for &v in r_cals {
                            visit_callee(v);
                        }
                    }
                }
            }
        }

        // Iterative Tarjan's SCC over `0..k` (zero recursion!).
        let mut timer = 0u32;
        let mut dfn = vec![0u32; k];
        let mut low = vec![0u32; k];
        let mut on_stack = vec![false; k];
        let mut comp_of = vec![u32::MAX; k];
        let mut tarjan_stack: Vec<usize> = Vec::new();
        let mut work_stack: Vec<(usize, usize)> = Vec::new();
        let mut comp_min_func: Vec<FuncId> = Vec::new();

        for start in 0..k {
            if dfn[start] != 0 {
                continue;
            }
            timer += 1;
            dfn[start] = timer;
            low[start] = timer;
            on_stack[start] = true;
            tarjan_stack.push(start);
            work_stack.push((start, 0));

            while let Some((u, pos)) = work_stack.last_mut() {
                let u_idx = *u;
                if *pos < adj[u_idx].len() {
                    let w = adj[u_idx][*pos];
                    *pos += 1;
                    if dfn[w] == 0 {
                        timer += 1;
                        dfn[w] = timer;
                        low[w] = timer;
                        on_stack[w] = true;
                        tarjan_stack.push(w);
                        work_stack.push((w, 0));
                    } else if on_stack[w] && dfn[w] < low[u_idx] {
                        low[u_idx] = dfn[w];
                    }
                } else {
                    let _ = work_stack.pop();
                    if let Some(&(parent, _)) = work_stack.last()
                        && low[u_idx] < low[parent]
                    {
                        low[parent] = low[u_idx];
                    }
                    if low[u_idx] == dfn[u_idx] {
                        let cid = comp_min_func.len() as u32;
                        let mut min_f = nodes[u_idx];
                        while let Some(popped) = tarjan_stack.pop() {
                            on_stack[popped] = false;
                            comp_of[popped] = cid;
                            if nodes[popped] < min_f {
                                min_f = nodes[popped];
                            }
                            if popped == u_idx {
                                break;
                            }
                        }
                        comp_min_func.push(min_f);
                    }
                }
            }
        }

        let mut comp_has_in_edge = vec![false; comp_min_func.len()];
        for u in 0..k {
            let cu = comp_of[u];
            for &w in &adj[u] {
                let cw = comp_of[w];
                if cu != cw {
                    comp_has_in_edge[cw as usize] = true;
                }
            }
        }

        let mut seeds: Vec<FuncId> = Vec::new();
        for (cid, &min_f) in comp_min_func.iter().enumerate() {
            if !comp_has_in_edge[cid] {
                seeds.push(min_f);
            }
        }

        // Under `follow_returns_past_seeds`, any `v ∈ V` that has at least one
        // corridor-allowed caller NOT covered by `G_Z` (such as a `__erek_ohos_harness__`
        // call site where `Zero -> Zero` is suppressed) must also be seeded so
        // `IfdsSolver`'s `seeded_or_unbalanced[v]` bit allows Phase-2 unbalanced exits.
        if self.config.follow_returns_past_seeds {
            for &v in &nodes {
                if Some(v) == self.harness.fid {
                    continue;
                }
                let mut needs_unbal_seed = false;
                for &call_iid in self.callgraph.callers_of(v) {
                    if !gz_call_edges.contains(&(call_iid, v))
                        && (self.gap_at(call_iid, v).is_some()
                            || !self.suppress_body_for_exclusive_summary(call_iid, v))
                        && self.allow_unbalanced_return_impl(Some(call_iid), v)
                    {
                        needs_unbal_seed = true;
                        break;
                    }
                }
                if !needs_unbal_seed
                    && let Some(g_callers) = self.rev_gap_callers.get(&v)
                    && g_callers
                        .iter()
                        .any(|&cf| Some(cf) == self.harness.fid || self.in_sink_corridor(cf))
                {
                    // Check if any gap call site into `v` was outside `gz_call_edges`.
                    for (&g_call, g_cals) in &self.gap_edges {
                        if g_cals.contains(&v)
                            && !gz_call_edges.contains(&(g_call, v))
                            && self.allow_unbalanced_return_impl(Some(g_call), v)
                        {
                            needs_unbal_seed = true;
                            break;
                        }
                    }
                }
                if needs_unbal_seed {
                    seeds.push(v);
                }
            }
        }

        seeds.sort_unstable();
        seeds.dedup();
        seeds
    }

    #[inline]
    pub(super) fn should_propagate_zero_to_callee(&self, call: InstId, callee: FuncId) -> bool {
        if self.arkui.is_specialized_thin_storage_call(call) {
            return false;
        }
        if self.config.seed_all_functions && self.config.follow_returns_past_seeds {
            return false;
        }
        if !self.zero_needed.get(callee.index()) || !self.in_sink_corridor(callee) {
            return false;
        }
        if self.config.follow_returns_past_seeds && self.is_harness_call(call) {
            return false;
        }
        if self
            .source_cb_edges
            .get(&call)
            .is_some_and(|fs| fs.contains(&callee))
        {
            return false;
        }
        self.gap_at(call, callee).is_some()
            || !self.suppress_body_for_exclusive_summary(call, callee)
    }
}
