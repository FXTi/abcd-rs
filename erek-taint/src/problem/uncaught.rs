//! Precomputed uncaught-exception observer cone (`#99`) and incomplete coroutine
//! suspension helpers (`#100`).
//!
//! `IfdsSolver::process_exit` routes in-function `try`/`catch` handlers covering a
//! `call_site` through `return_flow_out`, whereas `call_uncaught_exit_flow_out`
//! exclusively unwinds uncaught `Op::Throw` and `Op::Call` exits *past* `caller_fid`
//! to `caller_fid`'s own callers. Precomputing the exact set of functions whose
//! uncaught exits can transitively reach at least one catching call site eliminates
//! vacuous uncaught-exit propagation across the non-catching majority of large
//! OpenHarmony bundles (`modules.abc`).

use std::cell::RefCell;
use std::collections::{HashMap, HashSet, VecDeque};

use erek_analysis::dataflow::ifds::{CallGraphOracle, FactId};
use erek_ir::{BlockId, FuncId, InstId, Op, ValueId};

use crate::fact::TaintFact;

use super::{DetHashMap, FuncBitSet, TaintProblem};

/// Bundled uncaught-exception observer cone and coroutine incomplete-pairing tables.
#[derive(Default)]
pub(super) struct UncaughtState {
    /// Functions whose uncaught `Op::Throw` / `Op::Call` exits can transitively
    /// reach an `Op::Call` protected by an in-function `TryRegion` with a catch handler.
    observer_cone: FuncBitSet,
    /// Whether synthetic `__erek_ohos_harness__` itself contains any `TryRegion`s.
    pub(super) harness_has_try_regions: bool,
    /// Per-function suspended/awaited operand values when any `Op::ResumeGenerator`
    /// in that function has `CoroutineIndex::is_pairing_incomplete == true`.
    incomplete_coro_vals: DetHashMap<FuncId, Box<[ValueId]>>,
    /// Memoized `(caller_fid, owner_tag, source_fact_id) -> observable` answers for
    /// uncaught state-fact unwinds (suppressing `*reaches_harness` when `!harness_has_try_regions`).
    uncaught_obs_memo: RefCell<DetHashMap<(FuncId, u32, u32), bool>>,
}

impl UncaughtState {
    pub(super) fn clear_for_replay(&mut self) {
        self.observer_cone = FuncBitSet::default();
        self.harness_has_try_regions = false;
        self.incomplete_coro_vals = DetHashMap::default();
        *self.uncaught_obs_memo.borrow_mut() = DetHashMap::default();
    }
}

impl<'m> TaintProblem<'m> {
    /// Populate [`UncaughtState`] once `gap_edges` and `harness.finalize_call_routing` are ready.
    pub(super) fn init_uncaught_state(&mut self) {
        let n_funcs = self.module.functions.len();
        let mut observer_cone = FuncBitSet::new(n_funcs);
        let mut queue: VecDeque<FuncId> = VecDeque::new();
        let mut catch_all_blocks_by_func: HashMap<FuncId, HashSet<BlockId>> = HashMap::new();

        let harness_has_try_regions = self
            .harness
            .fid
            .and_then(|hf| self.module.func(hf))
            .is_some_and(|hfd| !hfd.try_regions.is_empty());

        let is_valid_callee = |f: FuncId| -> bool {
            Some(f) != self.harness.fid
                && f.index() < n_funcs
                && self
                    .module
                    .func(f)
                    .is_some_and(|fd| !fd.is_external && !fd.blocks.is_empty())
        };

        for (fi, fd) in self.module.functions.iter().enumerate() {
            if fd.is_external || fd.blocks.is_empty() || fd.try_regions.is_empty() {
                continue;
            }
            let fid = FuncId::new(fi as u32);
            let mut any_catch_blocks: HashSet<BlockId> = HashSet::new();
            let mut catch_all_blocks: HashSet<BlockId> = HashSet::new();

            for region in &fd.try_regions {
                if region.catches.is_empty() {
                    continue;
                }
                let has_catch_all = region.catches.iter().any(|c| c.type_class.is_none());
                for &pb in &region.protected {
                    any_catch_blocks.insert(pb);
                    if has_catch_all {
                        catch_all_blocks.insert(pb);
                    }
                }
            }

            if !catch_all_blocks.is_empty() {
                catch_all_blocks_by_func.insert(fid, catch_all_blocks);
            }

            for &b in &fd.blocks {
                if !any_catch_blocks.contains(&b) {
                    continue;
                }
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
                    for &c in self.callgraph.callees_of_call_at(iid) {
                        if is_valid_callee(c) && observer_cone.set(c.index()) {
                            queue.push_back(c);
                        }
                    }
                    if let Some(cbs) = self.gap_edges.get(&iid) {
                        for &cb in cbs {
                            if is_valid_callee(cb) && observer_cone.set(cb.index()) {
                                queue.push_back(cb);
                            }
                        }
                    }
                    if let Some(rcs) = self.require_module_edges.get(&iid) {
                        for &rc in rcs {
                            if is_valid_callee(rc) && observer_cone.set(rc.index()) {
                                queue.push_back(rc);
                            }
                        }
                    }
                }
            }
        }

        while let Some(u) = queue.pop_front() {
            let Some(ufd) = self.module.func(u) else {
                continue;
            };
            let catch_all_opt = catch_all_blocks_by_func.get(&u);
            for &b in &ufd.blocks {
                if catch_all_opt.is_some_and(|s| s.contains(&b)) {
                    continue;
                }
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
                    for &sub in self.callgraph.callees_of_call_at(iid) {
                        if is_valid_callee(sub) && observer_cone.set(sub.index()) {
                            queue.push_back(sub);
                        }
                    }
                    if let Some(cbs) = self.gap_edges.get(&iid) {
                        for &cb in cbs {
                            if is_valid_callee(cb) && observer_cone.set(cb.index()) {
                                queue.push_back(cb);
                            }
                        }
                    }
                    if let Some(rcs) = self.require_module_edges.get(&iid) {
                        for &rc in rcs {
                            if is_valid_callee(rc) && observer_cone.set(rc.index()) {
                                queue.push_back(rc);
                            }
                        }
                    }
                }
            }
        }

        let mut incomplete_coro_vals: DetHashMap<FuncId, Box<[ValueId]>> = DetHashMap::default();
        for site in self.coroutine_idx.sites() {
            if !site.pairing_incomplete || incomplete_coro_vals.contains_key(&site.func) {
                continue;
            }
            let Some(fd) = self.module.func(site.func) else {
                continue;
            };
            let mut vals: Vec<ValueId> = Vec::new();
            for &b in &fd.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    let Some(inst) = self.module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::SuspendGenerator { value, .. }
                        | Op::AwaitUncaught { value, .. }
                        | Op::Await { value }
                            if !vals.contains(value) =>
                        {
                            vals.push(*value);
                        }
                        _ => {}
                    }
                }
            }
            if !vals.is_empty() {
                incomplete_coro_vals.insert(site.func, vals.into_boxed_slice());
            }
        }

        self.uncaught_state = UncaughtState {
            observer_cone,
            harness_has_try_regions,
            incomplete_coro_vals,
            uncaught_obs_memo: RefCell::new(DetHashMap::default()),
        };
    }

    #[inline]
    pub(super) fn has_uncaught_observers_for(&self, func: FuncId) -> bool {
        self.in_path_replay || self.uncaught_state.observer_cone.get(func.index())
    }

    #[inline]
    pub(super) fn incomplete_coro_suspend_vals(&self, func: FuncId) -> &[ValueId] {
        self.uncaught_state
            .incomplete_coro_vals
            .get(&func)
            .map_or(&[], Box::as_ref)
    }

    /// Whether `resume_inst` is a complete `ResumeGenerator` whose result is unused
    /// outside uncaught synthetic rethrows (`!is_pairing_incomplete` and zero
    /// enclosing `catch` handlers on its synthetic rethrow instructions).
    #[inline]
    pub(super) fn is_truly_unused_await_resume(&self, resume_inst: InstId) -> bool {
        !self.coroutine_idx.is_pairing_incomplete(resume_inst)
            && self.coroutine_idx.is_unused_await_resume(resume_inst)
            && self
                .coroutine_idx
                .resume_info(resume_inst)
                .is_none_or(|info| {
                    !info
                        .synth_rethrow_insts
                        .iter()
                        .any(|&rt| self.coroutine_idx.rethrow_has_enclosing_catch(rt))
                })
    }

    /// Gate state-base facts unwinding *past* `call_site` inside `call_uncaught_exit_flow_out`.
    /// Depends solely on `(call_site, callee, source_id, fact)` (never on which `Op::Call`
    /// inside `callee` was coalesced; `Codex P1 #4`).
    pub(super) fn can_uncaught_unwind_observe_state(
        &self,
        call_site: InstId,
        callee: FuncId,
        source_id: FactId,
        fact: &TaintFact,
    ) -> bool {
        if self.in_path_replay {
            return true;
        }
        if self.state_leave_owner_blocks(callee, source_id, fact) {
            return false;
        }
        let Some(caller_fid) = self.links.inst_func(self.module, call_site) else {
            return true;
        };
        if Some(caller_fid) == self.harness.fid {
            return self.uncaught_state.harness_has_try_regions
                && self.allow_state_across_harness(call_site, callee, fact, false);
        }
        if !self.uncaught_state.observer_cone.get(caller_fid.index()) {
            return false;
        }
        if self.uncaught_state.harness_has_try_regions {
            return self.can_caller_observe_returned_state(call_site, callee, source_id, fact);
        }
        let owner_tag = self.returned_state_owner_tag(callee, fact);
        if source_id.0 != 0
            && let Some(&cached) = self.uncaught_state.uncaught_obs_memo.borrow().get(&(
                caller_fid,
                owner_tag,
                source_id.0,
            ))
        {
            return cached;
        }
        let ans = self
            .can_caller_observe_returned_state_uncached(caller_fid, callee, source_id, fact, false);
        if source_id.0 != 0 {
            self.uncaught_state
                .uncaught_obs_memo
                .borrow_mut()
                .insert((caller_fid, owner_tag, source_id.0), ans);
        }
        ans
    }
}
