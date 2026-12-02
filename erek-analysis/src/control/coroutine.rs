//! Linear-time coroutine/async/generator resumption and synthetic-rethrow
//! index (`#100`).
//!
//! Pre-indexes [`Op::ResumeGenerator`] instructions per function in
//! `O(|B_f| + |I_f|)` time with explicit heap workstacks (zero recursion) and
//! deterministic arena/block order (`N20`), fast-skipping functions without
//! [`Op::ResumeGenerator`] in a single scan.

use std::collections::{HashMap, HashSet};

use erek_ir::{
    BlockId, CmpOp, Const, EdgeKind, FuncId, InstId, Module, Op, ResumeMode, UnOp, ValueDef,
    ValueId,
};

/// Pre-indexed resumption, suspension/await pairing, and synthetic-rethrow
/// metadata for a single [`Op::ResumeGenerator`] instruction (`#100`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResumeSiteInfo {
    /// Owning function of [`Self::resume_inst`].
    pub func: FuncId,
    /// The [`Op::ResumeGenerator`] instruction.
    pub resume_inst: InstId,
    /// Peeled coroutine/generator handle (`genobj` / `funcobj`).
    pub handle: ValueId,
    /// Backward-paired [`Op::SuspendGenerator`] instructions on the same peeled handle.
    pub suspend_insts: Vec<InstId>,
    /// Backward-paired awaited/yielded [`ValueId`]s in deterministic encounter
    /// order (exact parity with [`super::awaited_values_for_resume`]).
    pub awaited_values: Vec<ValueId>,
    /// `true` when [`Self::handle`] traces (across [`Op::Mov`] / [`Op::Phi`])
    /// to [`Op::AsyncFunctionEnter`].
    pub is_async_await: bool,
    /// Verified compiler-emitted `mode == ResumeMode::Throw` (`1`) synthetic
    /// rethrow instructions ([`Op::Throw`], [`Op::AsyncReject`], or
    /// [`Op::AsyncGeneratorReject`]) consuming this resumption's result.
    pub synth_rethrow_insts: Vec<InstId>,
    /// `true` iff [`Self::resume_inst`] produces a result and every non-[`Op::Mov`]
    /// instruction in [`Self::func`] using that result (or any transitive
    /// [`Op::Mov`] alias of it) belongs to [`Self::synth_rethrow_insts`].
    pub result_unused_except_rethrow: bool,
    /// `true` when [`Self::suspend_insts`] is empty, [`Self::handle`] is not a
    /// direct coroutine handle (`CreateGenerator`, `CreateAsyncGenerator`,
    /// `AsyncFunctionEnter`), or another `SuspendGenerator`/`AwaitUncaught` in
    /// the function uses a non-direct/aliased handle that may alias [`Self::handle`].
    pub pairing_incomplete: bool,
}

/// Module- or function-scoped index of coroutine [`Op::ResumeGenerator`] sites
/// and verified `ResumeMode::Throw` synthetic rethrow blocks (`#100`).
#[derive(Clone, Debug, Default)]
pub struct CoroutineIndex {
    sites: Vec<ResumeSiteInfo>,
    resume_by_inst: HashMap<InstId, usize>,
    await_resume: HashMap<InstId, Vec<ValueId>>,
    synth_rethrow_insts: HashSet<InstId>,
    caught_synth_rethrow_insts: HashSet<InstId>,
    rethrow_blocks: HashSet<BlockId>,
}

impl CoroutineIndex {
    /// Build a [`CoroutineIndex`] across all functions in `module`,
    /// fast-skipping functions with zero [`Op::ResumeGenerator`] instructions.
    #[must_use]
    pub fn build(module: &Module) -> Self {
        let mut index = Self::default();
        for fi in 0..module.functions.len() {
            index.index_function(module, FuncId::new(fi as u32));
        }
        index
    }

    /// Build a [`CoroutineIndex`] scoped to a single function `func`.
    #[must_use]
    pub fn build_for_func(module: &Module, func: FuncId) -> Self {
        let mut index = Self::default();
        index.index_function(module, func);
        index
    }

    /// All indexed [`ResumeSiteInfo`] entries in deterministic block/instruction order.
    #[must_use]
    #[inline]
    pub fn sites(&self) -> &[ResumeSiteInfo] {
        &self.sites
    }

    /// Whether zero [`Op::ResumeGenerator`] sites were found.
    #[must_use]
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.sites.is_empty()
    }

    /// Look up the [`ResumeSiteInfo`] for a [`Op::ResumeGenerator`] instruction `inst`.
    #[must_use]
    #[inline]
    pub fn resume_info(&self, inst: InstId) -> Option<&ResumeSiteInfo> {
        let &idx = self.resume_by_inst.get(&inst)?;
        self.sites.get(idx)
    }

    /// Backward-paired awaited/yielded [`ValueId`]s for `inst` (`&[]` if absent).
    #[must_use]
    #[inline]
    pub fn awaited_values(&self, inst: InstId) -> &[ValueId] {
        self.resume_info(inst)
            .map_or(&[], |info| info.awaited_values.as_slice())
    }

    /// Whether `inst` is an [`Op::ResumeGenerator`] whose result is unused
    /// outside verified `ResumeMode::Throw` synthetic rethrow instructions.
    #[must_use]
    #[inline]
    pub fn is_unused_await_resume(&self, inst: InstId) -> bool {
        self.resume_info(inst)
            .is_some_and(|info| info.result_unused_except_rethrow)
    }

    /// Whether `inst` is a verified compiler-emitted `ResumeMode::Throw`
    /// synthetic rethrow (`Throw`, `AsyncReject`, or `AsyncGeneratorReject`).
    #[must_use]
    #[inline]
    pub fn is_synth_rethrow_inst(&self, inst: InstId) -> bool {
        self.synth_rethrow_insts.contains(&inst)
    }

    /// Whether `inst` is a polarity-verified `ResumeMode::Throw` synthetic
    /// rethrow instruction (`Throw`, `AsyncReject`, or `AsyncGeneratorReject`).
    #[must_use]
    #[inline]
    pub fn is_synthetic_rethrow_throw(&self, inst: InstId) -> bool {
        self.synth_rethrow_insts.contains(&inst)
    }

    /// Whether `inst` is a verified synthetic rethrow whose block is covered by
    /// at least one in-function `TryRegion` with a non-empty catch list.
    #[must_use]
    #[inline]
    pub fn rethrow_has_enclosing_catch(&self, inst: InstId) -> bool {
        self.caught_synth_rethrow_insts.contains(&inst)
    }

    /// Whether `resume_inst` has incomplete/ambiguous suspension pairing (no
    /// paired `SuspendGenerator`, a non-direct coroutine handle such as `Phi` or
    /// `Param`, or an ambiguous `SuspendGenerator`/`AwaitUncaught` handle in the
    /// same function).
    #[must_use]
    #[inline]
    pub fn is_pairing_incomplete(&self, resume_inst: InstId) -> bool {
        self.resume_info(resume_inst)
            .is_none_or(|info| info.pairing_incomplete)
    }

    /// Whether `block` is a verified compiler-emitted `ResumeMode::Throw`
    /// synthetic rethrow target block.
    #[must_use]
    #[inline]
    pub fn is_rethrow_block(&self, block: BlockId) -> bool {
        self.rethrow_blocks.contains(&block)
    }

    /// Borrow the `ResumeGenerator InstId -> awaited ValueIds` map (containing
    /// entries with non-empty `awaited_values`, matching
    /// [`super::build_await_resume_map`]).
    #[must_use]
    #[inline]
    pub fn await_resume_map(&self) -> &HashMap<InstId, Vec<ValueId>> {
        &self.await_resume
    }

    /// Consume the index and return the owned `ResumeGenerator -> awaited ValueIds` map.
    #[must_use]
    #[inline]
    pub fn into_await_resume_map(self) -> HashMap<InstId, Vec<ValueId>> {
        self.await_resume
    }

    fn index_function(&mut self, module: &Module, func: FuncId) {
        let Some(fd) = module.func(func) else {
            return;
        };
        if fd.is_external || fd.blocks.is_empty() {
            return;
        }

        // Fast path: scan once for any `Op::ResumeGenerator`; >98% of functions
        // have none and return immediately with zero allocations.
        let has_resume = fd.blocks.iter().any(|&b| {
            module.block(b).is_some_and(|bb| {
                bb.insts.iter().any(|&iid| {
                    matches!(
                        module.inst(iid).map(|i| &i.op),
                        Some(Op::ResumeGenerator { .. })
                    )
                })
            })
        });
        if !has_resume {
            return;
        }

        let n_blocks = fd.blocks.len();
        let mut block_to_idx: HashMap<BlockId, usize> = HashMap::with_capacity(n_blocks);
        for (bi, &b) in fd.blocks.iter().enumerate() {
            block_to_idx.entry(b).or_insert(bi);
        }

        // Memoized cycle-safe `Mov`-peeling helper (`O(|I_f|)` amortized across the function).
        let mut mov_memo: HashMap<ValueId, ValueId> = HashMap::new();
        let mut mov_trail: Vec<ValueId> = Vec::new();
        let mut mov_seen: HashSet<ValueId> = HashSet::new();

        // Precompute normal in-function predecessor indices in `bb.preds.iter().rev()`
        // order (so LIFO `stack.pop()` matches `awaited_values_for_resume` exactly)
        // plus per-handle, per-block ascending coroutine event slices (`O(|I_f|)`).
        let mut norm_preds: Vec<Vec<usize>> = Vec::with_capacity(n_blocks);
        let mut has_exc_pred: Vec<bool> = vec![false; n_blocks];
        let mut events_by_handle: HashMap<ValueId, HandleBlockEvents> = HashMap::new();
        let mut inst_pos_of: HashMap<InstId, (usize, usize)> = HashMap::new();
        let mut raw_resumes: Vec<(usize, usize, InstId, ValueId, Option<ValueId>)> = Vec::new();
        let mut has_ambiguous_suspend_handle = false;

        for (bi, &b) in fd.blocks.iter().enumerate() {
            let Some(bb) = module.block(b) else {
                norm_preds.push(Vec::new());
                continue;
            };
            let mut preds = Vec::new();
            for edge in bb.preds.iter().rev() {
                match edge.kind {
                    EdgeKind::Normal => {
                        if let Some(&pbi) = block_to_idx.get(&edge.from) {
                            preds.push(pbi);
                        }
                    }
                    EdgeKind::Exceptional => {
                        has_exc_pred[bi] = true;
                    }
                }
            }
            norm_preds.push(preds);

            for (pos, &iid) in bb.insts.iter().enumerate() {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::AwaitUncaught { funcobj, value } => {
                        let h = peel_mov_memo(
                            module,
                            *funcobj,
                            &mut mov_memo,
                            &mut mov_trail,
                            &mut mov_seen,
                        );
                        if !is_direct_coro_handle(module, h) {
                            has_ambiguous_suspend_handle = true;
                        }
                        events_by_handle
                            .entry(h)
                            .or_default()
                            .entry(bi)
                            .or_default()
                            .push((pos, iid, CoroEvent::AwaitUncaught(*value)));
                    }
                    Op::SuspendGenerator { genobj, value } => {
                        let h = peel_mov_memo(
                            module,
                            *genobj,
                            &mut mov_memo,
                            &mut mov_trail,
                            &mut mov_seen,
                        );
                        if !is_direct_coro_handle(module, h) {
                            has_ambiguous_suspend_handle = true;
                        }
                        events_by_handle
                            .entry(h)
                            .or_default()
                            .entry(bi)
                            .or_default()
                            .push((pos, iid, CoroEvent::Suspend(*value)));
                    }
                    Op::ResumeGenerator { genobj } => {
                        let h = peel_mov_memo(
                            module,
                            *genobj,
                            &mut mov_memo,
                            &mut mov_trail,
                            &mut mov_seen,
                        );
                        inst_pos_of.insert(iid, (bi, pos));
                        events_by_handle
                            .entry(h)
                            .or_default()
                            .entry(bi)
                            .or_default()
                            .push((pos, iid, CoroEvent::Resume));
                        raw_resumes.push((bi, pos, iid, h, inst.result));
                    }
                    Op::GetResumeMode { .. } => {
                        inst_pos_of.insert(iid, (bi, pos));
                    }
                    _ => {}
                }
            }
        }

        let mut catch_handlers: HashSet<BlockId> = HashSet::new();
        let mut protected_with_catch: HashSet<BlockId> = HashSet::new();
        for region in &fd.try_regions {
            if !region.catches.is_empty() {
                for &pb in &region.protected {
                    protected_with_catch.insert(pb);
                }
            }
            for catch in &region.catches {
                catch_handlers.insert(catch.handler);
            }
        }

        let mut async_handle_memo: HashMap<ValueId, bool> = HashMap::new();
        let mut direct_handle_memo: HashMap<ValueId, bool> = HashMap::new();
        let base_site_offset = self.sites.len();
        let mut rv_to_site_idx: HashMap<ValueId, usize> = HashMap::with_capacity(raw_resumes.len());
        let mut visited_stamp: Vec<u32> = vec![0; n_blocks];
        let mut cur_stamp = 0u32;
        let mut walk_stack: Vec<usize> = Vec::new();

        for (start_bi, start_pos, resume_iid, target_gen, result_opt) in raw_resumes {
            let mut suspend_insts: Vec<InstId> = Vec::new();
            let mut awaited_values: Vec<ValueId> = Vec::new();
            let push_val = |out: &mut Vec<ValueId>, v: ValueId| {
                if !out.contains(&v) {
                    out.push(v);
                }
            };
            let push_inst = |out: &mut Vec<InstId>, i: InstId| {
                if !out.contains(&i) {
                    out.push(i);
                }
            };

            let per_block = events_by_handle.get(&target_gen);
            let mut stopped_in_start = false;
            if let Some(start_evs) = per_block.and_then(|m| m.get(&start_bi)) {
                let cut = start_evs.partition_point(|&(ev_pos, _, _)| ev_pos < start_pos);
                for &(_, ev_iid, ref ev) in start_evs[..cut].iter().rev() {
                    match *ev {
                        CoroEvent::AwaitUncaught(val) => {
                            push_val(&mut awaited_values, val);
                            stopped_in_start = true;
                            break;
                        }
                        CoroEvent::Suspend(val) => {
                            push_inst(&mut suspend_insts, ev_iid);
                            push_val(&mut awaited_values, val);
                        }
                        CoroEvent::Resume => {
                            stopped_in_start = true;
                            break;
                        }
                    }
                }
            }

            if !stopped_in_start && let Some(handle_blocks) = per_block {
                cur_stamp = cur_stamp.wrapping_add(1);
                if cur_stamp == 0 {
                    visited_stamp.fill(0);
                    cur_stamp = 1;
                }
                walk_stack.clear();
                walk_stack.extend_from_slice(&norm_preds[start_bi]);

                while let Some(bi) = walk_stack.pop() {
                    if visited_stamp[bi] == cur_stamp {
                        continue;
                    }
                    visited_stamp[bi] = cur_stamp;

                    let mut stopped = false;
                    if let Some(evs) = handle_blocks.get(&bi) {
                        for &(_, ev_iid, ref ev) in evs.iter().rev() {
                            match *ev {
                                CoroEvent::AwaitUncaught(val) => {
                                    push_val(&mut awaited_values, val);
                                    stopped = true;
                                    break;
                                }
                                CoroEvent::Suspend(val) => {
                                    push_inst(&mut suspend_insts, ev_iid);
                                    push_val(&mut awaited_values, val);
                                }
                                CoroEvent::Resume => {
                                    stopped = true;
                                    break;
                                }
                            }
                        }
                    }
                    if !stopped {
                        for &pred_bi in &norm_preds[bi] {
                            if visited_stamp[pred_bi] != cur_stamp {
                                walk_stack.push(pred_bi);
                            }
                        }
                    }
                }
            }

            let is_async_await = *async_handle_memo
                .entry(target_gen)
                .or_insert_with(|| traces_to_async_enter(module, target_gen));
            let is_direct = *direct_handle_memo
                .entry(target_gen)
                .or_insert_with(|| is_direct_coro_handle(module, target_gen));
            let pairing_incomplete =
                suspend_insts.is_empty() || !is_direct || has_ambiguous_suspend_handle;

            let site_idx = self.sites.len();
            if !awaited_values.is_empty() {
                self.await_resume.insert(resume_iid, awaited_values.clone());
            }
            if let Some(rv) = result_opt {
                let peeled_rv =
                    peel_mov_memo(module, rv, &mut mov_memo, &mut mov_trail, &mut mov_seen);
                rv_to_site_idx.insert(peeled_rv, site_idx);
            }
            self.resume_by_inst.insert(resume_iid, site_idx);
            self.sites.push(ResumeSiteInfo {
                func,
                resume_inst: resume_iid,
                handle: target_gen,
                suspend_insts,
                awaited_values,
                is_async_await,
                synth_rethrow_insts: Vec::new(),
                result_unused_except_rethrow: result_opt.is_some(),
                pairing_incomplete,
            });
        }

        // Match polarity-verified `GetResumeMode` -> `Compare(..., 1)` ->
        // `CondBranch` or `GetResumeMode` -> `Switch` synthetic rethrow blocks
        // across `fd.blocks`, verifying no intervening `ResumeGenerator` on
        // `mode_handle` can execute between `resume_inst` and `GetResumeMode`.
        for (branch_bi, &branch_bb_id) in fd.blocks.iter().enumerate() {
            let Some(branch_bb) = module.block(branch_bb_id) else {
                continue;
            };
            let Some(&last_iid) = branch_bb.insts.last() else {
                continue;
            };
            let matched = match module.inst(last_iid).map(|i| &i.op) {
                Some(Op::CondBranch {
                    cond,
                    true_dest,
                    false_dest,
                }) if *true_dest != *false_dest => match_throw_mode_branch(
                    module,
                    *cond,
                    *true_dest,
                    *false_dest,
                    &mut mov_memo,
                    &mut mov_trail,
                    &mut mov_seen,
                ),
                Some(Op::Switch(sw)) => match_throw_mode_switch(
                    module,
                    sw,
                    &mut mov_memo,
                    &mut mov_trail,
                    &mut mov_seen,
                ),
                _ => None,
            };
            let Some((mode_iid, mode_handle, throw_target)) = matched else {
                continue;
            };

            let Some(&rb_bi) = block_to_idx.get(&throw_target) else {
                continue;
            };
            if rb_bi == branch_bi
                || has_exc_pred[rb_bi]
                || catch_handlers.contains(&throw_target)
                || norm_preds[rb_bi].as_slice() != [branch_bi]
            {
                continue;
            }
            let Some(rb_bb) = module.block(throw_target) else {
                continue;
            };
            if let Some((rethrow_iid, peeled_thrown)) = match_pure_rethrow_block(
                module,
                rb_bb,
                mode_handle,
                &mut mov_memo,
                &mut mov_trail,
                &mut mov_seen,
            ) && let Some(&site_idx) = rv_to_site_idx.get(&peeled_thrown)
                && site_idx >= base_site_offset
                && self.sites[site_idx].handle == mode_handle
                && no_intervening_resume_on_handle(
                    self.sites[site_idx].resume_inst,
                    mode_iid,
                    &inst_pos_of,
                    events_by_handle.get(&mode_handle),
                    &norm_preds,
                    &mut visited_stamp,
                    &mut cur_stamp,
                    &mut walk_stack,
                )
            {
                if !self.sites[site_idx]
                    .synth_rethrow_insts
                    .contains(&rethrow_iid)
                {
                    self.sites[site_idx].synth_rethrow_insts.push(rethrow_iid);
                }
                self.synth_rethrow_insts.insert(rethrow_iid);
                if protected_with_catch.contains(&throw_target) {
                    self.caught_synth_rethrow_insts.insert(rethrow_iid);
                }
                self.rethrow_blocks.insert(throw_target);
            }
        }

        // Single linear pass over all non-`Mov` instructions in `func` to set
        // `result_unused_except_rethrow` accurately (`O(|I_f|)`).
        if !rv_to_site_idx.is_empty() {
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    if matches!(inst.op, Op::Mov { .. }) {
                        continue;
                    }
                    inst.op.for_each_operand(|op_val| {
                        let root = peel_mov_memo(
                            module,
                            op_val,
                            &mut mov_memo,
                            &mut mov_trail,
                            &mut mov_seen,
                        );
                        if let Some(&site_idx) = rv_to_site_idx.get(&root)
                            && site_idx >= base_site_offset
                            && !self.sites[site_idx].synth_rethrow_insts.contains(&iid)
                        {
                            self.sites[site_idx].result_unused_except_rethrow = false;
                        }
                    });
                }
            }
        }
    }
}

enum CoroEvent {
    AwaitUncaught(ValueId),
    Suspend(ValueId),
    Resume,
}

type HandleBlockEvents = HashMap<usize, Vec<(usize, InstId, CoroEvent)>>;

fn is_direct_coro_handle(module: &Module, peeled_handle: ValueId) -> bool {
    let Some(ValueDef::Inst(iid)) = module.value(peeled_handle).map(|v| v.def) else {
        return false;
    };
    matches!(
        module.inst(iid).map(|i| &i.op),
        Some(Op::CreateGenerator { .. } | Op::CreateAsyncGenerator { .. } | Op::AsyncFunctionEnter)
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "reuses caller-allocated stamp buffers for O(|B_f|) epoch verification"
)]
fn no_intervening_resume_on_handle(
    resume_iid: InstId,
    mode_iid: InstId,
    inst_pos_of: &HashMap<InstId, (usize, usize)>,
    handle_blocks: Option<&HandleBlockEvents>,
    norm_preds: &[Vec<usize>],
    visited_stamp: &mut [u32],
    cur_stamp: &mut u32,
    walk_stack: &mut Vec<usize>,
) -> bool {
    let Some(&(res_bi, res_pos)) = inst_pos_of.get(&resume_iid) else {
        return false;
    };
    let Some(&(mode_bi, mode_pos)) = inst_pos_of.get(&mode_iid) else {
        return false;
    };
    let Some(blocks_map) = handle_blocks else {
        return false;
    };

    if res_bi == mode_bi && res_pos < mode_pos {
        if let Some(evs) = blocks_map.get(&mode_bi) {
            let lo = evs.partition_point(|&(p, _, _)| p <= res_pos);
            let hi = evs.partition_point(|&(p, _, _)| p < mode_pos);
            return !evs[lo..hi]
                .iter()
                .any(|(_, _, ev)| matches!(ev, CoroEvent::Resume));
        }
        return true;
    }

    if let Some(evs) = blocks_map.get(&mode_bi) {
        let hi = evs.partition_point(|&(p, _, _)| p < mode_pos);
        if evs[..hi]
            .iter()
            .any(|(_, _, ev)| matches!(ev, CoroEvent::Resume))
        {
            return false;
        }
    }
    if norm_preds[mode_bi].is_empty() {
        return false;
    }

    *cur_stamp = cur_stamp.wrapping_add(1);
    if *cur_stamp == 0 {
        visited_stamp.fill(0);
        *cur_stamp = 1;
    }
    let stamp = *cur_stamp;
    walk_stack.clear();
    walk_stack.extend_from_slice(&norm_preds[mode_bi]);

    while let Some(bi) = walk_stack.pop() {
        if visited_stamp[bi] == stamp {
            continue;
        }
        visited_stamp[bi] = stamp;
        if bi == res_bi {
            if let Some(evs) = blocks_map.get(&res_bi) {
                let lo = evs.partition_point(|&(p, _, _)| p <= res_pos);
                if evs[lo..]
                    .iter()
                    .any(|(_, _, ev)| matches!(ev, CoroEvent::Resume))
                {
                    return false;
                }
            }
            continue;
        }
        if let Some(evs) = blocks_map.get(&bi)
            && evs.iter().any(|(_, _, ev)| matches!(ev, CoroEvent::Resume))
        {
            return false;
        }
        if norm_preds[bi].is_empty() {
            return false;
        }
        for &pred_bi in &norm_preds[bi] {
            if visited_stamp[pred_bi] != stamp {
                walk_stack.push(pred_bi);
            }
        }
    }
    true
}

fn peel_mov_memo(
    module: &Module,
    start: ValueId,
    memo: &mut HashMap<ValueId, ValueId>,
    trail: &mut Vec<ValueId>,
    seen: &mut HashSet<ValueId>,
) -> ValueId {
    if let Some(&cached) = memo.get(&start) {
        return cached;
    }
    trail.clear();
    seen.clear();
    let mut cur = start;
    while seen.insert(cur) {
        if let Some(&cached) = memo.get(&cur) {
            cur = cached;
            break;
        }
        let Some(val) = module.value(cur) else {
            break;
        };
        let ValueDef::Inst(iid) = val.def else {
            break;
        };
        let Some(Op::Mov { src }) = module.inst(iid).map(|i| &i.op) else {
            break;
        };
        trail.push(cur);
        cur = *src;
    }
    for &v in trail.iter() {
        memo.insert(v, cur);
    }
    memo.insert(start, cur);
    cur
}

/// Check whether `handle` traces (across `Mov` and loop-header `Phi`s) to
/// [`Op::AsyncFunctionEnter`] using an explicit workstack.
fn traces_to_async_enter(module: &Module, handle: ValueId) -> bool {
    let mut stack = vec![handle];
    let mut visited = HashSet::new();
    let mut saw_enter = false;
    while let Some(v) = stack.pop() {
        if !visited.insert(v) {
            continue;
        }
        let Some(val) = module.value(v) else {
            return false;
        };
        let ValueDef::Inst(iid) = val.def else {
            return false;
        };
        let Some(inst) = module.inst(iid) else {
            return false;
        };
        match &inst.op {
            Op::AsyncFunctionEnter => {
                saw_enter = true;
            }
            Op::Mov { src } => {
                stack.push(*src);
            }
            Op::Phi { entries } => {
                if entries.is_empty() {
                    return false;
                }
                for (_, incoming) in entries {
                    if *incoming != v {
                        stack.push(*incoming);
                    }
                }
            }
            _ => return false,
        }
    }
    saw_enter
}

fn const_id_resume_mode(module: &Module, cid: erek_ir::ConstId) -> Option<ResumeMode> {
    let code: i64 = match module.consts.get(cid)? {
        Const::Int8(v) => i64::from(*v),
        Const::Int32(v) => i64::from(*v as i32),
        Const::Int64(v) => *v,
        Const::UInt64(v) => i64::try_from(*v).ok()?,
        Const::Float32(bits) => {
            let f = f32::from_bits(*bits);
            if !f.is_finite() || f.fract() != 0.0 || !(-16.0..=16.0).contains(&f) {
                return None;
            }
            f as i64
        }
        Const::Number(bits) => {
            let f = f64::from_bits(*bits);
            if !f.is_finite() || f.fract() != 0.0 || !(-16.0..=16.0).contains(&f) {
                return None;
            }
            f as i64
        }
        _ => return None,
    };
    ResumeMode::from_code(code)
}

/// Extract an integer [`ResumeMode`] code (`0..=2`) from a constant SSA value,
/// returning `None` for non-integer or out-of-range constants.
fn const_resume_mode(
    module: &Module,
    val: ValueId,
    memo: &mut HashMap<ValueId, ValueId>,
    trail: &mut Vec<ValueId>,
    seen: &mut HashSet<ValueId>,
) -> Option<ResumeMode> {
    let root = peel_mov_memo(module, val, memo, trail, seen);
    let cid = match module.value(root)?.def {
        ValueDef::Const(c) => c,
        ValueDef::Inst(iid) => match &module.inst(iid)?.op {
            Op::LoadConst(c) => *c,
            _ => return None,
        },
        ValueDef::Param(_) | ValueDef::ExceptionParam(_) => return None,
    };
    const_id_resume_mode(module, cid)
}

/// Match `GetResumeMode { genobj }` dispatched via [`Op::Switch`] where an
/// explicit `ResumeMode::Throw` (`1`) case jumps to a dedicated target block
/// distinct from `default_dest` and from all non-`Throw` cases.
fn match_throw_mode_switch(
    module: &Module,
    sw: &erek_ir::SwitchData,
    memo: &mut HashMap<ValueId, ValueId>,
    trail: &mut Vec<ValueId>,
    seen: &mut HashSet<ValueId>,
) -> Option<(InstId, ValueId, BlockId)> {
    let disc = peel_mov_memo(module, sw.discriminant, memo, trail, seen);
    let ValueDef::Inst(mode_iid) = module.value(disc)?.def else {
        return None;
    };
    let Op::GetResumeMode { genobj } = &module.inst(mode_iid)?.op else {
        return None;
    };
    let mode_handle = peel_mov_memo(module, *genobj, memo, trail, seen);

    // First matching case wins in `Op::Switch` evaluation order.
    let mut throw_target = None;
    for &(cid, dest) in &sw.cases {
        if const_id_resume_mode(module, cid) == Some(ResumeMode::Throw) {
            throw_target = Some(dest);
            break;
        }
    }
    let target = throw_target?;
    if sw.default_dest == target {
        return None;
    }
    for &(cid, dest) in &sw.cases {
        if dest == target && const_id_resume_mode(module, cid) != Some(ResumeMode::Throw) {
            return None;
        }
    }
    Some((mode_iid, mode_handle, target))
}

/// Match `GetResumeMode { genobj }` compared against `ResumeMode::Throw` (`1`)
/// through optional `Mov` and boolean negation/truthiness `UnaryOp`s, returning
/// `(peeled_genobj_handle, exact_throw_branch_target)`.
fn match_throw_mode_branch(
    module: &Module,
    cond: ValueId,
    true_dest: BlockId,
    false_dest: BlockId,
    memo: &mut HashMap<ValueId, ValueId>,
    trail: &mut Vec<ValueId>,
    seen: &mut HashSet<ValueId>,
) -> Option<(InstId, ValueId, BlockId)> {
    let mut cur = cond;
    let mut negated = false;
    let mut visited = HashSet::new();
    let (cmp_op, lhs, rhs) = loop {
        if !visited.insert(cur) {
            return None;
        }
        let ValueDef::Inst(iid) = module.value(cur)?.def else {
            return None;
        };
        match &module.inst(iid)?.op {
            Op::Mov { src } => cur = *src,
            Op::UnaryOp {
                op: UnOp::LogicalNot | UnOp::IsFalse | UnOp::JumpEqz,
                operand,
            } => {
                negated = !negated;
                cur = *operand;
            }
            Op::UnaryOp {
                op: UnOp::IsTrue | UnOp::JumpNez,
                operand,
            } => {
                cur = *operand;
            }
            Op::Compare { op, lhs, rhs } => break (*op, *lhs, *rhs),
            _ => return None,
        }
    };

    let extract_mode_handle = |v: ValueId,
                               memo: &mut HashMap<ValueId, ValueId>,
                               trail: &mut Vec<ValueId>,
                               seen: &mut HashSet<ValueId>|
     -> Option<(InstId, ValueId)> {
        let r = peel_mov_memo(module, v, memo, trail, seen);
        let ValueDef::Inst(iid) = module.value(r)?.def else {
            return None;
        };
        match &module.inst(iid)?.op {
            Op::GetResumeMode { genobj } => {
                Some((iid, peel_mov_memo(module, *genobj, memo, trail, seen)))
            }
            _ => None,
        }
    };

    let (mode_iid, mode_handle) = if let Some(mh) = extract_mode_handle(lhs, memo, trail, seen)
        && const_resume_mode(module, rhs, memo, trail, seen) == Some(ResumeMode::Throw)
    {
        mh
    } else if let Some(mh) = extract_mode_handle(rhs, memo, trail, seen)
        && const_resume_mode(module, lhs, memo, trail, seen) == Some(ResumeMode::Throw)
    {
        mh
    } else {
        return None;
    };

    let throw_when_cond_true = match cmp_op {
        CmpOp::Eq | CmpOp::StrictEq => !negated,
        CmpOp::NotEq | CmpOp::StrictNotEq => negated,
        _ => return None,
    };
    let target = if throw_when_cond_true {
        true_dest
    } else {
        false_dest
    };
    Some((mode_iid, mode_handle, target))
}

fn is_const_undefined(
    module: &Module,
    val: ValueId,
    memo: &mut HashMap<ValueId, ValueId>,
    trail: &mut Vec<ValueId>,
    seen: &mut HashSet<ValueId>,
) -> bool {
    let root = peel_mov_memo(module, val, memo, trail, seen);
    let cid = match module.value(root).map(|v| v.def) {
        Some(ValueDef::Const(c)) => c,
        Some(ValueDef::Inst(iid)) => match module.inst(iid).map(|i| &i.op) {
            Some(Op::LoadConst(c)) => *c,
            _ => return false,
        },
        _ => return false,
    };
    matches!(module.consts.get(cid), Some(Const::Undefined))
}

/// Verify `rb` contains ONLY `Mov` / `PopLexEnv` / matching `SetGeneratorState`
/// instructions followed by a final `Op::Throw { value }` (+ optional
/// `Unreachable`) or `Op::AsyncReject` / `Op::AsyncGeneratorReject` (+ optional
/// `Return` of the rejected promise or `Undefined`), returning
/// `(rethrow_iid, peeled_thrown_value)`.
fn match_pure_rethrow_block(
    module: &Module,
    rb: &erek_ir::Block,
    mode_handle: ValueId,
    memo: &mut HashMap<ValueId, ValueId>,
    trail: &mut Vec<ValueId>,
    seen: &mut HashSet<ValueId>,
) -> Option<(InstId, ValueId)> {
    let mut idx = 0usize;
    let insts = &rb.insts;
    while idx < insts.len() {
        let iid = insts[idx];
        let inst = module.inst(iid)?;
        match &inst.op {
            Op::Mov { .. } | Op::PopLexEnv => {
                idx += 1;
            }
            Op::SetGeneratorState { genobj, .. }
                if peel_mov_memo(module, *genobj, memo, trail, seen) == mode_handle =>
            {
                idx += 1;
            }
            Op::Throw { value } => {
                let peeled_val = peel_mov_memo(module, *value, memo, trail, seen);
                for &tail_iid in &insts[idx + 1..] {
                    let tail = module.inst(tail_iid)?;
                    if !matches!(tail.op, Op::Unreachable) {
                        return None;
                    }
                }
                return Some((iid, peeled_val));
            }
            Op::AsyncReject { funcobj, value }
            | Op::AsyncGeneratorReject {
                genobj: funcobj,
                value,
            } => {
                if peel_mov_memo(module, *funcobj, memo, trail, seen) != mode_handle {
                    return None;
                }
                let peeled_val = peel_mov_memo(module, *value, memo, trail, seen);
                let reject_res = inst
                    .result
                    .map(|r| peel_mov_memo(module, r, memo, trail, seen));
                for (rem_i, &tail_iid) in insts[idx + 1..].iter().enumerate() {
                    let is_last = idx + 1 + rem_i + 1 == insts.len();
                    let tail = module.inst(tail_iid)?;
                    match &tail.op {
                        Op::Mov { .. } | Op::PopLexEnv => {}
                        Op::LoadConst(cid)
                            if matches!(module.consts.get(*cid), Some(Const::Undefined)) => {}
                        Op::Return { value: ret_opt } if is_last => match ret_opt {
                            None => {}
                            Some(rv) => {
                                let pr = peel_mov_memo(module, *rv, memo, trail, seen);
                                if pr == peeled_val
                                    || (Some(pr) != reject_res
                                        && !is_const_undefined(module, pr, memo, trail, seen))
                                {
                                    return None;
                                }
                            }
                        },
                        Op::Unreachable if is_last => {}
                        _ => return None,
                    }
                }
                return Some((iid, peeled_val));
            }
            _ => return None,
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::*;

    fn inst_of(m: &Module, v: ValueId) -> InstId {
        match m.value(v).expect("value").def {
            ValueDef::Inst(i) => i,
            other => panic!("expected Inst value, got {other:?}"),
        }
    }

    #[test]
    fn user_throw_on_return_branch_is_never_classified_as_synth_rethrow() {
        // Models `const e = await p; throw e;`:
        // - `b_synth` (`mode === 1`, `true_dest`) IS a synthetic rethrow;
        // - `b_cont` (`mode !== 1`, `false_dest`) executes `const e = resumed; throw e;`
        //   in user code — MUST NOT be classified as `is_synth_rethrow_inst`,
        //   MUST NOT mark `b_cont` as `is_rethrow_block`, and MUST keep
        //   `is_unused_await_resume == false`!
        let mut m = mk_module();
        let f = add_func(&mut m);
        let b_entry = entry_of(&m, f);
        let b_synth = add_block(&mut m, f);
        let b_cont = add_block(&mut m, f);

        let genobj = emit(&mut m, b_entry, Op::AsyncFunctionEnter);
        let promised = load_string(&mut m, b_entry, "err_payload");
        let aw = emit(
            &mut m,
            b_entry,
            Op::AwaitUncaught {
                funcobj: genobj,
                value: promised,
            },
        );
        let _ = emit(&mut m, b_entry, Op::SuspendGenerator { genobj, value: aw });
        let resumed = emit(&mut m, b_entry, Op::ResumeGenerator { genobj });
        let resume_iid = inst_of(&m, resumed);
        let mode = emit(&mut m, b_entry, Op::GetResumeMode { genobj });
        let one = load_number(&mut m, b_entry, 1.0);
        let cmp = emit(
            &mut m,
            b_entry,
            Op::Compare {
                op: CmpOp::StrictEq,
                lhs: mode,
                rhs: one,
            },
        );
        emit_void(
            &mut m,
            b_entry,
            Op::CondBranch {
                cond: cmp,
                true_dest: b_synth,
                false_dest: b_cont,
            },
        );
        link(&mut m, b_entry, b_synth);
        link(&mut m, b_entry, b_cont);

        // `b_synth`: compiler-emitted `mode === 1` synthetic rethrow.
        let synth_throw = emit_void(&mut m, b_synth, Op::Throw { value: resumed });
        emit_void(&mut m, b_synth, Op::Unreachable);

        // `b_cont`: user code `const e = await p; throw e;` on the `RETURN`/`NEXT` branch!
        let e_user = emit(&mut m, b_cont, Op::Mov { src: resumed });
        let user_throw = emit_void(&mut m, b_cont, Op::Throw { value: e_user });
        emit_void(&mut m, b_cont, Op::Unreachable);

        let idx = CoroutineIndex::build(&m);
        let info = idx.resume_info(resume_iid).expect("resume site indexed");
        assert!(info.is_async_await);
        assert_eq!(info.awaited_values, vec![aw, promised]);
        assert_eq!(info.synth_rethrow_insts, vec![synth_throw]);
        assert!(!info.result_unused_except_rethrow);

        assert!(idx.is_synth_rethrow_inst(synth_throw));
        assert!(idx.is_rethrow_block(b_synth));

        assert!(
            !idx.is_synth_rethrow_inst(user_throw),
            "user `throw e` on `mode != 1` branch must never be marked synthetic"
        );
        assert!(!idx.is_rethrow_block(b_cont));
        assert!(!idx.is_unused_await_resume(resume_iid));
    }

    #[test]
    fn genuine_strict_eq_and_strict_not_eq_and_negated_synth_rethrows() {
        let mut m = mk_module();

        // 1) `mode === 1` (`StrictEq` -> `true_dest`), unused await result.
        let f_eq = add_func(&mut m);
        let (res_eq, throw_eq, rb_eq, cont_eq) = {
            let b0 = entry_of(&m, f_eq);
            let b_rethrow = add_block(&mut m, f_eq);
            let b_ok = add_block(&mut m, f_eq);
            let genobj = emit(&mut m, b0, Op::AsyncFunctionEnter);
            let p = load_number(&mut m, b0, 7.0);
            let aw = emit(
                &mut m,
                b0,
                Op::AwaitUncaught {
                    funcobj: genobj,
                    value: p,
                },
            );
            let _ = emit(&mut m, b0, Op::SuspendGenerator { genobj, value: aw });
            let r = emit(&mut m, b0, Op::ResumeGenerator { genobj });
            let mode = emit(&mut m, b0, Op::GetResumeMode { genobj });
            let one = load_number(&mut m, b0, 1.0);
            let cmp = emit(
                &mut m,
                b0,
                Op::Compare {
                    op: CmpOp::StrictEq,
                    lhs: one,
                    rhs: mode,
                },
            );
            emit_void(
                &mut m,
                b0,
                Op::CondBranch {
                    cond: cmp,
                    true_dest: b_rethrow,
                    false_dest: b_ok,
                },
            );
            link(&mut m, b0, b_rethrow);
            link(&mut m, b0, b_ok);

            let r_alias = emit(&mut m, b_rethrow, Op::Mov { src: r });
            emit_void(&mut m, b_rethrow, Op::PopLexEnv);
            let rej = emit(
                &mut m,
                b_rethrow,
                Op::AsyncReject {
                    funcobj: genobj,
                    value: r_alias,
                },
            );
            let rej_iid = inst_of(&m, rej);
            emit_void(&mut m, b_rethrow, Op::Return { value: Some(rej) });
            emit_void(&mut m, b_ok, Op::Return { value: None });
            (inst_of(&m, r), rej_iid, b_rethrow, b_ok)
        };

        // 2) `mode !== 1` (`StrictNotEq` -> `false_dest`), plus odd negation `!(mode !== 1)` -> `true_dest`.
        let f_neq = add_func(&mut m);
        let (res_neq, throw_neq, rb_neq, res_neg, throw_neg, rb_neg) = {
            let b0 = entry_of(&m, f_neq);
            let b_ok1 = add_block(&mut m, f_neq);
            let b_rethrow1 = add_block(&mut m, f_neq);
            let b_ok2 = add_block(&mut m, f_neq);
            let b_rethrow2 = add_block(&mut m, f_neq);

            let genobj = emit(&mut m, b0, Op::AsyncFunctionEnter);
            let p1 = load_number(&mut m, b0, 10.0);
            let aw1 = emit(
                &mut m,
                b0,
                Op::AwaitUncaught {
                    funcobj: genobj,
                    value: p1,
                },
            );
            let _ = emit(&mut m, b0, Op::SuspendGenerator { genobj, value: aw1 });
            let r1 = emit(&mut m, b0, Op::ResumeGenerator { genobj });
            let m1 = emit(&mut m, b0, Op::GetResumeMode { genobj });
            let one_cid = m.consts.push(Const::Int32(1));
            let one = emit(&mut m, b0, Op::LoadConst(one_cid));
            let cmp1 = emit(
                &mut m,
                b0,
                Op::Compare {
                    op: CmpOp::StrictNotEq,
                    lhs: m1,
                    rhs: one,
                },
            );
            emit_void(
                &mut m,
                b0,
                Op::CondBranch {
                    cond: cmp1,
                    true_dest: b_ok1,
                    false_dest: b_rethrow1,
                },
            );
            link(&mut m, b0, b_ok1);
            link(&mut m, b0, b_rethrow1);
            let t1 = emit_void(&mut m, b_rethrow1, Op::Throw { value: r1 });
            emit_void(&mut m, b_rethrow1, Op::Unreachable);

            // Second await in `b_ok1`: `LogicalNot(NotEq(m2, 1))` -> `true_dest` is `mode == 1`.
            let p2 = load_number(&mut m, b_ok1, 20.0);
            let aw2 = emit(
                &mut m,
                b_ok1,
                Op::AwaitUncaught {
                    funcobj: genobj,
                    value: p2,
                },
            );
            let _ = emit(&mut m, b_ok1, Op::SuspendGenerator { genobj, value: aw2 });
            let r2 = emit(&mut m, b_ok1, Op::ResumeGenerator { genobj });
            let m2 = emit(&mut m, b_ok1, Op::GetResumeMode { genobj });
            let cmp2 = emit(
                &mut m,
                b_ok1,
                Op::Compare {
                    op: CmpOp::NotEq,
                    lhs: m2,
                    rhs: one,
                },
            );
            let not_cmp2 = emit(
                &mut m,
                b_ok1,
                Op::UnaryOp {
                    op: UnOp::LogicalNot,
                    operand: cmp2,
                },
            );
            emit_void(
                &mut m,
                b_ok1,
                Op::CondBranch {
                    cond: not_cmp2,
                    true_dest: b_rethrow2,
                    false_dest: b_ok2,
                },
            );
            link(&mut m, b_ok1, b_rethrow2);
            link(&mut m, b_ok1, b_ok2);
            let t2 = emit_void(&mut m, b_rethrow2, Op::Throw { value: r2 });
            emit_void(&mut m, b_rethrow2, Op::Unreachable);
            emit_void(&mut m, b_ok2, Op::Return { value: None });

            (
                inst_of(&m, r1),
                t1,
                b_rethrow1,
                inst_of(&m, r2),
                t2,
                b_rethrow2,
            )
        };

        // 3) Non-`1` comparison (`mode === 0`, i.e. `ResumeMode::Return`) MUST NOT match!
        let f_ret_mode = add_func(&mut m);
        let (res_mode0, throw_mode0, rb_mode0) = {
            let b0 = entry_of(&m, f_ret_mode);
            let b_m0 = add_block(&mut m, f_ret_mode);
            let b_else = add_block(&mut m, f_ret_mode);
            let genobj = emit(&mut m, b0, Op::AsyncFunctionEnter);
            let r = emit(&mut m, b0, Op::ResumeGenerator { genobj });
            let mode = emit(&mut m, b0, Op::GetResumeMode { genobj });
            let zero = load_number(&mut m, b0, 0.0);
            let cmp0 = emit(
                &mut m,
                b0,
                Op::Compare {
                    op: CmpOp::StrictEq,
                    lhs: mode,
                    rhs: zero,
                },
            );
            emit_void(
                &mut m,
                b0,
                Op::CondBranch {
                    cond: cmp0,
                    true_dest: b_m0,
                    false_dest: b_else,
                },
            );
            link(&mut m, b0, b_m0);
            link(&mut m, b0, b_else);
            let t0 = emit_void(&mut m, b_m0, Op::Throw { value: r });
            emit_void(&mut m, b_m0, Op::Unreachable);
            emit_void(&mut m, b_else, Op::Return { value: None });
            (inst_of(&m, r), t0, b_m0)
        };

        let idx = CoroutineIndex::build(&m);

        assert!(idx.is_unused_await_resume(res_eq));
        assert!(idx.is_synth_rethrow_inst(throw_eq));
        assert!(idx.is_rethrow_block(rb_eq));
        assert!(!idx.is_rethrow_block(cont_eq));

        assert!(idx.is_unused_await_resume(res_neq));
        assert!(idx.is_synth_rethrow_inst(throw_neq));
        assert!(idx.is_rethrow_block(rb_neq));

        assert!(idx.is_unused_await_resume(res_neg));
        assert!(idx.is_synth_rethrow_inst(throw_neg));
        assert!(idx.is_rethrow_block(rb_neg));

        assert!(!idx.is_synth_rethrow_inst(throw_mode0));
        assert!(!idx.is_rethrow_block(rb_mode0));
        assert!(!idx.is_unused_await_resume(res_mode0));

        // Single-function constructor agrees with module-wide constructor on `f_eq`.
        let sub = CoroutineIndex::build_for_func(&m, f_eq);
        assert_eq!(sub.resume_info(res_eq), idx.resume_info(res_eq));
    }

    #[test]
    fn rethrow_enclosing_catch_incomplete_pairing_and_intervening_resume_epoch_guard() {
        use erek_ir::{Edge, EdgeKind};

        let mut m = mk_module();

        // 1) `try { await p; } catch (e) {}`: synthetic rethrow block inside try region
        //    has `rethrow_has_enclosing_catch == true`, while an outer uncaught await has `false`.
        let f_catch = add_func(&mut m);
        let (caught_rethrow, uncaught_rethrow) = {
            let b_try = entry_of(&m, f_catch);
            let b_rethrow_caught = add_block(&mut m, f_catch);
            let b_catch = add_block(&mut m, f_catch);
            let b_after = add_block(&mut m, f_catch);
            let b_rethrow_uncaught = add_block(&mut m, f_catch);
            let b_done = add_block(&mut m, f_catch);

            let genobj = emit(&mut m, b_try, Op::AsyncFunctionEnter);
            let p1 = load_number(&mut m, b_try, 1.0);
            let aw1 = emit(
                &mut m,
                b_try,
                Op::AwaitUncaught {
                    funcobj: genobj,
                    value: p1,
                },
            );
            let _ = emit(&mut m, b_try, Op::SuspendGenerator { genobj, value: aw1 });
            let r1 = emit(&mut m, b_try, Op::ResumeGenerator { genobj });
            let m1 = emit(&mut m, b_try, Op::GetResumeMode { genobj });
            let one = load_number(&mut m, b_try, 1.0);
            let cmp1 = emit(
                &mut m,
                b_try,
                Op::Compare {
                    op: CmpOp::StrictEq,
                    lhs: m1,
                    rhs: one,
                },
            );
            emit_void(
                &mut m,
                b_try,
                Op::CondBranch {
                    cond: cmp1,
                    true_dest: b_rethrow_caught,
                    false_dest: b_after,
                },
            );
            link(&mut m, b_try, b_rethrow_caught);
            link(&mut m, b_try, b_after);

            let t_caught = emit_void(&mut m, b_rethrow_caught, Op::Throw { value: r1 });
            emit_void(&mut m, b_rethrow_caught, Op::Unreachable);

            let exc_v = add_exception_param(&mut m, b_catch);
            add_try(
                &mut m,
                f_catch,
                vec![b_try, b_rethrow_caught],
                b_catch,
                exc_v,
            );
            emit_void(&mut m, b_catch, Op::Branch { dest: b_after });
            link(&mut m, b_catch, b_after);

            let p2 = load_number(&mut m, b_after, 2.0);
            let aw2 = emit(
                &mut m,
                b_after,
                Op::AwaitUncaught {
                    funcobj: genobj,
                    value: p2,
                },
            );
            let _ = emit(&mut m, b_after, Op::SuspendGenerator { genobj, value: aw2 });
            let r2 = emit(&mut m, b_after, Op::ResumeGenerator { genobj });
            let m2 = emit(&mut m, b_after, Op::GetResumeMode { genobj });
            let cmp2 = emit(
                &mut m,
                b_after,
                Op::Compare {
                    op: CmpOp::StrictEq,
                    lhs: m2,
                    rhs: one,
                },
            );
            emit_void(
                &mut m,
                b_after,
                Op::CondBranch {
                    cond: cmp2,
                    true_dest: b_rethrow_uncaught,
                    false_dest: b_done,
                },
            );
            link(&mut m, b_after, b_rethrow_uncaught);
            link(&mut m, b_after, b_done);
            let t_uncaught = emit_void(&mut m, b_rethrow_uncaught, Op::Throw { value: r2 });
            emit_void(&mut m, b_rethrow_uncaught, Op::Unreachable);
            emit_void(&mut m, b_done, Op::Return { value: None });
            (t_caught, t_uncaught)
        };

        // 2) Incomplete pairing (`Phi` handle & missing `SuspendGenerator`) + intervening `ResumeGenerator`.
        let f_epoch = add_func(&mut m);
        let (res_phi_iid, res_stale_iid, throw_stale_iid, res_h1_iid, res_h2_iid) = {
            let b0 = entry_of(&m, f_epoch);
            let b_left = add_block(&mut m, f_epoch);
            let b_right = add_block(&mut m, f_epoch);
            let b_join = add_block(&mut m, f_epoch);
            let b_stale_throw = add_block(&mut m, f_epoch);
            let b_end = add_block(&mut m, f_epoch);

            let cond0 = load_number(&mut m, b0, 1.0);
            emit_void(
                &mut m,
                b0,
                Op::CondBranch {
                    cond: cond0,
                    true_dest: b_left,
                    false_dest: b_right,
                },
            );
            link(&mut m, b0, b_left);
            link(&mut m, b0, b_right);

            let h_left = emit(&mut m, b_left, Op::AsyncFunctionEnter);
            emit_void(&mut m, b_left, Op::Branch { dest: b_join });
            link(&mut m, b_left, b_join);

            let h_right = emit(&mut m, b_right, Op::AsyncFunctionEnter);
            emit_void(&mut m, b_right, Op::Branch { dest: b_join });
            link(&mut m, b_right, b_join);

            let phi_h = emit(
                &mut m,
                b_join,
                Op::Phi {
                    entries: vec![
                        (
                            Edge {
                                from: b_left,
                                kind: EdgeKind::Normal,
                            },
                            h_left,
                        ),
                        (
                            Edge {
                                from: b_right,
                                kind: EdgeKind::Normal,
                            },
                            h_right,
                        ),
                    ],
                },
            );
            let r_phi = emit(&mut m, b_join, Op::ResumeGenerator { genobj: phi_h });

            // Interleaved multi-handle awaits + intervening `ResumeGenerator` on `h1`:
            // `r_stale = Resume(h1)` -> `r_h1 = Resume(h1)` -> `m_h1 = GetResumeMode(h1)` -> `Throw(r_stale)`!
            let h1 = emit(&mut m, b_join, Op::AsyncFunctionEnter);
            let h2 = emit(&mut m, b_join, Op::AsyncFunctionEnter);
            let v1 = load_string(&mut m, b_join, "v1");
            let v2 = load_string(&mut m, b_join, "v2");
            let aw_h1 = emit(
                &mut m,
                b_join,
                Op::AwaitUncaught {
                    funcobj: h1,
                    value: v1,
                },
            );
            let _ = emit(
                &mut m,
                b_join,
                Op::SuspendGenerator {
                    genobj: h1,
                    value: aw_h1,
                },
            );
            let r_stale = emit(&mut m, b_join, Op::ResumeGenerator { genobj: h1 });

            let aw_h2 = emit(
                &mut m,
                b_join,
                Op::AwaitUncaught {
                    funcobj: h2,
                    value: v2,
                },
            );
            let _ = emit(
                &mut m,
                b_join,
                Op::SuspendGenerator {
                    genobj: h2,
                    value: aw_h2,
                },
            );

            // Second suspend+resume on `h1` BEFORE `GetResumeMode(h1)`!
            let _ = emit(
                &mut m,
                b_join,
                Op::SuspendGenerator {
                    genobj: h1,
                    value: aw_h1,
                },
            );
            let r_h1 = emit(&mut m, b_join, Op::ResumeGenerator { genobj: h1 });
            let r_h2 = emit(&mut m, b_join, Op::ResumeGenerator { genobj: h2 });

            let m_h1 = emit(&mut m, b_join, Op::GetResumeMode { genobj: h1 });
            let one = load_number(&mut m, b_join, 1.0);
            let cmp = emit(
                &mut m,
                b_join,
                Op::Compare {
                    op: CmpOp::StrictEq,
                    lhs: m_h1,
                    rhs: one,
                },
            );
            emit_void(
                &mut m,
                b_join,
                Op::CondBranch {
                    cond: cmp,
                    true_dest: b_stale_throw,
                    false_dest: b_end,
                },
            );
            link(&mut m, b_join, b_stale_throw);
            link(&mut m, b_join, b_end);
            // Throws `r_stale` (from the earlier epoch before `r_h1`), NOT `r_h1`!
            let t_stale = emit_void(&mut m, b_stale_throw, Op::Throw { value: r_stale });
            emit_void(&mut m, b_stale_throw, Op::Unreachable);
            emit_void(&mut m, b_end, Op::Return { value: None });

            (
                inst_of(&m, r_phi),
                inst_of(&m, r_stale),
                t_stale,
                inst_of(&m, r_h1),
                inst_of(&m, r_h2),
            )
        };

        let idx = CoroutineIndex::build(&m);
        assert!(idx.is_synth_rethrow_inst(caught_rethrow));
        assert!(idx.rethrow_has_enclosing_catch(caught_rethrow));
        assert!(idx.is_synth_rethrow_inst(uncaught_rethrow));
        assert!(!idx.rethrow_has_enclosing_catch(uncaught_rethrow));

        assert!(idx.is_pairing_incomplete(res_phi_iid));
        assert!(!idx.is_pairing_incomplete(res_h1_iid));
        assert!(!idx.is_pairing_incomplete(res_h2_iid));
        assert_eq!(idx.awaited_values(res_h1_iid).len(), 1);
        assert_eq!(idx.awaited_values(res_h2_iid).len(), 2);

        // Stale-epoch `Throw(r_stale)` guarded by `GetResumeMode(h1)` after `r_h1` MUST NOT match!
        assert!(!idx.is_synth_rethrow_inst(throw_stale_iid));
        assert!(!idx.is_unused_await_resume(res_stale_iid));
    }

    #[test]
    fn switch_on_resume_mode_detects_synth_rethrow_block() {
        let mut m = mk_module();
        let f = add_func(&mut m);
        let b0 = entry_of(&m, f);
        let b_ret = add_block(&mut m, f);
        let b_rethrow = add_block(&mut m, f);
        let b_next = add_block(&mut m, f);

        let genobj = emit(&mut m, b0, Op::AsyncFunctionEnter);
        let p = load_string(&mut m, b0, "awaited");
        let aw = emit(
            &mut m,
            b0,
            Op::AwaitUncaught {
                funcobj: genobj,
                value: p,
            },
        );
        let _ = emit(&mut m, b0, Op::SuspendGenerator { genobj, value: aw });
        let r = emit(&mut m, b0, Op::ResumeGenerator { genobj });
        let mode = emit(&mut m, b0, Op::GetResumeMode { genobj });

        let c_ret = m.consts.push(Const::Int32(0));
        let c_throw = m.consts.push(Const::Int32(1));
        emit_void(
            &mut m,
            b0,
            Op::Switch(Box::new(erek_ir::SwitchData {
                discriminant: mode,
                cases: vec![(c_ret, b_ret), (c_throw, b_rethrow)],
                default_dest: b_next,
            })),
        );
        link(&mut m, b0, b_ret);
        link(&mut m, b0, b_rethrow);
        link(&mut m, b0, b_next);

        emit_void(&mut m, b_ret, Op::Return { value: None });
        let t_synth = emit_void(&mut m, b_rethrow, Op::Throw { value: r });
        emit_void(&mut m, b_rethrow, Op::Unreachable);
        emit_void(&mut m, b_next, Op::Return { value: None });

        let idx = CoroutineIndex::build(&m);
        let r_iid = inst_of(&m, r);
        assert!(idx.is_unused_await_resume(r_iid));
        assert!(idx.is_synth_rethrow_inst(t_synth));
        assert!(idx.is_rethrow_block(b_rethrow));
        assert!(!idx.is_rethrow_block(b_ret));
        assert!(!idx.is_rethrow_block(b_next));
    }
}
