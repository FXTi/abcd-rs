//! Factored post-solve witness-path index (`PathIndex`) and bounded backward
//! `EdgeKey` BFS path reconstruction (`#78`, `#99`).
//!
//! Consumes [`IfdsResult::reached_node_facts`], [`IfdsResult::has_anchor_at`],
//! [`IfdsResult::for_each_anchor_at`], [`IfdsResult::has_any_fact_with_anchor_at`],
//! and [`IfdsResult::for_each_fact_with_anchor_at`] directly without ever
//! materializing flat `(source_id, target_node, target_id)` path-edge triples
//! or `EdgeCsr`.

use std::collections::{HashMap, HashSet, VecDeque};

use erek_analysis::dataflow::ifds::{CallGraphOracle, IfdsProblem, IfdsResult};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::{BlockId, FuncId, InstId, Module, Op};

use crate::fact::{Fact, TaintFact, UNCAUGHT_EXCEPTION_VALUE};
use crate::problem::{FuncBitSet, TaintProblem};

use super::{PathStep, SinkHit};

/// Compact factored path-edge state `(source_fact_id, inst, target_fact_id)` (`#99`).
type EdgeKey = (u32, InstId, u32);

/// Instruction predecessors for path reconstruction: the previous
/// instruction in the block, the last instruction of each normal predecessor
/// block, or the throwing instructions of each exceptional predecessor block.
fn inst_preds(module: &Module, index: &PathIndex<'_>, inst: InstId) -> Vec<InstId> {
    let Some(i) = module.inst(inst) else {
        return Vec::new();
    };
    let Some(block) = module.block(i.block) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    let pos = index
        .inst_pos_in_block
        .get(&inst)
        .copied()
        .filter(|&p| (p as usize) < block.insts.len() && block.insts[p as usize] == inst)
        .map(|p| p as usize)
        .or_else(|| block.insts.iter().position(|&x| x == inst));
    if let Some(pos) = pos
        && pos > 0
    {
        out.push(block.insts[pos - 1]);
        return out;
    }
    for pred in &block.preds {
        let Some(pb) = module.block(pred.from) else {
            continue;
        };
        match pred.kind {
            erek_ir::EdgeKind::Normal => {
                if let Some(&last) = pb.insts.last() {
                    out.push(last);
                }
            }
            erek_ir::EdgeKind::Exceptional => {
                let before = out.len();
                for &iid in &pb.insts {
                    if module
                        .inst(iid)
                        .is_some_and(|pi| pi.op.effects_in(module).may_throw)
                    {
                        out.push(iid);
                    }
                }
                if out.len() == before
                    && let Some(&last) = pb.insts.last()
                {
                    out.push(last);
                }
            }
        }
    }
    out
}

/// Sparse reached-function indices over the factored `(InstId, u32)` vertex set
/// for backward witness-path reconstruction (`#78`, `#99`).
pub(super) struct PathIndex<'m> {
    /// Borrowed `BlockId::index() -> Option<FuncId>` owning-function slice from `ModuleLinkTable`.
    block_func: &'m [Option<FuncId>],
    /// Reached target fact IDs per instruction in `reached_funcs`, in deterministic arrival order (`#99`).
    facts_at_inst: HashMap<InstId, Box<[u32]>>,
    /// Sparse `InstId -> u32` instruction position in its block for `reached_funcs`.
    inst_pos_in_block: HashMap<InstId, u32>,
    /// start point → function (for `reached_funcs`).
    func_of_sp: HashMap<InstId, FuncId>,
    /// handler entry block's first instruction → catch `ExceptionParam` value.
    handler_entry_exc: HashMap<InstId, erek_ir::ValueId>,
    /// function → exit instructions (Return/Throw).
    exits_of: HashMap<FuncId, Vec<InstId>>,
    /// function → unprotected call sites (`!has_catch_all`) that may propagate uncaught exceptions.
    uncaught_calls_of: HashMap<FuncId, Vec<InstId>>,
    /// return site → call instructions it is a return site of.
    calls_at_return_site: HashMap<InstId, Vec<InstId>>,
}

impl<'m> PathIndex<'m> {
    pub(super) fn build(
        module: &'m Module,
        links: &'m ModuleLinkTable,
        result: &IfdsResult<Fact>,
    ) -> Self {
        let block_func = links.block_func_slice();
        let mut reached_set = FuncBitSet::new(module.functions.len());
        let mut reached_funcs: Vec<FuncId> = Vec::new();
        let mut raw_facts_at_inst: HashMap<InstId, Vec<u32>> = HashMap::new();
        for &(target_node, dst_id) in result.reached_node_facts() {
            if let Some(inst) = module.inst(target_node)
                && let Some(fid) = block_func.get(inst.block.index()).copied().flatten()
            {
                if reached_set.set(fid.index()) {
                    reached_funcs.push(fid);
                }
                raw_facts_at_inst
                    .entry(target_node)
                    .or_default()
                    .push(dst_id);
            }
        }
        for &(_, origin) in result.global_origins() {
            if let Some(inst) = module.inst(origin.publisher)
                && let Some(fid) = block_func.get(inst.block.index()).copied().flatten()
                && reached_set.set(fid.index())
            {
                reached_funcs.push(fid);
            }
        }
        reached_funcs.sort_unstable();
        let facts_at_inst: HashMap<InstId, Box<[u32]>> = raw_facts_at_inst
            .into_iter()
            .map(|(iid, v)| (iid, v.into_boxed_slice()))
            .collect();

        let mut inst_pos_in_block: HashMap<InstId, u32> = HashMap::new();
        for &func in &reached_funcs {
            let Some(f) = module.func(func) else {
                continue;
            };
            for &b in &f.blocks {
                let Some(bb) = module.block(b) else { continue };
                for (pos, &iid) in bb.insts.iter().enumerate() {
                    inst_pos_in_block.insert(iid, pos as u32);
                }
            }
        }

        // Pre-index exceptional handler entry instructions per protected block
        // strictly across `reached_funcs` (`#78`).
        let mut block_exc_handlers: HashMap<BlockId, Vec<InstId>> = HashMap::new();
        let mut block_has_catch_all: HashSet<BlockId> = HashSet::new();
        let mut handler_entry_exc: HashMap<InstId, erek_ir::ValueId> = HashMap::new();
        for &func in &reached_funcs {
            let Some(f) = module.func(func) else {
                continue;
            };
            for region in &f.try_regions {
                let mut catch_entries = Vec::new();
                let mut region_catch_all = false;
                for catch in &region.catches {
                    if catch.type_class.is_none() {
                        region_catch_all = true;
                    }
                    if let Some(&first) =
                        module.block(catch.handler).and_then(|bb| bb.insts.first())
                    {
                        handler_entry_exc.entry(first).or_insert(catch.exception);
                        if !catch_entries.contains(&first) {
                            catch_entries.push(first);
                        }
                    }
                }
                if catch_entries.is_empty() && !region_catch_all {
                    continue;
                }
                for &prot_b in &region.protected {
                    if block_func.get(prot_b.index()).copied().flatten() != Some(func) {
                        continue;
                    }
                    if region_catch_all {
                        block_has_catch_all.insert(prot_b);
                    }
                    if !catch_entries.is_empty() {
                        let slot = block_exc_handlers.entry(prot_b).or_default();
                        for &first in &catch_entries {
                            if !slot.contains(&first) {
                                slot.push(first);
                            }
                        }
                    }
                }
            }
        }

        let mut func_of_sp = HashMap::new();
        let mut exits_of: HashMap<FuncId, Vec<InstId>> = HashMap::new();
        let mut uncaught_calls_of: HashMap<FuncId, Vec<InstId>> = HashMap::new();
        let mut calls_at_return_site: HashMap<InstId, Vec<InstId>> = HashMap::new();
        let mut rs_buf: Vec<InstId> = Vec::new();
        for &func in &reached_funcs {
            let Some(f) = module.func(func) else {
                continue;
            };
            if let Some(sp) = f
                .entry()
                .and_then(|b| module.block(b))
                .and_then(|bb| bb.insts.first())
            {
                func_of_sp.insert(*sp, func);
            }
            let mut exits = Vec::new();
            let mut uncaught_calls = Vec::new();
            for &b in &f.blocks {
                let Some(bb) = module.block(b) else { continue };
                for (pos, &iid) in bb.insts.iter().enumerate() {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    if matches!(inst.op, Op::Return { .. } | Op::Throw { .. }) {
                        exits.push(iid);
                    }
                    if matches!(inst.op, Op::Call { .. } | Op::RequireModule { .. }) {
                        if !block_has_catch_all.contains(&inst.block) {
                            uncaught_calls.push(iid);
                        }
                        rs_buf.clear();
                        if inst.block == b {
                            if pos + 1 < bb.insts.len() {
                                rs_buf.push(bb.insts[pos + 1]);
                            } else {
                                for s in erek_analysis::control::block_succs(module, b) {
                                    if let Some(&first) =
                                        module.block(s).and_then(|sb| sb.insts.first())
                                    {
                                        rs_buf.push(first);
                                    }
                                }
                            }
                        } else if let Some(actual_bb) = module.block(inst.block)
                            && let Some(&raw_pos) = inst_pos_in_block.get(&iid)
                        {
                            let actual_pos = raw_pos as usize;
                            if actual_pos + 1 < actual_bb.insts.len() {
                                rs_buf.push(actual_bb.insts[actual_pos + 1]);
                            } else {
                                for s in erek_analysis::control::block_succs(module, inst.block) {
                                    if let Some(&first) =
                                        module.block(s).and_then(|sb| sb.insts.first())
                                    {
                                        rs_buf.push(first);
                                    }
                                }
                            }
                        }
                        if inst.op.effects_in(module).may_throw
                            && let Some(exc_list) = block_exc_handlers.get(&inst.block)
                        {
                            for &first in exc_list {
                                if !rs_buf.contains(&first) {
                                    rs_buf.push(first);
                                }
                            }
                        }
                        for &rs in &rs_buf {
                            calls_at_return_site.entry(rs).or_default().push(iid);
                        }
                    }
                }
            }
            exits_of.insert(func, exits);
            if !uncaught_calls.is_empty() {
                uncaught_calls_of.insert(func, uncaught_calls);
            }
        }
        PathIndex {
            block_func,
            facts_at_inst,
            inst_pos_in_block,
            func_of_sp,
            handler_entry_exc,
            exits_of,
            uncaught_calls_of,
            calls_at_return_site,
        }
    }

    pub(super) fn func_of_inst(&self, module: &Module, inst: InstId) -> Option<FuncId> {
        let block = module.inst(inst)?.block;
        self.block_func.get(block.index()).copied().flatten()
    }

    #[inline]
    fn reached_facts_at(&self, inst: InstId) -> &[u32] {
        self.facts_at_inst.get(&inst).map_or(&[], Box::as_ref)
    }
}

/// Best-effort backward-BFS path from the sink edge back to the seed,
/// over the solver's factored `(InstId, FactId)` anchor graph — and the seed itself.
///
/// Path-edge anchoring: intraprocedural
/// edges keep the ORIGINAL anchor, which for the seed's own function is
/// the ZERO fact (seeds are `(Zero, sp, fact)` edges); the anchor
/// switches to the callee-entry fact at call boundaries. Predecessors
/// of an edge `(d1, n, d2)`:
///
/// 1. `n` a start point, `d1 == Zero` → terminal seed edge
///    (seed = `(func(n), d2)`);
/// 2. `n` a start point, `d1 == d2 != Zero` → callee-anchor self-loop:
///    predecessors are the call edges into `func(n)`;
/// 3. otherwise → same-anchor edges at instruction predecessors, plus —
///    when `n` is a return site of call `c` — the call edge `(d1, c, *)`
///    and the callee exit edges (any anchor; the exact producing exit
///    is not recoverable from the edge set alone — documented
///    approximation, deterministic via BFS order and insertion-ordered
///    indices).
pub(super) fn reconstruct_path(
    module: &Module,
    problem: &TaintProblem<'_>,
    callgraph: &impl CallGraphOracle,
    result: &IfdsResult<Fact>,
    index: &PathIndex<'_>,
    hit: &SinkHit,
) -> ((FuncId, Fact), Vec<PathStep>) {
    let step_of = |inst: InstId| -> PathStep {
        let i = module.inst(inst);
        PathStep {
            inst,
            loc: i.and_then(|x| x.loc),
            op: i.map(|x| op_tag(&x.op)).unwrap_or_default(),
        }
    };

    let fallback = || {
        (
            (
                index
                    .func_of_inst(module, hit.call)
                    .unwrap_or(FuncId::new(0)),
                Fact::Zero,
            ),
            vec![step_of(hit.call)],
        )
    };

    let zero_id = result.id_of_fact(&Fact::Zero);
    let Some(hit_fact_id) = result.id_of_fact(&Fact::Taint(hit.fact.clone())) else {
        return fallback();
    };
    let mut start_src: Option<u32> = None;
    result.for_each_anchor_at(hit.call, hit_fact_id, |src_id| {
        if start_src.is_none() || Some(src_id) == zero_id {
            start_src = Some(src_id);
        }
    });
    let Some(start_src_id) = start_src else {
        return fallback();
    };
    let start_edge: EdgeKey = (start_src_id, hit.call, hit_fact_id);

    let fact_local_base = |fact_id: u32| -> Option<erek_ir::ValueId> {
        result
            .fact_by_id(fact_id)
            .and_then(Fact::taint)
            .and_then(TaintFact::local_base)
    };

    let mut visited: HashSet<EdgeKey> = HashSet::new();
    let mut parent: HashMap<EdgeKey, EdgeKey> = HashMap::new();
    let mut zero_queue: VecDeque<EdgeKey> = VecDeque::new();
    let mut queue: VecDeque<EdgeKey> = VecDeque::new();
    let mut replay_buf: Vec<Fact> = Vec::new();
    let mut peeled_ops: Vec<erek_ir::ValueId> = Vec::new();
    if Some(start_edge.0) == zero_id {
        zero_queue.push_back(start_edge);
    } else {
        queue.push_back(start_edge);
    }
    visited.insert(start_edge);
    let mut seed_edge: Option<(EdgeKey, FuncId)> = None;

    'bfs: while let Some(edge) = zero_queue.pop_front().or_else(|| queue.pop_front()) {
        let (src_id, n, dst_id) = edge;
        // Terminal: a seed edge (Zero, sp, non-zero fact), unless `dst_id` arrived at `sp`
        // via a non-seed `GlobalLane` publication.
        if Some(src_id) == zero_id
            && let Some(&func) = index.func_of_sp.get(&n)
            && result
                .global_fact_origin(dst_id)
                .is_none_or(|o| o.is_initial_seed && o.publisher == n)
        {
            if Some(dst_id) != zero_id {
                seed_edge = Some((edge, func));
                break;
            }
            continue; // the zero self-loop root: do not expand
        }
        let max_parent = if Some(src_id) == zero_id { 8192 } else { 4096 };
        if parent.len() > max_parent {
            break; // cap: report the partial path
        }
        let mut preds: Vec<EdgeKey> = Vec::new();
        if src_id == dst_id && Some(src_id) != zero_id && index.func_of_sp.contains_key(&n) {
            // Callee-anchor self-loop: call edges into this function,
            // restricted to identical state/pass-through facts (`p_dst == src_id`)
            // or caller facts mapped to `sp_fact` by `call_flow`.
            let func = index.func_of_sp[&n];
            let sp_fact = result.fact_by_id(dst_id);
            for call in callgraph.callers_of(func) {
                let Some(call_inst) = module.inst(*call) else {
                    continue;
                };
                let call_base = crate::names::call_base_value(module, call_inst);
                let skip_unrelated_locals = !matches!(
                    call_inst.op,
                    Op::Call {
                        kind: erek_ir::CallKind::SuperForwardAllArgs,
                        ..
                    }
                ) && !problem.is_modeled_reactive_call(*call);
                peeled_ops.clear();
                if skip_unrelated_locals {
                    if let Some(bv) = call_base {
                        peeled_ops.push(crate::names::peel_movs_fast(module, bv));
                    }
                    call_inst.op.for_each_operand(|ov| {
                        peeled_ops.push(crate::names::peel_movs_fast(module, ov));
                    });
                }
                for &p_dst in index.reached_facts_at(*call) {
                    let matches_call = p_dst == src_id
                        || (Some(p_dst) != zero_id
                            && sp_fact.is_some_and(|df| {
                                result.fact_by_id(p_dst).is_some_and(|pf| {
                                    if skip_unrelated_locals
                                        && let Fact::Taint(ptf) = pf
                                        && let crate::fact::TaintBase::Local(lv) = ptf.base
                                        && !call_inst.op.has_operand(lv)
                                        && call_base != Some(lv)
                                        && !peeled_ops
                                            .contains(&crate::names::peel_movs_fast(module, lv))
                                    {
                                        return false;
                                    }
                                    replay_buf.clear();
                                    problem.call_flow(module, *call, func, pf, &mut replay_buf);
                                    replay_buf.contains(df)
                                })
                            }));
                    if matches_call {
                        result.for_each_anchor_at(*call, p_dst, |p_src| {
                            preds.push((p_src, *call, p_dst));
                        });
                    }
                }
            }
        } else {
            let dst_fact = result.fact_by_id(dst_id);
            let dst_local = fact_local_base(dst_id);

            // Uncaught-exit disambiguation at a throwing `Op::Call` site (`!has_catch_all`):
            // replay `call_uncaught_exit_flow` across callee `Return`/`Throw` exits and
            // nested uncaught `Op::Call` sites so multi-frame exception paths reconstruct
            // every callee frame back to the originating `Throw`.
            let mut via_uncaught_call = false;
            if matches!(
                module.inst(n).map(|i| &i.op),
                Some(Op::Call { .. } | Op::RequireModule { .. })
            ) && Some(dst_id) != zero_id
            {
                let is_uncaught_sentinel = dst_local == Some(UNCAUGHT_EXCEPTION_VALUE);
                let is_uncaught_state = !is_uncaught_sentinel
                    && dst_local.is_none()
                    && !has_sparse_intraproc_arrival(
                        module, index, result, n, src_id, dst_id, dst_fact,
                    );
                if (is_uncaught_sentinel || is_uncaught_state)
                    && let Some(dst_f) = dst_fact
                {
                    let mut uncaught_preds: Vec<EdgeKey> = Vec::new();
                    for &callee in callgraph.callees_of_call_at(n) {
                        let exit_iter = index
                            .exits_of
                            .get(&callee)
                            .into_iter()
                            .flatten()
                            .chain(index.uncaught_calls_of.get(&callee).into_iter().flatten());
                        for &callee_exit in exit_iter {
                            for &p_dst in index.reached_facts_at(callee_exit) {
                                let Some(src_f) = result.fact_by_id(p_dst) else {
                                    continue;
                                };
                                replay_buf.clear();
                                problem.call_uncaught_exit_flow(
                                    module,
                                    n,
                                    callee,
                                    callee_exit,
                                    src_f,
                                    &mut replay_buf,
                                );
                                if replay_buf.contains(dst_f) {
                                    result.for_each_anchor_at(callee_exit, p_dst, |e_src| {
                                        if !(is_uncaught_state
                                            && e_src == dst_id
                                            && p_dst == dst_id)
                                        {
                                            uncaught_preds.push((e_src, callee_exit, p_dst));
                                        }
                                    });
                                }
                            }
                        }
                    }
                    if !uncaught_preds.is_empty() {
                        preds.extend(uncaught_preds);
                        via_uncaught_call = true;
                    }
                }
            }

            if !via_uncaught_call
                && let Some(origin) = result.global_fact_origin(dst_id)
                && !(origin.is_initial_seed && origin.publisher == n)
            {
                if origin.is_initial_seed {
                    if let Some(zid) = zero_id {
                        preds.push((zid, origin.publisher, dst_id));
                    }
                } else if Some(origin.pred_fact_id) == zero_id {
                    preds.push((origin.pred_fact_id, origin.publisher, origin.pred_fact_id));
                } else {
                    let before = preds.len();
                    result.for_each_anchor_at(origin.publisher, origin.pred_fact_id, |e_src| {
                        preds.push((e_src, origin.publisher, origin.pred_fact_id));
                    });
                    if preds.len() == before
                        && let Some(zid) = zero_id
                    {
                        preds.push((zid, origin.publisher, origin.pred_fact_id));
                    }
                }
            } else if !via_uncaught_call {
                collect_sparse_intraproc_or_return_preds(
                    module,
                    problem,
                    callgraph,
                    result,
                    index,
                    n,
                    src_id,
                    dst_id,
                    zero_id,
                    dst_fact,
                    dst_local,
                    &mut replay_buf,
                    &mut preds,
                );
            }
        }
        for &pred_edge in &preds {
            if Some(pred_edge.0) == zero_id && pred_edge != edge && visited.insert(pred_edge) {
                parent.insert(pred_edge, edge);
                let (_, p_node, p_dst) = pred_edge;
                if Some(dst_id) != zero_id && Some(p_dst) == zero_id {
                    seed_edge = Some((
                        pred_edge,
                        index.func_of_inst(module, p_node).unwrap_or(FuncId::new(0)),
                    ));
                    break 'bfs;
                }
                zero_queue.push_back(pred_edge);
            }
        }
        for pred_edge in preds {
            if Some(pred_edge.0) != zero_id && pred_edge != edge {
                if parent.len() > 4096 || queue.len() > 8192 {
                    break;
                }
                if visited.insert(pred_edge) {
                    parent.insert(pred_edge, edge);
                    let (_, p_node, p_dst) = pred_edge;
                    if Some(dst_id) != zero_id && Some(p_dst) == zero_id {
                        seed_edge = Some((
                            pred_edge,
                            index.func_of_inst(module, p_node).unwrap_or(FuncId::new(0)),
                        ));
                        break 'bfs;
                    }
                    queue.push_back(pred_edge);
                }
            }
        }
        if zero_queue.len() > 8192 || (zero_queue.is_empty() && queue.len() > 8192) {
            break;
        }
    }

    let Some((seed_ek, seed_func)) = seed_edge else {
        return fallback();
    };
    let (_, _, seed_dst) = seed_ek;
    let Some(seed_fact) = result.fact_by_id(seed_dst).cloned() else {
        return fallback();
    };
    let seed = (seed_func, seed_fact);

    // Rebuild seed → sink along the child links.
    let mut chain = vec![seed_ek];
    let mut cur = seed_ek;
    while let Some(&next) = parent.get(&cur) {
        chain.push(next);
        cur = next;
        if chain.len() > 4096 {
            break;
        }
    }
    let path = chain
        .into_iter()
        .map(|(_, node, _)| step_of(node))
        .collect();
    (seed, path)
}

/// Whether `pred_inst -> succ_inst` can mint/transform into `dst_fact` inside a
/// function (preventing sparse backward BFS from latching onto an unrelated
/// `(src_id, mid_inst, other_fact)` edge at an intermediate skipped node; `#99`).
fn can_inst_mint_fact(
    module: &Module,
    index: &PathIndex<'_>,
    pred_inst: InstId,
    succ_inst: InstId,
    dst_fact: Option<&Fact>,
) -> bool {
    let Some(Fact::Taint(tf)) = dst_fact else {
        return true;
    };
    let Some(p_inst) = module.inst(pred_inst) else {
        return false;
    };
    match &tf.base {
        crate::fact::TaintBase::Local(v) => {
            if p_inst.result == Some(*v) {
                return true;
            }
            if index.handler_entry_exc.get(&succ_inst) == Some(v)
                && matches!(p_inst.op, Op::Throw { .. })
            {
                return true;
            }
            if let Some(s_inst) = module.inst(succ_inst)
                && matches!(s_inst.op, Op::Phi { .. })
                && let Some(s_bb) = module.block(s_inst.block)
                && s_bb.insts.first().copied() == Some(succ_inst)
            {
                for &phi_iid in &s_bb.insts {
                    let Some(phi_i) = module.inst(phi_iid) else {
                        break;
                    };
                    let Op::Phi { entries } = &phi_i.op else {
                        break;
                    };
                    if phi_i.result == Some(*v)
                        && entries.iter().any(|(e, _)| e.from == p_inst.block)
                    {
                        return true;
                    }
                }
            }
            if *v == UNCAUGHT_EXCEPTION_VALUE {
                return matches!(
                    p_inst.op,
                    Op::Throw { .. } | Op::Call { .. } | Op::RequireModule { .. }
                );
            }
            match &p_inst.op {
                Op::ArraySpread { dst, .. } | Op::CopyDataProps { dst, .. } => *dst == *v,
                Op::SetObjectWithProto { obj, .. } | Op::DefineMethod { object: obj, .. } => {
                    *obj == *v
                }
                Op::Call { .. } | Op::RequireModule { .. } => {
                    p_inst.op.has_operand(*v)
                        || crate::names::call_base_value(module, p_inst) == Some(*v)
                }
                Op::StoreProp { .. }
                | Op::StoreOwnPropName { .. }
                | Op::StorePropIdx { .. }
                | Op::StoreOwnPropIdx { .. }
                | Op::StorePropDyn { .. }
                | Op::StoreOwnPropDyn { .. }
                | Op::StorePrivate { .. }
                | Op::DefinePrivate { .. }
                | Op::StoreSuper { .. } => !tf.fields.is_empty(),
                _ => false,
            }
        }
        crate::fact::TaintBase::Global(gsym) => match &p_inst.op {
            Op::StoreGlobal { name, .. }
            | Op::StoreGlobalRecord { name, .. }
            | Op::TryStoreGlobal { name, .. } => *name == *gsym,
            Op::StoreProp { .. }
            | Op::StoreOwnPropName { .. }
            | Op::StorePropIdx { .. }
            | Op::StoreOwnPropIdx { .. }
            | Op::StorePropDyn { .. }
            | Op::StoreOwnPropDyn { .. }
            | Op::Call { .. }
            | Op::RequireModule { .. } => true,
            _ => false,
        },
        crate::fact::TaintBase::ModuleVar(_, _) => matches!(
            p_inst.op,
            Op::StoreModuleVar { .. }
                | Op::StoreProp { .. }
                | Op::StoreOwnPropName { .. }
                | Op::StorePropIdx { .. }
                | Op::StoreOwnPropIdx { .. }
                | Op::StorePropDyn { .. }
                | Op::StoreOwnPropDyn { .. }
                | Op::Call { .. }
                | Op::RequireModule { .. }
        ),
        crate::fact::TaintBase::LexVar(_, slot) => {
            matches!(p_inst.op, Op::PutLexVar { slot: s, .. } if s == *slot)
        }
        crate::fact::TaintBase::Heap(_) => matches!(
            p_inst.op,
            Op::StoreProp { .. }
                | Op::StoreOwnPropName { .. }
                | Op::StorePropIdx { .. }
                | Op::StoreOwnPropIdx { .. }
                | Op::StorePropDyn { .. }
                | Op::StoreOwnPropDyn { .. }
                | Op::StorePrivate { .. }
                | Op::DefinePrivate { .. }
                | Op::StoreSuper { .. }
                | Op::PutLexVar { .. }
                | Op::ArraySpread { .. }
                | Op::CopyDataProps { .. }
                | Op::CreateObjectWithExcludedKeys { .. }
                | Op::GetUnmappedArgs
                | Op::CopyRestArgs { .. }
                | Op::DefineMethod { .. }
                | Op::Call { .. }
                | Op::RequireModule { .. }
        ),
    }
}

/// Check whether `(src_id, n, dst_id)` has a normal intraprocedural predecessor
/// in `func(n)` across sparse pass-through jumps (`#99`).
fn has_sparse_intraproc_arrival(
    module: &Module,
    index: &PathIndex<'_>,
    result: &IfdsResult<Fact>,
    n: InstId,
    src_id: u32,
    dst_id: u32,
    dst_fact: Option<&Fact>,
) -> bool {
    let mut visited: HashSet<InstId> = HashSet::from([n]);
    let mut queue: VecDeque<InstId> = VecDeque::from([n]);
    while let Some(u) = queue.pop_front() {
        if visited.len() > 2048 {
            break;
        }
        let non_call_preds = inst_preds(module, index, u);
        let call_preds = index
            .calls_at_return_site
            .get(&u)
            .map_or(&[][..], Vec::as_slice);
        for p in non_call_preds.into_iter().chain(call_preds.iter().copied()) {
            if result.has_anchor_at(p, dst_id, src_id) {
                return true;
            }
            if can_inst_mint_fact(module, index, p, u, dst_fact)
                && result.has_any_fact_with_anchor_at(p, src_id)
            {
                return true;
            }
            if !matches!(
                module.inst(p).map(|i| &i.op),
                Some(Op::Call { .. } | Op::RequireModule { .. })
            ) && visited.insert(p)
            {
                queue.push_back(p);
            }
        }
        for &c in call_preds {
            if visited.insert(c) {
                queue.push_back(c);
            }
        }
    }
    false
}

/// Sparse-aware intraprocedural & return-site predecessor search (`#99`):
/// resolves immediate predecessors first (dense fast path), and when empty due to
/// sparse pass-through jumps, walks backward iteratively across skipped instructions
/// inside `func(n)`.
#[expect(
    clippy::too_many_arguments,
    reason = "reuses caller scratch buffers without extra allocations"
)]
fn collect_sparse_intraproc_or_return_preds(
    module: &Module,
    problem: &TaintProblem<'_>,
    callgraph: &impl CallGraphOracle,
    result: &IfdsResult<Fact>,
    index: &PathIndex<'_>,
    n: InstId,
    src_id: u32,
    dst_id: u32,
    zero_id: Option<u32>,
    dst_fact: Option<&Fact>,
    dst_local: Option<erek_ir::ValueId>,
    replay_buf: &mut Vec<Fact>,
    preds: &mut Vec<EdgeKey>,
) {
    let check_return_site = |u: InstId, replay_buf: &mut Vec<Fact>| -> Option<Vec<EdgeKey>> {
        let calls = index.calls_at_return_site.get(&u)?;
        let handler_exc = index.handler_entry_exc.get(&u).copied();
        for c in calls {
            let result_val = module.inst(*c).and_then(|i| i.result);
            let is_handler_exc = dst_local.is_some() && dst_local == handler_exc;
            let on_result = (dst_local == result_val && result_val.is_some()) || is_handler_exc;
            let is_arg_field_writeback = dst_local.is_some_and(|v| {
                dst_fact.is_some_and(|f| matches!(f, Fact::Taint(tf) if !tf.fields.is_empty()))
                    && module.inst(*c).is_some_and(|ci| ci.op.has_operand(v))
            });
            let is_heap_return = (dst_local.is_none() || is_arg_field_writeback)
                && Some(dst_id) != zero_id
                && !result.has_anchor_at(*c, dst_id, src_id);
            if !on_result && !is_heap_return {
                continue;
            }
            // When `src_id != zero_id`, the call `c` must be reachable under the same
            // procedure-entry anchor `src_id` (either directly at `c` or upstream in `func(c)`).
            if Some(src_id) != zero_id && !result.has_any_fact_with_anchor_at(*c, src_id) {
                continue;
            }
            let mut exit_preds: Vec<EdgeKey> = Vec::new();
            if let Some(dst_f) = dst_fact {
                for &callee in callgraph.callees_of_call_at(*c) {
                    let uncaught_slice: &[InstId] = if is_handler_exc {
                        index
                            .uncaught_calls_of
                            .get(&callee)
                            .map_or(&[], Vec::as_slice)
                    } else {
                        &[]
                    };
                    let exit_iter = index
                        .exits_of
                        .get(&callee)
                        .map_or(&[][..], Vec::as_slice)
                        .iter()
                        .chain(uncaught_slice.iter());
                    for &exit in exit_iter {
                        for &p_dst in index.reached_facts_at(exit) {
                            let Some(src_f) = result.fact_by_id(p_dst) else {
                                continue;
                            };
                            replay_buf.clear();
                            problem.return_flow(
                                module,
                                Some(*c),
                                callee,
                                exit,
                                Some(u),
                                src_f,
                                replay_buf,
                            );
                            if replay_buf.contains(dst_f) {
                                result.for_each_anchor_at(exit, p_dst, |e_src| {
                                    // An identity summary `(dst_id, exit, dst_id)` is CTR-subsumed
                                    // and never originates a new state fact in a caller that lacked it.
                                    if !(is_heap_return && e_src == dst_id && p_dst == dst_id) {
                                        exit_preds.push((e_src, exit, p_dst));
                                    }
                                });
                            }
                        }
                    }
                }
            }
            if !exit_preds.is_empty() {
                return Some(exit_preds);
            }
        }
        None
    };

    if let Some(exit_preds) = check_return_site(n, replay_buf) {
        preds.extend(exit_preds);
        return;
    }

    // Fast path: check immediate CFG & call-bypass predecessors of `n`.
    let directly_mints_from_zero = |p: InstId, succ: InstId, replay_buf: &mut Vec<Fact>| -> bool {
        let (Some(zid), Some(dst_f)) = (zero_id, dst_fact) else {
            return false;
        };
        if Some(src_id) != Some(zid) || !result.has_anchor_at(p, zid, zid) {
            return false;
        }
        replay_buf.clear();
        match module.inst(p).map(|i| &i.op) {
            Some(Op::Call { .. }) => {
                problem.call_to_return_flow(module, p, succ, &Fact::Zero, replay_buf);
            }
            Some(Op::RequireModule { .. }) => {
                problem.call_to_return_flow(module, p, succ, &Fact::Zero, replay_buf);
                if !replay_buf.contains(dst_f) {
                    problem.normal_flow(module, p, succ, &Fact::Zero, replay_buf);
                }
            }
            _ => {
                problem.normal_flow(module, p, succ, &Fact::Zero, replay_buf);
            }
        }
        replay_buf.contains(dst_f)
    };

    let mut exact_preds: Vec<EdgeKey> = Vec::new();
    let mut mint_preds: Vec<EdgeKey> = Vec::new();
    let mut zero_preds: Vec<EdgeKey> = Vec::new();

    for p in inst_preds(module, index, n) {
        if result.has_anchor_at(p, dst_id, src_id) {
            exact_preds.push((src_id, p, dst_id));
        } else if can_inst_mint_fact(module, index, p, n, dst_fact) {
            if directly_mints_from_zero(p, n, replay_buf) {
                exact_preds.push((src_id, p, src_id));
                continue;
            }
            result.for_each_fact_with_anchor_at(p, src_id, |p_dst| {
                if Some(p_dst) != zero_id {
                    mint_preds.push((src_id, p, p_dst));
                } else {
                    zero_preds.push((src_id, p, p_dst));
                }
            });
        }
    }
    if let Some(calls) = index.calls_at_return_site.get(&n) {
        for &c in calls {
            if result.has_anchor_at(c, dst_id, src_id) {
                exact_preds.push((src_id, c, dst_id));
            } else if can_inst_mint_fact(module, index, c, n, dst_fact) {
                if directly_mints_from_zero(c, n, replay_buf) {
                    exact_preds.push((src_id, c, src_id));
                    continue;
                }
                result.for_each_fact_with_anchor_at(c, src_id, |p_dst| {
                    if Some(p_dst) != zero_id {
                        mint_preds.push((src_id, c, p_dst));
                    } else {
                        zero_preds.push((src_id, c, p_dst));
                    }
                });
            }
        }
    }

    if !exact_preds.is_empty() {
        preds.extend(exact_preds);
        return;
    }
    if !mint_preds.is_empty() {
        preds.extend(mint_preds);
        return;
    }

    let mut visited_insts: HashSet<InstId> = HashSet::from([n]);
    let mut bfs_q: VecDeque<InstId> = VecDeque::new();
    for p in inst_preds(module, index, n) {
        if !matches!(
            module.inst(p).map(|i| &i.op),
            Some(Op::Call { .. } | Op::RequireModule { .. })
        ) && visited_insts.insert(p)
        {
            bfs_q.push_back(p);
        }
    }
    if let Some(calls) = index.calls_at_return_site.get(&n) {
        for &c in calls {
            if visited_insts.insert(c) {
                bfs_q.push_back(c);
            }
        }
    }

    let local_fields_empty = dst_local.is_some_and(|v| v != UNCAUGHT_EXCEPTION_VALUE)
        && dst_fact.is_some_and(|f| matches!(f, Fact::Taint(tf) if tf.fields.is_empty()));
    while let Some(u) = bfs_q.pop_front() {
        if visited_insts.len() > 4096 {
            break;
        }
        if let Some(exit_preds) = check_return_site(u, replay_buf) {
            preds.extend(exit_preds);
            return;
        }
        let step_preds = inst_preds(module, index, u);
        let step_calls = index
            .calls_at_return_site
            .get(&u)
            .map_or(&[][..], Vec::as_slice);
        for p in step_preds.iter().copied().chain(step_calls.iter().copied()) {
            if result.has_anchor_at(p, dst_id, src_id) {
                exact_preds.push((src_id, p, dst_id));
                continue;
            }
            if can_inst_mint_fact(module, index, p, u, dst_fact) {
                if directly_mints_from_zero(p, u, replay_buf) {
                    exact_preds.push((src_id, p, src_id));
                    continue;
                }
                result.for_each_fact_with_anchor_at(p, src_id, |p_dst| {
                    if Some(p_dst) != zero_id {
                        mint_preds.push((src_id, p, p_dst));
                    }
                });
            }
        }
        if !exact_preds.is_empty() {
            preds.extend(exact_preds);
            return;
        }
        if !mint_preds.is_empty() {
            preds.extend(mint_preds);
            return;
        }
        let stops_local_def = |iid: InstId| -> bool {
            local_fields_empty && module.inst(iid).and_then(|i| i.result) == dst_local
        };
        for p in step_preds {
            if !matches!(
                module.inst(p).map(|i| &i.op),
                Some(Op::Call { .. } | Op::RequireModule { .. })
            ) && !stops_local_def(p)
                && visited_insts.insert(p)
            {
                bfs_q.push_back(p);
            }
        }
        for &c in step_calls {
            if !stops_local_def(c) && visited_insts.insert(c) {
                bfs_q.push_back(c);
            }
        }
    }

    preds.extend(zero_preds);
}

/// The `Op` variant name for reporting (Debug-prefix; no per-variant
/// list to maintain — reporting only, never semantics).
pub(super) fn op_tag(op: &Op) -> String {
    let s = format!("{op:?}");
    let end = s.find([' ', '{', '(']).unwrap_or(s.len());
    s[..end].to_owned()
}
