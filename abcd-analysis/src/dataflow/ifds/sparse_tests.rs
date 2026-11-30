//! Differential and unit tests for Wave 16a IFDS optimizations (`#99`):
//! - Intraprocedural sparse next-relevant tabulation (`SparseDroid`, ASE'19) vs
//!   dense tabulation across long pass-through chains, diamond strong-kill vs
//!   preserve branches, loops, irrelevant vs relevant `Op::Call` sites (including
//!   `try`/`catch` handler return sites), block-entry `Op::Phi` nodes, and
//!   Phase-2 unbalanced returns (`follow_returns_past_seeds: true`).
//! - Partitioned `incoming` / `end_summary` `classify_identity_ctr_subsumption`
//!   bit-exact path-edge and step-count equivalence when `sparse_enabled == false`.
//! - `256 KiB`-stack deep loop/chain regression check confirming zero recursion.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};

use super::*;
use crate::callgraph::CallGraph;
use crate::testutil::*;
use abcd_ir::{
    BlockId, CallKind, ClassId, Const, Edge, EdgeKind, FunctionKind, Modifiers, Op, ValueDef,
    ValueId,
};

fn add_external_sink(m: &mut Module, name: &str) -> FuncId {
    let sym = m.sym.intern(name);
    let id = FuncId::new(m.functions.len() as u32);
    let mut fd = abcd_ir::FunctionData::new(ClassId::new(0), sym, FunctionKind::Function);
    fd.is_external = true;
    m.functions.push(fd);
    m.classes[0].methods.push(id);
    id
}

fn add_static_fn(m: &mut Module, name: &str, formals: u16) -> (FuncId, Vec<ValueId>) {
    let f = add_func_named(m, name);
    m.func_mut(f).unwrap().modifiers = Modifiers::STATIC;
    let mut params = Vec::new();
    for idx in 0..(3 + formals) {
        params.push(add_param(m, f, idx));
    }
    (f, params)
}

fn inst_of(m: &Module, v: ValueId) -> InstId {
    match m.value(v).expect("value").def {
        ValueDef::Inst(i) => i,
        other => panic!("expected ValueDef::Inst, got {other:?}"),
    }
}

fn const_value(m: &mut Module, c: Const) -> ValueId {
    let cid = m.consts.push(c);
    let val = ValueId::new(m.values.len() as u32);
    m.values.push(abcd_ir::function::Value {
        def: ValueDef::Const(cid),
        ty: abcd_ir::ty::Ty::Any,
    });
    val
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum DslFact {
    Zero,
    Local(ValueId),
    State(u32),
}

/// Configurable SSA + global-state taint problem supporting both dense and
/// sparse tabulation (`sparse_enabled`) plus optional `sparse_fact_class`
/// sharing across `DslFact::State` facts.
struct SparseDiffProblem {
    seeds: Vec<(FuncId, DslFact)>,
    gen_locals: BTreeMap<InstId, ValueId>,
    gen_states: BTreeMap<InstId, u32>,
    kill_locals: BTreeSet<(InstId, ValueId)>,
    kill_states: BTreeSet<(InstId, u32)>,
    read_states: BTreeMap<(InstId, u32), ValueId>,
    sink_calls: BTreeSet<InstId>,
    state_admitting_calls: BTreeSet<(InstId, u32)>,
    catch_params: BTreeMap<BlockId, ValueId>,
    sparse: bool,
    use_fact_class: bool,
    partition_ctr: bool,
    normal_evals: Cell<usize>,
    id_subsumption_queries: Cell<usize>,
}

impl SparseDiffProblem {
    fn new(seeds: Vec<(FuncId, DslFact)>) -> Self {
        Self {
            seeds,
            gen_locals: BTreeMap::new(),
            gen_states: BTreeMap::new(),
            kill_locals: BTreeSet::new(),
            kill_states: BTreeSet::new(),
            read_states: BTreeMap::new(),
            sink_calls: BTreeSet::new(),
            state_admitting_calls: BTreeSet::new(),
            catch_params: BTreeMap::new(),
            sparse: false,
            use_fact_class: false,
            partition_ctr: false,
            normal_evals: Cell::new(0),
            id_subsumption_queries: Cell::new(0),
        }
    }

    fn func_touches_state(&self, module: &Module, func: FuncId, st: u32) -> bool {
        let Some(fd) = module.func(func) else {
            return true;
        };
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else {
                continue;
            };
            for &iid in &bb.insts {
                if self.kill_states.contains(&(iid, st))
                    || self.read_states.contains_key(&(iid, st))
                    || self.state_admitting_calls.contains(&(iid, st))
                    || self.sink_calls.contains(&iid)
                {
                    return true;
                }
            }
        }
        false
    }
}

impl IfdsProblem for SparseDiffProblem {
    type Fact = DslFact;

    fn zero(&self) -> DslFact {
        DslFact::Zero
    }

    fn initial_seeds(&self) -> Vec<(FuncId, DslFact)> {
        self.seeds.clone()
    }

    fn sparse_enabled(&self) -> bool {
        self.sparse
    }

    fn sparse_fact_class(
        &self,
        module: &Module,
        func: FuncId,
        _fact_id: FactId,
        fact: &DslFact,
    ) -> Option<u64> {
        if !self.use_fact_class {
            return None;
        }
        match *fact {
            // All `State(st)` facts untouched inside `func` share class `0xDEAD_0001`.
            DslFact::State(st) if !self.func_touches_state(module, func, st) => Some(0xDEAD_0001),
            _ => None,
        }
    }

    fn is_sparse_relevant(
        &self,
        module: &Module,
        _func: FuncId,
        inst_id: InstId,
        _fact_id: FactId,
        fact: &DslFact,
    ) -> bool {
        let Some(inst) = module.inst(inst_id) else {
            return true;
        };
        if self.sink_calls.contains(&inst_id) {
            return true;
        }
        match *fact {
            DslFact::Zero => true,
            DslFact::Local(v) => {
                if self.kill_locals.contains(&(inst_id, v)) {
                    return true;
                }
                match &inst.op {
                    Op::Mov { src } => *src == v,
                    Op::BinaryOp { left, right, .. } => *left == v || *right == v,
                    Op::Phi { entries } => entries.iter().any(|&(_, inc)| inc == v),
                    Op::Branch { dest } => {
                        // Edge-sensitive `Phi` on `dest` first instruction.
                        module
                            .block(*dest)
                            .and_then(|bb| bb.insts.first().copied())
                            .and_then(|first| module.inst(first))
                            .is_some_and(|fi| {
                                matches!(&fi.op, Op::Phi { entries } if entries.iter().any(|&(e, inc)| e.from == inst.block && inc == v))
                            })
                    }
                    Op::CondBranch {
                        true_dest,
                        false_dest,
                        ..
                    } => [*true_dest, *false_dest].into_iter().any(|d| {
                        module
                            .block(d)
                            .and_then(|bb| bb.insts.first().copied())
                            .and_then(|first| module.inst(first))
                            .is_some_and(|fi| {
                                matches!(&fi.op, Op::Phi { entries } if entries.iter().any(|&(e, inc)| e.from == inst.block && inc == v))
                            })
                    }),
                    Op::Call { args, .. } => args.contains(&v),
                    Op::Return { value: Some(rv) } => *rv == v,
                    Op::Throw { value } => *value == v,
                    _ => false,
                }
            }
            DslFact::State(st) => {
                if self.kill_states.contains(&(inst_id, st))
                    || self.read_states.contains_key(&(inst_id, st))
                {
                    return true;
                }
                matches!(&inst.op, Op::Call { .. } if self.state_admitting_calls.contains(&(inst_id, st)))
            }
        }
    }

    fn classify_identity_ctr_subsumption(
        &self,
        _module: &Module,
        _call_site: InstId,
        _callee: FuncId,
        _fact_id: FactId,
        fact: &DslFact,
    ) -> (bool, bool) {
        if self.partition_ctr && matches!(fact, DslFact::State(_)) {
            // `call_to_return_flow_out` passes `State(st)` through to all return sites;
            // `return_flow_out` on `Return` exits only passes `State(st)` through,
            // whereas non-`Return` uncaught exits still unwind via `call_uncaught_exit_flow_out`.
            (true, false)
        } else {
            (false, false)
        }
    }

    fn is_identity_return_subsumed_by_ctr(
        &self,
        module: &Module,
        _call_site: InstId,
        _callee: FuncId,
        exit: InstId,
        _fact_id: FactId,
        fact: &DslFact,
    ) -> bool {
        self.id_subsumption_queries
            .set(self.id_subsumption_queries.get() + 1);
        matches!(fact, DslFact::State(_))
            && matches!(module.inst(exit).map(|i| &i.op), Some(Op::Return { .. }))
    }

    fn normal_flow_out(
        &self,
        module: &Module,
        curr: InstId,
        succ: InstId,
        _source_id: FactId,
        source: &DslFact,
        out: &mut FlowSink<DslFact>,
    ) {
        self.normal_evals.set(self.normal_evals.get() + 1);
        let Some(inst) = module.inst(curr) else {
            return;
        };
        match *source {
            DslFact::Zero => {
                out.pass_through();
                if let Some(&v) = self.gen_locals.get(&curr) {
                    out.emit(DslFact::Local(v));
                }
                if let Some(&st) = self.gen_states.get(&curr) {
                    out.emit(DslFact::State(st));
                }
            }
            DslFact::Local(v) => {
                if self.kill_locals.contains(&(curr, v)) {
                    return;
                }
                out.pass_through();
                match &inst.op {
                    Op::Mov { src } if *src == v => {
                        if let Some(r) = inst.result {
                            out.emit(DslFact::Local(r));
                        }
                    }
                    Op::BinaryOp { left, right, .. } if *left == v || *right == v => {
                        if let Some(r) = inst.result {
                            out.emit(DslFact::Local(r));
                        }
                    }
                    _ => {}
                }
                if let Some(succ_inst) = module.inst(succ)
                    && let Op::Phi { entries } = &succ_inst.op
                    && entries
                        .iter()
                        .any(|&(e, inc)| e.from == inst.block && inc == v)
                    && let Some(r) = succ_inst.result
                {
                    out.emit(DslFact::Local(r));
                }
            }
            DslFact::State(st) => {
                if self.kill_states.contains(&(curr, st)) {
                    return;
                }
                out.pass_through();
                if let Some(&dst_v) = self.read_states.get(&(curr, st)) {
                    out.emit(DslFact::Local(dst_v));
                }
            }
        }
    }

    fn call_flow_out(
        &self,
        module: &Module,
        call: InstId,
        callee: FuncId,
        _source_id: FactId,
        source: &DslFact,
        out: &mut FlowSink<DslFact>,
    ) {
        match *source {
            DslFact::Zero => out.pass_through(),
            DslFact::Local(v) => {
                let Some(Op::Call { args, .. }) = module.inst(call).map(|i| &i.op) else {
                    return;
                };
                let Some(fd) = module.func(callee) else {
                    return;
                };
                for (ai, &arg) in args.iter().enumerate() {
                    if arg == v
                        && let Some(&param) = fd.params.get(3 + ai)
                    {
                        out.emit(DslFact::Local(param));
                    }
                }
            }
            DslFact::State(st) => {
                if self.state_admitting_calls.contains(&(call, st)) {
                    out.pass_through();
                }
            }
        }
    }

    fn return_flow_out(
        &self,
        module: &Module,
        call_site: Option<InstId>,
        _callee: FuncId,
        exit: InstId,
        return_site: Option<InstId>,
        _source_id: FactId,
        source: &DslFact,
        out: &mut FlowSink<DslFact>,
    ) {
        let Some(cs) = call_site else {
            return;
        };
        let Some(rs) = return_site else {
            return;
        };
        match *source {
            DslFact::Zero => {}
            DslFact::Local(v) => match module.inst(exit).map(|i| &i.op) {
                Some(Op::Return { value: Some(rv) }) if *rv == v => {
                    if let Some(res) = module.inst(cs).and_then(|i| i.result) {
                        out.emit(DslFact::Local(res));
                    }
                }
                Some(Op::Throw { value }) if *value == v => {
                    if let Some(rs_inst) = module.inst(rs)
                        && let Some(&exc_v) = self.catch_params.get(&rs_inst.block)
                    {
                        out.emit(DslFact::Local(exc_v));
                    }
                }
                _ => {}
            },
            DslFact::State(_) => {
                out.pass_through();
            }
        }
    }

    fn call_uncaught_exit_flow_out(
        &self,
        _module: &Module,
        _call_site: InstId,
        _callee: FuncId,
        _callee_exit: InstId,
        _source_id: FactId,
        source: &DslFact,
        out: &mut FlowSink<DslFact>,
    ) {
        if matches!(source, DslFact::State(_)) {
            out.pass_through();
        }
    }

    fn call_to_return_flow_out(
        &self,
        _module: &Module,
        call: InstId,
        _return_site: InstId,
        _source_id: FactId,
        source: &DslFact,
        out: &mut FlowSink<DslFact>,
    ) {
        match *source {
            DslFact::Zero | DslFact::Local(_) => out.pass_through(),
            DslFact::State(st) => {
                // Keep CTR pass-through unless `call` unconditionally kills `st` (none here).
                let _ = (call, st);
                out.pass_through();
            }
        }
    }
}

fn sorted_facts(res: &IfdsResult<DslFact>, node: InstId) -> BTreeSet<DslFact> {
    res.facts_at(node, &DslFact::Zero).into_iter().collect()
}

#[test]
fn sparse_collapses_long_linear_passthrough_chain_and_matches_dense_at_relevant_nodes() {
    let mut m = mk_module();
    let sink_fn = add_external_sink(&mut m, "sink");
    let (main, _) = add_static_fn(&mut m, "main", 0);
    let b = entry_of(&m, main);

    let src_v = alloc_object(&mut m, b);
    let src_iid = inst_of(&m, src_v);

    // Emit 250 completely irrelevant instructions between `src_v` and `sink(src_v)`.
    for i in 0..250 {
        let _ = load_number(&mut m, b, f64::from(i));
    }
    let sink_ref = const_value(&mut m, Const::method_ref(sink_fn));
    let sink_v = emit(
        &mut m,
        b,
        Op::Call {
            callee: sink_ref,
            this: None,
            args: vec![src_v],
            kind: CallKind::Direct,
        },
    );
    let sink_iid = inst_of(&m, sink_v);
    let ret_iid = emit_void(&mut m, b, Op::Return { value: Some(src_v) });

    let cg = CallGraph::build(&m);
    let mut dense = SparseDiffProblem::new(vec![(main, DslFact::Zero)]);
    dense.gen_locals.insert(src_iid, src_v);
    dense.sink_calls.insert(sink_iid);
    let res_dense = IfdsSolver::new(&m, &dense, &cg, IfdsConfig::default()).solve();

    let mut sparse = SparseDiffProblem::new(vec![(main, DslFact::Zero)]);
    sparse.gen_locals.insert(src_iid, src_v);
    sparse.sink_calls.insert(sink_iid);
    sparse.sparse = true;
    let res_sparse = IfdsSolver::new(&m, &sparse, &cg, IfdsConfig::default()).solve();

    for check in [src_iid, sink_iid, ret_iid] {
        assert_eq!(
            sorted_facts(&res_sparse, check),
            sorted_facts(&res_dense, check)
        );
    }
    assert!(res_sparse.is_reached(sink_iid, &DslFact::Local(src_v)));
    assert!(res_sparse.is_reached(ret_iid, &DslFact::Local(src_v)));
    // Sparse skips `normal_flow_out` for `Local(src_v)` across all 250 irrelevant instructions!
    assert!(
        sparse.normal_evals.get() + 240 <= dense.normal_evals.get(),
        "sparse normal_evals ({}) must skip the 250 irrelevant instructions vs dense ({})",
        sparse.normal_evals.get(),
        dense.normal_evals.get()
    );
    assert!(res_sparse.path_edge_count() + 240 <= res_dense.path_edge_count());
}

#[test]
fn sparse_matches_dense_across_diamonds_strong_kills_phis_loops_and_try_catch_calls() {
    let mut m = mk_module();
    let sink_fn = add_external_sink(&mut m, "sink");
    let (irrelev_callee, _) = add_static_fn(&mut m, "irrelev_callee", 0);
    {
        let cb = entry_of(&m, irrelev_callee);
        for i in 0..20 {
            let _ = load_number(&mut m, cb, f64::from(i));
        }
        emit_void(&mut m, cb, Op::Return { value: None });
    }
    let (relev_callee, rc_params) = add_static_fn(&mut m, "relev_callee", 1);
    let rc_ret = {
        let cb = entry_of(&m, relev_callee);
        for i in 0..15 {
            let _ = load_number(&mut m, cb, f64::from(i));
        }
        let copy = emit(&mut m, cb, Op::Mov { src: rc_params[3] });
        for i in 0..15 {
            let _ = load_number(&mut m, cb, f64::from(i + 100));
        }
        emit_void(&mut m, cb, Op::Return { value: Some(copy) })
    };

    let (main, m_params) = add_static_fn(&mut m, "main", 1);
    let b_entry = entry_of(&m, main);
    let b_kill_arm = add_block(&mut m, main);
    let b_keep_arm = add_block(&mut m, main);
    let b_join = add_block(&mut m, main);
    let b_loop_hdr = add_block(&mut m, main);
    let b_loop_body = add_block(&mut m, main);
    let b_try = add_block(&mut m, main);
    let b_catch = add_block(&mut m, main);
    let b_done = add_block(&mut m, main);
    let exc_p = add_exception_param(&mut m, b_catch);
    add_try(&mut m, main, vec![b_try], b_catch, exc_p);

    // Entry: generate `v1` (survives one diamond arm), `v2` (killed in BOTH diamond arms!),
    // and `State(7)` + `State(8)` (untouched in `irrelev_callee`).
    let v1 = alloc_object(&mut m, b_entry);
    let v1_iid = inst_of(&m, v1);
    let v2 = alloc_object(&mut m, b_entry);
    let v2_iid = inst_of(&m, v2);
    emit_void(
        &mut m,
        b_entry,
        Op::CondBranch {
            cond: m_params[3],
            true_dest: b_kill_arm,
            false_dest: b_keep_arm,
        },
    );
    link(&mut m, b_entry, b_kill_arm);
    link(&mut m, b_entry, b_keep_arm);

    // Arm 1: kills BOTH `v1` and `v2`, creates `arm1_phi_in` (tainted from `v1` before kill).
    let arm1_tainted = emit(&mut m, b_kill_arm, Op::Mov { src: v1 });
    let k1_v = load_number(&mut m, b_kill_arm, 99.0);
    let kill1_iid = inst_of(&m, k1_v);
    emit_void(&mut m, b_kill_arm, Op::Branch { dest: b_join });
    link(&mut m, b_kill_arm, b_join);

    // Arm 2: 20 irrelevant instructions, kills ONLY `v2`, preserves `v1`, clean `arm2_clean`.
    let arm2_clean = load_number(&mut m, b_keep_arm, 0.0);
    for i in 0..20 {
        let _ = load_number(&mut m, b_keep_arm, f64::from(i));
    }
    let k2_v = load_number(&mut m, b_keep_arm, 88.0);
    let kill2_iid = inst_of(&m, k2_v);
    emit_void(&mut m, b_keep_arm, Op::Branch { dest: b_join });
    link(&mut m, b_keep_arm, b_join);

    // Join block: block-entry `Op::Phi` merging `arm1_tainted` and `arm2_clean`.
    let phi_v = emit(
        &mut m,
        b_join,
        Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: b_kill_arm,
                        kind: EdgeKind::Normal,
                    },
                    arm1_tainted,
                ),
                (
                    Edge {
                        from: b_keep_arm,
                        kind: EdgeKind::Normal,
                    },
                    arm2_clean,
                ),
            ],
        },
    );
    emit_void(&mut m, b_join, Op::Branch { dest: b_loop_hdr });
    link(&mut m, b_join, b_loop_hdr);

    // Loop: `b_loop_hdr -> { b_loop_body, b_try }`, `b_loop_body` transforms `phi_v -> loop_v`
    // and jumps back around `b_loop_hdr` to reach `b_try`!
    emit_void(
        &mut m,
        b_loop_hdr,
        Op::CondBranch {
            cond: m_params[3],
            true_dest: b_loop_body,
            false_dest: b_try,
        },
    );
    link(&mut m, b_loop_hdr, b_loop_body);
    link(&mut m, b_loop_hdr, b_try);

    for i in 0..15 {
        let _ = load_number(&mut m, b_loop_body, f64::from(i));
    }
    let loop_v = emit(&mut m, b_loop_body, Op::Mov { src: phi_v });
    emit_void(&mut m, b_loop_body, Op::Branch { dest: b_loop_hdr });
    link(&mut m, b_loop_body, b_loop_hdr);

    // Protected `b_try`: calls `irrelev_callee()` (irrelevant for locals & states, so sparse
    // must jump across `return_sites` into BOTH `b_done` AND `b_catch`!) and `relev_callee(loop_v)`.
    let ir_ref = const_value(&mut m, Const::method_ref(irrelev_callee));
    let _ = emit(
        &mut m,
        b_try,
        Op::Call {
            callee: ir_ref,
            this: None,
            args: vec![],
            kind: CallKind::Direct,
        },
    );
    let rel_ref = const_value(&mut m, Const::method_ref(relev_callee));
    let rel_out = emit(
        &mut m,
        b_try,
        Op::Call {
            callee: rel_ref,
            this: None,
            args: vec![loop_v],
            kind: CallKind::Direct,
        },
    );
    emit_void(&mut m, b_try, Op::Branch { dest: b_done });
    link(&mut m, b_try, b_done);

    // Catch handler: `sink(v1)` + `Branch(b_done)` (verifies `v1` reached `b_catch` across `irrelev_callee`).
    let sink_ref_c = const_value(&mut m, Const::method_ref(sink_fn));
    let catch_sink_v = emit(
        &mut m,
        b_catch,
        Op::Call {
            callee: sink_ref_c,
            this: None,
            args: vec![v1, v2],
            kind: CallKind::Direct,
        },
    );
    let catch_sink = inst_of(&m, catch_sink_v);
    emit_void(&mut m, b_catch, Op::Branch { dest: b_done });
    link(&mut m, b_catch, b_done);

    // Done block: reads `State(7)` into `state_read_v`, calls `sink`, returns.
    let state_read_v = alloc_object(&mut m, b_done);
    let state_read_iid = inst_of(&m, state_read_v);
    let sink_ref_d = const_value(&mut m, Const::method_ref(sink_fn));
    let done_sink_v = emit(
        &mut m,
        b_done,
        Op::Call {
            callee: sink_ref_d,
            this: None,
            args: vec![v1, v2, phi_v, loop_v, rel_out, state_read_v],
            kind: CallKind::Direct,
        },
    );
    let done_sink = inst_of(&m, done_sink_v);
    let main_ret = emit_void(&mut m, b_done, Op::Return { value: None });

    let cg = CallGraph::build(&m);
    let configure = |p: &mut SparseDiffProblem| {
        p.gen_locals.insert(v1_iid, v1);
        p.gen_locals.insert(v2_iid, v2);
        p.gen_states.insert(v1_iid, 7);
        p.gen_states.insert(v2_iid, 8);
        p.kill_locals.insert((kill1_iid, v1));
        p.kill_locals.insert((kill1_iid, v2));
        p.kill_locals.insert((kill2_iid, v2));
        p.read_states.insert((state_read_iid, 7), state_read_v);
        p.sink_calls.insert(catch_sink);
        p.sink_calls.insert(done_sink);
        p.catch_params.insert(b_catch, exc_p);
    };

    let mut dense = SparseDiffProblem::new(vec![(main, DslFact::Zero)]);
    configure(&mut dense);
    let res_dense = IfdsSolver::new(&m, &dense, &cg, IfdsConfig::default()).solve();

    let mut sparse = SparseDiffProblem::new(vec![(main, DslFact::Zero)]);
    configure(&mut sparse);
    sparse.sparse = true;
    sparse.use_fact_class = true;
    sparse.partition_ctr = true;
    let res_sparse = IfdsSolver::new(&m, &sparse, &cg, IfdsConfig::default()).solve();

    // Universal SparseDroid Theorem 1 check: at EVERY instruction `iid` in the
    // module and EVERY fact `f` discovered by dense tabulation, whenever `iid` is
    // an exit or `sparse.is_sparse_relevant(..., iid, ..., &f)` holds, sparse
    // reachability MUST equal dense reachability (`res_sparse == res_dense`)!
    let mut all_dense_facts: BTreeSet<DslFact> = BTreeSet::new();
    for pe in res_dense.path_edges() {
        if pe.target_fact != DslFact::Zero {
            all_dense_facts.insert(pe.target_fact);
        }
    }
    for (fi, fd) in m.functions.iter().enumerate() {
        let func = FuncId::new(fi as u32);
        for &b in &fd.blocks {
            for &iid in &m.block(b).unwrap().insts {
                let is_exit = matches!(
                    m.inst(iid).unwrap().op,
                    Op::Return { .. } | Op::Throw { .. }
                );
                for &fact in &all_dense_facts {
                    if is_exit || sparse.is_sparse_relevant(&m, func, iid, FactId(1), &fact) {
                        assert_eq!(
                            res_sparse.is_reached(iid, &fact),
                            res_dense.is_reached(iid, &fact),
                            "Theorem 1 mismatch at relevant/exit inst {iid:?} for {fact:?}"
                        );
                    }
                }
            }
        }
    }

    // At `state_read_iid`, ONLY `State(7)` is relevant -> irrelevant facts skip it!
    assert_eq!(
        sorted_facts(&res_sparse, state_read_iid),
        BTreeSet::from([DslFact::State(7)])
    );
    for check in [rc_ret, catch_sink, done_sink, main_ret] {
        assert_eq!(
            sorted_facts(&res_sparse, check),
            sorted_facts(&res_dense, check),
            "mismatch at full-observer node {check:?}"
        );
    }

    // Semantic sanity checks on the tricky diamond/loop/phi/catch facts:
    assert!(res_sparse.is_reached(done_sink, &DslFact::Local(v1)));
    assert!(
        !res_sparse.is_reached(done_sink, &DslFact::Local(v2)),
        "v2 was strong-killed on BOTH diamond arms and must NOT reach done_sink"
    );
    assert!(res_sparse.is_reached(catch_sink, &DslFact::Local(v1)));
    assert!(!res_sparse.is_reached(catch_sink, &DslFact::Local(v2)));
    assert!(res_sparse.is_reached(done_sink, &DslFact::Local(phi_v)));
    assert!(res_sparse.is_reached(done_sink, &DslFact::Local(loop_v)));
    assert!(res_sparse.is_reached(done_sink, &DslFact::Local(rel_out)));
    assert!(res_sparse.is_reached(done_sink, &DslFact::Local(state_read_v)));
}

#[test]
fn partitioned_incoming_and_end_summary_preserve_bit_exact_dense_edges_and_unbalanced_phase2() {
    // 1. Build a shared helper `callee` (with 1 Return exit and 1 uncaught Throw exit)
    //    called from 40 ordinary callers (`d_call == d_entry` State(1..=4)) PLUS 1 caller
    //    that maps `Local(arg) -> State(99)` (`d_call != d_entry`), plus an unbalanced
    //    seed inside `callee` returning `State(50)` in Phase 2 (`follow_returns_past_seeds: true`).
    let mut m = mk_module();
    let (callee, c_params) = add_static_fn(&mut m, "shared_callee", 1);
    let (unbal_gen_iid, callee_ret, _callee_throw) = {
        let b0 = entry_of(&m, callee);
        let b_ret = add_block(&mut m, callee);
        let b_thr = add_block(&mut m, callee);
        let unbal_v = alloc_object(&mut m, b0);
        emit_void(
            &mut m,
            b0,
            Op::CondBranch {
                cond: c_params[3],
                true_dest: b_ret,
                false_dest: b_thr,
            },
        );
        link(&mut m, b0, b_ret);
        link(&mut m, b0, b_thr);
        let r = emit_void(&mut m, b_ret, Op::Return { value: None });
        let t = emit_void(&mut m, b_thr, Op::Throw { value: c_params[3] });
        emit_void(&mut m, b_thr, Op::Unreachable);
        (inst_of(&m, unbal_v), r, t)
    };

    let (driver, _) = add_static_fn(&mut m, "driver", 0);
    let db = entry_of(&m, driver);
    let seed_v = alloc_object(&mut m, db);
    let seed_iid = inst_of(&m, seed_v);

    let mut call_sites = Vec::new();
    let mut after_sites = Vec::new();
    for i in 0..40 {
        let arg = load_number(&mut m, db, f64::from(i));
        let cref = const_value(&mut m, Const::method_ref(callee));
        let cv = emit(
            &mut m,
            db,
            Op::Call {
                callee: cref,
                this: None,
                args: vec![arg],
                kind: CallKind::Direct,
            },
        );
        call_sites.push(inst_of(&m, cv));
        let av = load_number(&mut m, db, f64::from(i + 1000));
        after_sites.push(inst_of(&m, av));
    }
    let driver_ret = emit_void(&mut m, db, Op::Return { value: None });

    let (unbal_caller, _) = add_static_fn(&mut m, "unbal_caller", 0);
    let unbal_caller_ret = {
        let ub = entry_of(&m, unbal_caller);
        for i in 0..25 {
            let _ = load_number(&mut m, ub, f64::from(i));
        }
        let arg = load_number(&mut m, ub, 0.0);
        let cref = const_value(&mut m, Const::method_ref(callee));
        let _ = emit(
            &mut m,
            ub,
            Op::Call {
                callee: cref,
                this: None,
                args: vec![arg],
                kind: CallKind::Direct,
            },
        );
        for i in 0..25 {
            let _ = load_number(&mut m, ub, f64::from(i + 50));
        }
        emit_void(&mut m, ub, Op::Return { value: None })
    };

    let cg = CallGraph::build(&m);
    let cfg = IfdsConfig {
        follow_returns_past_seeds: true,
        step_budget: None,
    };

    let setup = |p: &mut SparseDiffProblem| {
        p.gen_states.insert(seed_iid, 1);
        p.gen_states.insert(unbal_gen_iid, 50);
        for &cs in &call_sites {
            p.state_admitting_calls.insert((cs, 1));
        }
    };

    let mut base_prob =
        SparseDiffProblem::new(vec![(driver, DslFact::Zero), (callee, DslFact::Zero)]);
    setup(&mut base_prob);
    let res_base = IfdsSolver::new(&m, &base_prob, &cg, cfg).solve();

    let mut part_prob =
        SparseDiffProblem::new(vec![(driver, DslFact::Zero), (callee, DslFact::Zero)]);
    setup(&mut part_prob);
    part_prob.partition_ctr = true;
    let res_part = IfdsSolver::new(&m, &part_prob, &cg, cfg).solve();

    // 100% bit-exact path edges and step count when `sparse_enabled == false`!
    assert_eq!(res_part.raw_path_edges(), res_base.raw_path_edges());
    assert_eq!(res_part.steps_taken(), res_base.steps_taken());
    // And `is_identity_return_subsumed_by_ctr` was NOT called 40 times on Return exit!
    assert!(
        part_prob.id_subsumption_queries.get() + 35 <= base_prob.id_subsumption_queries.get(),
        "partitioned incoming/end_summary must skip O(callers) Return subsumption checks ({} vs {})",
        part_prob.id_subsumption_queries.get(),
        base_prob.id_subsumption_queries.get()
    );

    // Also verify sparse + Phase-2 unbalanced return reaches `unbal_caller_ret` identically!
    let mut sparse_prob =
        SparseDiffProblem::new(vec![(driver, DslFact::Zero), (callee, DslFact::Zero)]);
    setup(&mut sparse_prob);
    sparse_prob.partition_ctr = true;
    sparse_prob.sparse = true;
    sparse_prob.use_fact_class = true;
    let res_sparse = IfdsSolver::new(&m, &sparse_prob, &cg, cfg).solve();

    for check in [callee_ret, driver_ret, unbal_caller_ret] {
        assert_eq!(
            sorted_facts(&res_sparse, check),
            sorted_facts(&res_base, check)
        );
    }
    assert!(res_sparse.is_reached(unbal_caller_ret, &DslFact::State(50)));
}

#[test]
fn sparse_solver_runs_deep_5000_block_loop_chain_on_256_kib_stack() {
    let handle = std::thread::Builder::new()
        .name("sparse-ifds-256k".into())
        .stack_size(256 * 1024)
        .spawn(|| {
            let mut m = mk_module();
            let (main, params) = add_static_fn(&mut m, "deep_chain", 1);
            let b0 = entry_of(&m, main);
            let src_v = alloc_object(&mut m, b0);
            let src_iid = inst_of(&m, src_v);

            let mut prev: BlockId = b0;
            for i in 0..5_000u32 {
                let nb = add_block(&mut m, main);
                let _ = load_number(&mut m, prev, f64::from(i));
                emit_void(&mut m, prev, Op::Branch { dest: nb });
                link(&mut m, prev, nb);
                prev = nb;
            }
            let b_exit = add_block(&mut m, main);
            emit_void(
                &mut m,
                prev,
                Op::CondBranch {
                    cond: params[3],
                    true_dest: b0,
                    false_dest: b_exit,
                },
            );
            link(&mut m, prev, b0);
            link(&mut m, prev, b_exit);
            let ret_iid = emit_void(&mut m, b_exit, Op::Return { value: Some(src_v) });

            let cg = CallGraph::build(&m);
            let mut prob = SparseDiffProblem::new(vec![(main, DslFact::Zero)]);
            prob.gen_locals.insert(src_iid, src_v);
            prob.sparse = true;
            let res = IfdsSolver::new(&m, &prob, &cg, IfdsConfig::default()).solve();
            assert!(res.is_reached(ret_iid, &DslFact::Local(src_v)));
        })
        .expect("spawn 256 KiB thread");
    handle
        .join()
        .expect("256 KiB sparse IFDS thread must not overflow stack");
}
