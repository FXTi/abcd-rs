//! Unit tests for Wave 17a factored `(InstId, FactId)` IFDS tabulation (`VId` /
//! `UncVId` separation, one-time transfer expansion across multi-word `64`-bit
//! `HybridBitSet` anchors, non-materializing `IfdsResult` queries, and
//! `SparseJumpCache` `(FuncId, u32)` class memoization; `#96`, `#99`).

use std::cell::Cell;
use std::collections::BTreeSet;

use super::*;
use crate::callgraph::CallGraph;
use crate::testutil::*;
use erek_ir::{BlockId, CallKind, Const, Modifiers, Op, ValueDef, ValueId};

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
    m.values.push(erek_ir::function::Value {
        def: ValueDef::Const(cid),
        ty: erek_ir::ty::Ty::Any,
    });
    val
}

#[test]
fn factored_multi_anchor_expands_each_vertex_once_and_answers_queries_without_materializing() {
    let mut m = mk_module();
    let (leaf, _) = add_static_fn(&mut m, "leaf", 0);
    {
        let b = entry_of(&m, leaf);
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let (hub, _) = add_static_fn(&mut m, "hub", 0);
    let (hub_gen_iid, hub_call_iid, hub_after_iid, hub_ret_iid) = {
        let b = entry_of(&m, hub);
        let gen_v = alloc_object(&mut m, b);
        for i in 0..8 {
            let _ = load_number(&mut m, b, f64::from(i));
        }
        let lref = const_value(&mut m, Const::method_ref(leaf));
        let call_v = emit(
            &mut m,
            b,
            Op::Call {
                callee: lref,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let after_v = load_number(&mut m, b, 99.0);
        let ret = emit_void(&mut m, b, Op::Return { value: None });
        (
            inst_of(&m, gen_v),
            inst_of(&m, call_v),
            inst_of(&m, after_v),
            ret,
        )
    };

    // `driver` generates 80 distinct `Anchor(0..80)` facts and passes all 80 into `hub()`
    // so `hub` is entered with 80 distinct `d1` self-loop anchors `(Anchor(i), sp_hub, Anchor(i))`
    // (spilling `HybridBitSet` across multiple 64-bit word blocks).
    let (driver, _) = add_static_fn(&mut m, "driver", 0);
    let driver_seed_iid = {
        let b = entry_of(&m, driver);
        let sv = alloc_object(&mut m, b);
        let href = const_value(&mut m, Const::method_ref(hub));
        let _ = emit(
            &mut m,
            b,
            Op::Call {
                callee: href,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
        inst_of(&m, sv)
    };

    let cg = CallGraph::build(&m);

    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
    enum AnchorFact {
        Zero,
        Anchor(u32),
        Shared,
    }

    struct MultiAnchorProblem {
        driver: FuncId,
        driver_seed_iid: InstId,
        hub: FuncId,
        hub_gen_iid: InstId,
        hub_call_iid: InstId,
        hub_after_iid: InstId,
        shared_normal_evals_at_after: Cell<usize>,
        shared_call_evals: Cell<usize>,
        shared_ctr_evals: Cell<usize>,
        shared_return_evals: Cell<usize>,
    }

    impl IfdsProblem for MultiAnchorProblem {
        type Fact = AnchorFact;

        fn zero(&self) -> AnchorFact {
            AnchorFact::Zero
        }

        fn initial_seeds(&self) -> Vec<(FuncId, AnchorFact)> {
            vec![(self.driver, AnchorFact::Zero)]
        }

        fn normal_flow_out(
            &self,
            _module: &Module,
            curr: InstId,
            _succ: InstId,
            _source_id: FactId,
            source: &AnchorFact,
            out: &mut FlowSink<AnchorFact>,
        ) {
            match *source {
                AnchorFact::Zero => {
                    out.pass_through();
                    if curr == self.driver_seed_iid {
                        for i in 0..80 {
                            out.emit(AnchorFact::Anchor(i));
                        }
                    }
                }
                AnchorFact::Anchor(_) => {
                    out.pass_through();
                    if curr == self.hub_gen_iid {
                        out.emit(AnchorFact::Shared);
                    }
                }
                AnchorFact::Shared => {
                    if curr == self.hub_after_iid {
                        self.shared_normal_evals_at_after
                            .set(self.shared_normal_evals_at_after.get() + 1);
                    }
                    out.pass_through();
                }
            }
        }

        fn call_flow_out(
            &self,
            _module: &Module,
            call: InstId,
            callee: FuncId,
            _source_id: FactId,
            source: &AnchorFact,
            out: &mut FlowSink<AnchorFact>,
        ) {
            if callee == self.hub && matches!(source, AnchorFact::Anchor(_)) {
                out.pass_through();
            } else if call == self.hub_call_iid && *source == AnchorFact::Shared {
                self.shared_call_evals.set(self.shared_call_evals.get() + 1);
                out.pass_through();
            }
        }

        fn return_flow_out(
            &self,
            _module: &Module,
            _call_site: Option<InstId>,
            callee: FuncId,
            _exit: InstId,
            _return_site: Option<InstId>,
            _source_id: FactId,
            source: &AnchorFact,
            out: &mut FlowSink<AnchorFact>,
        ) {
            if *source == AnchorFact::Shared {
                if callee != self.hub {
                    self.shared_return_evals
                        .set(self.shared_return_evals.get() + 1);
                }
                out.pass_through();
            }
        }

        fn call_to_return_flow_out(
            &self,
            _module: &Module,
            call: InstId,
            _return_site: InstId,
            _source_id: FactId,
            source: &AnchorFact,
            out: &mut FlowSink<AnchorFact>,
        ) {
            if call == self.hub_call_iid && *source == AnchorFact::Shared {
                self.shared_ctr_evals.set(self.shared_ctr_evals.get() + 1);
                out.pass_through();
            }
        }
    }

    let prob = MultiAnchorProblem {
        driver,
        driver_seed_iid,
        hub,
        hub_gen_iid,
        hub_call_iid,
        hub_after_iid,
        shared_normal_evals_at_after: Cell::new(0),
        shared_call_evals: Cell::new(0),
        shared_ctr_evals: Cell::new(0),
        shared_return_evals: Cell::new(0),
    };
    let res = IfdsSolver::new(&m, &prob, &cg, IfdsConfig::default()).solve();

    // Every `(inst, Shared)` transfer inside `hub` runs AT MOST ONCE despite 80 distinct `d1` anchors!
    assert_eq!(prob.shared_normal_evals_at_after.get(), 1);
    assert_eq!(prob.shared_call_evals.get(), 1);
    assert_eq!(prob.shared_ctr_evals.get(), 1);
    assert_eq!(prob.shared_return_evals.get(), 1);

    // Non-materializing queries must NOT allocate `ordered_edges`, `csr`, or `path_edges`.
    assert!(res.ordered_edges.get().is_none());
    assert!(res.csr.get().is_none());
    assert!(res.path_edges.get().is_none());

    assert!(res.has_any_fact_at(hub_ret_iid));
    assert!(res.has_non_zero_fact_at(hub_ret_iid, &AnchorFact::Zero));
    assert!(res.is_reached(hub_ret_iid, &AnchorFact::Shared));
    assert!(!res.reached_node_facts().is_empty());

    let shared_id = res.id_of_fact(&AnchorFact::Shared).unwrap();
    let mut anchors_at_ret = Vec::new();
    res.for_each_anchor_at(hub_ret_iid, shared_id, |src_id| anchors_at_ret.push(src_id));
    assert_eq!(anchors_at_ret.len(), 80);
    for i in 0..80 {
        let aid = res.id_of_fact(&AnchorFact::Anchor(i)).unwrap();
        assert!(res.has_anchor_at(hub_ret_iid, shared_id, aid));
    }
    assert!(!res.has_anchor_at(hub_ret_iid, shared_id, 0));

    // STILL unmaterialized after all non-materializing queries AND cloning!
    assert!(res.ordered_edges.get().is_none());
    assert!(res.csr.get().is_none());
    assert!(res.path_edges.get().is_none());
    let cloned_unmat = res.clone();
    assert!(cloned_unmat.ordered_edges.get().is_none());

    let expected_count = res.path_edge_count();
    let raw = res.raw_path_edges();
    assert_eq!(raw.len(), expected_count);
    assert!(res.ordered_edges.get().is_some());
}

#[test]
fn factored_d6_uncaught_and_normal_same_fact_at_call_stay_disjoint_until_merged() {
    let mut m = mk_module();
    let (thrower, _) = add_static_fn(&mut m, "thrower", 0);
    {
        let b = entry_of(&m, thrower);
        let v = load_number(&mut m, b, 1.0);
        emit_void(&mut m, b, Op::Throw { value: v });
        emit_void(&mut m, b, Op::Unreachable);
    }

    let (caller, c_params) = add_static_fn(&mut m, "caller", 1);
    let (call_iid, after_iid, gen_x_late_iid) = {
        let b_entry = entry_of(&m, caller);
        let b_call = add_block(&mut m, caller);
        let b_late = add_block(&mut m, caller);

        emit_void(
            &mut m,
            b_entry,
            Op::CondBranch {
                cond: c_params[3],
                true_dest: b_call,
                false_dest: b_late,
            },
        );
        link(&mut m, b_entry, b_call);
        link(&mut m, b_entry, b_late);

        // `b_late` creates `FactX` on a longer path so `UncVId(call_iid, FactX)` arrives
        // BEFORE normal `VId(call_iid, FactX)`!
        let g = alloc_object(&mut m, b_late);
        let m1 = emit(&mut m, b_late, Op::Mov { src: g });
        let _ = emit(&mut m, b_late, Op::Mov { src: m1 });
        emit_void(&mut m, b_late, Op::Branch { dest: b_call });
        link(&mut m, b_late, b_call);

        let tref = const_value(&mut m, Const::method_ref(thrower));
        let cv = emit(
            &mut m,
            b_call,
            Op::Call {
                callee: tref,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let av = load_number(&mut m, b_call, 2.0);
        emit_void(&mut m, b_call, Op::Return { value: None });
        (inst_of(&m, cv), inst_of(&m, av), inst_of(&m, g))
    };

    // `driver` calls `caller` with `SeedUnc` and `SeedNorm` so `caller` has two distinct
    // `d1` entry anchors (`SeedUnc` and `SeedNorm`).
    let (driver, _) = add_static_fn(&mut m, "driver", 0);
    let driver_seed_iid = {
        let b = entry_of(&m, driver);
        let sv = alloc_object(&mut m, b);
        let arg = load_number(&mut m, b, 1.0);
        let cref = const_value(&mut m, Const::method_ref(caller));
        let _ = emit(
            &mut m,
            b,
            Op::Call {
                callee: cref,
                this: None,
                args: vec![arg],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
        inst_of(&m, sv)
    };

    let cg = CallGraph::build(&m);

    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    enum OverlapFact {
        Zero,
        SeedUnc,
        SeedNorm,
        FactX,
    }

    struct OverlapProblem {
        driver: FuncId,
        driver_seed_iid: InstId,
        caller: FuncId,
        call_iid: InstId,
        gen_x_late_iid: InstId,
        factx_ctr_calls: Cell<usize>,
    }

    impl IfdsProblem for OverlapProblem {
        type Fact = OverlapFact;
        fn zero(&self) -> OverlapFact {
            OverlapFact::Zero
        }
        fn initial_seeds(&self) -> Vec<(FuncId, OverlapFact)> {
            vec![(self.driver, OverlapFact::Zero)]
        }
        fn normal_flow_out(
            &self,
            _module: &Module,
            curr: InstId,
            _succ: InstId,
            _source_id: FactId,
            source: &OverlapFact,
            out: &mut FlowSink<OverlapFact>,
        ) {
            match *source {
                OverlapFact::Zero => {
                    out.pass_through();
                    if curr == self.driver_seed_iid {
                        out.emit(OverlapFact::SeedUnc);
                        out.emit(OverlapFact::SeedNorm);
                    }
                }
                OverlapFact::SeedNorm if curr == self.gen_x_late_iid => {
                    out.emit(OverlapFact::FactX);
                }
                _ => out.pass_through(),
            }
        }
        fn call_flow_out(
            &self,
            _module: &Module,
            _call: InstId,
            callee: FuncId,
            _source_id: FactId,
            source: &OverlapFact,
            out: &mut FlowSink<OverlapFact>,
        ) {
            if (callee == self.caller
                && matches!(source, OverlapFact::SeedUnc | OverlapFact::SeedNorm))
                || (callee != self.caller && *source == OverlapFact::SeedUnc)
            {
                out.pass_through();
            }
        }
        fn call_uncaught_exit_flow_out(
            &self,
            _module: &Module,
            _call_site: InstId,
            callee: FuncId,
            _callee_exit: InstId,
            _source_id: FactId,
            source: &OverlapFact,
            out: &mut FlowSink<OverlapFact>,
        ) {
            if callee != self.caller && *source == OverlapFact::SeedUnc {
                out.emit(OverlapFact::FactX);
            }
        }
        fn call_to_return_flow_out(
            &self,
            _module: &Module,
            call: InstId,
            _return_site: InstId,
            _source_id: FactId,
            source: &OverlapFact,
            out: &mut FlowSink<OverlapFact>,
        ) {
            if call == self.call_iid && *source == OverlapFact::FactX {
                self.factx_ctr_calls.set(self.factx_ctr_calls.get() + 1);
            }
            out.pass_through();
        }
    }

    let prob = OverlapProblem {
        driver,
        driver_seed_iid,
        caller,
        call_iid,
        gen_x_late_iid,
        factx_ctr_calls: Cell::new(0),
    };
    let res = IfdsSolver::new(&m, &prob, &cg, IfdsConfig::default()).solve();

    // Normal arrival `(SeedNorm, call_iid, FactX)` MUST still trigger CTR across `call_iid`
    // to `after_iid`, while uncaught exit `(SeedUnc, call_iid, FactX)` MUST NOT leak to `after_iid`!
    assert_eq!(prob.factx_ctr_calls.get(), 1);
    let fx_id = res.id_of_fact(&OverlapFact::FactX).unwrap();
    let seed_unc_id = res.id_of_fact(&OverlapFact::SeedUnc).unwrap();
    let seed_norm_id = res.id_of_fact(&OverlapFact::SeedNorm).unwrap();

    assert!(res.has_anchor_at(call_iid, fx_id, seed_unc_id));
    assert!(res.has_anchor_at(call_iid, fx_id, seed_norm_id));
    assert!(res.has_anchor_at(after_iid, fx_id, seed_norm_id));
    assert!(!res.has_anchor_at(after_iid, fx_id, seed_unc_id));

    // Merged `raw_path_edges` has zero duplicate triples.
    let raw = res.raw_path_edges();
    let unique: BTreeSet<(u32, u32, u32)> = raw.iter().map(|&(a, i, b)| (a, i.raw(), b)).collect();
    assert_eq!(unique.len(), raw.len());
}

#[test]
fn sparse_jump_cache_memoizes_sparse_fact_class_at_most_once_per_func_and_fact() {
    let mut m = mk_module();
    let (f, _) = add_static_fn(&mut m, "memo_fn", 0);
    let (gen_iid, ret_iid) = {
        let b = entry_of(&m, f);
        let gv = alloc_object(&mut m, b);
        for i in 0..40 {
            let _ = load_number(&mut m, b, f64::from(i));
        }
        let r = emit_void(&mut m, b, Op::Return { value: Some(gv) });
        (inst_of(&m, gv), r)
    };

    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    enum ClsFact {
        Zero,
        Classed(u32),
        Unclassed(ValueId),
    }

    struct MemoCheckProblem {
        f: FuncId,
        gen_iid: InstId,
        gen_val: ValueId,
        class_queries: Cell<usize>,
    }

    impl IfdsProblem for MemoCheckProblem {
        type Fact = ClsFact;
        fn zero(&self) -> ClsFact {
            ClsFact::Zero
        }
        fn initial_seeds(&self) -> Vec<(FuncId, ClsFact)> {
            let mut s = vec![(self.f, ClsFact::Zero)];
            for k in 0..6 {
                s.push((self.f, ClsFact::Classed(k)));
            }
            s
        }
        fn sparse_enabled(&self) -> bool {
            true
        }
        fn sparse_fact_class(
            &self,
            _module: &Module,
            _func: FuncId,
            _fact_id: FactId,
            fact: &ClsFact,
        ) -> Option<u64> {
            self.class_queries.set(self.class_queries.get() + 1);
            match *fact {
                ClsFact::Classed(_) => Some(42),
                _ => None,
            }
        }
        fn is_sparse_relevant(
            &self,
            module: &Module,
            _func: FuncId,
            inst: InstId,
            _fact_id: FactId,
            fact: &ClsFact,
        ) -> bool {
            match *fact {
                ClsFact::Zero => true,
                ClsFact::Classed(_) => false,
                ClsFact::Unclassed(v) => matches!(
                    module.inst(inst).map(|i| &i.op),
                    Some(Op::Return { value: Some(rv) }) if *rv == v
                ),
            }
        }
        fn normal_flow_out(
            &self,
            _module: &Module,
            curr: InstId,
            _succ: InstId,
            _source_id: FactId,
            source: &ClsFact,
            out: &mut FlowSink<ClsFact>,
        ) {
            out.pass_through();
            if *source == ClsFact::Zero && curr == self.gen_iid {
                out.emit(ClsFact::Unclassed(self.gen_val));
                for k in 0..6 {
                    out.emit(ClsFact::Classed(k));
                }
            }
        }
    }

    let gen_val = m.inst(gen_iid).unwrap().result.unwrap();
    let cg = CallGraph::build(&m);
    let prob = MemoCheckProblem {
        f,
        gen_iid,
        gen_val,
        class_queries: Cell::new(0),
    };
    let res = IfdsSolver::new(&m, &prob, &cg, IfdsConfig::default()).solve();

    assert!(res.is_reached(ret_iid, &ClsFact::Unclassed(gen_val)));
    for k in 0..6 {
        assert!(res.is_reached(ret_iid, &ClsFact::Classed(k)));
    }
    // Total non-zero facts in `f` = 6 `Classed` + 1 `Unclassed` = 7.
    // Even though each `Classed(k)` hits both `resolve_after_irrelevant` (from seed at `sp`)
    // AND `resolve_at` (emitted from `gen_iid`), `sparse_fact_class` is called AT MOST ONCE
    // per `(f, fact_id)` -> exactly `7` calls!
    assert_eq!(prob.class_queries.get(), 7);
}

#[test]
fn factored_exit_summaries_and_batched_call_join_match_reference_rhs_on_64x64_graph() {
    let mut m = mk_module();

    // `leaf_thrower`: throws unprotected so callers observe uncaught `Op::Call` unwinding.
    let (leaf_thrower, _) = add_static_fn(&mut m, "leaf_thrower", 0);
    {
        let b = entry_of(&m, leaf_thrower);
        let v = load_number(&mut m, b, 7.0);
        emit_void(&mut m, b, Op::Throw { value: v });
        emit_void(&mut m, b, Op::Unreachable);
    }

    // `worker_ret_multi(cond)`: generates `DeadLocal` + `Out(0..64)` (from `State(0..64)`)
    // + `Out(0..8)` (from `Zero`, for Phase-2 unbalanced return), then splits to 2 `Op::Return`s.
    let (worker_ret, wr_params) = add_static_fn(&mut m, "worker_ret_multi", 1);
    let wr_gen_iid = {
        let b0 = entry_of(&m, worker_ret);
        let b1 = add_block(&mut m, worker_ret);
        let b2 = add_block(&mut m, worker_ret);
        let gv = alloc_object(&mut m, b0);
        emit_void(
            &mut m,
            b0,
            Op::CondBranch {
                cond: wr_params[3],
                true_dest: b1,
                false_dest: b2,
            },
        );
        link(&mut m, b0, b1);
        link(&mut m, b0, b2);
        emit_void(&mut m, b1, Op::Return { value: Some(gv) });
        emit_void(&mut m, b2, Op::Return { value: Some(gv) });
        inst_of(&m, gv)
    };

    // `worker_exc(cond)`: either throws directly (`Op::Throw`) or runs 2 unprotected calls
    // to `leaf_thrower` (`coalesce_uncaught_call_exits`).
    let (worker_exc, we_params) = add_static_fn(&mut m, "worker_exc", 1);
    {
        let b0 = entry_of(&m, worker_exc);
        let b_thr = add_block(&mut m, worker_exc);
        let b_calls = add_block(&mut m, worker_exc);
        emit_void(
            &mut m,
            b0,
            Op::CondBranch {
                cond: we_params[3],
                true_dest: b_thr,
                false_dest: b_calls,
            },
        );
        link(&mut m, b0, b_thr);
        link(&mut m, b0, b_calls);

        let tv = load_number(&mut m, b_thr, 1.0);
        emit_void(&mut m, b_thr, Op::Throw { value: tv });
        emit_void(&mut m, b_thr, Op::Unreachable);

        let lref1 = const_value(&mut m, Const::method_ref(leaf_thrower));
        let _ = emit(
            &mut m,
            b_calls,
            Op::Call {
                callee: lref1,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let lref2 = const_value(&mut m, Const::method_ref(leaf_thrower));
        let _ = emit(
            &mut m,
            b_calls,
            Op::Call {
                callee: lref2,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_calls, Op::Return { value: None });
    }

    // `hub(cond)`: called from TWO branches (`branch_a`, `branch_b`) with all `K = 64`
    // `State(0..64)` facts + `ParamTag`, calls `worker_ret` twice (testing saturation
    // short-circuit on the second call + sequential `CallSiteId` chaining!) and calls
    // `worker_exc` once unprotected (unwinding back to `branch_a`'s `try/catch` and
    // `branch_b` -> `driver`'s `try/catch`).
    let (hub, hub_params) = add_static_fn(&mut m, "hub", 1);
    {
        let b = entry_of(&m, hub);
        let wr1 = const_value(&mut m, Const::method_ref(worker_ret));
        let _ = emit(
            &mut m,
            b,
            Op::Call {
                callee: wr1,
                this: None,
                args: vec![hub_params[3]],
                kind: CallKind::Direct,
            },
        );
        let wr2 = const_value(&mut m, Const::method_ref(worker_ret));
        let _ = emit(
            &mut m,
            b,
            Op::Call {
                callee: wr2,
                this: None,
                args: vec![hub_params[3]],
                kind: CallKind::Direct,
            },
        );
        let we = const_value(&mut m, Const::method_ref(worker_exc));
        let _ = emit(
            &mut m,
            b,
            Op::Call {
                callee: we,
                this: None,
                args: vec![hub_params[3]],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    // `branch_a`: wraps `hub()` in `try / catch`.
    let (branch_a, _) = add_static_fn(&mut m, "branch_a", 0);
    {
        let b_try = entry_of(&m, branch_a);
        let b_catch = add_block(&mut m, branch_a);
        let b_done = add_block(&mut m, branch_a);
        let exc = add_exception_param(&mut m, b_catch);
        add_try(&mut m, branch_a, vec![b_try], b_catch, exc);
        let c = load_number(&mut m, b_try, 1.0);
        let href = const_value(&mut m, Const::method_ref(hub));
        let _ = emit(
            &mut m,
            b_try,
            Op::Call {
                callee: href,
                this: None,
                args: vec![c],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_try, Op::Branch { dest: b_done });
        emit_void(&mut m, b_catch, Op::Branch { dest: b_done });
        link(&mut m, b_try, b_done);
        link(&mut m, b_catch, b_done);
        emit_void(&mut m, b_done, Op::Return { value: None });
    }

    // `branch_b`: calls `hub()` unprotected (unwinding to `driver`'s catch block).
    let (branch_b, _) = add_static_fn(&mut m, "branch_b", 0);
    {
        let b = entry_of(&m, branch_b);
        let c = load_number(&mut m, b, 2.0);
        let href = const_value(&mut m, Const::method_ref(hub));
        let _ = emit(
            &mut m,
            b,
            Op::Call {
                callee: href,
                this: None,
                args: vec![c],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    // `driver`: generates `State(0..64)` (`K = 64`), calls `branch_a()` and `branch_b()`
    // inside `try / catch`.
    let (driver, _) = add_static_fn(&mut m, "driver", 0);
    let driver_gen_iid = {
        let b_try = entry_of(&m, driver);
        let b_catch = add_block(&mut m, driver);
        let b_done = add_block(&mut m, driver);
        let exc = add_exception_param(&mut m, b_catch);
        add_try(&mut m, driver, vec![b_try], b_catch, exc);
        let gv = alloc_object(&mut m, b_try);
        let ra = const_value(&mut m, Const::method_ref(branch_a));
        let _ = emit(
            &mut m,
            b_try,
            Op::Call {
                callee: ra,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let rb = const_value(&mut m, Const::method_ref(branch_b));
        let _ = emit(
            &mut m,
            b_try,
            Op::Call {
                callee: rb,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_try, Op::Branch { dest: b_done });
        emit_void(&mut m, b_catch, Op::Branch { dest: b_done });
        link(&mut m, b_try, b_done);
        link(&mut m, b_catch, b_done);
        emit_void(&mut m, b_done, Op::Return { value: None });
        inst_of(&m, gv)
    };

    // `unbal_caller`: unseeded caller of `worker_ret` receiving Phase-2 unbalanced `Out(0..8)`.
    let (unbal_caller, _) = add_static_fn(&mut m, "unbal_caller", 0);
    let unbal_ret_iid = {
        let b = entry_of(&m, unbal_caller);
        let c = load_number(&mut m, b, 0.0);
        let wr = const_value(&mut m, Const::method_ref(worker_ret));
        let _ = emit(
            &mut m,
            b,
            Op::Call {
                callee: wr,
                this: None,
                args: vec![c],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None })
    };

    let cg = CallGraph::build(&m);

    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
    enum DiffFact {
        Zero,
        State(u32),
        Out(u32),
        UncOut(u32),
        CallerParam,
        CalleeParam,
        DeadLocal,
    }

    let mut catch_blocks = BTreeSet::new();
    for fd in &m.functions {
        for tr in &fd.try_regions {
            for c in &tr.catches {
                catch_blocks.insert(c.handler);
            }
        }
    }

    struct Wave18DiffProblem {
        driver: FuncId,
        driver_gen_iid: InstId,
        worker_ret: FuncId,
        wr_gen_iid: InstId,
        leaf_thrower: FuncId,
        catch_blocks: BTreeSet<BlockId>,
        enable_hooks: bool,
        out_return_evals: Cell<usize>,
    }

    impl IfdsProblem for Wave18DiffProblem {
        type Fact = DiffFact;

        fn zero(&self) -> DiffFact {
            DiffFact::Zero
        }

        fn initial_seeds(&self) -> Vec<(FuncId, DiffFact)> {
            vec![
                (self.driver, DiffFact::Zero),
                (self.worker_ret, DiffFact::Zero),
            ]
        }

        fn has_uncaught_exit_observers(&self, func: FuncId) -> bool {
            func != self.driver
        }

        fn coalesce_uncaught_call_exits(&self) -> bool {
            self.enable_hooks
        }

        fn uncaught_exit_requires_handler_or_observer(&self) -> bool {
            self.enable_hooks
        }

        fn can_exit_fact_affect_any_caller(
            &self,
            _module: &Module,
            _callee: FuncId,
            _exit: InstId,
            _fact_id: FactId,
            fact: &DiffFact,
        ) -> bool {
            !self.enable_hooks || *fact != DiffFact::DeadLocal
        }

        fn is_exit_invariant_return(
            &self,
            _module: &Module,
            callee: FuncId,
            _exit: InstId,
            _fact_id: FactId,
            fact: &DiffFact,
        ) -> bool {
            self.enable_hooks
                && callee == self.worker_ret
                && matches!(fact, DiffFact::Out(_) | DiffFact::State(_))
        }

        fn classify_identity_ctr_subsumption(
            &self,
            _module: &Module,
            _call_site: InstId,
            _callee: FuncId,
            _fact_id: FactId,
            fact: &DiffFact,
        ) -> (bool, bool) {
            if !self.enable_hooks {
                return (false, false);
            }
            match *fact {
                DiffFact::Zero | DiffFact::State(0..16) => (true, true),
                DiffFact::State(32..48) => (true, false),
                _ => (false, false),
            }
        }

        fn is_identity_return_subsumed_by_ctr(
            &self,
            module: &Module,
            _call_site: InstId,
            _callee: FuncId,
            exit: InstId,
            _fact_id: FactId,
            fact: &DiffFact,
        ) -> bool {
            if !self.enable_hooks {
                return false;
            }
            match *fact {
                DiffFact::Zero | DiffFact::State(0..16) => true,
                DiffFact::State(32..48) => {
                    matches!(module.inst(exit).map(|i| &i.op), Some(Op::Return { .. }))
                }
                _ => false,
            }
        }

        fn is_identity_uncaught_subsumed_by_ctr(
            &self,
            module: &Module,
            _call_site: InstId,
            _callee: FuncId,
            exit: InstId,
            _fact_id: FactId,
            fact: &DiffFact,
        ) -> bool {
            self.enable_hooks
                && matches!(fact, DiffFact::State(32..48))
                && matches!(
                    module.inst(exit).map(|i| &i.op),
                    Some(Op::Throw { .. } | Op::Call { .. })
                )
        }

        fn normal_flow_out(
            &self,
            _module: &Module,
            curr: InstId,
            _succ: InstId,
            _source_id: FactId,
            source: &DiffFact,
            out: &mut FlowSink<DiffFact>,
        ) {
            out.pass_through();
            match *source {
                DiffFact::Zero if curr == self.driver_gen_iid => {
                    for k in 0..64 {
                        out.emit(DiffFact::State(k));
                    }
                    out.emit(DiffFact::CallerParam);
                }
                DiffFact::Zero if curr == self.wr_gen_iid => {
                    out.emit(DiffFact::DeadLocal);
                    for j in 0..8 {
                        out.emit(DiffFact::Out(j));
                    }
                }
                DiffFact::State(_) if curr == self.wr_gen_iid => {
                    for j in 0..64 {
                        out.emit(DiffFact::Out(j));
                    }
                }
                _ => {}
            }
        }

        fn call_flow_out(
            &self,
            _module: &Module,
            _call: InstId,
            callee: FuncId,
            _source_id: FactId,
            source: &DiffFact,
            out: &mut FlowSink<DiffFact>,
        ) {
            match *source {
                DiffFact::Zero => out.pass_through(),
                DiffFact::State(_) => out.pass_through(),
                DiffFact::CallerParam if callee == self.worker_ret => {
                    out.emit(DiffFact::CalleeParam);
                }
                DiffFact::CallerParam => out.pass_through(),
                _ => {}
            }
        }

        fn return_flow_out(
            &self,
            module: &Module,
            _call_site: Option<InstId>,
            callee: FuncId,
            exit: InstId,
            return_site: Option<InstId>,
            _source_id: FactId,
            source: &DiffFact,
            out: &mut FlowSink<DiffFact>,
        ) {
            let is_ret = matches!(module.inst(exit).map(|i| &i.op), Some(Op::Return { .. }));
            let is_catch_rs = return_site
                .and_then(|rs| module.inst(rs).map(|i| i.block))
                .is_some_and(|b| self.catch_blocks.contains(&b));
            match *source {
                DiffFact::Zero | DiffFact::DeadLocal => {}
                DiffFact::State(0..64) if (is_ret && !is_catch_rs) || (!is_ret && is_catch_rs) => {
                    out.pass_through();
                }
                DiffFact::Out(_) => {
                    if callee == self.worker_ret {
                        self.out_return_evals.set(self.out_return_evals.get() + 1);
                    }
                    if is_ret && !is_catch_rs {
                        out.pass_through();
                    }
                }
                DiffFact::UncOut(_) if !is_ret && is_catch_rs => {
                    out.pass_through();
                }
                DiffFact::CalleeParam if is_ret && !is_catch_rs => {
                    out.emit(DiffFact::Out(0));
                }
                _ => {}
            }
        }

        fn call_uncaught_exit_flow_out(
            &self,
            module: &Module,
            _call_site: InstId,
            callee: FuncId,
            callee_exit: InstId,
            _source_id: FactId,
            source: &DiffFact,
            out: &mut FlowSink<DiffFact>,
        ) {
            let is_exc = matches!(
                module.inst(callee_exit).map(|i| &i.op),
                Some(Op::Throw { .. } | Op::Call { .. })
            );
            if !is_exc {
                return;
            }
            if callee == self.leaf_thrower && matches!(source, DiffFact::State(16..32)) {
                if let DiffFact::State(k) = *source {
                    out.emit(DiffFact::UncOut(k - 16));
                }
                return;
            }
            if matches!(source, DiffFact::State(16..64) | DiffFact::UncOut(_)) {
                out.pass_through();
            }
        }

        fn call_to_return_flow_out(
            &self,
            _module: &Module,
            _call: InstId,
            _return_site: InstId,
            _source_id: FactId,
            source: &DiffFact,
            out: &mut FlowSink<DiffFact>,
        ) {
            if !matches!(source, DiffFact::DeadLocal) {
                out.pass_through();
            }
        }
    }

    // Independent flat `(d1, inst, d2)` RHS95 + Phase-2 reference tabulator for ground-truth check!
    let ref_edges = reference_two_phase_rhs(
        &m,
        &Wave18DiffProblem {
            driver,
            driver_gen_iid,
            worker_ret,
            wr_gen_iid,
            leaf_thrower,
            catch_blocks: catch_blocks.clone(),
            enable_hooks: false,
            out_return_evals: Cell::new(0),
        },
        &cg,
    );

    let cfg = IfdsConfig {
        follow_returns_past_seeds: true,
        step_budget: None,
    };

    // 1. Run `IfdsSolver` with hooks DISABLED (`enable_hooks = false`): must match `ref_edges` 100%!
    let prob_no_hooks = Wave18DiffProblem {
        driver,
        driver_gen_iid,
        worker_ret,
        wr_gen_iid,
        leaf_thrower,
        catch_blocks: catch_blocks.clone(),
        enable_hooks: false,
        out_return_evals: Cell::new(0),
    };
    let res_no_hooks = IfdsSolver::new(&m, &prob_no_hooks, &cg, cfg).solve();
    let no_hooks_edges: BTreeSet<(DiffFact, u32, DiffFact)> = res_no_hooks
        .path_edges()
        .iter()
        .map(|pe| (pe.source_fact, pe.target_node.raw(), pe.target_fact))
        .collect();
    assert_eq!(
        no_hooks_edges, ref_edges,
        "factored ExitVId + CallSiteId solver without hooks must match classic RHS"
    );

    // 2. Run `IfdsSolver` with ALL Wave 18 hooks ENABLED (`ExitVId` coalescing, CTR
    //    subsumption, uncaught-only identity, dead-exit gating, `CallSiteId` saturation):
    //    must ALSO match `ref_edges` 100%!
    let prob_hooks = Wave18DiffProblem {
        driver,
        driver_gen_iid,
        worker_ret,
        wr_gen_iid,
        leaf_thrower,
        catch_blocks: catch_blocks.clone(),
        enable_hooks: true,
        out_return_evals: Cell::new(0),
    };
    let res_hooks = IfdsSolver::new(&m, &prob_hooks, &cg, cfg).solve();
    let hooks_edges: BTreeSet<(DiffFact, u32, DiffFact)> = res_hooks
        .path_edges()
        .iter()
        .map(|pe| (pe.source_fact, pe.target_node.raw(), pe.target_fact))
        .collect();
    assert_eq!(
        hooks_edges, ref_edges,
        "factored ExitVId + CallSiteId solver with hooks must produce 100% identical (d1, inst, d2) path edges to classic RHS"
    );

    // Verify `Out(0..64)` `return_flow_out` on `worker_ret` (`3` call sites total:
    // `2` in `hub` + `1` in `unbal_caller`, `2` `Op::Return` sites coalesced to `1`):
    // `2` `hub` call sites × `64` `Out` facts + `1` `unbal_caller` × `8` `Out` facts = `136`
    // (NEVER `64 anchors × 64 Out × 2 returns × 2 calls = 16,384`!).
    assert_eq!(prob_hooks.out_return_evals.get(), 136);
    assert!(res_hooks.is_reached(unbal_ret_iid, &DiffFact::Out(7)));
    assert!(!res_hooks.is_reached(unbal_ret_iid, &DiffFact::Out(8)));

    // 3. Verify `N20` determinism + `step_budget` behavior!
    let prob_repeat = Wave18DiffProblem {
        driver,
        driver_gen_iid,
        worker_ret,
        wr_gen_iid,
        leaf_thrower,
        catch_blocks: catch_blocks.clone(),
        enable_hooks: true,
        out_return_evals: Cell::new(0),
    };
    let res_repeat = IfdsSolver::new(&m, &prob_repeat, &cg, cfg).solve();
    assert_eq!(res_hooks.raw_path_edges(), res_repeat.raw_path_edges());

    let total_steps = res_hooks.steps_taken();
    let mid = total_steps / 2;
    let cap1 = IfdsSolver::new(
        &m,
        &Wave18DiffProblem {
            driver,
            driver_gen_iid,
            worker_ret,
            wr_gen_iid,
            leaf_thrower,
            catch_blocks: catch_blocks.clone(),
            enable_hooks: true,
            out_return_evals: Cell::new(0),
        },
        &cg,
        IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: Some(mid),
        },
    )
    .solve();
    let cap2 = IfdsSolver::new(
        &m,
        &Wave18DiffProblem {
            driver,
            driver_gen_iid,
            worker_ret,
            wr_gen_iid,
            leaf_thrower,
            catch_blocks,
            enable_hooks: true,
            out_return_evals: Cell::new(0),
        },
        &cg,
        IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: Some(mid),
        },
    )
    .solve();
    assert!(cap1.is_capped());
    assert_eq!(cap1.steps_taken(), mid);
    assert_eq!(cap1.raw_path_edges(), cap2.raw_path_edges());
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Wave20Fact {
    Zero,
    /// Non-anchor local noise facts (`0..160`) interned BEFORE and BETWEEN anchors
    /// so `FactId`s are sparsely scattered (`FactId != AnchorId`), exercising the
    /// dense `AnchorId` bijection and `NO_ANCHOR` query rejection.
    LocalNoise(u16),
    /// Procedure-entry anchors (`0..2100`, `33` `64`-bit words -> `HybridRepr::Dense`).
    Anchor(u16),
    /// Callee-generated exit fact that is NEVER a `d3` anchor (`opt_d_exit_aid == None`).
    FreshOut(u16),
    /// Uncaught exception fact emitted at call sites.
    Unc(u16),
}

struct Wave20AnchorDomainProblem {
    driver: FuncId,
    hub: FuncId,
    driver_gen_iid: InstId,
    zero_callee_call: InstId,
    one_callee: FuncId,
    multi_a: FuncId,
    multi_b: FuncId,
}

impl IfdsProblem for Wave20AnchorDomainProblem {
    type Fact = Wave20Fact;

    fn zero(&self) -> Wave20Fact {
        Wave20Fact::Zero
    }

    fn initial_seeds(&self) -> Vec<(FuncId, Wave20Fact)> {
        vec![
            (self.driver, Wave20Fact::Zero),
            (self.hub, Wave20Fact::Zero),
        ]
    }

    fn has_uncaught_exit_observers(&self, _caller: FuncId) -> bool {
        true
    }

    fn classify_identity_ctr_subsumption(
        &self,
        _module: &Module,
        _call_site: InstId,
        callee: FuncId,
        _d3_id: FactId,
        d3: &Wave20Fact,
    ) -> (bool, bool) {
        match *d3 {
            Wave20Fact::Anchor(k) if callee == self.one_callee && k.is_multiple_of(4) => {
                (true, true)
            }
            Wave20Fact::Anchor(k) if callee == self.multi_a && k % 4 == 1 => (true, false),
            _ => (false, false),
        }
    }

    fn is_identity_uncaught_subsumed_by_ctr(
        &self,
        _module: &Module,
        _call_site: InstId,
        callee: FuncId,
        _callee_exit: InstId,
        _d_id: FactId,
        d: &Wave20Fact,
    ) -> bool {
        matches!(*d, Wave20Fact::Anchor(k) if callee == self.multi_a && k % 4 == 2)
    }

    fn normal_flow_out(
        &self,
        _module: &Module,
        node: InstId,
        _succ: InstId,
        _source_id: FactId,
        source: &Wave20Fact,
        out: &mut FlowSink<Wave20Fact>,
    ) {
        out.pass_through();
        if node == self.driver_gen_iid && *source == Wave20Fact::Zero {
            // Interleave `LocalNoise` (`FactId`s that NEVER become anchors) with `2,100`
            // `Anchor`s (`> 32` `64`-bit words -> auto-upgrades `HybridBitSet` to `Dense`!).
            for k in 0..160u16 {
                out.emit(Wave20Fact::LocalNoise(k));
                out.emit(Wave20Fact::Anchor(k));
            }
            for k in 160..2100u16 {
                out.emit(Wave20Fact::Anchor(k));
            }
        }
    }

    fn call_flow_out(
        &self,
        _module: &Module,
        call_site: InstId,
        callee: FuncId,
        _source_id: FactId,
        source: &Wave20Fact,
        out: &mut FlowSink<Wave20Fact>,
    ) {
        if call_site == self.zero_callee_call {
            return;
        }
        match *source {
            Wave20Fact::Zero => out.pass_through(),
            Wave20Fact::Anchor(k) => {
                // Identity `d3 = Anchor(k)` + non-identity `Anchor((k + 1) % 2100)` on `multi_b`.
                out.pass_through();
                if callee == self.multi_b && k < 20 {
                    out.emit(Wave20Fact::Anchor((k + 1) % 2100));
                }
            }
            Wave20Fact::LocalNoise(_) | Wave20Fact::FreshOut(_) | Wave20Fact::Unc(_) => {
                // `LocalNoise` NEVER crosses into a callee, so its `fact_to_anchor` stays `NO_ANCHOR`!
            }
        }
    }

    fn return_flow_out(
        &self,
        _module: &Module,
        _call_site: Option<InstId>,
        callee: FuncId,
        callee_exit: InstId,
        _return_site: Option<InstId>,
        _source_id: FactId,
        source: &Wave20Fact,
        out: &mut FlowSink<Wave20Fact>,
    ) {
        let is_ret = matches!(
            _module.inst(callee_exit).map(|i| &i.op),
            Some(Op::Return { .. })
        );
        match *source {
            Wave20Fact::Zero => {
                if is_ret && callee == self.one_callee {
                    out.emit(Wave20Fact::FreshOut(0));
                }
            }
            Wave20Fact::Anchor(k) => {
                if is_ret {
                    out.pass_through();
                    if callee == self.multi_b && k < 12 {
                        out.emit(Wave20Fact::FreshOut(k + 1));
                    }
                }
            }
            Wave20Fact::FreshOut(_) => {
                if is_ret {
                    out.pass_through();
                }
            }
            Wave20Fact::LocalNoise(_) | Wave20Fact::Unc(_) => {}
        }
    }

    fn call_uncaught_exit_flow_out(
        &self,
        module: &Module,
        _call_site: InstId,
        _callee: FuncId,
        callee_exit: InstId,
        _source_id: FactId,
        source: &Wave20Fact,
        out: &mut FlowSink<Wave20Fact>,
    ) {
        let is_throw = matches!(
            module.inst(callee_exit).map(|i| &i.op),
            Some(Op::Throw { .. })
        );
        if is_throw && let Wave20Fact::Anchor(k) = *source {
            out.emit(Wave20Fact::Unc(k));
        }
    }

    fn call_to_return_flow_out(
        &self,
        _module: &Module,
        _call_site: InstId,
        _return_site: InstId,
        _source_id: FactId,
        source: &Wave20Fact,
        out: &mut FlowSink<Wave20Fact>,
    ) {
        out.pass_through();
        let _ = source;
    }
}

#[test]
fn wave20_dense_anchor_bijection_identity_bitsets_and_inline_call_vid_regs() {
    use std::collections::BTreeMap;

    #[derive(Default)]
    struct TestCg {
        callees: BTreeMap<InstId, Vec<FuncId>>,
        callers: BTreeMap<FuncId, Vec<InstId>>,
    }
    impl TestCg {
        fn add(&mut self, cs: InstId, callee: FuncId) {
            self.callees.entry(cs).or_default().push(callee);
            self.callers.entry(callee).or_default().push(cs);
        }
    }
    impl CallGraphOracle for TestCg {
        fn callees_of_call_at(&self, call: InstId) -> &[FuncId] {
            self.callees.get(&call).map_or(&[], Vec::as_slice)
        }
        fn callers_of(&self, func: FuncId) -> &[InstId] {
            self.callers.get(&func).map_or(&[], Vec::as_slice)
        }
    }

    let mk_call = |m: &mut Module, b: BlockId, callee_v: ValueId| -> (InstId, ValueId) {
        let v = emit(
            m,
            b,
            Op::Call {
                callee: callee_v,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        (inst_of(m, v), v)
    };

    // Topology exercising all 3 `CallVidRegs` variants + `HybridRepr::Dense` (`2,101`
    // anchors = `33` `64`-bit words) + `NO_ANCHOR` rejection + identity bitsets:
    //   `driver` -> `hub` (1-callee), and `unbal_caller` -> `hub` (Phase-2 unbalanced)
    //   Inside `hub`:
    //     - `cs_zero` (`0` callees -> `CallVidRegs::Empty`)
    //     - `cs_one` (`1` callee: `one_callee` -> `CallVidRegs::One`)
    //     - `cs_many` (`2` callees: `[multi_a, multi_b]` -> `CallVidRegs::Many`)
    let mut m = mk_module();
    let (driver, _) = add_static_fn(&mut m, "w20_driver", 0);
    let (hub, _) = add_static_fn(&mut m, "w20_hub", 0);
    let (one_callee, _) = add_static_fn(&mut m, "w20_one_callee", 0);
    let (multi_a, _) = add_static_fn(&mut m, "w20_multi_a", 0);
    let (multi_b, _) = add_static_fn(&mut m, "w20_multi_b", 0);
    let (unbal_caller, _) = add_static_fn(&mut m, "w20_unbal_caller", 0);

    let driver_b = entry_of(&m, driver);
    let driver_gen_v = load_number(&mut m, driver_b, 1.0);
    let driver_gen_iid = m.block(driver_b).unwrap().insts[0];
    let (drv_call_hub, drv_call_v) = mk_call(&mut m, driver_b, driver_gen_v);
    let _ = emit_void(
        &mut m,
        driver_b,
        Op::Return {
            value: Some(drv_call_v),
        },
    );

    let hub_b = entry_of(&m, hub);
    let hub_c = load_number(&mut m, hub_b, 2.0);
    let (cs_zero, _) = mk_call(&mut m, hub_b, hub_c);
    let (cs_one, _) = mk_call(&mut m, hub_b, hub_c);
    let (cs_many, cs_many_v) = mk_call(&mut m, hub_b, hub_c);
    let hub_ret_iid = emit_void(
        &mut m,
        hub_b,
        Op::Return {
            value: Some(cs_many_v),
        },
    );

    // `one_callee`: pure `Return`
    {
        let b = entry_of(&m, one_callee);
        let v = load_number(&mut m, b, 3.0);
        emit_void(&mut m, b, Op::Return { value: Some(v) });
    }
    // `multi_a`: `Throw` exit (exercises `is_identity_uncaught_subsumed_by_ctr`)
    {
        let b = entry_of(&m, multi_a);
        let tv = load_number(&mut m, b, 9.0);
        emit_void(&mut m, b, Op::Throw { value: tv });
    }
    // `multi_b`: non-identity `d3` + `FreshOut` return
    {
        let b = entry_of(&m, multi_b);
        let v = load_number(&mut m, b, 4.0);
        emit_void(&mut m, b, Op::Return { value: Some(v) });
    }
    // `unbal_caller`: calls `hub` without initial seed (reached in Phase 2)
    let unbal_b = entry_of(&m, unbal_caller);
    let unbal_c = load_number(&mut m, unbal_b, 5.0);
    let (unbal_call_hub, unbal_v) = mk_call(&mut m, unbal_b, unbal_c);
    let unbal_ret_iid = emit_void(
        &mut m,
        unbal_b,
        Op::Return {
            value: Some(unbal_v),
        },
    );

    let mut cg = TestCg::default();
    cg.add(drv_call_hub, hub);
    // `cs_zero` intentionally has 0 callees (`CallVidRegs::Empty`)!
    cg.add(cs_one, one_callee);
    cg.add(cs_many, multi_a);
    cg.add(cs_many, multi_b);
    cg.add(unbal_call_hub, hub);

    let prob = Wave20AnchorDomainProblem {
        driver,
        hub,
        driver_gen_iid,
        zero_callee_call: cs_zero,
        one_callee,
        multi_a,
        multi_b,
    };
    let cfg = IfdsConfig {
        follow_returns_past_seeds: true,
        step_budget: None,
    };
    let res = IfdsSolver::new(&m, &prob, &cg, cfg).solve();

    // Verify `hub`'s per-function `FuncAnchorTable` slot compacted `2,101` local
    // anchors (`Zero` + `2,100` `Anchor(k)`, `33` `64`-bit words -> `HybridRepr::Dense`!)
    // while `driver` stayed at `1` (`Zero`) even though `facts` contains `4,300+` facts!
    assert_eq!(res.anchors.local_anchor_count(Some(hub)), 2101);
    assert_eq!(res.anchors.local_anchor_count(Some(driver)), 1);
    assert!(res.facts.len() >= 4300);

    // Every `LocalNoise(k)` was interned in `driver`, NEVER entered any callee as `d3`,
    // so `has_anchor_at(..., noise_id)` MUST return `false` (`anchors.lookup == None`)!
    let zero_fid = res.id_of_fact(&Wave20Fact::Zero).unwrap();
    let fresh0_fid = res.id_of_fact(&Wave20Fact::FreshOut(0)).unwrap();
    assert!(res.has_anchor_at(hub_ret_iid, fresh0_fid, zero_fid));
    for k in 0..160u16 {
        let noise_fid = res.id_of_fact(&Wave20Fact::LocalNoise(k)).unwrap();
        assert_eq!(res.anchors.lookup(Some(hub), noise_fid), None);
        assert!(!res.has_anchor_at(hub_ret_iid, fresh0_fid, noise_fid));
    }

    // Check `for_each_anchor_at` matches `has_anchor_at` and `raw_path_edges`!
    for k in [0u16, 1, 2, 3, 11, 2099] {
        let afid = res.id_of_fact(&Wave20Fact::Anchor(k)).unwrap();
        assert!(res.has_anchor_at(hub_ret_iid, afid, afid));
        let mut anchors = Vec::new();
        res.for_each_anchor_at(hub_ret_iid, afid, |src| anchors.push(src));
        assert!(anchors.contains(&afid));
    }
    assert!(res.is_reached(unbal_ret_iid, &Wave20Fact::FreshOut(0)));

    // Reference two-phase classic RHS oracle check for 100% path-edge equivalence!
    let ref_edges = reference_two_phase_rhs(&m, &prob, &cg);

    let got_edges: BTreeSet<(Wave20Fact, u32, Wave20Fact)> = res
        .path_edges()
        .iter()
        .map(|pe| (pe.source_fact, pe.target_node.raw(), pe.target_fact))
        .collect();
    if got_edges != ref_edges {
        let only_got: Vec<_> = got_edges.difference(&ref_edges).take(10).collect();
        let only_ref: Vec<_> = ref_edges.difference(&got_edges).take(10).collect();
        panic!("edge mismatch: only_got={only_got:?}, only_ref={only_ref:?}");
    }
}

/// Generic hook-free two-phase classic RHS reference tabulator for ground-truth
/// verification of factored `IfdsSolver` optimizations (`#99`).
pub(super) fn reference_two_phase_rhs<P, C>(
    m: &Module,
    prob: &P,
    cg: &C,
) -> BTreeSet<(P::Fact, u32, P::Fact)>
where
    P: IfdsProblem,
    P::Fact: Copy + Ord,
    C: CallGraphOracle,
{
    use std::collections::{BTreeMap, VecDeque};

    let zero = prob.zero();
    let mut sg = super::solver::Supergraph::new(m, None);
    let func_of_inst = |iid: InstId| -> FuncId {
        let b = m.inst(iid).unwrap().block;
        m.functions
            .iter()
            .enumerate()
            .find(|(_, f)| f.blocks.contains(&b))
            .map(|(fi, _)| FuncId::new(fi as u32))
            .unwrap()
    };
    let sp_of_func = |fid: FuncId| -> InstId {
        let eb = m.func(fid).unwrap().entry().unwrap();
        m.block(eb).unwrap().insts[0]
    };
    let call_may_uncaught =
        |cs: InstId| -> bool {
            let f = func_of_inst(cs);
            if !prob.has_uncaught_exit_observers(f) {
                return false;
            }
            let blk = m.inst(cs).unwrap().block;
            !m.func(f).unwrap().try_regions.iter().any(|r| {
                r.protected.contains(&blk) && r.catches.iter().any(|c| c.type_class.is_none())
            })
        };
    let succs_of = |sg: &mut super::solver::Supergraph<'_, '_>, iid: InstId| -> Vec<InstId> {
        let f = func_of_inst(iid);
        let fg = sg.ensure_func(f).unwrap();
        let slot = fg.local_slot(iid).unwrap();
        fg.succs_of_slot(slot).to_vec()
    };
    let is_exit_inst = |sg: &mut super::solver::Supergraph<'_, '_>, iid: InstId| -> bool {
        let f = func_of_inst(iid);
        let fg = sg.ensure_func(f).unwrap();
        let slot = fg.local_slot(iid).unwrap();
        fg.slot_is_exit(slot)
    };
    let eval_sink =
        |src: P::Fact, keep_zero: bool, run_fn: &dyn Fn(&mut FlowSink<P::Fact>)| -> Vec<P::Fact> {
            let mut sink = FlowSink::new();
            run_fn(&mut sink);
            let mut out = Vec::new();
            if sink.pass_through {
                out.push(src);
            }
            out.extend(sink.facts);
            if keep_zero && !out.contains(&zero) {
                out.push(zero);
            }
            out
        };

    type NodeFactTable<F> = BTreeMap<(InstId, F), BTreeSet<(InstId, F)>>;

    let mut norm_edges: BTreeSet<(P::Fact, u32, P::Fact)> = BTreeSet::new();
    let mut unc_edges: BTreeSet<(P::Fact, u32, P::Fact)> = BTreeSet::new();
    let mut work: VecDeque<(P::Fact, InstId, P::Fact, bool)> = VecDeque::new();
    let mut incoming: NodeFactTable<P::Fact> = BTreeMap::new();
    let mut end_sum: NodeFactTable<P::Fact> = BTreeMap::new();
    let mut norm_by_target: BTreeMap<(InstId, P::Fact), BTreeSet<P::Fact>> = BTreeMap::new();
    let mut seeded_unbal: BTreeSet<FuncId> = BTreeSet::new();
    let mut unbal_q: VecDeque<(FuncId, InstId, P::Fact)> = VecDeque::new();
    let mut unbal_seen: BTreeSet<(FuncId, InstId, P::Fact)> = BTreeSet::new();

    let push_norm = |d1: P::Fact,
                     inst: InstId,
                     d2: P::Fact,
                     ne: &mut BTreeSet<(P::Fact, u32, P::Fact)>,
                     nbt: &mut BTreeMap<(InstId, P::Fact), BTreeSet<P::Fact>>,
                     wq: &mut VecDeque<(P::Fact, InstId, P::Fact, bool)>| {
        if ne.insert((d1, inst.raw(), d2)) {
            nbt.entry((inst, d2)).or_default().insert(d1);
            wq.push_back((d1, inst, d2, false));
        }
    };

    for (sf, sfact) in prob.initial_seeds() {
        seeded_unbal.insert(sf);
        let sp = sp_of_func(sf);
        for df in [zero, sfact] {
            push_norm(
                zero,
                sp,
                df,
                &mut norm_edges,
                &mut norm_by_target,
                &mut work,
            );
        }
    }

    loop {
        while let Some((d1, n, d2, is_unc)) = work.pop_front() {
            let fn_n = func_of_inst(n);
            let sp_n = sp_of_func(fn_n);
            if is_unc || is_exit_inst(&mut sg, n) {
                if end_sum.entry((sp_n, d1)).or_default().insert((n, d2)) {
                    let inc = incoming.get(&(sp_n, d1)).cloned().unwrap_or_default();
                    for (cs, d4) in inc {
                        let d1s = norm_by_target.get(&(cs, d4)).cloned().unwrap_or_default();
                        for rs in succs_of(&mut sg, cs) {
                            let d5s = eval_sink(d2, d2 == zero, &|out| {
                                prob.return_flow_out(
                                    m,
                                    Some(cs),
                                    fn_n,
                                    n,
                                    Some(rs),
                                    FactId(0),
                                    &d2,
                                    out,
                                );
                            });
                            for d5 in d5s {
                                if d5 == zero
                                    || prob.retain_returned_fact(m, cs, fn_n, rs, FactId(0), &d5)
                                {
                                    for &cd1 in &d1s {
                                        push_norm(
                                            cd1,
                                            rs,
                                            d5,
                                            &mut norm_edges,
                                            &mut norm_by_target,
                                            &mut work,
                                        );
                                    }
                                }
                            }
                        }
                        if call_may_uncaught(cs) {
                            let d_uncs = eval_sink(d2, false, &|out| {
                                prob.call_uncaught_exit_flow_out(
                                    m,
                                    cs,
                                    fn_n,
                                    n,
                                    FactId(0),
                                    &d2,
                                    out,
                                );
                            });
                            for du in d_uncs {
                                for &cd1 in &d1s {
                                    if unc_edges.insert((cd1, cs.raw(), du)) {
                                        work.push_back((cd1, cs, du, true));
                                    }
                                }
                            }
                        }
                    }
                }
                if d1 == zero
                    && seeded_unbal.contains(&fn_n)
                    && prob.can_unbalanced_exit_return(m, fn_n, n, FactId(0), &d2)
                    && unbal_seen.insert((fn_n, n, d2))
                {
                    unbal_q.push_back((fn_n, n, d2));
                }
                if is_unc {
                    continue;
                }
            }

            let is_call = matches!(m.inst(n).map(|i| &i.op), Some(Op::Call { .. }));
            if is_call {
                for &callee in cg.callees_of_call_at(n) {
                    let sp_c = sp_of_func(callee);
                    let keep_z = d2 == zero && prob.propagate_zero_to_callee(n, callee);
                    let d3s = eval_sink(d2, keep_z, &|out| {
                        prob.call_flow_out(m, n, callee, FactId(0), &d2, out);
                    });
                    for d3 in d3s {
                        push_norm(
                            d3,
                            sp_c,
                            d3,
                            &mut norm_edges,
                            &mut norm_by_target,
                            &mut work,
                        );
                        incoming.entry((sp_c, d3)).or_default().insert((n, d2));
                        let es = end_sum.get(&(sp_c, d3)).cloned().unwrap_or_default();
                        for (ep, dout) in es {
                            for rs in succs_of(&mut sg, n) {
                                let d5s = eval_sink(dout, dout == zero, &|out| {
                                    prob.return_flow_out(
                                        m,
                                        Some(n),
                                        callee,
                                        ep,
                                        Some(rs),
                                        FactId(0),
                                        &dout,
                                        out,
                                    );
                                });
                                for d5 in d5s {
                                    if d5 == zero
                                        || prob.retain_returned_fact(
                                            m,
                                            n,
                                            callee,
                                            rs,
                                            FactId(0),
                                            &d5,
                                        )
                                    {
                                        push_norm(
                                            d1,
                                            rs,
                                            d5,
                                            &mut norm_edges,
                                            &mut norm_by_target,
                                            &mut work,
                                        );
                                    }
                                }
                            }
                            if call_may_uncaught(n) {
                                let d_uncs = eval_sink(dout, false, &|out| {
                                    prob.call_uncaught_exit_flow_out(
                                        m,
                                        n,
                                        callee,
                                        ep,
                                        FactId(0),
                                        &dout,
                                        out,
                                    );
                                });
                                for du in d_uncs {
                                    if unc_edges.insert((d1, n.raw(), du)) {
                                        work.push_back((d1, n, du, true));
                                    }
                                }
                            }
                        }
                    }
                }
                for rs in succs_of(&mut sg, n) {
                    let d6s = eval_sink(d2, d2 == zero, &|out| {
                        prob.call_to_return_flow_out(m, n, rs, FactId(0), &d2, out);
                    });
                    for d6 in d6s {
                        push_norm(d1, rs, d6, &mut norm_edges, &mut norm_by_target, &mut work);
                    }
                }
            } else {
                for succ in succs_of(&mut sg, n) {
                    let d3s = eval_sink(d2, d2 == zero, &|out| {
                        prob.normal_flow_out(m, n, succ, FactId(0), &d2, out);
                    });
                    for d3 in d3s {
                        push_norm(
                            d1,
                            succ,
                            d3,
                            &mut norm_edges,
                            &mut norm_by_target,
                            &mut work,
                        );
                    }
                }
            }
        }

        let Some((uf, uexit, ud2)) = unbal_q.pop_front() else {
            break;
        };
        let sp_u = sp_of_func(uf);
        for &cs in cg.callers_of(uf) {
            if !prob.allow_unbalanced_return(m, Some(cs), uf, uexit, FactId(0), &ud2) {
                continue;
            }
            let cf = func_of_inst(cs);
            let bal_z = incoming
                .get(&(sp_u, zero))
                .is_some_and(|inc| inc.contains(&(cs, zero)))
                && norm_edges.contains(&(zero, cs.raw(), zero));
            if bal_z && seeded_unbal.contains(&cf) {
                continue;
            }
            let mut ret_any = false;
            for rs in succs_of(&mut sg, cs) {
                let d5s = eval_sink(ud2, false, &|out| {
                    prob.return_flow_out(m, Some(cs), uf, uexit, Some(rs), FactId(0), &ud2, out);
                });
                for d5 in d5s {
                    if d5 == zero || prob.retain_returned_fact(m, cs, uf, rs, FactId(0), &d5) {
                        ret_any = true;
                        if !bal_z {
                            push_norm(
                                zero,
                                rs,
                                d5,
                                &mut norm_edges,
                                &mut norm_by_target,
                                &mut work,
                            );
                        }
                    }
                }
            }
            if call_may_uncaught(cs) {
                let d_uncs = eval_sink(ud2, false, &|out| {
                    prob.call_uncaught_exit_flow_out(m, cs, uf, uexit, FactId(0), &ud2, out);
                });
                for du in d_uncs {
                    ret_any = true;
                    if !bal_z && unc_edges.insert((zero, cs.raw(), du)) {
                        work.push_back((zero, cs, du, true));
                    }
                }
            }
            if ret_any && seeded_unbal.insert(cf) {
                let sp_cf = sp_of_func(cf);
                for (ep, dout) in end_sum.get(&(sp_cf, zero)).cloned().unwrap_or_default() {
                    if prob.can_unbalanced_exit_return(m, cf, ep, FactId(0), &dout)
                        && unbal_seen.insert((cf, ep, dout))
                    {
                        unbal_q.push_back((cf, ep, dout));
                    }
                }
            }
        }
    }
    norm_edges.extend(unc_edges);
    norm_edges
}

#[test]
fn wave22_zero_unc_vid_self_passthrough_and_other_uncaught_cache() {
    // 4-frame + Phase-2 unbalanced unwinding topology exercising:
    //   - `F3` (seeded `Zero`): `try { F2() } catch { read_probe }` + unprotected `F2()`
    //   - `F2` (creates `State(0..32)` under `Zero` + receives `CallerState(0..16)` from `F3`,
    //     calls `F1_throw()` and `F1_chain()`, unwinding via `CoalescedUncaughtCall` / `ExactUncaughtCall`)
    //   - `F1_throw`: `Op::Throw` exercising all 4 `UncaughtOnlyCache` arms:
    //       * `State(0..12)` / `CallerState(0..8)` -> `SelfPassthrough(caller_ev)` (zero `UncVId`!)
    //       * `State(12..20)` -> `Other { also_self: true }` (`PassThrough` + `ExcVal(k)`)
    //       * `State(20..26)` -> `Other { also_self: false }` (`ExcVal(k)` only)
    //       * `State(26..32)` -> `Empty` (dead / filtered uncaught exit)
    //   - `F1_chain` -> `F0_leaf` (`Op::Throw`) + `Op::Return` in `F2` (verifies
    //     `CACHE_EXIT_COALESCED_UNC` never collides with `CACHE_EXIT_COALESCED_RET`!)
    //   - `unbal_top` (unseeded caller of `F3`) receiving Phase-2 unbalanced uncaught unwind!
    let mut m = mk_module();
    let (f0_leaf, _) = add_static_fn(&mut m, "w22_f0_leaf", 0);
    {
        let b = entry_of(&m, f0_leaf);
        let tv = load_number(&mut m, b, 1.0);
        emit_void(&mut m, b, Op::Throw { value: tv });
    }
    let (f1_throw, _) = add_static_fn(&mut m, "w22_f1_throw", 0);
    {
        let b = entry_of(&m, f1_throw);
        let tv = load_number(&mut m, b, 2.0);
        emit_void(&mut m, b, Op::Throw { value: tv });
    }
    let (f1_chain, _) = add_static_fn(&mut m, "w22_f1_chain", 0);
    {
        let b = entry_of(&m, f1_chain);
        let r0 = const_value(&mut m, Const::method_ref(f0_leaf));
        let _ = emit(
            &mut m,
            b,
            Op::Call {
                callee: r0,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let (f2, _) = add_static_fn(&mut m, "w22_f2", 0);
    let f2_gen_iid = {
        let b_entry = entry_of(&m, f2);
        let b_alt = add_block(&mut m, f2);
        let gv = alloc_object(&mut m, b_entry);
        let r_th = const_value(&mut m, Const::method_ref(f1_throw));
        let _ = emit(
            &mut m,
            b_entry,
            Op::Call {
                callee: r_th,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let r_ch = const_value(&mut m, Const::method_ref(f1_chain));
        let _ = emit(
            &mut m,
            b_entry,
            Op::Call {
                callee: r_ch,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_entry, Op::Branch { dest: b_alt });
        link(&mut m, b_entry, b_alt);
        let rv = load_number(&mut m, b_alt, 9.0);
        emit_void(&mut m, b_alt, Op::Return { value: Some(rv) });
        inst_of(&m, gv)
    };

    let (f3, _) = add_static_fn(&mut m, "w22_f3", 0);
    let (f3_gen_iid, f3_catch_block, f3_catch_probe) = {
        let b_try = entry_of(&m, f3);
        let b_catch = add_block(&mut m, f3);
        let b_done = add_block(&mut m, f3);
        let exc = add_exception_param(&mut m, b_catch);
        add_try(&mut m, f3, vec![b_try], b_catch, exc);
        let gv = alloc_object(&mut m, b_try);
        let rf2 = const_value(&mut m, Const::method_ref(f2));
        let _ = emit(
            &mut m,
            b_try,
            Op::Call {
                callee: rf2,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_try, Op::Branch { dest: b_done });
        link(&mut m, b_try, b_done);
        let probe = load_number(&mut m, b_catch, 42.0);
        emit_void(&mut m, b_catch, Op::Branch { dest: b_done });
        link(&mut m, b_catch, b_done);
        // Unprotected call to `f2` in `b_done` so `f3` itself also unwinds uncaught to `unbal_top`!
        let _ = emit(
            &mut m,
            b_done,
            Op::Call {
                callee: rf2,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_done, Op::Return { value: None });
        (inst_of(&m, gv), b_catch, inst_of(&m, probe))
    };

    let (unbal_top, _) = add_static_fn(&mut m, "w22_unbal_top", 0);
    let unbal_top_catch_probe = {
        let b_try = entry_of(&m, unbal_top);
        let b_catch = add_block(&mut m, unbal_top);
        let b_done = add_block(&mut m, unbal_top);
        let exc = add_exception_param(&mut m, b_catch);
        add_try(&mut m, unbal_top, vec![b_try], b_catch, exc);
        let rf3 = const_value(&mut m, Const::method_ref(f3));
        let _ = emit(
            &mut m,
            b_try,
            Op::Call {
                callee: rf3,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_try, Op::Branch { dest: b_done });
        link(&mut m, b_try, b_done);
        let probe = load_number(&mut m, b_catch, 77.0);
        emit_void(&mut m, b_catch, Op::Branch { dest: b_done });
        link(&mut m, b_catch, b_done);
        emit_void(&mut m, b_done, Op::Return { value: None });
        (b_catch, inst_of(&m, probe))
    };

    let cg = CallGraph::build(&m);
    let catch_blocks: BTreeSet<BlockId> = [f3_catch_block, unbal_top_catch_probe.0]
        .into_iter()
        .collect();

    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
    enum W22Fact {
        Zero,
        State(u8),
        CallerState(u8),
        ExcVal(u8),
    }

    struct W22Problem {
        f3: FuncId,
        f3_gen_iid: InstId,
        f2_gen_iid: InstId,
        unbal_top: FuncId,
        catch_blocks: BTreeSet<BlockId>,
        coalesce_unc: bool,
    }

    impl IfdsProblem for W22Problem {
        type Fact = W22Fact;

        fn zero(&self) -> W22Fact {
            W22Fact::Zero
        }

        fn initial_seeds(&self) -> Vec<(FuncId, W22Fact)> {
            vec![(self.f3, W22Fact::Zero)]
        }

        fn has_uncaught_exit_observers(&self, func: FuncId) -> bool {
            func != self.unbal_top
        }

        fn coalesce_uncaught_call_exits(&self) -> bool {
            self.coalesce_unc
        }

        fn uncaught_exit_requires_handler_or_observer(&self) -> bool {
            true
        }

        fn is_exit_invariant_return(
            &self,
            _module: &Module,
            _callee: FuncId,
            _callee_exit: InstId,
            _d_exit_id: FactId,
            _d_exit: &W22Fact,
        ) -> bool {
            true
        }

        fn is_identity_uncaught_subsumed_by_ctr(
            &self,
            module: &Module,
            call_site: InstId,
            _callee: FuncId,
            _callee_exit: InstId,
            _d_id: FactId,
            d: &W22Fact,
        ) -> bool {
            let blk = module.inst(call_site).unwrap().block;
            let has_handler = module
                .functions
                .iter()
                .any(|fd| fd.try_regions.iter().any(|r| r.protected.contains(&blk)));
            !has_handler && matches!(d, W22Fact::State(_) | W22Fact::CallerState(_))
        }

        fn normal_flow_out(
            &self,
            _module: &Module,
            node: InstId,
            _succ: InstId,
            _source_id: FactId,
            source: &W22Fact,
            out: &mut FlowSink<W22Fact>,
        ) {
            out.pass_through();
            if *source == W22Fact::Zero {
                if node == self.f3_gen_iid {
                    for k in 0..16u8 {
                        out.emit(W22Fact::CallerState(k));
                    }
                } else if node == self.f2_gen_iid {
                    for k in 0..32u8 {
                        out.emit(W22Fact::State(k));
                    }
                }
            }
        }

        fn call_flow_out(
            &self,
            _module: &Module,
            _call_site: InstId,
            _callee: FuncId,
            _source_id: FactId,
            source: &W22Fact,
            out: &mut FlowSink<W22Fact>,
        ) {
            match *source {
                W22Fact::Zero | W22Fact::State(_) | W22Fact::CallerState(_) => out.pass_through(),
                W22Fact::ExcVal(_) => {}
            }
        }

        fn return_flow_out(
            &self,
            module: &Module,
            _call_site: Option<InstId>,
            _callee: FuncId,
            callee_exit: InstId,
            return_site: Option<InstId>,
            _source_id: FactId,
            source: &W22Fact,
            out: &mut FlowSink<W22Fact>,
        ) {
            let is_ret = matches!(
                module.inst(callee_exit).map(|i| &i.op),
                Some(Op::Return { .. })
            );
            let is_catch_rs = return_site
                .and_then(|rs| module.inst(rs).map(|i| i.block))
                .is_some_and(|b| self.catch_blocks.contains(&b));
            match *source {
                W22Fact::Zero => {}
                W22Fact::State(k) => {
                    if (is_ret && !is_catch_rs) || (!is_ret && is_catch_rs && k < 20) {
                        out.pass_through();
                    }
                }
                W22Fact::CallerState(_) => {
                    if (is_ret && !is_catch_rs) || (!is_ret && is_catch_rs) {
                        out.pass_through();
                    }
                }
                W22Fact::ExcVal(_) => {
                    if !is_ret && is_catch_rs {
                        out.pass_through();
                    }
                }
            }
        }

        fn call_uncaught_exit_flow_out(
            &self,
            module: &Module,
            _call_site: InstId,
            _callee: FuncId,
            callee_exit: InstId,
            _source_id: FactId,
            source: &W22Fact,
            out: &mut FlowSink<W22Fact>,
        ) {
            let op = module.inst(callee_exit).map(|i| &i.op);
            let is_throw = matches!(op, Some(Op::Throw { .. }));
            let is_call = matches!(op, Some(Op::Call { .. }));
            if !is_throw && !is_call {
                return;
            }
            match *source {
                W22Fact::Zero => {}
                W22Fact::CallerState(_) => out.pass_through(),
                W22Fact::State(k) => {
                    if is_throw {
                        if k < 12 {
                            out.pass_through();
                        } else if k < 20 {
                            out.pass_through();
                            out.emit(W22Fact::ExcVal(k));
                        } else if k < 26 {
                            out.emit(W22Fact::ExcVal(k));
                        }
                    } else if k < 20 {
                        out.pass_through();
                    }
                }
                W22Fact::ExcVal(_) => out.pass_through(),
            }
        }

        fn call_to_return_flow_out(
            &self,
            _module: &Module,
            _call_site: InstId,
            _return_site: InstId,
            _source_id: FactId,
            source: &W22Fact,
            out: &mut FlowSink<W22Fact>,
        ) {
            out.pass_through();
            let _ = source;
        }
    }

    let cfg = IfdsConfig {
        follow_returns_past_seeds: true,
        step_budget: None,
    };

    for coalesce_unc in [false, true] {
        let prob = W22Problem {
            f3,
            f3_gen_iid,
            f2_gen_iid,
            unbal_top,
            catch_blocks: catch_blocks.clone(),
            coalesce_unc,
        };
        let ref_edges = reference_two_phase_rhs(&m, &prob, &cg);
        let res = IfdsSolver::new(&m, &prob, &cg, cfg).solve();

        assert!(res.is_reached(f3_catch_probe, &W22Fact::State(0)));
        assert!(res.is_reached(f3_catch_probe, &W22Fact::State(15)));
        assert!(res.is_reached(f3_catch_probe, &W22Fact::ExcVal(15)));
        assert!(res.is_reached(f3_catch_probe, &W22Fact::ExcVal(22)));
        assert!(!res.is_reached(f3_catch_probe, &W22Fact::State(22)));
        assert!(res.is_reached(unbal_top_catch_probe.1, &W22Fact::State(0)));
        assert!(res.is_reached(unbal_top_catch_probe.1, &W22Fact::ExcVal(22)));

        assert_eq!(res.path_edge_count(), ref_edges.len());
        let got_edges: BTreeSet<(W22Fact, u32, W22Fact)> = res
            .path_edges()
            .iter()
            .map(|pe| (pe.source_fact, pe.target_node.raw(), pe.target_fact))
            .collect();
        assert_eq!(got_edges, ref_edges, "coalesce_unc={coalesce_unc}");

        let exp_node_facts: BTreeSet<(InstId, W22Fact)> = ref_edges
            .iter()
            .map(|&(_, raw_iid, df)| (InstId::new(raw_iid), df))
            .collect();
        let got_node_facts: BTreeSet<(InstId, W22Fact)> = res
            .reached_node_facts()
            .iter()
            .map(|&(iid, fid)| (iid, *res.fact_by_id(fid).unwrap()))
            .collect();
        assert_eq!(got_node_facts, exp_node_facts);
    }
}
