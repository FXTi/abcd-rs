//! Unit tests for IFDS uncaught-exit handler/observer short-circuiting and
//! exit-invariant `Op::Return` summary coalescing (`#99`).

use std::cell::Cell;

use super::*;
use crate::callgraph::CallGraph;
use crate::testutil::*;
use abcd_ir::{CallKind, Const, Modifiers, Op, ValueDef, ValueId};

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

#[test]
fn uncaught_exit_short_circuit_skips_unobserved_non_handler_callers_and_keeps_catch_and_unwinding()
{
    let mut m = mk_module();
    let (thrower, _) = add_static_fn(&mut m, "thrower", 0);
    let (mid, _) = add_static_fn(&mut m, "mid", 0);
    let (catcher, _) = add_static_fn(&mut m, "catcher", 0);
    let (harness, _) = add_static_fn(&mut m, "harness", 0);

    let alloc_iid = {
        let b = entry_of(&m, thrower);
        let v = alloc_object(&mut m, b);
        let _ = emit_void(&mut m, b, Op::Throw { value: v });
        emit_void(&mut m, b, Op::Unreachable);
        inst_of(&m, v)
    };

    // `mid` has NO catch handler, calls `thrower()`, and DOES have an uncaught observer (`catcher`).
    let mid_call_iid = {
        let b = entry_of(&m, mid);
        let cal = const_value(&mut m, Const::method_ref(thrower));
        let c = emit(
            &mut m,
            b,
            Op::Call {
                callee: cal,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
        inst_of(&m, c)
    };

    // `catcher` wraps `mid()` in a `try { mid(); } catch (e) { ... }`.
    let catch_done = {
        let b_try = entry_of(&m, catcher);
        let b_ok = add_block(&mut m, catcher);
        let b_catch = add_block(&mut m, catcher);
        let exc_p = add_exception_param(&mut m, b_catch);
        add_try(&mut m, catcher, vec![b_try], b_catch, exc_p);
        let cal = const_value(&mut m, Const::method_ref(mid));
        let _ = emit(
            &mut m,
            b_try,
            Op::Call {
                callee: cal,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_try, Op::Branch { dest: b_ok });
        link(&mut m, b_try, b_ok);
        emit_void(&mut m, b_ok, Op::Return { value: None });
        emit_void(&mut m, b_catch, Op::Return { value: None })
    };

    // `harness` has `has_uncaught_exit_observers == false` and NO catch handler around `thrower()`.
    let harness_call_iid = {
        let b = entry_of(&m, harness);
        let cal_t = const_value(&mut m, Const::method_ref(thrower));
        let c = emit(
            &mut m,
            b,
            Op::Call {
                callee: cal_t,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        let cal_c = const_value(&mut m, Const::method_ref(catcher));
        let _ = emit(
            &mut m,
            b,
            Op::Call {
                callee: cal_c,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
        inst_of(&m, c)
    };

    let cg = CallGraph::build(&m);

    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    enum ExcFact {
        Zero,
        Thrown,
    }

    struct ShortCircuitProblem {
        harness: FuncId,
        alloc_iid: InstId,
        catch_done: InstId,
        return_flow_calls_for_harness_or_mid: Cell<usize>,
        harness_call_iid: InstId,
        mid_call_iid: InstId,
    }

    impl IfdsProblem for ShortCircuitProblem {
        type Fact = ExcFact;
        fn zero(&self) -> ExcFact {
            ExcFact::Zero
        }
        fn initial_seeds(&self) -> Vec<(FuncId, ExcFact)> {
            vec![(self.harness, ExcFact::Zero)]
        }
        fn has_uncaught_exit_observers(&self, func: FuncId) -> bool {
            func != self.harness
        }
        fn uncaught_exit_requires_handler_or_observer(&self) -> bool {
            true
        }
        fn normal_flow_out(
            &self,
            _module: &Module,
            curr: InstId,
            _succ: InstId,
            _source_id: FactId,
            source: &ExcFact,
            out: &mut FlowSink<ExcFact>,
        ) {
            out.pass_through();
            if *source == ExcFact::Zero && curr == self.alloc_iid {
                out.emit(ExcFact::Thrown);
            }
        }
        fn call_flow_out(
            &self,
            _module: &Module,
            _call: InstId,
            _callee: FuncId,
            _source_id: FactId,
            source: &ExcFact,
            out: &mut FlowSink<ExcFact>,
        ) {
            if *source == ExcFact::Zero {
                out.pass_through();
            }
        }
        fn return_flow_out(
            &self,
            _module: &Module,
            call_site: Option<InstId>,
            _callee: FuncId,
            _exit: InstId,
            return_site: Option<InstId>,
            _source_id: FactId,
            source: &ExcFact,
            out: &mut FlowSink<ExcFact>,
        ) {
            if call_site == Some(self.harness_call_iid) || call_site == Some(self.mid_call_iid) {
                self.return_flow_calls_for_harness_or_mid
                    .set(self.return_flow_calls_for_harness_or_mid.get() + 1);
            }
            if *source == ExcFact::Thrown && return_site == Some(self.catch_done) {
                out.emit(ExcFact::Thrown);
            }
        }
        fn call_uncaught_exit_flow_out(
            &self,
            _module: &Module,
            _call_site: InstId,
            _callee: FuncId,
            _callee_exit: InstId,
            _source_id: FactId,
            source: &ExcFact,
            out: &mut FlowSink<ExcFact>,
        ) {
            if *source == ExcFact::Thrown {
                out.pass_through();
            }
        }
        fn call_to_return_flow_out(
            &self,
            _module: &Module,
            _call: InstId,
            _return_site: InstId,
            _source_id: FactId,
            source: &ExcFact,
            out: &mut FlowSink<ExcFact>,
        ) {
            out.pass_through();
            let _ = source;
        }
    }

    let prob = ShortCircuitProblem {
        harness,
        alloc_iid,
        catch_done,
        return_flow_calls_for_harness_or_mid: Cell::new(0),
        harness_call_iid,
        mid_call_iid,
    };
    let res = IfdsSolver::new(&m, &prob, &cg, IfdsConfig::default()).solve();
    assert!(
        res.is_reached(catch_done, &ExcFact::Thrown),
        "catch handler on catcher must still receive Thrown across thrower -> mid -> catcher"
    );
    assert_eq!(
        prob.return_flow_calls_for_harness_or_mid.get(),
        0,
        "return_flow_out must be skipped on non-handler call sites for non-Return exits"
    );
}

#[test]
fn exit_invariant_return_coalesces_multi_return_summaries_across_balanced_and_unbalanced_callers() {
    let mut m = mk_module();
    let (multi_ret, mr_params) = add_static_fn(&mut m, "multi_ret", 1);
    let (bal_caller, _) = add_static_fn(&mut m, "bal_caller", 0);
    let (unbal_caller, _) = add_static_fn(&mut m, "unbal_caller", 0);

    let (gen_iid, ret1, ret2, ret3) = {
        let b0 = entry_of(&m, multi_ret);
        let b1 = add_block(&mut m, multi_ret);
        let b2 = add_block(&mut m, multi_ret);
        let b3 = add_block(&mut m, multi_ret);
        let b12 = add_block(&mut m, multi_ret);
        let gen_v = alloc_object(&mut m, b0);
        emit_void(
            &mut m,
            b0,
            Op::CondBranch {
                cond: mr_params[3],
                true_dest: b1,
                false_dest: b12,
            },
        );
        link(&mut m, b0, b1);
        link(&mut m, b0, b12);
        emit_void(
            &mut m,
            b12,
            Op::CondBranch {
                cond: mr_params[3],
                true_dest: b2,
                false_dest: b3,
            },
        );
        link(&mut m, b12, b2);
        link(&mut m, b12, b3);
        let r1 = emit_void(&mut m, b1, Op::Return { value: None });
        let r2 = emit_void(&mut m, b2, Op::Return { value: None });
        let r3 = emit_void(&mut m, b3, Op::Return { value: None });
        (inst_of(&m, gen_v), r1, r2, r3)
    };

    let bal_after = {
        let b = entry_of(&m, bal_caller);
        let arg = alloc_object(&mut m, b);
        let cal = const_value(&mut m, Const::method_ref(multi_ret));
        let _ = emit(
            &mut m,
            b,
            Op::Call {
                callee: cal,
                this: None,
                args: vec![arg],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None })
    };

    let unbal_after = {
        let b = entry_of(&m, unbal_caller);
        let arg = alloc_object(&mut m, b);
        let cal = const_value(&mut m, Const::method_ref(multi_ret));
        let _ = emit(
            &mut m,
            b,
            Op::Call {
                callee: cal,
                this: None,
                args: vec![arg],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None })
    };

    let cg = CallGraph::build(&m);

    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    enum StateFact {
        Zero,
        CallerTag,
        GlobalDirty,
    }

    struct InvariantRetProblem {
        bal_caller: FuncId,
        multi_ret: FuncId,
        gen_iid: InstId,
        coalesce: bool,
        return_evals: Cell<usize>,
    }

    impl IfdsProblem for InvariantRetProblem {
        type Fact = StateFact;
        fn zero(&self) -> StateFact {
            StateFact::Zero
        }
        fn initial_seeds(&self) -> Vec<(FuncId, StateFact)> {
            vec![
                (self.bal_caller, StateFact::CallerTag),
                (self.multi_ret, StateFact::Zero),
            ]
        }
        fn is_exit_invariant_return(
            &self,
            _module: &Module,
            callee: FuncId,
            _exit: InstId,
            _fact_id: FactId,
            fact: &StateFact,
        ) -> bool {
            self.coalesce && callee == self.multi_ret && *fact != StateFact::Zero
        }
        fn normal_flow_out(
            &self,
            _module: &Module,
            curr: InstId,
            _succ: InstId,
            _source_id: FactId,
            source: &StateFact,
            out: &mut FlowSink<StateFact>,
        ) {
            out.pass_through();
            if *source == StateFact::Zero && curr == self.gen_iid {
                out.emit(StateFact::GlobalDirty);
            }
        }
        fn call_flow_out(
            &self,
            _module: &Module,
            _call: InstId,
            _callee: FuncId,
            _source_id: FactId,
            source: &StateFact,
            out: &mut FlowSink<StateFact>,
        ) {
            out.pass_through();
            let _ = source;
        }
        fn return_flow_out(
            &self,
            _module: &Module,
            _call_site: Option<InstId>,
            callee: FuncId,
            _exit: InstId,
            _return_site: Option<InstId>,
            _source_id: FactId,
            source: &StateFact,
            out: &mut FlowSink<StateFact>,
        ) {
            if *source == StateFact::GlobalDirty {
                if callee == self.multi_ret {
                    self.return_evals.set(self.return_evals.get() + 1);
                }
                out.pass_through();
            } else if *source == StateFact::CallerTag {
                out.pass_through();
            }
        }
        fn call_to_return_flow_out(
            &self,
            _module: &Module,
            _call: InstId,
            _return_site: InstId,
            _source_id: FactId,
            source: &StateFact,
            out: &mut FlowSink<StateFact>,
        ) {
            if *source == StateFact::Zero {
                out.pass_through();
            }
        }
    }

    let cfg = IfdsConfig {
        follow_returns_past_seeds: true,
        step_budget: None,
    };
    let uncoalesced = InvariantRetProblem {
        bal_caller,
        multi_ret,
        gen_iid,
        coalesce: false,
        return_evals: Cell::new(0),
    };
    let res_uncoal = IfdsSolver::new(&m, &uncoalesced, &cg, cfg).solve();
    assert_eq!(uncoalesced.return_evals.get(), 6);

    let prob = InvariantRetProblem {
        bal_caller,
        multi_ret,
        gen_iid,
        coalesce: true,
        return_evals: Cell::new(0),
    };
    let res = IfdsSolver::new(&m, &prob, &cg, cfg).solve();

    for r in [ret1, ret2, ret3] {
        assert_eq!(
            res.facts_at(r, &StateFact::Zero),
            res_uncoal.facts_at(r, &StateFact::Zero)
        );
        assert!(res.is_reached(r, &StateFact::GlobalDirty));
        assert!(res.is_reached(r, &StateFact::CallerTag));
    }
    assert_eq!(
        res.facts_at(bal_after, &StateFact::Zero),
        res_uncoal.facts_at(bal_after, &StateFact::Zero)
    );
    assert_eq!(
        res.facts_at(unbal_after, &StateFact::Zero),
        res_uncoal.facts_at(unbal_after, &StateFact::Zero)
    );
    assert!(res.is_reached(bal_after, &StateFact::GlobalDirty));
    assert!(res.is_reached(bal_after, &StateFact::CallerTag));
    assert!(res.is_reached(unbal_after, &StateFact::GlobalDirty));
    // With exit-invariant coalescing, `multi_ret`'s 3 `Op::Return`s evaluate
    // `return_flow_out` once per caller call site (`2` total, down from `6`)!
    assert_eq!(prob.return_evals.get(), 2);
}
