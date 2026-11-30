//! Unit tests for two-phase balanced/unbalanced IFDS tabulation, pruning hooks
//! (`allow_unbalanced_return`, `retain_returned_fact`), and `step_budget`
//! determinism (`#99`).

use std::collections::HashSet;

use super::*;
use crate::callgraph::CallGraph;
use crate::testutil::*;
use abcd_ir::{CallKind, Const, Modifiers, Op, ValueDef, ValueId};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum ValFact {
    Zero,
    Val(ValueId),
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

/// Simple value-flow problem over static `[func, new.target, this, formals..]`
/// functions with configurable initial seeds, source `LoadConst` sites, and
/// `allow_unbalanced_return` / `retain_returned_fact` hooks.
struct TwoPhaseTaintProblem {
    seeds: Vec<(FuncId, ValFact)>,
    source_insts: HashSet<InstId>,
    blocked_unbalanced_call_sites: HashSet<InstId>,
    blocked_returned_vals: HashSet<ValueId>,
    propagate_zero: bool,
}

impl Default for TwoPhaseTaintProblem {
    fn default() -> Self {
        Self {
            seeds: Vec::new(),
            source_insts: HashSet::new(),
            blocked_unbalanced_call_sites: HashSet::new(),
            blocked_returned_vals: HashSet::new(),
            propagate_zero: true,
        }
    }
}

impl IfdsProblem for TwoPhaseTaintProblem {
    type Fact = ValFact;

    fn zero(&self) -> ValFact {
        ValFact::Zero
    }

    fn initial_seeds(&self) -> Vec<(FuncId, ValFact)> {
        self.seeds.clone()
    }

    fn propagate_zero_to_callee(&self, _call: InstId, _callee: FuncId) -> bool {
        self.propagate_zero
    }

    fn allow_unbalanced_return(
        &self,
        _module: &Module,
        call_site: Option<InstId>,
        _callee: FuncId,
        _exit: InstId,
        _source_id: FactId,
        _source: &ValFact,
    ) -> bool {
        call_site.is_none_or(|cs| !self.blocked_unbalanced_call_sites.contains(&cs))
    }

    fn retain_returned_fact(
        &self,
        _module: &Module,
        _call_site: InstId,
        _callee: FuncId,
        _return_site: InstId,
        _fact_id: FactId,
        fact: &ValFact,
    ) -> bool {
        match *fact {
            ValFact::Zero => true,
            ValFact::Val(v) => !self.blocked_returned_vals.contains(&v),
        }
    }

    fn normal_flow(
        &self,
        module: &Module,
        curr: InstId,
        _succ: InstId,
        source: &ValFact,
        out: &mut Vec<ValFact>,
    ) {
        let Some(inst) = module.inst(curr) else {
            return;
        };
        match *source {
            ValFact::Zero => {
                if self.source_insts.contains(&curr)
                    && let Some(r) = inst.result
                {
                    out.push(ValFact::Val(r));
                }
            }
            ValFact::Val(v) => {
                out.push(ValFact::Val(v));
                if inst.op.has_operand(v)
                    && let Some(r) = inst.result
                {
                    out.push(ValFact::Val(r));
                }
            }
        }
    }

    fn call_flow(
        &self,
        module: &Module,
        call: InstId,
        callee: FuncId,
        source: &ValFact,
        out: &mut Vec<ValFact>,
    ) {
        let ValFact::Val(v) = *source else {
            return;
        };
        let Some(Op::Call { args, .. }) = module.inst(call).map(|i| &i.op) else {
            return;
        };
        let Some(fd) = module.func(callee) else {
            return;
        };
        for (idx, &arg) in args.iter().enumerate() {
            if arg == v
                && let Some(&formal) = fd.params.get(3 + idx)
            {
                out.push(ValFact::Val(formal));
            }
        }
    }

    fn return_flow(
        &self,
        module: &Module,
        call_site: Option<InstId>,
        _callee: FuncId,
        exit: InstId,
        _return_site: Option<InstId>,
        source: &ValFact,
        out: &mut Vec<ValFact>,
    ) {
        let ValFact::Val(v) = *source else {
            return;
        };
        let Some(cs) = call_site else {
            return;
        };
        if let Some(Op::Return {
            value: Some(ret_val),
        }) = module.inst(exit).map(|i| &i.op)
            && *ret_val == v
            && let Some(call_res) = module.inst(cs).and_then(|i| i.result)
        {
            out.push(ValFact::Val(call_res));
        }
    }

    fn call_to_return_flow(
        &self,
        _module: &Module,
        _call: InstId,
        _return_site: InstId,
        source: &ValFact,
        out: &mut Vec<ValFact>,
    ) {
        if let ValFact::Val(v) = *source {
            out.push(ValFact::Val(v));
        }
    }
}

#[test]
fn unbalanced_return_into_unseeded_caller_triggers_balanced_helper_call() {
    // 1. Unbalanced return `g -> f` followed by balanced call `f -> h` (where
    //    neither `f` nor `h` was seeded) reaches `h` and returns back to `f`!
    let mut m = mk_module();

    let (g_fn, _) = add_static_fn(&mut m, "g", 0);
    let g_src_iid = {
        let b = entry_of(&m, g_fn);
        let src = load_string(&mut m, b, "secret");
        emit_void(&mut m, b, Op::Return { value: Some(src) });
        inst_of(&m, src)
    };

    let (h_fn, h_params) = add_static_fn(&mut m, "h", 1);
    let h_ret_iid = {
        let b = entry_of(&m, h_fn);
        let passthrough = emit(&mut m, b, Op::Mov { src: h_params[3] });
        emit_void(
            &mut m,
            b,
            Op::Return {
                value: Some(passthrough),
            },
        )
    };

    let (f_fn, _) = add_static_fn(&mut m, "f", 0);
    let (h_res, f_ret_iid) = {
        let b = entry_of(&m, f_fn);
        let g_ref = const_value(&mut m, Const::method_ref(g_fn));
        let from_g = emit(
            &mut m,
            b,
            Op::Call {
                callee: g_ref,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let h_ref = const_value(&mut m, Const::method_ref(h_fn));
        let from_h = emit(
            &mut m,
            b,
            Op::Call {
                callee: h_ref,
                this: None,
                args: vec![from_g],
                kind: CallKind::Direct,
            },
        );
        let ret = emit_void(
            &mut m,
            b,
            Op::Return {
                value: Some(from_h),
            },
        );
        (from_h, ret)
    };

    let cg = CallGraph::build(&m);
    let prob = TwoPhaseTaintProblem {
        seeds: vec![(g_fn, ValFact::Zero)],
        source_insts: HashSet::from([g_src_iid]),
        ..TwoPhaseTaintProblem::default()
    };
    let res = IfdsSolver::new(
        &m,
        &prob,
        &cg,
        IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: None,
        },
    )
    .solve();

    assert!(!res.is_capped());
    assert!(res.steps_taken() > 0);
    assert!(
        res.is_reached(h_ret_iid, &ValFact::Val(h_params[3])),
        "balanced call f -> h must reach unseeded helper h after unbalanced g -> f"
    );
    assert!(
        res.is_reached(f_ret_iid, &ValFact::Val(h_res)),
        "balanced summary of h must return back to f"
    );
}

#[test]
fn balanced_only_callee_does_not_leak_to_unseeded_caller_under_follow_returns_past_seeds() {
    // 2. `h` is NOT seeded and is called from both seeded `a` and unseeded `b`.
    //    Even when `a` enters `h` with `Zero -> Zero` (so `h` produces a
    //    `Zero`-anchored exit summary) and `a` passes a tainted value into `h`,
    //    `h` must NOT leak any return fact to unseeded `b`!
    let mut m = mk_module();

    let (h_fn, h_params) = add_static_fn(&mut m, "h", 1);
    let h_internal_src_iid = {
        let b = entry_of(&m, h_fn);
        let internal_src = load_string(&mut m, b, "from_h_under_zero");
        let sum = emit(
            &mut m,
            b,
            Op::BinaryOp {
                op: abcd_ir::BinOp::Add,
                left: h_params[3],
                right: internal_src,
            },
        );
        emit_void(&mut m, b, Op::Return { value: Some(sum) });
        inst_of(&m, internal_src)
    };

    let (a_fn, _) = add_static_fn(&mut m, "a", 0);
    let (a_src_iid, a_call_res, a_ret_iid) = {
        let b = entry_of(&m, a_fn);
        let a_sec = load_string(&mut m, b, "a_secret");
        let h_ref = const_value(&mut m, Const::method_ref(h_fn));
        let r = emit(
            &mut m,
            b,
            Op::Call {
                callee: h_ref,
                this: None,
                args: vec![a_sec],
                kind: CallKind::Direct,
            },
        );
        let ret = emit_void(&mut m, b, Op::Return { value: Some(r) });
        (inst_of(&m, a_sec), r, ret)
    };

    let (b_fn, _) = add_static_fn(&mut m, "b_unseeded", 0);
    let (b_call_res, b_ret_iid) = {
        let b = entry_of(&m, b_fn);
        let clean = load_number(&mut m, b, 0.0);
        let h_ref = const_value(&mut m, Const::method_ref(h_fn));
        let r = emit(
            &mut m,
            b,
            Op::Call {
                callee: h_ref,
                this: None,
                args: vec![clean],
                kind: CallKind::Direct,
            },
        );
        let ret = emit_void(&mut m, b, Op::Return { value: Some(r) });
        (r, ret)
    };

    let cg = CallGraph::build(&m);
    let prob = TwoPhaseTaintProblem {
        seeds: vec![(a_fn, ValFact::Zero)],
        source_insts: HashSet::from([a_src_iid, h_internal_src_iid]),
        ..TwoPhaseTaintProblem::default()
    };
    let res = IfdsSolver::new(
        &m,
        &prob,
        &cg,
        IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: None,
        },
    )
    .solve();

    assert!(
        res.is_reached(a_ret_iid, &ValFact::Val(a_call_res)),
        "seeded caller a must receive h's return fact"
    );
    assert!(
        !res.is_reached(b_ret_iid, &ValFact::Val(b_call_res)),
        "balanced-only callee h must NOT leak return facts to unseeded caller b"
    );
    assert!(!res.has_any_fact_at(b_ret_iid));
}

#[test]
fn multi_hop_unbalanced_chain_propagates_even_with_earlier_zero_summary_on_mid() {
    // 3. Multi-hop unbalanced return `g -> f -> outer` when `f` ALREADY had a
    //    `Zero`-anchored exit summarized in Phase 1 (via balanced caller `a -> f`).
    let mut m = mk_module();

    let (g_fn, _) = add_static_fn(&mut m, "g", 0);
    let g_src_iid = {
        let b = entry_of(&m, g_fn);
        let s = load_string(&mut m, b, "g_secret");
        emit_void(&mut m, b, Op::Return { value: Some(s) });
        inst_of(&m, s)
    };

    // `f` has two branches:
    // - `b_early`: generates `f_early_src` from `Zero` and returns it (summarized
    //   under `(sp_f, Zero)` in Phase 1 when `a` calls `f`!);
    // - `b_call_g`: calls `g()` and returns `from_g`.
    let (f_fn, _) = add_static_fn(&mut m, "f", 0);
    let f_early_src_iid = {
        let b_entry = entry_of(&m, f_fn);
        let b_early = add_block(&mut m, f_fn);
        let b_call_g = add_block(&mut m, f_fn);
        let cond = load_number(&mut m, b_entry, 1.0);
        emit_void(
            &mut m,
            b_entry,
            Op::CondBranch {
                cond,
                true_dest: b_early,
                false_dest: b_call_g,
            },
        );
        link(&mut m, b_entry, b_early);
        link(&mut m, b_entry, b_call_g);

        let early_s = load_string(&mut m, b_early, "f_early");
        emit_void(
            &mut m,
            b_early,
            Op::Return {
                value: Some(early_s),
            },
        );

        let g_ref = const_value(&mut m, Const::method_ref(g_fn));
        let from_g = emit(
            &mut m,
            b_call_g,
            Op::Call {
                callee: g_ref,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(
            &mut m,
            b_call_g,
            Op::Return {
                value: Some(from_g),
            },
        );
        inst_of(&m, early_s)
    };

    // Seeded caller `a` calls `f()`, causing `(sp_f, Zero)` to summarize `f_early` in Phase 1
    // (with `propagate_zero_to_callee` disabled on `f -> g` by seeding `a` and `g` while
    // we test both `propagate_zero: true` and `false`: with `a` calling `f` and `outer`
    // unseeded calling `f`, let's keep `a` entering `f` with `Zero` while `g` is called
    // via a dynamic/non-zero-propagated edge or `g` seeded with a param fact!).
    let (g2_fn, g2_params) = add_static_fn(&mut m, "g_param_seeded", 1);
    {
        let b = entry_of(&m, g2_fn);
        emit_void(
            &mut m,
            b,
            Op::Return {
                value: Some(g2_params[3]),
            },
        );
    }
    // Wire `f`'s second branch to also call `g2_fn` so `g2_fn`'s param seed
    // (`(Zero, sp_g2, Val(param))`) is NOT entered via `(call_g2, Zero)`!
    let b_f_call = m.func(f_fn).unwrap().blocks[2];
    // Replace the `Return` in `b_f_call` with a call to `g2_fn` + return of `Phi`/add.
    m.blocks[b_f_call.index()].insts.pop();
    let g2_ref = const_value(&mut m, Const::method_ref(g2_fn));
    let dummy_arg = load_number(&mut m, b_f_call, 0.0);
    let from_g2 = emit(
        &mut m,
        b_f_call,
        Op::Call {
            callee: g2_ref,
            this: None,
            args: vec![dummy_arg],
            kind: CallKind::Direct,
        },
    );
    emit_void(
        &mut m,
        b_f_call,
        Op::Return {
            value: Some(from_g2),
        },
    );

    let (a_fn, _) = add_static_fn(&mut m, "a_seeded", 0);
    {
        let b = entry_of(&m, a_fn);
        let f_ref = const_value(&mut m, Const::method_ref(f_fn));
        let _ = emit(
            &mut m,
            b,
            Op::Call {
                callee: f_ref,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let (outer_fn, _) = add_static_fn(&mut m, "outer_unseeded", 0);
    let (outer_res, outer_ret_iid) = {
        let b = entry_of(&m, outer_fn);
        let f_ref = const_value(&mut m, Const::method_ref(f_fn));
        let r = emit(
            &mut m,
            b,
            Op::Call {
                callee: f_ref,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let ret = emit_void(&mut m, b, Op::Return { value: Some(r) });
        (r, ret)
    };

    let _ = g_src_iid;
    let cg = CallGraph::build(&m);
    let prob = TwoPhaseTaintProblem {
        // `a_fn` is seeded with `Zero` (summarizing `(sp_f, Zero) -> f_early` in Phase 1);
        // `g2_fn` is seeded with `Val(g2_params[3])` (returning unbalanced into `f` in Phase 2,
        // which flips `seeded_or_unbalanced[f] = true` and forwards to `outer_fn`!).
        seeds: vec![(a_fn, ValFact::Zero), (g2_fn, ValFact::Val(g2_params[3]))],
        source_insts: HashSet::from([f_early_src_iid]),
        ..TwoPhaseTaintProblem::default()
    };
    let res = IfdsSolver::new(
        &m,
        &prob,
        &cg,
        IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: None,
        },
    )
    .solve();

    assert!(
        res.is_reached(outer_ret_iid, &ValFact::Val(outer_res)),
        "multi-hop unbalanced g2 -> f -> outer must reach unseeded outer even when f had an earlier Phase-1 Zero summary"
    );
}

#[test]
fn step_budget_determinism_and_pruning_hooks() {
    // 4. `step_budget: Some(0)` and `Some(k)` determinism across repeated runs,
    //    exact-convergence `is_capped == false`, and `allow_unbalanced_return` /
    //    `retain_returned_fact` hooks.
    let mut m = mk_module();

    let (g_fn, _) = add_static_fn(&mut m, "g", 0);
    let g_src_iid = {
        let b = entry_of(&m, g_fn);
        let s = load_string(&mut m, b, "secret");
        emit_void(&mut m, b, Op::Return { value: Some(s) });
        inst_of(&m, s)
    };

    let (caller_allow, _) = add_static_fn(&mut m, "caller_allow", 0);
    let (allow_call, allow_res, allow_ret) = {
        let b = entry_of(&m, caller_allow);
        let g_ref = const_value(&mut m, Const::method_ref(g_fn));
        let r = emit(
            &mut m,
            b,
            Op::Call {
                callee: g_ref,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let ret = emit_void(&mut m, b, Op::Return { value: Some(r) });
        (inst_of(&m, r), r, ret)
    };

    let (caller_block_unbal, _) = add_static_fn(&mut m, "caller_block_unbal", 0);
    let (block_unbal_call, block_unbal_res, block_unbal_ret) = {
        let b = entry_of(&m, caller_block_unbal);
        let g_ref = const_value(&mut m, Const::method_ref(g_fn));
        let r = emit(
            &mut m,
            b,
            Op::Call {
                callee: g_ref,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let ret = emit_void(&mut m, b, Op::Return { value: Some(r) });
        (inst_of(&m, r), r, ret)
    };

    let (caller_drop_fact, _) = add_static_fn(&mut m, "caller_drop_fact", 0);
    let (drop_fact_res, drop_fact_ret) = {
        let b = entry_of(&m, caller_drop_fact);
        let g_ref = const_value(&mut m, Const::method_ref(g_fn));
        let r = emit(
            &mut m,
            b,
            Op::Call {
                callee: g_ref,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let ret = emit_void(&mut m, b, Op::Return { value: Some(r) });
        (r, ret)
    };
    let _ = allow_call;

    let cg = CallGraph::build(&m);
    let prob = TwoPhaseTaintProblem {
        seeds: vec![(g_fn, ValFact::Zero)],
        source_insts: HashSet::from([g_src_iid]),
        blocked_unbalanced_call_sites: HashSet::from([block_unbal_call]),
        blocked_returned_vals: HashSet::from([drop_fact_res]),
        ..TwoPhaseTaintProblem::default()
    };

    // (a) Full uncapped run: hooks prune `caller_block_unbal` and `caller_drop_fact`,
    //     while `caller_allow` receives the unbalanced return.
    let full = IfdsSolver::new(
        &m,
        &prob,
        &cg,
        IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: None,
        },
    )
    .solve();
    assert!(!full.is_capped());
    let total_steps = full.steps_taken();
    assert!(total_steps >= 3);
    assert!(full.is_reached(allow_ret, &ValFact::Val(allow_res)));
    assert!(!full.is_reached(block_unbal_ret, &ValFact::Val(block_unbal_res)));
    assert!(!full.is_reached(drop_fact_ret, &ValFact::Val(drop_fact_res)));

    // (b) `step_budget = Some(0)` with non-empty seeds -> `steps_taken == 0`, `is_capped == true`.
    let zero_cap = IfdsSolver::new(
        &m,
        &prob,
        &cg,
        IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: Some(0),
        },
    )
    .solve();
    assert_eq!(zero_cap.steps_taken(), 0);
    assert!(zero_cap.is_capped());

    // (c) `step_budget = Some(total_steps)` (exact convergence) -> `is_capped == false`!
    let exact = IfdsSolver::new(
        &m,
        &prob,
        &cg,
        IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: Some(total_steps),
        },
    )
    .solve();
    assert_eq!(exact.steps_taken(), total_steps);
    assert!(!exact.is_capped());
    assert_eq!(exact.raw_path_edges(), full.raw_path_edges());

    // (d) Mid-run budget `Some(k)` (`1 <= k < total_steps`) is capped and 100% deterministic.
    let mid_budget = total_steps / 2;
    let run1 = IfdsSolver::new(
        &m,
        &prob,
        &cg,
        IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: Some(mid_budget),
        },
    )
    .solve();
    let run2 = IfdsSolver::new(
        &m,
        &prob,
        &cg,
        IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: Some(mid_budget),
        },
    )
    .solve();
    assert!(run1.is_capped());
    assert_eq!(run1.steps_taken(), mid_budget);
    assert_eq!(run1.raw_path_edges(), run2.raw_path_edges());
    assert_eq!(run1.clone().steps_taken(), mid_budget);
    assert!(run1.clone().is_capped());
}

#[test]
fn identity_return_subsumed_by_ctr_eliminates_replay_and_preserves_facts() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    enum StateFact {
        Zero,
        GlobalState,
        Val(ValueId),
    }

    let mut m = mk_module();

    // Shared `log_util(x) { return x; }` called across many seeded callers with
    // `Zero`, `GlobalState`, and `Val(arg)` (covering both `process_exit` incoming
    // fan-out and `process_call` `end_summary` replay).
    let (log_util, log_params) = add_static_fn(&mut m, "log_util", 1);
    {
        let b = entry_of(&m, log_util);
        emit_void(
            &mut m,
            b,
            Op::Return {
                value: Some(log_params[3]),
            },
        );
    }

    // `seed_state_callee() { return; }`: entered via `Zero -> GlobalState` in
    // `call_flow_out` (`d_call = Zero != d_entry = GlobalState`), so its
    // `(GlobalState, ret, GlobalState)` summary MUST NOT be skipped at its call site!
    let (seed_state_callee, _) = add_static_fn(&mut m, "seed_state_callee", 0);
    {
        let b = entry_of(&m, seed_state_callee);
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let mut seeds = Vec::new();
    let mut state_gen_insts = HashSet::new();
    let mut caller_checks = Vec::new();

    for idx in 0..8 {
        let (caller, _) = add_static_fn(&mut m, &format!("caller_{idx}"), 0);
        let b = entry_of(&m, caller);
        let gen_s = load_string(&mut m, b, "init_global_state");
        state_gen_insts.insert(inst_of(&m, gen_s));
        let arg = load_string(&mut m, b, "tainted_arg");
        let lref1 = const_value(&mut m, Const::method_ref(log_util));
        let r1 = emit(
            &mut m,
            b,
            Op::Call {
                callee: lref1,
                this: None,
                args: vec![arg],
                kind: CallKind::Direct,
            },
        );
        let lref2 = const_value(&mut m, Const::method_ref(log_util));
        let r2 = emit(
            &mut m,
            b,
            Op::Call {
                callee: lref2,
                this: None,
                args: vec![r1],
                kind: CallKind::Direct,
            },
        );
        let ret = emit_void(&mut m, b, Op::Return { value: Some(r2) });
        seeds.push((caller, StateFact::Zero));
        caller_checks.push((ret, arg, r2));
    }

    let (non_id_caller, _) = add_static_fn(&mut m, "non_id_caller", 0);
    let non_id_ret = {
        let b = entry_of(&m, non_id_caller);
        let sref = const_value(&mut m, Const::method_ref(seed_state_callee));
        let _ = emit(
            &mut m,
            b,
            Op::Call {
                callee: sref,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None })
    };
    seeds.push((non_id_caller, StateFact::Zero));

    let cg = CallGraph::build(&m);

    struct CtrSubsumedProblem<'a> {
        seeds: Vec<(FuncId, StateFact)>,
        state_gen_insts: HashSet<InstId>,
        seed_state_callee: FuncId,
        subsumed: bool,
        return_evals: &'a AtomicUsize,
    }

    impl IfdsProblem for CtrSubsumedProblem<'_> {
        type Fact = StateFact;

        fn zero(&self) -> StateFact {
            StateFact::Zero
        }

        fn initial_seeds(&self) -> Vec<(FuncId, StateFact)> {
            self.seeds.clone()
        }

        fn is_identity_return_subsumed_by_ctr(
            &self,
            module: &Module,
            _call_site: InstId,
            _callee: FuncId,
            exit: InstId,
            _fact_id: FactId,
            fact: &StateFact,
        ) -> bool {
            if !self.subsumed {
                return false;
            }
            match *fact {
                StateFact::Zero => true,
                StateFact::GlobalState => {
                    matches!(module.inst(exit).map(|i| &i.op), Some(Op::Return { .. }))
                }
                StateFact::Val(_) => false,
            }
        }

        fn normal_flow_out(
            &self,
            module: &Module,
            curr: InstId,
            _succ: InstId,
            _source_id: FactId,
            source: &StateFact,
            out: &mut FlowSink<StateFact>,
        ) {
            match *source {
                StateFact::Zero => {
                    if self.state_gen_insts.contains(&curr) {
                        out.emit(StateFact::GlobalState);
                    }
                    if let Some(inst) = module.inst(curr)
                        && matches!(&inst.op, Op::LoadConst(cid) if matches!(module.consts.get(*cid), Some(Const::String(s)) if module.sym.resolve(*s) == Some("tainted_arg")))
                        && let Some(r) = inst.result
                    {
                        out.emit(StateFact::Val(r));
                    }
                }
                StateFact::GlobalState | StateFact::Val(_) => out.pass_through(),
            }
        }

        fn call_flow_out(
            &self,
            module: &Module,
            call: InstId,
            callee: FuncId,
            _source_id: FactId,
            source: &StateFact,
            out: &mut FlowSink<StateFact>,
        ) {
            match *source {
                StateFact::Zero => {
                    if callee == self.seed_state_callee {
                        out.emit(StateFact::GlobalState);
                    }
                }
                StateFact::GlobalState => out.pass_through(),
                StateFact::Val(v) => {
                    if let Some(Op::Call { args, .. }) = module.inst(call).map(|i| &i.op)
                        && let Some(fd) = module.func(callee)
                    {
                        for (idx, &a) in args.iter().enumerate() {
                            if a == v
                                && let Some(&p) = fd.params.get(3 + idx)
                            {
                                out.emit(StateFact::Val(p));
                            }
                        }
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
            _return_site: Option<InstId>,
            _source_id: FactId,
            source: &StateFact,
            out: &mut FlowSink<StateFact>,
        ) {
            self.return_evals.fetch_add(1, Ordering::Relaxed);
            match *source {
                StateFact::Zero => {}
                StateFact::GlobalState => {
                    if matches!(module.inst(exit).map(|i| &i.op), Some(Op::Return { .. })) {
                        out.pass_through();
                    }
                }
                StateFact::Val(v) => {
                    if let Some(cs) = call_site
                        && let Some(Op::Return { value: Some(rv) }) =
                            module.inst(exit).map(|i| &i.op)
                        && *rv == v
                        && let Some(res) = module.inst(cs).and_then(|i| i.result)
                    {
                        out.emit(StateFact::Val(res));
                    }
                }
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
            if *source != StateFact::Zero {
                out.pass_through();
            }
        }
    }

    let base_evals = AtomicUsize::new(0);
    let res_base = IfdsSolver::new(
        &m,
        &CtrSubsumedProblem {
            seeds: seeds.clone(),
            state_gen_insts: state_gen_insts.clone(),
            seed_state_callee,
            subsumed: false,
            return_evals: &base_evals,
        },
        &cg,
        IfdsConfig::default(),
    )
    .solve();

    let sub_evals = AtomicUsize::new(0);
    let res_sub = IfdsSolver::new(
        &m,
        &CtrSubsumedProblem {
            seeds,
            state_gen_insts,
            seed_state_callee,
            subsumed: true,
            return_evals: &sub_evals,
        },
        &cg,
        IfdsConfig::default(),
    )
    .solve();

    // Every instruction across the entire module retains 100% identical `facts_at` sets!
    for raw in 0..(m.insts.len() as u32) {
        let iid = InstId::new(raw);
        let mut f_base = res_base.facts_at(iid, &StateFact::Zero);
        let mut f_sub = res_sub.facts_at(iid, &StateFact::Zero);
        f_base.sort_by_key(|f| match *f {
            StateFact::Zero => (0u8, 0u32),
            StateFact::GlobalState => (1, 0),
            StateFact::Val(v) => (2, v.raw()),
        });
        f_sub.sort_by_key(|f| match *f {
            StateFact::Zero => (0u8, 0u32),
            StateFact::GlobalState => (1, 0),
            StateFact::Val(v) => (2, v.raw()),
        });
        assert_eq!(f_sub, f_base, "facts mismatch at {iid:?}");
    }

    for &(ret_iid, arg, r2) in &caller_checks {
        assert!(res_sub.is_reached(ret_iid, &StateFact::GlobalState));
        assert!(res_sub.is_reached(ret_iid, &StateFact::Val(arg)));
        assert!(res_sub.is_reached(ret_iid, &StateFact::Val(r2)));
    }
    // Non-identity entry (`Zero -> GlobalState` in `seed_state_callee`) still returns `GlobalState`!
    assert!(res_sub.is_reached(non_id_ret, &StateFact::GlobalState));

    // Subsumed runs 0 identity `Zero`/`GlobalState` `return_flow_out` calls on `log_util`
    // and skips `Zero` on `seed_state_callee` while keeping non-identity `Zero -> GlobalState`
    // (`17` total `return_flow_out` calls vs `50` baseline, saving `33` calls) and eliminating
    // redundant `process_exit` incoming step charges!
    assert_eq!(base_evals.load(Ordering::Relaxed), 50);
    assert_eq!(sub_evals.load(Ordering::Relaxed), 17);
    assert!(
        res_sub.steps_taken() < res_base.steps_taken(),
        "expected subsumed steps ({}) < baseline steps ({})",
        res_sub.steps_taken(),
        res_base.steps_taken()
    );
}

#[test]
fn identity_uncaught_subsumed_by_ctr_and_call_cache_preserve_catch_delivery() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    enum UncFact {
        Zero,
        StateA,
        StateB,
    }

    let mut m = mk_module();

    // 3-deep throwing chain `f1 -> f2 -> f3`, where `f3` throws unprotected!
    let (f3, _) = add_static_fn(&mut m, "f3", 0);
    {
        let b = entry_of(&m, f3);
        let err = load_string(&mut m, b, "boom");
        emit_void(&mut m, b, Op::Throw { value: err });
        emit_void(&mut m, b, Op::Unreachable);
    }
    let (f2, _) = add_static_fn(&mut m, "f2", 0);
    let call_f3 = {
        let b = entry_of(&m, f2);
        let r3 = const_value(&mut m, Const::method_ref(f3));
        let v = emit(
            &mut m,
            b,
            Op::Call {
                callee: r3,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: Some(v) });
        inst_of(&m, v)
    };
    let (f1, _) = add_static_fn(&mut m, "f1", 0);
    let call_f2 = {
        let b = entry_of(&m, f1);
        let r2 = const_value(&mut m, Const::method_ref(f2));
        let v = emit(
            &mut m,
            b,
            Op::Call {
                callee: r2,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: Some(v) });
        inst_of(&m, v)
    };

    // 1. `caller_protected`: creates `Zero -> StateA` AND enters with seeded `StateB`
    //    (exercising `CachedCallSite` reuse across multiple `d1` anchors `(Zero, call_f1, StateA)`
    //    and `(StateB, call_f1, StateA)`), then calls `try { f1() } catch (e) { ... }`.
    let (caller_prot, _) = add_static_fn(&mut m, "caller_protected", 0);
    let (gen_a1_iid, prot_catch_ret) = {
        let b_try = entry_of(&m, caller_prot);
        let b_catch = add_block(&mut m, caller_prot);
        let b_done = add_block(&mut m, caller_prot);
        let ga = load_string(&mut m, b_try, "gen_state_a");
        let r1 = const_value(&mut m, Const::method_ref(f1));
        let _ = emit(
            &mut m,
            b_try,
            Op::Call {
                callee: r1,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_try, Op::Branch { dest: b_done });

        let exc = add_exception_param(&mut m, b_catch);
        let cret = emit_void(&mut m, b_catch, Op::Return { value: None });
        emit_void(&mut m, b_done, Op::Return { value: None });
        link(&mut m, b_try, b_done);
        link(&mut m, b_catch, b_done);
        add_try(&mut m, caller_prot, vec![b_try], b_catch, exc);
        (inst_of(&m, ga), cret)
    };

    // 2. `outer_catcher` calls `mid_creator` inside `try / catch`, where `mid_creator`
    //    creates `Zero -> StateA` (`d1 = Zero != d2 = StateA`) before calling the 3-deep
    //    throwing chain `f1 -> f2 -> f3` unprotected!
    let (mid_creator, _) = add_static_fn(&mut m, "mid_creator", 0);
    let gen_a2_iid = {
        let b = entry_of(&m, mid_creator);
        let ga = load_string(&mut m, b, "gen_state_a");
        let r1 = const_value(&mut m, Const::method_ref(f1));
        let v = emit(
            &mut m,
            b,
            Op::Call {
                callee: r1,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: Some(v) });
        inst_of(&m, ga)
    };
    let (outer_catcher, _) = add_static_fn(&mut m, "outer_catcher", 0);
    let outer_catch_ret = {
        let b_try = entry_of(&m, outer_catcher);
        let b_catch = add_block(&mut m, outer_catcher);
        let b_done = add_block(&mut m, outer_catcher);
        let rm = const_value(&mut m, Const::method_ref(mid_creator));
        let _ = emit(
            &mut m,
            b_try,
            Op::Call {
                callee: rm,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_try, Op::Branch { dest: b_done });
        let exc = add_exception_param(&mut m, b_catch);
        let cret = emit_void(&mut m, b_catch, Op::Return { value: None });
        emit_void(&mut m, b_done, Op::Return { value: None });
        link(&mut m, b_try, b_done);
        link(&mut m, b_catch, b_done);
        add_try(&mut m, outer_catcher, vec![b_try], b_catch, exc);
        cret
    };

    // 3. `root_harness` (`has_uncaught_exit_observers == false`): calls `f1()` unprotected
    //    after generating `StateA`; must suppress all uncaught-exit work in `root_harness`
    //    while keeping its `Op::Return` exit intact.
    let (root_harness, _) = add_static_fn(&mut m, "root_harness", 0);
    let (gen_a3_iid, harness_call_f1, harness_ret) = {
        let b = entry_of(&m, root_harness);
        let ga = load_string(&mut m, b, "gen_state_a");
        let r1 = const_value(&mut m, Const::method_ref(f1));
        let v = emit(
            &mut m,
            b,
            Op::Call {
                callee: r1,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let ret = emit_void(&mut m, b, Op::Return { value: Some(v) });
        (inst_of(&m, ga), inst_of(&m, v), ret)
    };

    let cg = CallGraph::build(&m);
    let gen_insts = HashSet::from([gen_a1_iid, gen_a2_iid, gen_a3_iid]);
    let f_chain_set = HashSet::from([f1, f2, f3]);

    struct UncaughtSubsumedProblem<'a> {
        caller_prot: FuncId,
        outer_catcher: FuncId,
        root_harness: FuncId,
        harness_call_f1: InstId,
        gen_insts: HashSet<InstId>,
        f_chain_set: HashSet<FuncId>,
        opt: bool,
        call_evals: &'a AtomicUsize,
        f_chain_return_evals: &'a AtomicUsize,
        harness_uncaught_evals: &'a AtomicUsize,
    }

    impl IfdsProblem for UncaughtSubsumedProblem<'_> {
        type Fact = UncFact;

        fn zero(&self) -> UncFact {
            UncFact::Zero
        }

        fn initial_seeds(&self) -> Vec<(FuncId, UncFact)> {
            vec![
                (self.caller_prot, UncFact::Zero),
                (self.caller_prot, UncFact::StateB),
                (self.outer_catcher, UncFact::Zero),
                (self.root_harness, UncFact::Zero),
            ]
        }

        fn has_uncaught_exit_observers(&self, func: FuncId) -> bool {
            !self.opt || func != self.root_harness
        }

        fn is_identity_return_subsumed_by_ctr(
            &self,
            module: &Module,
            _call_site: InstId,
            _callee: FuncId,
            exit: InstId,
            _fact_id: FactId,
            fact: &UncFact,
        ) -> bool {
            self.opt
                && (*fact == UncFact::Zero
                    || matches!(module.inst(exit).map(|i| &i.op), Some(Op::Return { .. })))
        }

        fn is_identity_uncaught_subsumed_by_ctr(
            &self,
            module: &Module,
            _call_site: InstId,
            _callee: FuncId,
            exit: InstId,
            _fact_id: FactId,
            fact: &UncFact,
        ) -> bool {
            self.opt
                && *fact != UncFact::Zero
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
            source: &UncFact,
            out: &mut FlowSink<UncFact>,
        ) {
            if self.gen_insts.contains(&curr) && *source != UncFact::StateA {
                // Both `Zero` and `StateB` generate `StateA` so `(call_f1, StateA)`
                // is reached from TWO distinct `d1` anchors (`Zero` and `StateB`)!
                out.emit(UncFact::StateA);
            }
            if *source != UncFact::Zero {
                out.pass_through();
            }
        }

        fn call_flow_out(
            &self,
            _module: &Module,
            _call: InstId,
            _callee: FuncId,
            _source_id: FactId,
            source: &UncFact,
            out: &mut FlowSink<UncFact>,
        ) {
            self.call_evals.fetch_add(1, Ordering::Relaxed);
            if *source != UncFact::Zero {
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
            source: &UncFact,
            out: &mut FlowSink<UncFact>,
        ) {
            if self.f_chain_set.contains(&callee) && *source != UncFact::Zero {
                self.f_chain_return_evals.fetch_add(1, Ordering::Relaxed);
            }
            if *source != UncFact::Zero {
                out.pass_through();
            }
        }

        fn call_to_return_flow_out(
            &self,
            _module: &Module,
            _call: InstId,
            _return_site: InstId,
            _source_id: FactId,
            source: &UncFact,
            out: &mut FlowSink<UncFact>,
        ) {
            if *source != UncFact::Zero {
                out.pass_through();
            }
        }

        fn call_uncaught_exit_flow_out(
            &self,
            module: &Module,
            call_site: InstId,
            _callee: FuncId,
            callee_exit: InstId,
            _source_id: FactId,
            source: &UncFact,
            out: &mut FlowSink<UncFact>,
        ) {
            if call_site == self.harness_call_f1 {
                self.harness_uncaught_evals.fetch_add(1, Ordering::Relaxed);
            }
            if *source != UncFact::Zero
                && matches!(
                    module.inst(callee_exit).map(|i| &i.op),
                    Some(Op::Throw { .. } | Op::Call { .. })
                )
            {
                out.pass_through();
            }
        }
    }

    let base_calls = AtomicUsize::new(0);
    let base_f_ret = AtomicUsize::new(0);
    let base_h_unc = AtomicUsize::new(0);
    let res_base = IfdsSolver::new(
        &m,
        &UncaughtSubsumedProblem {
            caller_prot,
            outer_catcher,
            root_harness,
            harness_call_f1,
            gen_insts: gen_insts.clone(),
            f_chain_set: f_chain_set.clone(),
            opt: false,
            call_evals: &base_calls,
            f_chain_return_evals: &base_f_ret,
            harness_uncaught_evals: &base_h_unc,
        },
        &cg,
        IfdsConfig::default(),
    )
    .solve();

    let opt_calls = AtomicUsize::new(0);
    let opt_f_ret = AtomicUsize::new(0);
    let opt_h_unc = AtomicUsize::new(0);
    let res_opt = IfdsSolver::new(
        &m,
        &UncaughtSubsumedProblem {
            caller_prot,
            outer_catcher,
            root_harness,
            harness_call_f1,
            gen_insts,
            f_chain_set,
            opt: true,
            call_evals: &opt_calls,
            f_chain_return_evals: &opt_f_ret,
            harness_uncaught_evals: &opt_h_unc,
        },
        &cg,
        IfdsConfig::default(),
    )
    .solve();

    // Catch-handler delivery is preserved in BOTH `caller_protected` AND `outer_catcher`
    // (across the 3-deep `mid_creator -> f1 -> f2 -> f3` throwing chain!), and `root_harness`
    // still reaches its `Op::Return` exit!
    assert!(res_opt.is_reached(prot_catch_ret, &UncFact::StateA));
    assert!(res_opt.is_reached(prot_catch_ret, &UncFact::StateB));
    assert!(res_opt.is_reached(outer_catch_ret, &UncFact::StateA));
    assert!(res_opt.is_reached(harness_ret, &UncFact::StateA));
    assert_eq!(
        res_opt.facts_at(prot_catch_ret, &UncFact::Zero),
        res_base.facts_at(prot_catch_ret, &UncFact::Zero),
    );
    assert_eq!(
        res_opt.facts_at(outer_catch_ret, &UncFact::Zero),
        res_base.facts_at(outer_catch_ret, &UncFact::Zero),
    );

    // `return_flow_out` is NEVER invoked on `f1`/`f2`/`f3` for `(d, ep, d)` when enabled!
    let _ = (call_f2, call_f3);
    assert!(base_f_ret.load(Ordering::Relaxed) >= 6);
    assert_eq!(opt_f_ret.load(Ordering::Relaxed), 0);

    // `has_uncaught_exit_observers(root_harness) == false` eliminates 100% of uncaught
    // exit evaluations inside `root_harness`!
    assert!(base_h_unc.load(Ordering::Relaxed) >= 1);
    assert_eq!(opt_h_unc.load(Ordering::Relaxed), 0);

    // `CachedCallSite` evaluates `call_flow_out(call_f1, f1, StateA)` ONCE across both
    // `(Zero, call_f1, StateA)` and `(StateB, call_f1, StateA)` anchors!
    assert_eq!(
        opt_calls.load(Ordering::Relaxed),
        base_calls.load(Ordering::Relaxed)
    );
    assert!(
        res_opt.steps_taken() < res_base.steps_taken(),
        "expected opt steps ({}) < base steps ({})",
        res_opt.steps_taken(),
        res_base.steps_taken()
    );
}

#[test]
fn exit_caller_gate_return_cache_and_two_hit_normal_cache_preserve_exact_results() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    enum CacheFact {
        Zero,
        Val(ValueId),
        SharedToken,
    }

    let mut m = mk_module();

    // `worker(p1, p2, p3, p4, p_exc)`:
    // - creates a callee-local dead fact `dead_local` (never returned or thrown);
    // - merges `p1..p4` into `cur` across 4 distinct `d1` entry anchors (`Val(p1)..Val(p4)`);
    // - returns `cur` on `true` branch and throws `p_exc` on `false` branch
    //   (exercising `can_exit_fact_affect_any_caller` and multi-anchor
    //   `cached_returns` / `return_arena` on both non-empty and cached-`0`
    //   return sites across Phase 1 and Phase 2!).
    let (worker, w_params) = add_static_fn(&mut m, "worker", 5);
    let (dead_local_iid, shared_gen_iid, w_ret_iid, w_throw_iid) = {
        let b_entry = entry_of(&m, worker);
        let b_ret = add_block(&mut m, worker);
        let b_thr = add_block(&mut m, worker);
        let dead_v = load_string(&mut m, b_entry, "dead_local");
        let shared_trigger = load_string(&mut m, b_entry, "gen_shared");
        let m12 = emit(
            &mut m,
            b_entry,
            Op::BinaryOp {
                op: abcd_ir::BinOp::Add,
                left: w_params[3],
                right: w_params[4],
            },
        );
        let m34 = emit(
            &mut m,
            b_entry,
            Op::BinaryOp {
                op: abcd_ir::BinOp::Add,
                left: w_params[5],
                right: w_params[6],
            },
        );
        let mut cur = emit(
            &mut m,
            b_entry,
            Op::BinaryOp {
                op: abcd_ir::BinOp::Add,
                left: m12,
                right: m34,
            },
        );
        for _ in 0..6 {
            cur = emit(&mut m, b_entry, Op::Mov { src: cur });
        }
        let cond = load_number(&mut m, b_entry, 1.0);
        emit_void(
            &mut m,
            b_entry,
            Op::CondBranch {
                cond,
                true_dest: b_ret,
                false_dest: b_thr,
            },
        );
        link(&mut m, b_entry, b_ret);
        link(&mut m, b_entry, b_thr);
        let r_iid = emit_void(&mut m, b_ret, Op::Return { value: Some(cur) });
        let t_iid = emit_void(&mut m, b_thr, Op::Throw { value: w_params[7] });
        emit_void(&mut m, b_thr, Op::Unreachable);
        (
            inst_of(&m, dead_v),
            inst_of(&m, shared_trigger),
            r_iid,
            t_iid,
        )
    };

    // 4 seeded callers (`caller_0 .. caller_3`) each calling `worker(s1..s4, s_exc)` inside
    // `try / catch`, PLUS 1 unseeded caller (`caller_4`) exercising Phase-2
    // unbalanced return replay from `cached_returns`!
    let mut seeds = vec![(worker, CacheFact::Zero)];
    let mut src_insts = HashSet::from([dead_local_iid]);
    let mut check_points = Vec::new();

    for idx in 0..5 {
        let (caller, _) = add_static_fn(&mut m, &format!("caller_{idx}"), 0);
        let b_try = entry_of(&m, caller);
        let b_catch = add_block(&mut m, caller);
        let b_done = add_block(&mut m, caller);
        let s1 = load_string(&mut m, b_try, "arg1");
        let s2 = load_string(&mut m, b_try, "arg2");
        let s3 = load_string(&mut m, b_try, "arg3");
        let s4 = load_string(&mut m, b_try, "arg4");
        let s_exc = load_string(&mut m, b_try, "arg_exc");
        if idx < 4 {
            for s in [s1, s2, s3, s4, s_exc] {
                src_insts.insert(inst_of(&m, s));
            }
            seeds.push((caller, CacheFact::Zero));
            seeds.push((caller, CacheFact::SharedToken));
        }
        let wref = const_value(&mut m, Const::method_ref(worker));
        let res = emit(
            &mut m,
            b_try,
            Op::Call {
                callee: wref,
                this: None,
                args: vec![s1, s2, s3, s4, s_exc],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_try, Op::Branch { dest: b_done });

        let exc = add_exception_param(&mut m, b_catch);
        let catch_mov = emit(&mut m, b_catch, Op::Mov { src: exc });
        let catch_br = emit_void(&mut m, b_catch, Op::Branch { dest: b_done });

        let done_ret = emit_void(&mut m, b_done, Op::Return { value: Some(res) });
        link(&mut m, b_try, b_done);
        link(&mut m, b_catch, b_done);
        add_try(&mut m, caller, vec![b_try], b_catch, exc);
        check_points.push((idx < 4, done_ret, res, catch_br, catch_mov));
    }

    let cg = CallGraph::build(&m);

    struct CacheVerifyProblem<'a> {
        seeds: Vec<(FuncId, CacheFact)>,
        src_insts: HashSet<InstId>,
        shared_gen_iid: InstId,
        dead_local_val: ValueId,
        gate_dead_exits: bool,
        return_evals: &'a AtomicUsize,
    }

    impl IfdsProblem for CacheVerifyProblem<'_> {
        type Fact = CacheFact;

        fn zero(&self) -> CacheFact {
            CacheFact::Zero
        }

        fn initial_seeds(&self) -> Vec<(FuncId, CacheFact)> {
            self.seeds.clone()
        }

        fn can_exit_fact_affect_any_caller(
            &self,
            module: &Module,
            _callee: FuncId,
            exit: InstId,
            _fact_id: FactId,
            fact: &CacheFact,
        ) -> bool {
            if !self.gate_dead_exits {
                return true;
            }
            match *fact {
                CacheFact::Zero => false,
                CacheFact::SharedToken => true,
                CacheFact::Val(v) => {
                    if v == self.dead_local_val {
                        return false;
                    }
                    matches!(
                        module.inst(exit).map(|i| &i.op),
                        Some(Op::Return { value: Some(rv) }) if *rv == v
                    ) || matches!(
                        module.inst(exit).map(|i| &i.op),
                        Some(Op::Throw { value }) if *value == v
                    )
                }
            }
        }

        fn normal_flow_out(
            &self,
            module: &Module,
            curr: InstId,
            _succ: InstId,
            _source_id: FactId,
            source: &CacheFact,
            out: &mut FlowSink<CacheFact>,
        ) {
            let Some(inst) = module.inst(curr) else {
                return;
            };
            match *source {
                CacheFact::Zero => {
                    if curr == self.shared_gen_iid {
                        out.emit(CacheFact::SharedToken);
                    }
                    if self.src_insts.contains(&curr)
                        && let Some(r) = inst.result
                    {
                        out.emit(CacheFact::Val(r));
                    }
                }
                CacheFact::SharedToken => out.pass_through(),
                CacheFact::Val(v) => {
                    out.pass_through();
                    if inst.op.has_operand(v)
                        && let Some(r) = inst.result
                    {
                        out.emit(CacheFact::Val(r));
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
            source: &CacheFact,
            out: &mut FlowSink<CacheFact>,
        ) {
            match *source {
                CacheFact::Zero => {}
                CacheFact::SharedToken => out.pass_through(),
                CacheFact::Val(v) => {
                    if let Some(Op::Call { args, .. }) = module.inst(call).map(|i| &i.op)
                        && let Some(fd) = module.func(callee)
                    {
                        for (i, &a) in args.iter().enumerate() {
                            if a == v
                                && let Some(&p) = fd.params.get(3 + i)
                            {
                                out.emit(CacheFact::Val(p));
                            }
                        }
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
            source: &CacheFact,
            out: &mut FlowSink<CacheFact>,
        ) {
            self.return_evals.fetch_add(1, Ordering::Relaxed);
            match *source {
                CacheFact::Zero => {}
                CacheFact::SharedToken => out.pass_through(),
                CacheFact::Val(v) => {
                    let Some(cs) = call_site else {
                        return;
                    };
                    let Some(rs) = return_site else {
                        return;
                    };
                    let is_catch = module.inst(rs).is_some_and(|ri| {
                        let b = ri.block;
                        module.functions.iter().any(|fd| {
                            fd.try_regions
                                .iter()
                                .any(|tr| tr.catches.iter().any(|c| c.handler == b))
                        })
                    });
                    match module.inst(exit).map(|i| &i.op) {
                        Some(Op::Return { value: Some(rv) }) if !is_catch && *rv == v => {
                            if let Some(res) = module.inst(cs).and_then(|i| i.result) {
                                out.emit(CacheFact::Val(res));
                            }
                        }
                        Some(Op::Throw { value }) if is_catch && *value == v => {
                            let rs_bb = module.inst(rs).unwrap().block;
                            for fd in &module.functions {
                                for tr in &fd.try_regions {
                                    for c in &tr.catches {
                                        if c.handler == rs_bb {
                                            out.emit(CacheFact::Val(c.exception));
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        fn call_to_return_flow_out(
            &self,
            _module: &Module,
            _call: InstId,
            _return_site: InstId,
            _source_id: FactId,
            source: &CacheFact,
            out: &mut FlowSink<CacheFact>,
        ) {
            if *source != CacheFact::Zero {
                out.pass_through();
            }
        }
    }

    let dead_local_val = m.inst(dead_local_iid).unwrap().result.unwrap();
    let cfg = IfdsConfig {
        follow_returns_past_seeds: true,
        step_budget: None,
    };

    let un_ret = AtomicUsize::new(0);
    let res_ungated = IfdsSolver::new(
        &m,
        &CacheVerifyProblem {
            seeds: seeds.clone(),
            src_insts: src_insts.clone(),
            shared_gen_iid,
            dead_local_val,
            gate_dead_exits: false,
            return_evals: &un_ret,
        },
        &cg,
        cfg,
    )
    .solve();

    let gt_ret = AtomicUsize::new(0);
    let res_gated = IfdsSolver::new(
        &m,
        &CacheVerifyProblem {
            seeds: seeds.clone(),
            src_insts: src_insts.clone(),
            shared_gen_iid,
            dead_local_val,
            gate_dead_exits: true,
            return_evals: &gt_ret,
        },
        &cg,
        cfg,
    )
    .solve();

    // Repeat run to assert bit-exact `N20` determinism of `raw_path_edges`.
    let gt_ret2 = AtomicUsize::new(0);
    let res_gated2 = IfdsSolver::new(
        &m,
        &CacheVerifyProblem {
            seeds,
            src_insts,
            shared_gen_iid,
            dead_local_val,
            gate_dead_exits: true,
            return_evals: &gt_ret2,
        },
        &cg,
        cfg,
    )
    .solve();
    assert_eq!(res_gated.raw_path_edges(), res_gated2.raw_path_edges());

    let _ = (w_ret_iid, w_throw_iid);
    // Non-zero `facts_at` at every instruction across the entire module is 100% identical!
    for raw in 0..(m.insts.len() as u32) {
        let iid = InstId::new(raw);
        let mut f_u = res_ungated.facts_at(iid, &CacheFact::Zero);
        let mut f_g = res_gated.facts_at(iid, &CacheFact::Zero);
        let key = |f: &CacheFact| match *f {
            CacheFact::Zero => (0u8, 0u32),
            CacheFact::SharedToken => (1, 0),
            CacheFact::Val(v) => (2, v.raw()),
        };
        f_u.sort_by_key(key);
        f_g.sort_by_key(key);
        assert_eq!(f_g, f_u, "facts mismatch at {iid:?}");
    }

    for &(is_seeded_caller, done_ret, res_v, catch_iid, catch_v) in &check_points {
        // Every caller (including unseeded Phase-2 caller!) receives `SharedToken`!
        assert!(res_gated.is_reached(done_ret, &CacheFact::SharedToken));
        if is_seeded_caller {
            assert!(res_gated.is_reached(done_ret, &CacheFact::Val(res_v)));
            assert!(res_gated.is_reached(catch_iid, &CacheFact::Val(catch_v)));
        }
    }

    // `can_exit_fact_affect_any_caller` prunes dead `(exit, dead_local)` / `(exit, Zero)`
    // summaries before `end_summary` / caller replay, strictly reducing `return_evals`!
    assert!(
        gt_ret.load(Ordering::Relaxed) < un_ret.load(Ordering::Relaxed),
        "expected gated return_evals ({}) < ungated return_evals ({})",
        gt_ret.load(Ordering::Relaxed),
        un_ret.load(Ordering::Relaxed)
    );
}

#[test]
fn unbalanced_return_continues_past_caller_when_ctr_bypass_already_propagated_fact() {
    // Regression test for Phase-2 unbalanced-return chaining (`S6`):
    // - `U` (unseeded) calls `M` at `cs_um`;
    // - `R` (seeded with `Zero`) calls `M` at `cs_rm` (`propagate_zero_to_callee == true`),
    //   so `M` is balanced-entered from `R` in Phase 1 (`seeded_or_unbalanced[M] == false`);
    // - Inside `M`, `Token` is generated before `cs_ml` (`M -> L`), bypassed across `cs_ml`
    //   via `call_to_return_flow_out` in Phase 1 (populating `(Zero, ret_ml, Token)` and
    //   `end_summary[(sp_M, Zero)] = {(ret_M, Token)}`), while `propagate_zero_to_callee`
    //   at `cs_ml` is `false`;
    // - `L` is seeded at entry, generates `Token`, and returns `Token` unbalanced to `M`
    //   in Phase 2. Even though `(Zero, ret_ml, Token)` is ALREADY in `path_edge` (so
    //   `self.propagate` returns `false`), `M` genuinely received an unbalanced return from
    //   `L` and MUST mark `seeded_or_unbalanced[M] = true`, forwarding `(M, ret_M, Token)`
    //   past `M` to unseeded caller `U`!
    let mut m = mk_module();
    let u_fn = add_func(&mut m);
    let r_fn = add_func(&mut m);
    let m_fn = add_func(&mut m);
    let l_fn = add_func(&mut m);

    let u_done = {
        let b = entry_of(&m, u_fn);
        let mref = const_value(&mut m, Const::method_ref(m_fn));
        let res = emit(
            &mut m,
            b,
            Op::Call {
                callee: mref,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: Some(res) })
    };

    {
        let b = entry_of(&m, r_fn);
        let mref = const_value(&mut m, Const::method_ref(m_fn));
        let _ = emit(
            &mut m,
            b,
            Op::Call {
                callee: mref,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let (m_gen_iid, cs_ml) = {
        let b = entry_of(&m, m_fn);
        let gen_v = load_number(&mut m, b, 1.0);
        let gen_iid = match m.value(gen_v).unwrap().def {
            ValueDef::Inst(i) => i,
            _ => unreachable!(),
        };
        let lref = const_value(&mut m, Const::method_ref(l_fn));
        let res = emit(
            &mut m,
            b,
            Op::Call {
                callee: lref,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let cs = match m.value(res).unwrap().def {
            ValueDef::Inst(i) => i,
            _ => unreachable!(),
        };
        emit_void(&mut m, b, Op::Return { value: Some(res) });
        (gen_iid, cs)
    };

    {
        let b = entry_of(&m, l_fn);
        let v = load_number(&mut m, b, 2.0);
        emit_void(&mut m, b, Op::Return { value: Some(v) });
    }

    let cg = CallGraph::build(&m);

    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    enum ChainFact {
        Zero,
        Token,
    }

    struct CtrShadowUnbalancedProblem {
        r_fn: FuncId,
        l_fn: FuncId,
        m_gen_iid: InstId,
        cs_ml: InstId,
    }

    impl IfdsProblem for CtrShadowUnbalancedProblem {
        type Fact = ChainFact;

        fn zero(&self) -> ChainFact {
            ChainFact::Zero
        }

        fn initial_seeds(&self) -> Vec<(FuncId, ChainFact)> {
            vec![(self.r_fn, ChainFact::Zero), (self.l_fn, ChainFact::Token)]
        }

        fn propagate_zero_to_callee(&self, call: InstId, _callee: FuncId) -> bool {
            call != self.cs_ml
        }

        fn normal_flow_out(
            &self,
            _module: &Module,
            curr: InstId,
            _succ: InstId,
            _source_id: FactId,
            source: &ChainFact,
            out: &mut FlowSink<ChainFact>,
        ) {
            out.pass_through();
            if *source == ChainFact::Zero && curr == self.m_gen_iid {
                out.emit(ChainFact::Token);
            }
        }

        fn call_flow_out(
            &self,
            _module: &Module,
            _call: InstId,
            _callee: FuncId,
            _source_id: FactId,
            _source: &ChainFact,
            _out: &mut FlowSink<ChainFact>,
        ) {
        }

        fn return_flow_out(
            &self,
            _module: &Module,
            _call_site: Option<InstId>,
            _callee: FuncId,
            _exit: InstId,
            _return_site: Option<InstId>,
            _source_id: FactId,
            source: &ChainFact,
            out: &mut FlowSink<ChainFact>,
        ) {
            if *source == ChainFact::Token {
                out.emit(ChainFact::Token);
            }
        }

        fn call_to_return_flow_out(
            &self,
            _module: &Module,
            _call: InstId,
            _return_site: InstId,
            _source_id: FactId,
            source: &ChainFact,
            out: &mut FlowSink<ChainFact>,
        ) {
            if *source != ChainFact::Zero {
                out.pass_through();
            }
        }
    }

    let res = IfdsSolver::new(
        &m,
        &CtrShadowUnbalancedProblem {
            r_fn,
            l_fn,
            m_gen_iid,
            cs_ml,
        },
        &cg,
        IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: None,
        },
    )
    .solve();

    assert!(
        res.is_reached(u_done, &ChainFact::Token),
        "unseeded caller U must receive Token via L -> M -> U unbalanced return even when M already had Token via Phase-1 CTR bypass"
    );
}
