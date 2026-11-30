//! Wave 23 & Wave 24 interprocedural IFDS tests (`#99`, `N20`) for:
//! - Zero-copy single-contributor `join_site_and_exit` (`propagate_vid_from_vid`
//!   and `propagate_uncaught_from_vid`, plus `UncaughtOnlyCache::Other` and
//!   `use_all_ca` uncaught unwinding),
//! - Multi-contributor `WordAcc` + `DeltaScratch` joins across `Inline`,
//!   `Spilled`, and `Dense` (> `128`-block) `AnchorId` sets,
//! - Per-`(callee, d3_aid)` inverted-index `process_site_replay`
//!   (`collect_matching_settled_exits` single-`d3` fast path and multi-`d3`
//!   `seen_words` deduplication + ascending `ExitVId` order),
//! - Per-`(callee, d3_aid)` inverted-index `process_exit_vid`
//!   (`collect_matching_callee_sites` `<= 8` fast path, `> 8` single-`d3` fast
//!   path, and multi-`d3` `seen_words` deduplication + ascending `CallSiteId`
//!   order) and single-lookup `cached_uncaught_only` dispatch.

use std::collections::BTreeSet;

use super::factored_tests::reference_two_phase_rhs;
use super::*;
use crate::callgraph::CallGraph;
use crate::testutil::*;
use abcd_ir::{BlockId, CallKind, Const, Modifiers, Op, ValueDef, ValueId};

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
fn wave23_single_and_multi_contributor_joins_and_inverted_index_site_replay() {
    // Topology:
    //   `root` (seeded `Zero`) generates `Anchor(0..220)` (spanning 4+ `64`-bit words) and
    //   calls `mid()` with all `Anchor(k)`.
    //   Inside `mid(cond)`:
    //     - Fast branch (`b_fast`) immediately enters `callee()` with `Anchor(0..10)` (via
    //       `EntrySingle`, `EntryMulti`, `EntryThrow`, and `EntryDead0..7`) so `callee`'s
    //       multiple `Op::Return` and `Op::Throw` `ExitVId`s settle FIRST!
    //     - Slow multi-hop chain (`b_slow1 -> b_slow2 -> b_slow3 -> b_join`) delivers the
    //       remaining `Anchor(10..220)` onto the SAME call site in `b_join` AFTER `callee`
    //       exits have already settled — forcing `notify_call_delta` -> `process_site_replay`
    //       (`collect_matching_settled_exits` for both `pending_d3s.len() == 1` and `>= 2`)!
    //     - At `call_callee` in `b_join`:
    //       * `EntrySingle` receives flow from ONLY ONE caller fact (`LocalSingle`), exercising
    //         the `!multi_used` zero-copy `propagate_vid_from_vid` & `propagate_uncaught_from_vid`
    //         fast path (while `site.d3_set` also holds `EntryMulti`/`EntryDead*`, so `!use_all_ca`!).
    //       * `EntryMulti` receives non-identity `call_flow` from 4 distinct caller facts
    //         (`LocalPart(0..4)`), each carrying a disjoint slice of `AnchorId`s (plus late
    //         arrivals), exercising `multi_used = true` (`WordAcc::or_bitset` + `drain_into_scratch`)
    //         on both normal `ret_vids` and uncaught `unc_vids`!
    //   `unbal_caller` (unseeded) calls `root()` without a catch handler to verify Phase-2
    //   unbalanced `ZERO_ANCHOR_ID` propagation across `propagate_uncaught_from_vid` and
    //   `propagate_uncaught_site_all_ca`.
    let mut m = mk_module();

    // `callee` has 3 distinct exits: `ret_a`, `ret_b`, and uncaught `throw_c`.
    let (callee, c_params) = add_static_fn(&mut m, "w23_callee", 2);
    let (callee_ret_a, callee_ret_b, callee_throw_c) = {
        let b_entry = entry_of(&m, callee);
        let b_ra = add_block(&mut m, callee);
        let b_branch2 = add_block(&mut m, callee);
        let b_rb = add_block(&mut m, callee);
        let b_th = add_block(&mut m, callee);

        emit_void(
            &mut m,
            b_entry,
            Op::CondBranch {
                cond: c_params[3],
                true_dest: b_ra,
                false_dest: b_branch2,
            },
        );
        link(&mut m, b_entry, b_ra);
        link(&mut m, b_entry, b_branch2);

        emit_void(
            &mut m,
            b_branch2,
            Op::CondBranch {
                cond: c_params[4],
                true_dest: b_rb,
                false_dest: b_th,
            },
        );
        link(&mut m, b_branch2, b_rb);
        link(&mut m, b_branch2, b_th);

        let va = load_number(&mut m, b_ra, 1.0);
        let ra = emit_void(&mut m, b_ra, Op::Return { value: Some(va) });
        let vb = load_number(&mut m, b_rb, 2.0);
        let rb = emit_void(&mut m, b_rb, Op::Return { value: Some(vb) });
        let vc = load_number(&mut m, b_th, 3.0);
        let tc = emit_void(&mut m, b_th, Op::Throw { value: vc });
        (ra, rb, tc)
    };

    // `mid` splits into a 1-step fast arm (`Anchor(0..10)`) and a 4-hop slow chain
    // (`Anchor(10..220)`) that reconverge before `call_callee` (unprotected, so uncaught
    // throws unwind out of `mid` to `root`!) AND a second protected `try { callee() } catch`
    // call site where every `d3` is active (`use_all_ca == true`!).
    let (mid, m_params) = add_static_fn(&mut m, "w23_mid", 1);
    let (
        mid_fast_gate,
        mid_slow_gate,
        mid_split_single,
        mid_split_multi,
        mid_call_main,
        mid_after_main,
        mid_call_all_ca,
    ) = {
        let b_entry = entry_of(&m, mid);
        let b_fast = add_block(&mut m, mid);
        let b_s1 = add_block(&mut m, mid);
        let b_s2 = add_block(&mut m, mid);
        let b_s3 = add_block(&mut m, mid);
        let b_s4 = add_block(&mut m, mid);
        let b_join = add_block(&mut m, mid);

        emit_void(
            &mut m,
            b_entry,
            Op::CondBranch {
                cond: m_params[3],
                true_dest: b_fast,
                false_dest: b_s1,
            },
        );
        link(&mut m, b_entry, b_fast);
        link(&mut m, b_entry, b_s1);

        let fg_v = load_number(&mut m, b_fast, 10.0);
        emit_void(&mut m, b_fast, Op::Branch { dest: b_join });
        link(&mut m, b_fast, b_join);

        let sg_v = load_number(&mut m, b_s1, 20.0);
        emit_void(&mut m, b_s1, Op::Branch { dest: b_s2 });
        link(&mut m, b_s1, b_s2);
        let _ = load_number(&mut m, b_s2, 21.0);
        emit_void(&mut m, b_s2, Op::Branch { dest: b_s3 });
        link(&mut m, b_s2, b_s3);
        let _ = load_number(&mut m, b_s3, 22.0);
        emit_void(&mut m, b_s3, Op::Branch { dest: b_s4 });
        link(&mut m, b_s3, b_s4);
        let _ = load_number(&mut m, b_s4, 23.0);
        emit_void(&mut m, b_s4, Op::Branch { dest: b_join });
        link(&mut m, b_s4, b_join);

        let sp_single = alloc_object(&mut m, b_join);
        let sp_multi = alloc_object(&mut m, b_join);
        let cref = const_value(&mut m, Const::method_ref(callee));
        let c_main = emit(
            &mut m,
            b_join,
            Op::Call {
                callee: cref,
                this: None,
                args: vec![m_params[3], m_params[3]],
                kind: CallKind::Direct,
            },
        );
        let after_main = load_number(&mut m, b_join, 55.0);
        let c_all = emit(
            &mut m,
            b_join,
            Op::Call {
                callee: cref,
                this: None,
                args: vec![m_params[3], m_params[3]],
                kind: CallKind::Direct,
            },
        );
        emit_void(
            &mut m,
            b_join,
            Op::Return {
                value: Some(after_main),
            },
        );
        (
            inst_of(&m, fg_v),
            inst_of(&m, sg_v),
            inst_of(&m, sp_single),
            inst_of(&m, sp_multi),
            inst_of(&m, c_main),
            inst_of(&m, after_main),
            inst_of(&m, c_all),
        )
    };

    let (root, _) = add_static_fn(&mut m, "w23_root", 0);
    let (root_seed_iid, root_catch_probe) = {
        let b_try = entry_of(&m, root);
        let b_catch = add_block(&mut m, root);
        let b_done = add_block(&mut m, root);
        let exc = add_exception_param(&mut m, b_catch);
        add_try(&mut m, root, vec![b_try], b_catch, exc);

        let sv = alloc_object(&mut m, b_try);
        let mref = const_value(&mut m, Const::method_ref(mid));
        let arg = load_number(&mut m, b_try, 1.0);
        let _ = emit(
            &mut m,
            b_try,
            Op::Call {
                callee: mref,
                this: None,
                args: vec![arg],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_try, Op::Branch { dest: b_done });
        link(&mut m, b_try, b_done);

        let cprobe = load_number(&mut m, b_catch, 88.0);
        emit_void(&mut m, b_catch, Op::Branch { dest: b_done });
        link(&mut m, b_catch, b_done);

        // Also an unprotected call so uncaught facts unwind out of `root` into `unbal_caller`!
        let arg2 = load_number(&mut m, b_done, 2.0);
        let _ = emit(
            &mut m,
            b_done,
            Op::Call {
                callee: mref,
                this: None,
                args: vec![arg2],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_done, Op::Return { value: None });
        (inst_of(&m, sv), inst_of(&m, cprobe))
    };

    let (unbal_caller, _) = add_static_fn(&mut m, "w23_unbal_caller", 0);
    let unbal_catch_probe = {
        let b_try = entry_of(&m, unbal_caller);
        let b_catch = add_block(&mut m, unbal_caller);
        let b_done = add_block(&mut m, unbal_caller);
        let exc = add_exception_param(&mut m, b_catch);
        add_try(&mut m, unbal_caller, vec![b_try], b_catch, exc);

        let rref = const_value(&mut m, Const::method_ref(root));
        let _ = emit(
            &mut m,
            b_try,
            Op::Call {
                callee: rref,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_try, Op::Branch { dest: b_done });
        link(&mut m, b_try, b_done);
        let uprobe = load_number(&mut m, b_catch, 99.0);
        emit_void(&mut m, b_catch, Op::Branch { dest: b_done });
        link(&mut m, b_catch, b_done);
        emit_void(&mut m, b_done, Op::Return { value: None });
        (b_catch, inst_of(&m, uprobe))
    };

    let root_catch_block = m.inst(root_catch_probe).unwrap().block;
    let catch_blocks: BTreeSet<BlockId> = [root_catch_block, unbal_catch_probe.0]
        .into_iter()
        .collect();
    let cg = CallGraph::build(&m);

    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
    enum W23Fact {
        Zero,
        Anchor(u16),
        LocalSingle,
        LocalSingleDup,
        LocalPart(u8),
        EntrySingle,
        EntryMulti,
        EntryDead(u8),
        EntryAllCa,
        RetSingleA,
        RetMultiB,
        RetAllCa,
        UncSingle,
        UncMulti,
        UncOtherFromId,
    }

    struct W23Problem {
        root: FuncId,
        root_seed_iid: InstId,
        mid: FuncId,
        mid_fast_gate: InstId,
        mid_slow_gate: InstId,
        mid_split_single: InstId,
        mid_split_multi: InstId,
        mid_call_main: InstId,
        mid_call_all_ca: InstId,
        callee: FuncId,
        callee_ret_a: InstId,
        callee_ret_b: InstId,
        callee_throw_c: InstId,
        catch_blocks: BTreeSet<BlockId>,
    }

    impl IfdsProblem for W23Problem {
        type Fact = W23Fact;

        fn zero(&self) -> W23Fact {
            W23Fact::Zero
        }

        fn initial_seeds(&self) -> Vec<(FuncId, W23Fact)> {
            vec![(self.root, W23Fact::Zero)]
        }

        fn is_identity_uncaught_subsumed_by_ctr(
            &self,
            _module: &Module,
            call_site: InstId,
            callee: FuncId,
            callee_exit: InstId,
            _fact_id: FactId,
            fact: &W23Fact,
        ) -> bool {
            // Exercise `UncaughtOnlyCache::Other` (`propagate_uncaught_from_vid` without scratch clone)
            // when `EntrySingle` also passes as an identity fact at `mid_call_main`!
            call_site == self.mid_call_main
                && callee == self.callee
                && callee_exit == self.callee_throw_c
                && *fact == W23Fact::EntrySingle
        }

        fn normal_flow_out(
            &self,
            _module: &Module,
            curr: InstId,
            _succ: InstId,
            _source_id: FactId,
            source: &W23Fact,
            out: &mut FlowSink<W23Fact>,
        ) {
            match *source {
                W23Fact::Zero => {
                    out.pass_through();
                    if curr == self.root_seed_iid {
                        for k in 0..220u16 {
                            out.emit(W23Fact::Anchor(k));
                        }
                    } else if curr == self.mid_split_single {
                        out.emit(W23Fact::EntryAllCa);
                    }
                }
                W23Fact::Anchor(k) => {
                    if curr == self.mid_fast_gate {
                        if k < 10 {
                            out.pass_through();
                        }
                    } else if curr == self.mid_slow_gate {
                        if k >= 10 {
                            out.pass_through();
                        }
                    } else if curr == self.mid_split_single {
                        out.pass_through();
                        if k < 150 {
                            out.emit(W23Fact::LocalSingle);
                            out.emit(W23Fact::EntrySingle);
                        }
                    } else if curr == self.mid_split_multi {
                        // Partition anchors across 4 distinct caller facts + overlapping ranges!
                        let bucket = (k % 4) as u8;
                        out.emit(W23Fact::LocalPart(bucket));
                        if k % 7 == 0 {
                            out.emit(W23Fact::LocalPart((bucket + 1) & 3));
                        }
                        if k < 8 {
                            out.emit(W23Fact::LocalSingleDup);
                        }
                    } else {
                        out.pass_through();
                    }
                }
                _ => out.pass_through(),
            }
        }

        fn call_flow_out(
            &self,
            _module: &Module,
            call: InstId,
            callee: FuncId,
            _source_id: FactId,
            source: &W23Fact,
            out: &mut FlowSink<W23Fact>,
        ) {
            if callee == self.mid {
                if matches!(source, W23Fact::Zero | W23Fact::Anchor(_)) {
                    out.pass_through();
                }
                return;
            }
            if callee == self.callee && call == self.mid_call_main {
                match *source {
                    W23Fact::LocalSingle => {
                        out.emit(W23Fact::EntrySingle);
                        for d in 0..6u8 {
                            out.emit(W23Fact::EntryDead(d));
                        }
                    }
                    W23Fact::EntrySingle => {
                        // Identity entry so `UncaughtOnlyCache::Other` fires on `callee_throw_c`!
                        out.pass_through();
                    }
                    W23Fact::LocalSingleDup => {}
                    W23Fact::LocalPart(_) => {
                        out.emit(W23Fact::EntryMulti);
                    }
                    _ => {}
                }
            } else if callee == self.callee && call == self.mid_call_all_ca {
                // Only `EntryAllCa` enters `mid_call_all_ca` (and `Zero` is suppressed below),
                // so `site.d3_set == {EntryAllCa}` -> `use_all_ca == true`!
                if matches!(source, W23Fact::EntryAllCa | W23Fact::RetMultiB) {
                    out.emit(W23Fact::EntryAllCa);
                }
            }
        }

        fn propagate_zero_to_callee(&self, call: InstId, callee: FuncId) -> bool {
            !(callee == self.callee && (call == self.mid_call_main || call == self.mid_call_all_ca))
        }

        fn return_flow_out(
            &self,
            module: &Module,
            _call_site: Option<InstId>,
            callee: FuncId,
            exit: InstId,
            return_site: Option<InstId>,
            _source_id: FactId,
            source: &W23Fact,
            out: &mut FlowSink<W23Fact>,
        ) {
            let is_catch = return_site
                .and_then(|rs| module.inst(rs).map(|i| i.block))
                .is_some_and(|b| self.catch_blocks.contains(&b));
            if callee == self.callee {
                match (*source, exit) {
                    (W23Fact::EntrySingle, e) if e == self.callee_ret_a && !is_catch => {
                        out.emit(W23Fact::RetSingleA);
                    }
                    // Identity `EntrySingle` on `callee_throw_c`: `call_to_return` already
                    // passes `EntrySingle` through, so catch/normal return flow is subsumed!
                    (W23Fact::EntryMulti, e) if e == self.callee_ret_b && !is_catch => {
                        out.emit(W23Fact::RetMultiB);
                    }
                    (W23Fact::EntryAllCa, e) if e == self.callee_ret_a && !is_catch => {
                        out.emit(W23Fact::RetAllCa);
                    }
                    _ => {}
                }
                return;
            }
            // Propagate uncaught-derived facts into `root` / `unbal_caller` catch blocks,
            // and normal facts across normal returns.
            let is_ret = matches!(module.inst(exit).map(|i| &i.op), Some(Op::Return { .. }));
            match *source {
                W23Fact::RetSingleA | W23Fact::RetMultiB | W23Fact::RetAllCa
                    if is_ret && !is_catch =>
                {
                    out.pass_through();
                }
                W23Fact::UncSingle
                | W23Fact::UncMulti
                | W23Fact::UncOtherFromId
                | W23Fact::EntryAllCa
                    if !is_ret && is_catch =>
                {
                    out.pass_through();
                }
                _ => {}
            }
        }

        fn call_uncaught_exit_flow_out(
            &self,
            _module: &Module,
            _call_site: InstId,
            callee: FuncId,
            callee_exit: InstId,
            _source_id: FactId,
            source: &W23Fact,
            out: &mut FlowSink<W23Fact>,
        ) {
            if callee == self.callee && callee_exit == self.callee_throw_c {
                match *source {
                    W23Fact::EntrySingle => {
                        out.pass_through();
                        out.emit(W23Fact::UncSingle);
                        out.emit(W23Fact::UncOtherFromId);
                    }
                    W23Fact::EntryMulti => {
                        out.emit(W23Fact::UncMulti);
                    }
                    W23Fact::EntryAllCa => {
                        out.pass_through();
                    }
                    _ => {}
                }
            } else if matches!(
                *source,
                W23Fact::UncSingle
                    | W23Fact::UncMulti
                    | W23Fact::UncOtherFromId
                    | W23Fact::EntryAllCa
            ) {
                out.pass_through();
            }
        }

        fn call_to_return_flow_out(
            &self,
            _module: &Module,
            _call: InstId,
            _return_site: InstId,
            _source_id: FactId,
            source: &W23Fact,
            out: &mut FlowSink<W23Fact>,
        ) {
            if matches!(
                *source,
                W23Fact::Zero | W23Fact::Anchor(_) | W23Fact::EntrySingle
            ) {
                out.pass_through();
            }
        }
    }

    let cfg = IfdsConfig {
        follow_returns_past_seeds: true,
        step_budget: None,
    };
    let prob = W23Problem {
        root,
        root_seed_iid,
        mid,
        mid_fast_gate,
        mid_slow_gate,
        mid_split_single,
        mid_split_multi,
        mid_call_main,
        mid_call_all_ca,
        callee,
        callee_ret_a,
        callee_ret_b,
        callee_throw_c,
        catch_blocks,
    };

    let ref_edges = reference_two_phase_rhs(&m, &prob, &cg);
    let res1 = IfdsSolver::new(&m, &prob, &cg, cfg).solve();
    let res2 = IfdsSolver::new(&m, &prob, &cg, cfg).solve();

    // Key reachability assertions across single-contributor, `WordAcc` multi-contributor,
    // `UncaughtOnlyCache::Other`, `use_all_ca`, `process_site_replay`, and Phase-2 unbalanced return:
    assert!(res1.is_reached(mid_after_main, &W23Fact::RetSingleA));
    assert!(res1.is_reached(mid_after_main, &W23Fact::RetMultiB));
    assert!(res1.is_reached(root_catch_probe, &W23Fact::UncSingle));
    assert!(res1.is_reached(root_catch_probe, &W23Fact::UncMulti));
    assert!(res1.is_reached(root_catch_probe, &W23Fact::UncOtherFromId));
    assert!(res1.is_reached(root_catch_probe, &W23Fact::EntryAllCa));
    assert!(res1.is_reached(unbal_catch_probe.1, &W23Fact::UncMulti));
    assert!(res1.is_reached(unbal_catch_probe.1, &W23Fact::EntryAllCa));

    // Verify all 220 anchors (`0..220`, multi-word `Spilled` -> `WordAcc` union) reached `RetMultiB`
    // and all 150 anchors (`0..150`, single-contributor `propagate_vid_from_vid`) reached `RetSingleA`!
    let ret_multi_id = res1.id_of_fact(&W23Fact::RetMultiB).unwrap();
    let ret_single_id = res1.id_of_fact(&W23Fact::RetSingleA).unwrap();
    for k in 0..220u16 {
        let aid = res1.id_of_fact(&W23Fact::Anchor(k)).unwrap();
        assert!(
            res1.has_anchor_at(mid_after_main, ret_multi_id, aid),
            "missing WordAcc + site_replay anchor Anchor({k}) on RetMultiB"
        );
        assert_eq!(
            res1.has_anchor_at(mid_after_main, ret_single_id, aid),
            k < 150,
            "single-contributor anchor mismatch at k={k}"
        );
    }

    // Exact path-edge & node-fact soundness/precision match against `reference_two_phase_rhs`:
    assert_eq!(res1.path_edge_count(), ref_edges.len());
    let got_edges: BTreeSet<(W23Fact, u32, W23Fact)> = res1
        .path_edges()
        .iter()
        .map(|pe| (pe.source_fact, pe.target_node.raw(), pe.target_fact))
        .collect();
    assert_eq!(got_edges, ref_edges);

    // `N20` bit-exact determinism across independent runs:
    assert_eq!(res1.steps_taken(), res2.steps_taken());
    assert_eq!(res1.reached_node_facts(), res2.reached_node_facts());
    assert_eq!(res1.raw_path_edges(), res2.raw_path_edges());
}

#[test]
fn wave24_indexed_callee_sites_exit_dispatch_and_single_lookup_uncaught_cache() {
    use super::factored::VId;
    use super::summaries::{CallSiteId, SummaryTable};
    use crate::dataflow::pta::HybridBitSet;

    // 1. Direct `SummaryTable::collect_matching_callee_sites` unit verification:
    //    - `<= 8` sites fast path returns `callee_sites(f_small)` verbatim;
    //    - `> 8` sites (`20` sites) single-`d3` fast path & multi-`d3` `seen_words`
    //      deduplication return the exact intersecting `CallSiteId`s in strictly
    //      ascending order, leaving `seen_words` cleared (`all(|&w| w == 0)`).
    {
        let mut st = SummaryTable::new(2, 0, true);
        let f_small = FuncId::new(0);
        let f_many = FuncId::new(1);
        for i in 0..6u32 {
            let sid = st.intern_call_site(InstId::new(i), f_small, None, false, false);
            st.register_call_d3(sid, 10 + i, VId(i), false, false, false);
        }
        let mut many_sids = Vec::with_capacity(20);
        for i in 0..20u32 {
            let sid = st.intern_call_site(InstId::new(100 + i), f_many, None, true, false);
            // Distinct anchor `100 + i`, pair anchor `200 + (i / 2)`, overlapping group `300 + (i % 4)` & `300 + ((i + 1) % 4)`.
            st.register_call_d3(sid, 100 + i, VId(100 + i), false, false, false);
            st.register_call_d3(sid, 200 + (i / 2), VId(100 + i), false, false, false);
            st.register_call_d3(sid, 300 + (i % 4), VId(100 + i), false, false, false);
            st.register_call_d3(sid, 300 + ((i + 1) % 4), VId(100 + i), false, false, false);
            many_sids.push(sid);
        }

        let mut out = Vec::new();
        let mut seen = Vec::new();
        let mut q = HybridBitSet::new();
        q.insert(12);
        st.collect_matching_callee_sites(f_small, &q, &mut out, &mut seen);
        assert_eq!(out.len(), 6);
        assert!(out.windows(2).all(|w| w[0] < w[1]));

        // Single-anchor unique (`107` -> `[many_sids[7]]`) and pair (`203` -> `[many_sids[6], many_sids[7]]`):
        let mut q_one = HybridBitSet::new();
        q_one.insert(107);
        st.collect_matching_callee_sites(f_many, &q_one, &mut out, &mut seen);
        assert_eq!(out, vec![many_sids[7]]);

        let mut q_pair = HybridBitSet::new();
        q_pair.insert(203);
        st.collect_matching_callee_sites(f_many, &q_pair, &mut out, &mut seen);
        assert_eq!(out, vec![many_sids[6], many_sids[7]]);

        // Multi-anchor overlapping (`{107, 301, 302}`) vs linear intersection baseline:
        let mut q_multi = HybridBitSet::new();
        q_multi.insert(107);
        q_multi.insert(301);
        q_multi.insert(302);
        st.collect_matching_callee_sites(f_many, &q_multi, &mut out, &mut seen);
        let linear_expected: Vec<CallSiteId> = st
            .callee_sites(f_many)
            .iter()
            .copied()
            .filter(|&sid| st.site(sid).d3_set.intersects(&q_multi))
            .collect();
        assert_eq!(out, linear_expected);
        assert!(out.windows(2).all(|w| w[0] < w[1]));
        assert!(seen.iter().all(|&w| w == 0));
    }

    // 2. End-to-end IFDS solver test with `24` (`> 16`) call sites to a shared `callee`
    //    (having both `Op::Return` and uncaught `Op::Throw`), distinct entry anchors `d3`,
    //    multi-anchor coalesced exits, and all 3 `UncaughtOnlyCache` variants (`Empty`,
    //    `SelfPassthrough`, `Other`) hit across both cache-miss and cache-hit waves.
    //    Also compares an identical `8`-site (`<= 8` linear fast path) vs `24`-site
    //    (`> 8` indexed path) solver run against `reference_two_phase_rhs`!
    for num_sites in [8usize, 24usize] {
        let mut m = mk_module();
        let (callee, c_params) = add_static_fn(&mut m, "w24_shared_callee", 1);
        let (callee_merge_iid, callee_ret_iid, callee_throw_iid) = {
            let b_entry = entry_of(&m, callee);
            let b_ret = add_block(&mut m, callee);
            let b_th = add_block(&mut m, callee);
            let merge_v = load_number(&mut m, b_entry, 7.0);
            emit_void(
                &mut m,
                b_entry,
                Op::CondBranch {
                    cond: c_params[3],
                    true_dest: b_ret,
                    false_dest: b_th,
                },
            );
            link(&mut m, b_entry, b_ret);
            link(&mut m, b_entry, b_th);
            let rv = load_number(&mut m, b_ret, 1.0);
            let r_iid = emit_void(&mut m, b_ret, Op::Return { value: Some(rv) });
            let tv = load_number(&mut m, b_th, 2.0);
            let t_iid = emit_void(&mut m, b_th, Op::Throw { value: tv });
            (inst_of(&m, merge_v), r_iid, t_iid)
        };

        let (caller, caller_params) = add_static_fn(&mut m, "w24_caller", 1);
        let (fast_gate, slow_gate, call_sites, after_calls, caller_done_probe) = {
            let b_entry = entry_of(&m, caller);
            let b_fast = add_block(&mut m, caller);
            let b_s1 = add_block(&mut m, caller);
            let b_s2 = add_block(&mut m, caller);
            let b_s3 = add_block(&mut m, caller);
            let b_s4 = add_block(&mut m, caller);
            let b_calls = add_block(&mut m, caller);

            emit_void(
                &mut m,
                b_entry,
                Op::CondBranch {
                    cond: caller_params[3],
                    true_dest: b_fast,
                    false_dest: b_s1,
                },
            );
            link(&mut m, b_entry, b_fast);
            link(&mut m, b_entry, b_s1);

            let fg_v = load_number(&mut m, b_fast, 10.0);
            emit_void(&mut m, b_fast, Op::Branch { dest: b_calls });
            link(&mut m, b_fast, b_calls);

            let sg_v = load_number(&mut m, b_s1, 20.0);
            emit_void(&mut m, b_s1, Op::Branch { dest: b_s2 });
            link(&mut m, b_s1, b_s2);
            let _ = load_number(&mut m, b_s2, 21.0);
            emit_void(&mut m, b_s2, Op::Branch { dest: b_s3 });
            link(&mut m, b_s2, b_s3);
            let _ = load_number(&mut m, b_s3, 22.0);
            emit_void(&mut m, b_s3, Op::Branch { dest: b_s4 });
            link(&mut m, b_s3, b_s4);
            let _ = load_number(&mut m, b_s4, 23.0);
            emit_void(&mut m, b_s4, Op::Branch { dest: b_calls });
            link(&mut m, b_s4, b_calls);

            let cref = const_value(&mut m, Const::method_ref(callee));
            let mut cs_iids = Vec::with_capacity(num_sites);
            let mut after_iids = Vec::with_capacity(num_sites);
            for idx in 0..num_sites {
                let cv = emit(
                    &mut m,
                    b_calls,
                    Op::Call {
                        callee: cref,
                        this: None,
                        args: vec![caller_params[3]],
                        kind: CallKind::Direct,
                    },
                );
                let av = load_number(&mut m, b_calls, 100.0 + idx as f64);
                cs_iids.push(inst_of(&m, cv));
                after_iids.push(inst_of(&m, av));
            }
            let done_v = load_number(&mut m, b_calls, 999.0);
            emit_void(
                &mut m,
                b_calls,
                Op::Return {
                    value: Some(done_v),
                },
            );
            (
                inst_of(&m, fg_v),
                inst_of(&m, sg_v),
                cs_iids,
                after_iids,
                inst_of(&m, done_v),
            )
        };

        let (root, _) = add_static_fn(&mut m, "w24_root", 0);
        let (root_seed_iid, root_catch_block, root_catch_probe) = {
            let b_try = entry_of(&m, root);
            let b_catch = add_block(&mut m, root);
            let b_done = add_block(&mut m, root);
            let exc = add_exception_param(&mut m, b_catch);
            add_try(&mut m, root, vec![b_try], b_catch, exc);

            let seed_v = alloc_object(&mut m, b_try);
            let caller_ref = const_value(&mut m, Const::method_ref(caller));
            let arg = load_number(&mut m, b_try, 1.0);
            let _ = emit(
                &mut m,
                b_try,
                Op::Call {
                    callee: caller_ref,
                    this: None,
                    args: vec![arg],
                    kind: CallKind::Direct,
                },
            );
            emit_void(&mut m, b_try, Op::Branch { dest: b_done });
            link(&mut m, b_try, b_done);

            let cprobe = load_number(&mut m, b_catch, 77.0);
            emit_void(&mut m, b_catch, Op::Branch { dest: b_done });
            link(&mut m, b_catch, b_done);
            emit_void(&mut m, b_done, Op::Return { value: None });
            (inst_of(&m, seed_v), b_catch, inst_of(&m, cprobe))
        };

        let cg = CallGraph::build(&m);

        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        enum W24Fact {
            Zero,
            WaveAnchor(u8),
            EntryDistinct(u8),
            EntryGroup(u8),
            CalleeMerged,
            IdUncEmpty,
            IdUncSelf,
            IdUncOther,
            RetDistinct(u8),
            RetMerged,
            UncDistinct(u8),
            UncMerged,
            UncFromIdOther,
        }

        struct W24Problem {
            root: FuncId,
            root_seed_iid: InstId,
            root_catch_block: BlockId,
            caller: FuncId,
            fast_gate: InstId,
            slow_gate: InstId,
            call_sites: Vec<InstId>,
            callee: FuncId,
            callee_merge_iid: InstId,
            callee_ret_iid: InstId,
            callee_throw_iid: InstId,
        }

        impl IfdsProblem for W24Problem {
            type Fact = W24Fact;

            fn zero(&self) -> W24Fact {
                W24Fact::Zero
            }

            fn initial_seeds(&self) -> Vec<(FuncId, W24Fact)> {
                vec![(self.root, W24Fact::Zero)]
            }

            fn is_identity_uncaught_subsumed_by_ctr(
                &self,
                _module: &Module,
                _call_site: InstId,
                callee: FuncId,
                callee_exit: InstId,
                _fact_id: FactId,
                fact: &W24Fact,
            ) -> bool {
                callee == self.callee
                    && callee_exit == self.callee_throw_iid
                    && matches!(
                        *fact,
                        W24Fact::IdUncEmpty | W24Fact::IdUncSelf | W24Fact::IdUncOther
                    )
            }

            fn normal_flow_out(
                &self,
                _module: &Module,
                curr: InstId,
                _succ: InstId,
                _source_id: FactId,
                source: &W24Fact,
                out: &mut FlowSink<W24Fact>,
            ) {
                match *source {
                    W24Fact::Zero => {
                        out.pass_through();
                        if curr == self.root_seed_iid {
                            for a in 0..16u8 {
                                out.emit(W24Fact::WaveAnchor(a));
                            }
                        }
                    }
                    W24Fact::WaveAnchor(a) => {
                        if curr == self.fast_gate {
                            if a < 4 {
                                out.pass_through();
                                out.emit(W24Fact::IdUncEmpty);
                                out.emit(W24Fact::IdUncSelf);
                                out.emit(W24Fact::IdUncOther);
                            }
                        } else if curr == self.slow_gate {
                            if a >= 4 {
                                out.pass_through();
                                // Second wave hits `cached_uncaught_only` cache entries (`Empty`,
                                // `SelfPassthrough`, and `Other`) via single lookup!
                                out.emit(W24Fact::IdUncEmpty);
                                out.emit(W24Fact::IdUncSelf);
                                out.emit(W24Fact::IdUncOther);
                            }
                        } else {
                            out.pass_through();
                        }
                    }
                    W24Fact::EntryGroup(_) if curr == self.callee_merge_iid => {
                        out.emit(W24Fact::CalleeMerged);
                    }
                    _ => out.pass_through(),
                }
            }

            fn call_flow_out(
                &self,
                _module: &Module,
                call: InstId,
                callee: FuncId,
                _source_id: FactId,
                source: &W24Fact,
                out: &mut FlowSink<W24Fact>,
            ) {
                if callee == self.caller {
                    if matches!(*source, W24Fact::Zero | W24Fact::WaveAnchor(_)) {
                        out.pass_through();
                    }
                    return;
                }
                if callee == self.callee
                    && let Some(idx) = self.call_sites.iter().position(|&cs| cs == call)
                {
                    let i = idx as u8;
                    match *source {
                        W24Fact::WaveAnchor(_) => {
                            out.emit(W24Fact::EntryDistinct(i));
                            out.emit(W24Fact::EntryGroup(i % 4));
                            out.emit(W24Fact::EntryGroup((i + 1) % 4));
                        }
                        W24Fact::IdUncEmpty if i % 3 == 0 => out.pass_through(),
                        W24Fact::IdUncSelf if i % 3 == 1 => out.pass_through(),
                        W24Fact::IdUncOther if i % 3 == 2 => out.pass_through(),
                        _ => {}
                    }
                }
            }

            fn propagate_zero_to_callee(&self, _call: InstId, callee: FuncId) -> bool {
                callee != self.callee
            }

            fn return_flow_out(
                &self,
                module: &Module,
                _call_site: Option<InstId>,
                callee: FuncId,
                exit: InstId,
                return_site: Option<InstId>,
                _source_id: FactId,
                source: &W24Fact,
                out: &mut FlowSink<W24Fact>,
            ) {
                let is_catch = return_site
                    .and_then(|rs| module.inst(rs).map(|i| i.block))
                    .is_some_and(|b| b == self.root_catch_block);
                if callee == self.callee {
                    if exit == self.callee_ret_iid && !is_catch {
                        match *source {
                            W24Fact::EntryDistinct(i) => out.emit(W24Fact::RetDistinct(i)),
                            W24Fact::CalleeMerged => out.emit(W24Fact::RetMerged),
                            _ => {}
                        }
                    }
                    return;
                }
                let is_ret = matches!(module.inst(exit).map(|i| &i.op), Some(Op::Return { .. }));
                if !is_ret
                    && is_catch
                    && matches!(
                        *source,
                        W24Fact::UncDistinct(_)
                            | W24Fact::UncMerged
                            | W24Fact::IdUncSelf
                            | W24Fact::IdUncOther
                            | W24Fact::UncFromIdOther
                    )
                {
                    out.pass_through();
                }
            }

            fn call_uncaught_exit_flow_out(
                &self,
                _module: &Module,
                _call_site: InstId,
                callee: FuncId,
                callee_exit: InstId,
                _source_id: FactId,
                source: &W24Fact,
                out: &mut FlowSink<W24Fact>,
            ) {
                if callee == self.callee && callee_exit == self.callee_throw_iid {
                    match *source {
                        W24Fact::EntryDistinct(i) => out.emit(W24Fact::UncDistinct(i)),
                        W24Fact::CalleeMerged => out.emit(W24Fact::UncMerged),
                        W24Fact::IdUncEmpty => {}
                        W24Fact::IdUncSelf => out.pass_through(),
                        W24Fact::IdUncOther => {
                            out.pass_through();
                            out.emit(W24Fact::UncFromIdOther);
                        }
                        _ => {}
                    }
                } else if matches!(
                    *source,
                    W24Fact::UncDistinct(_)
                        | W24Fact::UncMerged
                        | W24Fact::IdUncSelf
                        | W24Fact::IdUncOther
                        | W24Fact::UncFromIdOther
                ) {
                    out.pass_through();
                }
            }

            fn call_to_return_flow_out(
                &self,
                _module: &Module,
                _call: InstId,
                _return_site: InstId,
                _source_id: FactId,
                source: &W24Fact,
                out: &mut FlowSink<W24Fact>,
            ) {
                if matches!(
                    *source,
                    W24Fact::Zero
                        | W24Fact::WaveAnchor(_)
                        | W24Fact::RetDistinct(_)
                        | W24Fact::RetMerged
                        | W24Fact::IdUncEmpty
                        | W24Fact::IdUncSelf
                        | W24Fact::IdUncOther
                ) {
                    out.pass_through();
                }
            }
        }

        let prob = W24Problem {
            root,
            root_seed_iid,
            root_catch_block,
            caller,
            fast_gate,
            slow_gate,
            call_sites: call_sites.clone(),
            callee,
            callee_merge_iid,
            callee_ret_iid,
            callee_throw_iid,
        };
        let cfg = IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: None,
        };

        let ref_edges = reference_two_phase_rhs(&m, &prob, &cg);
        let res1 = IfdsSolver::new(&m, &prob, &cg, cfg).solve();
        let res2 = IfdsSolver::new(&m, &prob, &cg, cfg).solve();

        for idx in 0..num_sites {
            let i = idx as u8;
            assert!(res1.is_reached(after_calls[idx], &W24Fact::RetDistinct(i)));
            assert!(res1.is_reached(after_calls[idx], &W24Fact::RetMerged));
            if idx > 0 {
                // `RetDistinct(i)` must NOT leak to earlier call sites `0..idx`!
                assert!(!res1.is_reached(after_calls[idx - 1], &W24Fact::RetDistinct(i)));
            }
            assert!(res1.is_reached(root_catch_probe, &W24Fact::UncDistinct(i)));
        }
        assert!(res1.is_reached(caller_done_probe, &W24Fact::RetMerged));
        assert!(res1.is_reached(root_catch_probe, &W24Fact::UncMerged));
        assert!(res1.is_reached(root_catch_probe, &W24Fact::IdUncSelf));
        assert!(res1.is_reached(root_catch_probe, &W24Fact::IdUncOther));
        assert!(res1.is_reached(root_catch_probe, &W24Fact::UncFromIdOther));
        assert!(!res1.is_reached(root_catch_probe, &W24Fact::IdUncEmpty));

        // Exact path-edge soundness & precision match against `reference_two_phase_rhs`:
        assert_eq!(res1.path_edge_count(), ref_edges.len());
        let got_edges: BTreeSet<(W24Fact, u32, W24Fact)> = res1
            .path_edges()
            .iter()
            .map(|pe| (pe.source_fact, pe.target_node.raw(), pe.target_fact))
            .collect();
        assert_eq!(got_edges, ref_edges);

        // `N20` deterministic path edges & `steps_taken` (full solve + mid-join budget):
        assert_eq!(res1.steps_taken(), res2.steps_taken());
        assert_eq!(res1.reached_node_facts(), res2.reached_node_facts());
        assert_eq!(res1.raw_path_edges(), res2.raw_path_edges());

        let half_cfg = IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: Some(res1.steps_taken() / 2),
        };
        let half1 = IfdsSolver::new(&m, &prob, &cg, half_cfg).solve();
        let half2 = IfdsSolver::new(&m, &prob, &cg, half_cfg).solve();
        assert!(half1.is_capped());
        assert_eq!(half1.steps_taken(), half2.steps_taken());
        assert_eq!(half1.raw_path_edges(), half2.raw_path_edges());
    }
}

#[test]
fn wave26_sandwich_all_ca_short_circuit_and_id_vid_lookup() {
    use super::factored::VId;
    use super::summaries::SummaryTable;

    // 1. Direct `CallSiteEntry::lookup_id_vid` and `has_non_id` verification across >= 80 identity `d3`s:
    {
        let mut st = SummaryTable::new(2, 0, true);
        let sid = st.intern_call_site(InstId::new(10), FuncId::new(1), None, true, false);
        assert!(!st.site(sid).has_non_id());
        assert_eq!(st.site(sid).lookup_id_vid(0), None);

        for k in 0..80u32 {
            st.register_call_d3(sid, k, VId(500 + k), true, false, false);
        }
        assert!(!st.site(sid).has_non_id());
        for k in 0..80u32 {
            assert_eq!(st.site(sid).lookup_id_vid(k), Some(VId(500 + k)));
        }
        assert_eq!(st.site(sid).lookup_id_vid(99), None);

        st.register_call_d3(sid, 99, VId(999), false, false, false);
        assert!(st.site(sid).has_non_id());
        assert_eq!(st.site(sid).lookup_id_vid(99), None);
    }

    // 2. End-to-end IFDS verification:
    //    - Root-seeded `root` (`all_caller_anchors == {ZERO_ANCHOR_ID}`) emits `96` (`>= 64`)
    //      state facts `State(0..96)` into `call_root_to_callee` as identity `d3`s (`!has_non_id`).
    //      Inside `callee`, proper subset `State(0..72)` (`72 < 96`, so `use_all_ca == false`!)
    //      coalesces onto `CalleeMerged` -> `RetMerged` / `UncMerged`, triggering `reached_all_ca`
    //      on the VERY FIRST intersecting `d3_aid`! `State(80)` exercises `lookup_id_vid` in
    //      `is_identity_uncaught_subsumed_by_ctr`.
    //    - `multi_caller` (`all_caller_anchors == Anchor(0..12)`) passes `State(0)` carrying ONLY
    //      `Anchor(0..4)` (`!is_subset_of`), followed by `State(1)` carrying ALL `Anchor(0..12)`
    //      (`is_subset_of == true` after `single_cv` was already populated!), stopping before
    //      `State(2..72)`.
    let mut m = mk_module();
    let (callee, c_params) = add_static_fn(&mut m, "w26_callee", 1);
    let (callee_merge_iid, callee_ret_iid, callee_throw_iid) = {
        let b_entry = entry_of(&m, callee);
        let b_ret = add_block(&mut m, callee);
        let b_th = add_block(&mut m, callee);
        let mv = load_number(&mut m, b_entry, 1.0);
        emit_void(
            &mut m,
            b_entry,
            Op::CondBranch {
                cond: c_params[3],
                true_dest: b_ret,
                false_dest: b_th,
            },
        );
        link(&mut m, b_entry, b_ret);
        link(&mut m, b_entry, b_th);
        let rv = load_number(&mut m, b_ret, 2.0);
        let r_iid = emit_void(&mut m, b_ret, Op::Return { value: Some(rv) });
        let tv = load_number(&mut m, b_th, 3.0);
        let t_iid = emit_void(&mut m, b_th, Op::Throw { value: tv });
        (inst_of(&m, mv), r_iid, t_iid)
    };

    let (multi_caller, mc_params) = add_static_fn(&mut m, "w26_multi_caller", 1);
    let (mc_left_gate, mc_join_emit, mc_call_iid, mc_after_call) = {
        let b_entry = entry_of(&m, multi_caller);
        let b_left = add_block(&mut m, multi_caller);
        let b_right = add_block(&mut m, multi_caller);
        let b_join = add_block(&mut m, multi_caller);
        emit_void(
            &mut m,
            b_entry,
            Op::CondBranch {
                cond: mc_params[3],
                true_dest: b_left,
                false_dest: b_right,
            },
        );
        link(&mut m, b_entry, b_left);
        link(&mut m, b_entry, b_right);
        let lg = load_number(&mut m, b_left, 10.0);
        emit_void(&mut m, b_left, Op::Branch { dest: b_join });
        link(&mut m, b_left, b_join);
        let _ = load_number(&mut m, b_right, 20.0);
        emit_void(&mut m, b_right, Op::Branch { dest: b_join });
        link(&mut m, b_right, b_join);

        let je = alloc_object(&mut m, b_join);
        let cref = const_value(&mut m, Const::method_ref(callee));
        let c_val = emit(
            &mut m,
            b_join,
            Op::Call {
                callee: cref,
                this: None,
                args: vec![mc_params[3]],
                kind: CallKind::Direct,
            },
        );
        let after = load_number(&mut m, b_join, 30.0);
        emit_void(&mut m, b_join, Op::Return { value: Some(after) });
        (
            inst_of(&m, lg),
            inst_of(&m, je),
            inst_of(&m, c_val),
            inst_of(&m, after),
        )
    };

    let (root, _) = add_static_fn(&mut m, "w26_root", 0);
    let (root_seed_iid, root_call_callee, root_after_callee, root_catch_block, root_catch_probe) = {
        let b_try = entry_of(&m, root);
        let b_catch = add_block(&mut m, root);
        let b_done = add_block(&mut m, root);
        let exc = add_exception_param(&mut m, b_catch);
        add_try(&mut m, root, vec![b_try], b_catch, exc);

        let sv = alloc_object(&mut m, b_try);
        let arg = load_number(&mut m, b_try, 1.0);
        let cref = const_value(&mut m, Const::method_ref(callee));
        let rc = emit(
            &mut m,
            b_try,
            Op::Call {
                callee: cref,
                this: None,
                args: vec![arg],
                kind: CallKind::Direct,
            },
        );
        let after_rc = load_number(&mut m, b_try, 44.0);
        let mcref = const_value(&mut m, Const::method_ref(multi_caller));
        let _ = emit(
            &mut m,
            b_try,
            Op::Call {
                callee: mcref,
                this: None,
                args: vec![arg],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_try, Op::Branch { dest: b_done });
        link(&mut m, b_try, b_done);

        let cprobe = load_number(&mut m, b_catch, 88.0);
        emit_void(&mut m, b_catch, Op::Branch { dest: b_done });
        link(&mut m, b_catch, b_done);
        emit_void(&mut m, b_done, Op::Return { value: None });
        (
            inst_of(&m, sv),
            inst_of(&m, rc),
            inst_of(&m, after_rc),
            b_catch,
            inst_of(&m, cprobe),
        )
    };

    let cg = CallGraph::build(&m);

    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
    enum W26Fact {
        Zero,
        Anchor(u8),
        State(u8),
        CalleeMerged,
        RetMerged,
        UncMerged,
        UncId80,
    }

    struct W26Problem {
        root: FuncId,
        root_seed_iid: InstId,
        root_call_callee: InstId,
        root_catch_block: BlockId,
        multi_caller: FuncId,
        mc_left_gate: InstId,
        mc_join_emit: InstId,
        mc_call_iid: InstId,
        callee: FuncId,
        callee_merge_iid: InstId,
        callee_ret_iid: InstId,
        callee_throw_iid: InstId,
    }

    impl IfdsProblem for W26Problem {
        type Fact = W26Fact;

        fn zero(&self) -> W26Fact {
            W26Fact::Zero
        }

        fn initial_seeds(&self) -> Vec<(FuncId, W26Fact)> {
            vec![(self.root, W26Fact::Zero)]
        }

        fn is_identity_uncaught_subsumed_by_ctr(
            &self,
            _module: &Module,
            _call_site: InstId,
            callee: FuncId,
            callee_exit: InstId,
            _fact_id: FactId,
            fact: &W26Fact,
        ) -> bool {
            callee == self.callee
                && callee_exit == self.callee_throw_iid
                && *fact == W26Fact::State(80)
        }

        fn normal_flow_out(
            &self,
            _module: &Module,
            curr: InstId,
            _succ: InstId,
            _source_id: FactId,
            source: &W26Fact,
            out: &mut FlowSink<W26Fact>,
        ) {
            match *source {
                W26Fact::Zero => {
                    out.pass_through();
                    if curr == self.root_seed_iid {
                        for k in 0..96u8 {
                            out.emit(W26Fact::State(k));
                        }
                        for a in 0..12u8 {
                            out.emit(W26Fact::Anchor(a));
                        }
                    }
                }
                W26Fact::Anchor(a) => {
                    out.pass_through();
                    if curr == self.mc_left_gate && a < 4 {
                        // `State(0)` carries only `Anchor(0..4)` (proper subset of `all_caller_anchors`)!
                        out.emit(W26Fact::State(0));
                    } else if curr == self.mc_join_emit {
                        // `State(1..96)` carry ALL `Anchor(0..12) == all_caller_anchors`!
                        for k in 1..96u8 {
                            out.emit(W26Fact::State(k));
                        }
                    }
                }
                W26Fact::State(k) if curr == self.callee_merge_iid => {
                    if k < 72 {
                        out.emit(W26Fact::CalleeMerged);
                    } else if k == 80 {
                        out.pass_through();
                    }
                }
                _ => out.pass_through(),
            }
        }

        fn call_flow_out(
            &self,
            _module: &Module,
            call: InstId,
            callee: FuncId,
            _source_id: FactId,
            source: &W26Fact,
            out: &mut FlowSink<W26Fact>,
        ) {
            if callee == self.multi_caller {
                if matches!(*source, W26Fact::Anchor(_)) {
                    out.pass_through();
                }
                return;
            }
            if callee == self.callee
                && (call == self.root_call_callee || call == self.mc_call_iid)
                && matches!(*source, W26Fact::State(_))
            {
                out.pass_through();
            }
        }

        fn propagate_zero_to_callee(&self, _call: InstId, _callee: FuncId) -> bool {
            false
        }

        fn return_flow_out(
            &self,
            module: &Module,
            _call_site: Option<InstId>,
            callee: FuncId,
            exit: InstId,
            return_site: Option<InstId>,
            _source_id: FactId,
            source: &W26Fact,
            out: &mut FlowSink<W26Fact>,
        ) {
            let is_catch = return_site
                .and_then(|rs| module.inst(rs).map(|i| i.block))
                .is_some_and(|b| b == self.root_catch_block);
            if callee == self.callee {
                if exit == self.callee_ret_iid && *source == W26Fact::CalleeMerged && !is_catch {
                    out.emit(W26Fact::RetMerged);
                } else if exit == self.callee_throw_iid
                    && *source == W26Fact::CalleeMerged
                    && is_catch
                {
                    out.emit(W26Fact::UncMerged);
                } else if exit == self.callee_throw_iid && *source == W26Fact::State(80) && is_catch
                {
                    // Subsumed on normal return; catch return in `root` receives `UncId80` via uncaught flow.
                }
                return;
            }
            let is_ret = matches!(module.inst(exit).map(|i| &i.op), Some(Op::Return { .. }));
            if !is_ret && is_catch && matches!(*source, W26Fact::UncMerged | W26Fact::UncId80) {
                out.pass_through();
            }
        }

        fn call_uncaught_exit_flow_out(
            &self,
            _module: &Module,
            _call_site: InstId,
            callee: FuncId,
            callee_exit: InstId,
            _source_id: FactId,
            source: &W26Fact,
            out: &mut FlowSink<W26Fact>,
        ) {
            if callee == self.callee && callee_exit == self.callee_throw_iid {
                match *source {
                    W26Fact::CalleeMerged => out.emit(W26Fact::UncMerged),
                    W26Fact::State(80) => out.emit(W26Fact::UncId80),
                    _ => {}
                }
            } else if matches!(*source, W26Fact::UncMerged | W26Fact::UncId80) {
                out.pass_through();
            }
        }

        fn call_to_return_flow_out(
            &self,
            _module: &Module,
            _call: InstId,
            return_site: InstId,
            _source_id: FactId,
            source: &W26Fact,
            out: &mut FlowSink<W26Fact>,
        ) {
            let is_catch = _module
                .inst(return_site)
                .is_some_and(|i| i.block == self.root_catch_block);
            match *source {
                W26Fact::Zero | W26Fact::Anchor(_) => {
                    if !is_catch {
                        out.pass_through();
                    }
                }
                W26Fact::State(80) => out.pass_through(),
                _ => {}
            }
        }
    }

    let prob = W26Problem {
        root,
        root_seed_iid,
        root_call_callee,
        root_catch_block,
        multi_caller,
        mc_left_gate,
        mc_join_emit,
        mc_call_iid,
        callee,
        callee_merge_iid,
        callee_ret_iid,
        callee_throw_iid,
    };
    let cfg = IfdsConfig {
        follow_returns_past_seeds: true,
        step_budget: None,
    };

    let ref_edges = reference_two_phase_rhs(&m, &prob, &cg);
    let res1 = IfdsSolver::new(&m, &prob, &cg, cfg).solve();
    let res2 = IfdsSolver::new(&m, &prob, &cg, cfg).solve();

    assert!(res1.is_reached(root_after_callee, &W26Fact::RetMerged));
    assert!(res1.is_reached(mc_after_call, &W26Fact::RetMerged));
    assert!(res1.is_reached(root_catch_probe, &W26Fact::UncMerged));
    assert!(res1.is_reached(root_catch_probe, &W26Fact::UncId80));

    let ret_merged_id = res1.id_of_fact(&W26Fact::RetMerged).unwrap();
    for a in 0..12u8 {
        let aid = res1.id_of_fact(&W26Fact::Anchor(a)).unwrap();
        assert!(res1.has_anchor_at(mc_after_call, ret_merged_id, aid));
    }

    assert_eq!(res1.path_edge_count(), ref_edges.len());
    let got_edges: BTreeSet<(W26Fact, u32, W26Fact)> = res1
        .path_edges()
        .iter()
        .map(|pe| (pe.source_fact, pe.target_node.raw(), pe.target_fact))
        .collect();
    assert_eq!(got_edges, ref_edges);
    assert_eq!(res1.steps_taken(), res2.steps_taken());
    assert_eq!(res1.raw_path_edges(), res2.raw_path_edges());
}
