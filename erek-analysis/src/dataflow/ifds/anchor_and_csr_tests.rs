//! Unit tests for per-function local `AnchorId`s (`FuncAnchorTable`), `O(log K)`
//! `NodeCsr` and single-pass anchor queries, zero-copy `DeltaScratch::drain_from`
//! and density-guarded `HybridBitSet` upgrade, compact `FactoredGraph` sparse
//! `v_delta` slab, non-sticky `CompactU32Set`, `SparseJumpCache` bypassed-call
//! bitset, and `take_reopened_unbalanced_funcs` (`#99`).

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use erek_ir::{BlockId, CallKind, FuncId, InstId, Modifiers, Module, Op, ValueDef, ValueId};

use super::factored::{CompactU32Set, FactoredGraph, FuncAnchorTable};
use super::factored_tests::reference_two_phase_rhs;
use super::{
    CallGraphOracle, FactId, FlowSink, IfdsConfig, IfdsProblem, IfdsSolver, ZERO_ANCHOR_ID,
};
use crate::dataflow::pta::{DeltaScratch, HybridBitSet, WordAcc};
use crate::testutil::{
    add_block, add_func_named, add_param, emit, emit_void, entry_of, link, load_number, mk_module,
};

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

#[derive(Default)]
struct MapCg {
    callees: BTreeMap<InstId, Vec<FuncId>>,
    callers: BTreeMap<FuncId, Vec<InstId>>,
}

impl MapCg {
    fn add(&mut self, call: InstId, callee: FuncId) {
        self.callees.entry(call).or_default().push(callee);
        self.callers.entry(callee).or_default().push(call);
    }
}

impl CallGraphOracle for MapCg {
    fn callees_of_call_at(&self, call: InstId) -> &[FuncId] {
        self.callees.get(&call).map_or(&[], Vec::as_slice)
    }

    fn callers_of(&self, func: FuncId) -> &[InstId] {
        self.callers.get(&func).map_or(&[], Vec::as_slice)
    }
}

fn load_num(m: &mut Module, b: BlockId, n: f64) -> ValueId {
    load_number(m, b, n)
}

fn emit_call(m: &mut Module, b: BlockId, callee_v: ValueId) -> (InstId, ValueId) {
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
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum DiamondFact {
    Zero,
    Tag(u16),
    DerivedA(u16),
    DerivedB(u16),
    LeafOut(u16),
    UncLeaf(u16),
}

struct MultiCalleeLocalAnchorProblem {
    root: FuncId,
    root_gen: InstId,
    callee_a: FuncId,
    callee_b: FuncId,
    shared_leaf: FuncId,
    throw_leaf: FuncId,
}

impl IfdsProblem for MultiCalleeLocalAnchorProblem {
    type Fact = DiamondFact;

    fn zero(&self) -> DiamondFact {
        DiamondFact::Zero
    }

    fn initial_seeds(&self) -> Vec<(FuncId, DiamondFact)> {
        vec![(self.root, DiamondFact::Zero)]
    }

    fn normal_flow_out(
        &self,
        _module: &Module,
        curr: InstId,
        _succ: InstId,
        _source_id: FactId,
        source: &DiamondFact,
        out: &mut FlowSink<DiamondFact>,
    ) {
        out.pass_through();
        if curr == self.root_gen && *source == DiamondFact::Zero {
            for k in 0..150u16 {
                out.emit(DiamondFact::Tag(k));
            }
        }
    }

    fn call_flow_out(
        &self,
        _module: &Module,
        _call: InstId,
        callee: FuncId,
        _source_id: FactId,
        source: &DiamondFact,
        out: &mut FlowSink<DiamondFact>,
    ) {
        match *source {
            DiamondFact::Zero => out.pass_through(),
            DiamondFact::Tag(k) => {
                if callee == self.callee_a {
                    // Reverse-offset entry order so `callee_a` and `callee_b` assign
                    // distinct local `AnchorId`s to identical `FactId`s!
                    if k.is_multiple_of(2) {
                        out.emit(DiamondFact::Tag(149 - k));
                    }
                    out.pass_through();
                } else if callee == self.callee_b {
                    if k >= 30 {
                        out.pass_through();
                    }
                    if k < 10 {
                        out.emit(DiamondFact::DerivedB(k));
                    }
                } else if callee == self.shared_leaf || callee == self.throw_leaf {
                    out.pass_through();
                }
            }
            DiamondFact::DerivedA(k) | DiamondFact::DerivedB(k) => {
                if callee == self.shared_leaf && k < 8 {
                    out.pass_through();
                }
            }
            DiamondFact::LeafOut(_) | DiamondFact::UncLeaf(_) => {}
        }
    }

    fn return_flow_out(
        &self,
        module: &Module,
        _call_site: Option<InstId>,
        callee: FuncId,
        exit: InstId,
        _return_site: Option<InstId>,
        _source_id: FactId,
        source: &DiamondFact,
        out: &mut FlowSink<DiamondFact>,
    ) {
        if !matches!(module.inst(exit).map(|i| &i.op), Some(Op::Return { .. })) {
            return;
        }
        out.pass_through();
        if callee == self.callee_a
            && let DiamondFact::Tag(k) = *source
            && k < 8
        {
            out.emit(DiamondFact::DerivedA(k));
        }
        if callee == self.shared_leaf
            && let DiamondFact::Tag(k) = *source
            && k < 12
        {
            out.emit(DiamondFact::LeafOut(k));
        }
    }

    fn call_uncaught_exit_flow_out(
        &self,
        module: &Module,
        _call_site: InstId,
        _callee: FuncId,
        callee_exit: InstId,
        _source_id: FactId,
        source: &DiamondFact,
        out: &mut FlowSink<DiamondFact>,
    ) {
        if matches!(
            module.inst(callee_exit).map(|i| &i.op),
            Some(Op::Throw { .. })
        ) && let DiamondFact::Tag(k) = *source
            && k < 6
        {
            out.emit(DiamondFact::UncLeaf(k));
        }
    }

    fn call_to_return_flow_out(
        &self,
        _module: &Module,
        _call: InstId,
        _return_site: InstId,
        _source_id: FactId,
        _source: &DiamondFact,
        out: &mut FlowSink<DiamondFact>,
    ) {
        out.pass_through();
    }
}

#[test]
fn wave42_per_function_local_anchor_ids_multi_callee_shared_diamond_and_n20_determinism() {
    let mut m = mk_module();
    let (root, _) = add_static_fn(&mut m, "w42_root", 0);
    let (callee_a, _) = add_static_fn(&mut m, "w42_callee_a", 0);
    let (callee_b, _) = add_static_fn(&mut m, "w42_callee_b", 0);
    let (shared_leaf, _) = add_static_fn(&mut m, "w42_shared_leaf", 0);
    let (throw_leaf, _) = add_static_fn(&mut m, "w42_throw_leaf", 0);
    let (unvisited_fn, _) = add_static_fn(&mut m, "w42_unvisited", 0);

    // `root`: gen -> call `{callee_a, callee_b}` -> call `shared_leaf` -> return
    let rb = entry_of(&m, root);
    let rc = load_num(&mut m, rb, 1.0);
    let root_gen = m.block(rb).unwrap().insts[0];
    let (cs_root_ab, _) = emit_call(&mut m, rb, rc);
    let (cs_root_leaf, rv) = emit_call(&mut m, rb, rc);
    let root_ret = emit_void(&mut m, rb, Op::Return { value: Some(rv) });

    // `callee_a`: call `{shared_leaf, throw_leaf}` -> return
    let ab = entry_of(&m, callee_a);
    let ac = load_num(&mut m, ab, 2.0);
    let (cs_a_leaf, av) = emit_call(&mut m, ab, ac);
    let callee_a_ret = emit_void(&mut m, ab, Op::Return { value: Some(av) });

    // `callee_b`: call `shared_leaf` -> return
    let bb = entry_of(&m, callee_b);
    let bc = load_num(&mut m, bb, 3.0);
    let (cs_b_leaf, bv) = emit_call(&mut m, bb, bc);
    let callee_b_ret = emit_void(&mut m, bb, Op::Return { value: Some(bv) });

    // `shared_leaf`: return
    let lb = entry_of(&m, shared_leaf);
    let lv = load_num(&mut m, lb, 4.0);
    let leaf_ret = emit_void(&mut m, lb, Op::Return { value: Some(lv) });

    // `throw_leaf`: throw
    let tb = entry_of(&m, throw_leaf);
    let tv = load_num(&mut m, tb, 5.0);
    emit_void(&mut m, tb, Op::Throw { value: tv });

    // `unvisited_fn`: never called or seeded
    let ub = entry_of(&m, unvisited_fn);
    let uv = load_num(&mut m, ub, 6.0);
    emit_void(&mut m, ub, Op::Return { value: Some(uv) });

    let mut cg = MapCg::default();
    cg.add(cs_root_ab, callee_a);
    cg.add(cs_root_ab, callee_b);
    cg.add(cs_root_leaf, shared_leaf);
    cg.add(cs_a_leaf, shared_leaf);
    cg.add(cs_a_leaf, throw_leaf);
    cg.add(cs_b_leaf, shared_leaf);

    let prob = MultiCalleeLocalAnchorProblem {
        root,
        root_gen,
        callee_a,
        callee_b,
        shared_leaf,
        throw_leaf,
    };
    let cfg = IfdsConfig {
        follow_returns_past_seeds: true,
        step_budget: None,
    };
    let res1 = IfdsSolver::new(&m, &prob, &cg, cfg).solve();
    let res2 = IfdsSolver::new(&m, &prob, &cg, cfg).solve();

    // 1. Exact `N20` determinism across runs.
    assert_eq!(res1.reached_node_facts(), res2.reached_node_facts());
    assert_eq!(res1.raw_path_edges(), res2.raw_path_edges());
    assert_eq!(res1.path_edge_count(), res1.raw_path_edges().len());

    // 2. Per-function local `AnchorId` space isolation:
    //    - `root` and `unvisited_fn` have only `Zero` (`1` local anchor).
    //    - Shared `Tag(40)` gets DIFFERENT local `AnchorId`s in `callee_a` vs `callee_b`,
    //      yet `fact_of` recovers the exact global `FactId` in each function!
    assert_eq!(res1.anchors.local_anchor_count(Some(root)), 1);
    assert_eq!(res1.anchors.local_anchor_count(Some(unvisited_fn)), 1);
    let zero_fid = res1.id_of_fact(&DiamondFact::Zero).unwrap();
    let tag40_fid = res1.id_of_fact(&DiamondFact::Tag(40)).unwrap();
    let tag5_fid = res1.id_of_fact(&DiamondFact::Tag(5)).unwrap();

    let aid_a_40 = res1.anchors.lookup(Some(callee_a), tag40_fid).unwrap();
    let aid_b_40 = res1.anchors.lookup(Some(callee_b), tag40_fid).unwrap();
    assert_ne!(
        aid_a_40, aid_b_40,
        "shared fact must hold independent local AnchorIds per callee"
    );
    assert_eq!(res1.anchors.fact_of(Some(callee_a), aid_a_40), tag40_fid);
    assert_eq!(res1.anchors.fact_of(Some(callee_b), aid_b_40), tag40_fid);
    assert_eq!(
        res1.anchors.lookup(Some(unvisited_fn), zero_fid),
        Some(ZERO_ANCHOR_ID)
    );
    assert_eq!(res1.anchors.lookup(Some(unvisited_fn), tag40_fid), None);

    // `Tag(5)` entered `callee_a` (`aid_a_5 > 0`), NOT `callee_b` — even though `callee_b`
    // assigned that same numeric local `AnchorId` to a different fact, `has_anchor_at` in
    // `callee_b` MUST reject `tag5_fid`!
    assert!(res1.anchors.lookup(Some(callee_a), tag5_fid).is_some());
    assert_eq!(res1.anchors.lookup(Some(callee_b), tag5_fid), None);
    assert!(res1.has_anchor_at(callee_a_ret, tag5_fid, tag5_fid));
    assert!(!res1.has_anchor_at(callee_b_ret, tag40_fid, tag5_fid));

    // 3. `for_each_anchor_at` matches `has_anchor_at` and `raw_path_edges` at all returns.
    for &check_inst in &[root_ret, callee_a_ret, callee_b_ret, leaf_ret, cs_a_leaf] {
        for &(inst, dst_fid) in res1.reached_node_facts() {
            if inst != check_inst {
                continue;
            }
            let mut from_iter = Vec::new();
            res1.for_each_anchor_at(inst, dst_fid, |src_fid| from_iter.push(src_fid));
            assert!(!from_iter.is_empty());
            for &src_fid in &from_iter {
                assert!(res1.has_anchor_at(inst, dst_fid, src_fid));
            }
        }
    }

    // 4. Direct unit test of `FuncAnchorTable` `None` fallback slot.
    let mut fat = FuncAnchorTable::new(2, 0);
    assert_eq!(fat.intern(None, 0), ZERO_ANCHOR_ID);
    let fallback_aid = fat.intern(None, 77);
    assert_eq!(fallback_aid, 1);
    assert_eq!(fat.lookup(None, 77), Some(1));
    assert_eq!(fat.fact_of(None, 1), 77);
    assert_eq!(fat.lookup(Some(FuncId::new(0)), 77), None);

    // 5. Ground-truth path-edge equivalence against classic two-phase RHS oracle.
    let exp_edges = reference_two_phase_rhs(&m, &prob, &cg);
    let got_edges: BTreeSet<(DiamondFact, u32, DiamondFact)> = res1
        .path_edges()
        .iter()
        .map(|pe| (pe.source_fact, pe.target_node.raw(), pe.target_fact))
        .collect();
    assert_eq!(got_edges, exp_edges);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum SparseCallFact {
    Zero,
    Track(u8),
}

struct SparseBypassProblem {
    fn_sp_call: FuncId,
    fn_diamond: FuncId,
    rel_insts: BTreeSet<InstId>,
    use_class: bool,
}

impl IfdsProblem for SparseBypassProblem {
    type Fact = SparseCallFact;

    fn zero(&self) -> SparseCallFact {
        SparseCallFact::Zero
    }

    fn initial_seeds(&self) -> Vec<(FuncId, SparseCallFact)> {
        vec![
            (self.fn_sp_call, SparseCallFact::Track(1)),
            (self.fn_sp_call, SparseCallFact::Track(2)),
            (self.fn_diamond, SparseCallFact::Track(1)),
        ]
    }

    fn sparse_enabled(&self) -> bool {
        true
    }

    fn sparse_fact_class(
        &self,
        _module: &Module,
        _func: FuncId,
        _fact_id: FactId,
        fact: &SparseCallFact,
    ) -> Option<u64> {
        self.use_class.then_some(match fact {
            SparseCallFact::Zero => 0,
            SparseCallFact::Track(_) => 1,
        })
    }

    fn is_sparse_relevant(
        &self,
        _module: &Module,
        _func: FuncId,
        inst: InstId,
        _fact_id: FactId,
        _fact: &SparseCallFact,
    ) -> bool {
        self.rel_insts.contains(&inst)
    }

    fn normal_flow_out(
        &self,
        _module: &Module,
        _curr: InstId,
        _succ: InstId,
        _source_id: FactId,
        _source: &SparseCallFact,
        out: &mut FlowSink<SparseCallFact>,
    ) {
        out.pass_through();
    }

    fn call_flow_out(
        &self,
        _module: &Module,
        call: InstId,
        _callee: FuncId,
        _source_id: FactId,
        source: &SparseCallFact,
        out: &mut FlowSink<SparseCallFact>,
    ) {
        if self.rel_insts.contains(&call) || *source == SparseCallFact::Zero {
            out.pass_through();
        }
    }

    fn return_flow_out(
        &self,
        _module: &Module,
        _call_site: Option<InstId>,
        _callee: FuncId,
        _exit: InstId,
        _return_site: Option<InstId>,
        _source_id: FactId,
        _source: &SparseCallFact,
        out: &mut FlowSink<SparseCallFact>,
    ) {
        out.pass_through();
    }

    fn call_to_return_flow_out(
        &self,
        _module: &Module,
        _call: InstId,
        _return_site: InstId,
        _source_id: FactId,
        _source: &SparseCallFact,
        out: &mut FlowSink<SparseCallFact>,
    ) {
        out.pass_through();
    }
}

#[test]
fn wave42_sparse_jump_cache_records_exact_bypassed_calls() {
    let mut m = mk_module();
    let (fn_sp_call, _) = add_static_fn(&mut m, "w42_sp_call", 1);
    let (fn_diamond, _) = add_static_fn(&mut m, "w42_diamond", 1);
    let (fn_callee, _) = add_static_fn(&mut m, "w42_rel_callee", 0);
    let (fn_zero_only, _) = add_static_fn(&mut m, "w42_zero_only", 0);
    let (fn_dead, _) = add_static_fn(&mut m, "w42_dead", 0);

    // 1. `fn_sp_call`: `sp` itself IS an irrelevant `Op::Call` (`p0()`), followed by
    //    relevant `rel_mid`, followed by irrelevant `mid_call`, followed by `Return`.
    let sp_b = entry_of(&m, fn_sp_call);
    let sp_p0 = m.func(fn_sp_call).unwrap().params[0];
    let (sp_irrel_call, _) = emit_call(&mut m, sp_b, sp_p0);
    let rel_mid_v = load_num(&mut m, sp_b, 10.0);
    let rel_mid_inst = inst_of(&m, rel_mid_v);
    let (mid_irrel_call, mid_v) = emit_call(&mut m, sp_b, sp_p0);
    emit_void(&mut m, sp_b, Op::Return { value: Some(mid_v) });

    // 2. `fn_diamond`: entry relevant `LoadConst` -> `Branch` to:
    //    - `b_left`: irrelevant `left_irrel_call` -> `b_join`
    //    - `b_right`: relevant `right_rel_call` (calling `fn_callee` + `fn_zero_only`? no,
    //      calling `fn_callee`) whose return site IS an irrelevant `ret_site_irrel_call` -> `b_join`
    //    - `b_join`: relevant `join_inst` -> `Return`
    let d_entry = entry_of(&m, fn_diamond);
    let d_p0 = m.func(fn_diamond).unwrap().params[0];
    let b_left = add_block(&mut m, fn_diamond);
    let b_right = add_block(&mut m, fn_diamond);
    let b_join = add_block(&mut m, fn_diamond);

    let d_cond = load_num(&mut m, d_entry, 1.0);
    let d_entry_rel = inst_of(&m, d_cond);
    emit_void(
        &mut m,
        d_entry,
        Op::CondBranch {
            cond: d_cond,
            true_dest: b_left,
            false_dest: b_right,
        },
    );
    link(&mut m, d_entry, b_left);
    link(&mut m, d_entry, b_right);

    let (left_irrel_call, _) = emit_call(&mut m, b_left, d_p0);
    emit_void(&mut m, b_left, Op::Branch { dest: b_join });
    link(&mut m, b_left, b_join);

    let (right_rel_call, _) = emit_call(&mut m, b_right, d_p0);
    let (ret_site_irrel_call, _) = emit_call(&mut m, b_right, d_p0);
    emit_void(&mut m, b_right, Op::Branch { dest: b_join });
    link(&mut m, b_right, b_join);

    let join_v = load_num(&mut m, b_join, 2.0);
    let join_rel = inst_of(&m, join_v);
    emit_void(
        &mut m,
        b_join,
        Op::Return {
            value: Some(join_v),
        },
    );

    // `fn_callee`: calls `fn_zero_only` ONLY with `Zero` (because `fn_callee_call` is irrelevant
    // for `Track`? No: keep `fn_callee` pure `Return`, and put `zero_only_call` inside
    // `fn_zero_only` called from `sp_irrel_call` which only propagates `Zero`!).
    let cb = entry_of(&m, fn_callee);
    let cv = load_num(&mut m, cb, 3.0);
    emit_void(&mut m, cb, Op::Return { value: Some(cv) });

    let zb = entry_of(&m, fn_zero_only);
    let zv = load_num(&mut m, zb, 4.0);
    let (zero_only_call, zret) = emit_call(&mut m, zb, zv);
    emit_void(&mut m, zb, Op::Return { value: Some(zret) });

    let db = entry_of(&m, fn_dead);
    let dv = load_num(&mut m, db, 5.0);
    let (dead_call, dret) = emit_call(&mut m, db, dv);
    emit_void(&mut m, db, Op::Return { value: Some(dret) });

    let mut cg = MapCg::default();
    cg.add(right_rel_call, fn_callee);
    cg.add(sp_irrel_call, fn_zero_only);

    let rel_insts: BTreeSet<InstId> = [rel_mid_inst, d_entry_rel, right_rel_call, join_rel]
        .into_iter()
        .collect();

    for use_class in [false, true] {
        let prob = SparseBypassProblem {
            fn_sp_call,
            fn_diamond,
            rel_insts: rel_insts.clone(),
            use_class,
        };
        let res = IfdsSolver::new(&m, &prob, &cg, IfdsConfig::default()).solve();

        let mut bypassed = Vec::new();
        res.for_each_sparse_bypassed_call(|iid| bypassed.push(iid));
        let mut expected = vec![
            sp_irrel_call,
            mid_irrel_call,
            left_irrel_call,
            ret_site_irrel_call,
        ];
        expected.sort_unstable();
        assert_eq!(
            bypassed, expected,
            "exact bypassed call set mismatch for use_class={use_class}"
        );
        assert!(!bypassed.contains(&right_rel_call));
        assert!(!bypassed.contains(&zero_only_call));
        assert!(!bypassed.contains(&dead_call));

        // Check `sparse_bypassed_call_words` matches `bypassed` bit-for-bit.
        let words = res.sparse_bypassed_call_words();
        for &iid in &expected {
            let idx = iid.index();
            assert_ne!((words[idx >> 6] >> (idx & 63)) & 1, 0);
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ReopenFact {
    Zero,
    SeededLeaf,
    BalancedHelperFact,
}

struct ReopenUnbalancedProblem {
    seeded_leaf: FuncId,
    balanced_helper: FuncId,
    caller_early: FuncId,
    caller_late: FuncId,
    caller_third: FuncId,
    unlock_inst: InstId,
    cs_late: InstId,
    cs_third: InstId,
    state: RefCell<ReopenState>,
}

#[derive(Default)]
struct ReopenState {
    late_admitted: bool,
    reopened: Vec<FuncId>,
}

impl IfdsProblem for ReopenUnbalancedProblem {
    type Fact = ReopenFact;

    fn zero(&self) -> ReopenFact {
        ReopenFact::Zero
    }

    fn initial_seeds(&self) -> Vec<(FuncId, ReopenFact)> {
        vec![
            (self.seeded_leaf, ReopenFact::SeededLeaf),
            (self.caller_early, ReopenFact::Zero),
        ]
    }

    fn allow_unbalanced_return(
        &self,
        _module: &Module,
        call_site: Option<InstId>,
        _callee: FuncId,
        _exit: InstId,
        _source_id: FactId,
        _source: &ReopenFact,
    ) -> bool {
        if call_site == Some(self.cs_late) || call_site == Some(self.cs_third) {
            return self.state.borrow().late_admitted;
        }
        true
    }

    fn take_reopened_unbalanced_funcs(&self, out: &mut Vec<FuncId>) {
        out.append(&mut self.state.borrow_mut().reopened);
    }

    fn normal_flow_out(
        &self,
        _module: &Module,
        curr: InstId,
        _succ: InstId,
        _source_id: FactId,
        source: &ReopenFact,
        out: &mut FlowSink<ReopenFact>,
    ) {
        out.pass_through();
        // Once `SeededLeaf` arrives in `caller_early` and reaches `unlock_inst`,
        // widen Phase-2 admission to `caller_late` + `caller_third` and reopen both
        // `seeded_leaf` (already popped in Phase 2!) and `balanced_helper`!
        if curr == self.unlock_inst && *source == ReopenFact::SeededLeaf {
            let mut st = self.state.borrow_mut();
            if !st.late_admitted {
                st.late_admitted = true;
                st.reopened.push(self.seeded_leaf);
                st.reopened.push(self.balanced_helper);
                // Duplicate entry in the same batch must also be deduplicated cleanly.
                st.reopened.push(self.seeded_leaf);
            }
        }
    }

    fn call_flow_out(
        &self,
        _module: &Module,
        _call: InstId,
        _callee: FuncId,
        _source_id: FactId,
        source: &ReopenFact,
        out: &mut FlowSink<ReopenFact>,
    ) {
        if *source == ReopenFact::Zero {
            out.pass_through();
        }
    }

    fn return_flow_out(
        &self,
        module: &Module,
        _call_site: Option<InstId>,
        callee: FuncId,
        exit: InstId,
        _return_site: Option<InstId>,
        _source_id: FactId,
        source: &ReopenFact,
        out: &mut FlowSink<ReopenFact>,
    ) {
        if !matches!(module.inst(exit).map(|i| &i.op), Some(Op::Return { .. })) {
            return;
        }
        out.pass_through();
        if callee == self.balanced_helper && *source == ReopenFact::Zero {
            out.emit(ReopenFact::BalancedHelperFact);
        }
    }

    fn call_to_return_flow_out(
        &self,
        _module: &Module,
        _call: InstId,
        _return_site: InstId,
        _source_id: FactId,
        _source: &ReopenFact,
        out: &mut FlowSink<ReopenFact>,
    ) {
        out.pass_through();
    }
}

#[test]
fn wave42_reopened_unbalanced_funcs_redelivers_settled_zero_exits_to_newly_admitted_callers() {
    let mut m = mk_module();
    let (seeded_leaf, _) = add_static_fn(&mut m, "w42_seeded_leaf", 0);
    let (balanced_helper, _) = add_static_fn(&mut m, "w42_bal_helper", 0);
    let (caller_early, _) = add_static_fn(&mut m, "w42_caller_early", 0);
    let (caller_late, _) = add_static_fn(&mut m, "w42_caller_late", 0);
    let (caller_third, _) = add_static_fn(&mut m, "w42_caller_third", 0);

    // `seeded_leaf`: returns
    {
        let b = entry_of(&m, seeded_leaf);
        let v = load_num(&mut m, b, 1.0);
        emit_void(&mut m, b, Op::Return { value: Some(v) });
    }
    // `balanced_helper`: returns `BalancedHelperFact` from `Zero`
    {
        let b = entry_of(&m, balanced_helper);
        let v = load_num(&mut m, b, 2.0);
        emit_void(&mut m, b, Op::Return { value: Some(v) });
    }
    // `caller_early`: calls `balanced_helper` (giving `balanced_helper` a settled `Zero` exit in
    // Phase 1!), then has an unseeded-style call? Wait: `caller_early` is seeded with `Zero`,
    // so to receive `seeded_leaf` via Phase-2 unbalanced return, `caller_early` must NOT pass
    // balanced `Zero` into `seeded_leaf` — wait: let `unseeded_mid` call `seeded_leaf`!
    let (unseeded_mid, _) = add_static_fn(&mut m, "w42_unseeded_mid", 0);

    // `caller_early` (seeded `Zero`) calls `balanced_helper` (so `balanced_helper` gets a
    // settled `Zero` exit while `seeded_or_unbalanced[balanced_helper] == false`!).
    let eb = entry_of(&m, caller_early);
    let ec = load_num(&mut m, eb, 3.0);
    let (cs_early_helper, ev) = emit_call(&mut m, eb, ec);
    emit_void(&mut m, eb, Op::Return { value: Some(ev) });

    // `unseeded_mid` (NOT initially seeded!) calls `seeded_leaf`, then hits `unlock_inst` -> Return.
    let mb = entry_of(&m, unseeded_mid);
    let mc = load_num(&mut m, mb, 4.0);
    let (cs_mid_leaf, _) = emit_call(&mut m, mb, mc);
    let unlock_v = load_num(&mut m, mb, 44.0);
    let unlock_inst = inst_of(&m, unlock_v);
    let mid_ret = emit_void(
        &mut m,
        mb,
        Op::Return {
            value: Some(unlock_v),
        },
    );

    // `caller_late` (NOT initially seeded, initially blocked!) calls `seeded_leaf` -> Return.
    let lb = entry_of(&m, caller_late);
    let lc = load_num(&mut m, lb, 5.0);
    let (cs_late, lv) = emit_call(&mut m, lb, lc);
    let late_ret = emit_void(&mut m, lb, Op::Return { value: Some(lv) });

    // `caller_third` (NOT initially seeded, initially blocked!) calls `balanced_helper` -> Return.
    let tb = entry_of(&m, caller_third);
    let tc = load_num(&mut m, tb, 6.0);
    let (cs_third, tv) = emit_call(&mut m, tb, tc);
    let third_ret = emit_void(&mut m, tb, Op::Return { value: Some(tv) });

    let mut cg = MapCg::default();
    cg.add(cs_early_helper, balanced_helper);
    cg.add(cs_mid_leaf, seeded_leaf);
    cg.add(cs_late, seeded_leaf);
    cg.add(cs_third, balanced_helper);

    let prob = ReopenUnbalancedProblem {
        seeded_leaf,
        balanced_helper,
        caller_early,
        caller_late,
        caller_third,
        unlock_inst,
        cs_late,
        cs_third,
        state: RefCell::new(ReopenState::default()),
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

    assert!(res.is_reached(mid_ret, &ReopenFact::SeededLeaf));
    assert!(
        res.is_reached(late_ret, &ReopenFact::SeededLeaf),
        "reopened seeded_leaf must re-deliver already-settled Zero exit to newly admitted caller_late"
    );
    assert!(
        res.is_reached(third_ret, &ReopenFact::BalancedHelperFact),
        "reopened balanced_helper must deliver settled Zero exit to newly admitted caller_third"
    );
    assert_eq!(res.path_edge_count(), res.raw_path_edges().len());
    let _ = (prob.caller_late, prob.caller_third);
}

#[test]
fn wave42_compact_u32_set_overflow_clear_and_small_set_non_stickiness() {
    let mut set = CompactU32Set::default();
    assert_eq!(set.overflow_len(), None);

    // 1. `<= 8` items never allocate `overflow`.
    for x in [30u32, 10, 20, 40, 50, 60, 70, 80] {
        assert!(set.insert(x));
    }
    assert!(!set.insert(20));
    assert!(!set.insert(80));
    assert_eq!(set.len(), 8);
    assert_eq!(set.overflow_len(), None);

    // 2. 9th distinct item transitions to `overflow` (`len == 9..=12`).
    for x in [90u32, 100, 110, 120] {
        assert!(set.insert(x));
    }
    assert!(!set.insert(10));
    assert!(!set.insert(110));
    assert_eq!(set.len(), 12);
    assert_eq!(set.overflow_len(), Some(12));
    assert_eq!(
        set.items(),
        &[30, 10, 20, 40, 50, 60, 70, 80, 90, 100, 110, 120]
    );

    // 3. `clear()` after `> 8` empties `overflow`, and subsequent `<= 8` rounds
    //    NEVER touch `overflow` (`overflow_len()` stays `Some(0)`!).
    set.clear();
    assert!(set.is_empty());
    assert_eq!(set.overflow_len(), Some(0));

    for x in [1u32, 2, 3, 4, 5, 6, 7, 8] {
        assert!(set.insert(x));
    }
    assert!(!set.insert(4));
    assert!(!set.insert(8));
    assert_eq!(set.len(), 8);
    assert_eq!(
        set.overflow_len(),
        Some(0),
        "<= 8 insertions after overflow must not populate HashSet"
    );
    set.clear();
    assert_eq!(set.overflow_len(), Some(0));

    // 4. Subsequent `> 8` round re-populates `overflow` cleanly with zero stale items.
    for x in 100..110u32 {
        assert!(set.insert(x));
    }
    // Stale item `4` from previous `<= 8` round is NOT falsely treated as present:
    assert!(set.insert(4));
    assert!(!set.insert(105));
    assert_eq!(set.len(), 11);
    assert_eq!(set.overflow_len(), Some(11));
}

#[test]
fn wave42_delta_scratch_zero_copy_ultra_sparse_spilled_and_factored_slab_settling() {
    // 1. Prime `DeltaScratch` with large `spare_spilled` and `spare_dense` via `WordAcc`.
    let mut acc = WordAcc::new();
    let mut scratch = DeltaScratch::new();

    let mut prime_dn = HybridBitSet::new();
    for w in 0..120u32 {
        prime_dn.insert(w * 64 + 3);
    }
    assert!(prime_dn.is_dense());
    acc.or_bitset(&prime_dn);
    acc.drain_into_scratch(&mut scratch);
    let (_, peak_dn_cap) = scratch.active_or_spare_caps();
    assert!(peak_dn_cap >= 120);

    let is_spilled = |s: &HybridBitSet| !s.is_inline_zero_cap() && !s.is_dense();
    let spilled_cap = |s: &mut HybridBitSet| -> Option<usize> {
        if !is_spilled(s) {
            return None;
        }
        let mut tmp = DeltaScratch::new();
        tmp.drain_from(s);
        let (sp, _) = tmp.active_or_spare_caps();
        *s = std::mem::take(&mut tmp.set);
        Some(sp)
    };
    let dense_cap = |s: &mut HybridBitSet| -> Option<usize> {
        if !s.is_dense() {
            return None;
        }
        let mut tmp = DeltaScratch::new();
        tmp.drain_from(s);
        let (_, dn) = tmp.active_or_spare_caps();
        *s = std::mem::take(&mut tmp.set);
        Some(dn)
    };

    let mut prime_sp = HybridBitSet::new();
    for k in 0..30u32 {
        prime_sp.insert((k * 10) * 64 + 7);
    }
    assert!(is_spilled(&prime_sp));
    acc.or_bitset(&prime_sp);
    acc.drain_into_scratch(&mut scratch);
    let (peak_sp_cap, retained_dn_cap) = scratch.active_or_spare_caps();
    assert!(peak_sp_cap >= 30);
    assert_eq!(retained_dn_cap, peak_dn_cap);

    // 2. Zero-copy ownership transfer on smaller `Spilled` and `Dense` `drain_from`!
    let mut small_sp = HybridBitSet::new();
    for w in 0..6u32 {
        small_sp.insert(w * 64 + 11);
    }
    let orig_sp_cap = spilled_cap(&mut small_sp).unwrap();
    assert!(orig_sp_cap < peak_sp_cap);
    scratch.drain_from(&mut small_sp);
    assert!(small_sp.is_inline_zero_cap() && small_sp.is_empty());
    assert_eq!(
        spilled_cap(&mut scratch.set),
        Some(orig_sp_cap),
        "DeltaScratch::drain_from must move Spilled Vec buffer with zero element copying"
    );
    assert_eq!(scratch.active_or_spare_caps(), (peak_sp_cap, peak_dn_cap));

    let mut small_dn = HybridBitSet::new();
    for w in 0..40u32 {
        small_dn.insert(w * 64 + 17);
    }
    let orig_dn_cap = dense_cap(&mut small_dn).unwrap();
    assert!(orig_dn_cap < peak_dn_cap);
    scratch.drain_from(&mut small_dn);
    assert!(small_dn.is_inline_zero_cap() && small_dn.is_empty());
    assert_eq!(
        dense_cap(&mut scratch.set),
        Some(orig_dn_cap),
        "DeltaScratch::drain_from must move Dense Vec buffer with zero element copying"
    );
    assert_eq!(scratch.active_or_spare_caps(), (peak_sp_cap, peak_dn_cap));

    // Next `WordAcc::drain_into_scratch` reuses the retained `peak_sp_cap` buffer!
    acc.or_bitset(&prime_sp);
    acc.drain_into_scratch(&mut scratch);
    assert_eq!(spilled_cap(&mut scratch.set), Some(peak_sp_cap));

    // 3. Ultra-sparse `200`-block set (`stride 10` words, `max_w = 1990`, `< 25%` occupancy)
    //    stays `Spilled` across `insert`, `union_with`, `propagate_into`, and `WordAcc`!
    let mut ultra_sparse = HybridBitSet::new();
    let mut exp_ultra = BTreeSet::new();
    for b in 0..200u32 {
        let id = (b * 10) * 64 + (b % 61);
        assert!(ultra_sparse.insert(id));
        exp_ultra.insert(id);
    }
    assert_eq!(ultra_sparse.len(), 200);
    assert!(
        is_spilled(&ultra_sparse),
        "200 ultra-sparse blocks (< 25% occupancy) must stay Spilled"
    );
    assert_eq!(ultra_sparse.iter().collect::<BTreeSet<_>>(), exp_ultra);
    acc.or_bitset(&ultra_sparse);
    acc.drain_into_scratch(&mut scratch);
    assert!(is_spilled(&scratch.set));

    // 4. `FactoredGraph` sparse `v_delta` slab recycling + dual `(VId, UncVId)` settling
    //    in both arrival orders (normal-then-uncaught AND uncaught-then-normal).
    let mut fg = FactoredGraph::new();
    let i_norm_first = InstId::new(10);
    let i_unc_first = InstId::new(20);
    let i_unc_only = InstId::new(30);

    let v1 = fg.intern_vid(i_norm_first, 1);
    let v2 = fg.intern_vid(i_unc_first, 2);
    fg.begin_out_edges();
    fg.push_out_edge(v2);
    fg.finish_out_edges(v1);

    // `i_norm_first`: normal `{1}` arrives BEFORE uncaught `{2}`.
    assert!(fg.seed_vid_anchor(v1, 1));
    let uv1 = fg.intern_unc_vid(i_norm_first, 1);
    assert!(fg.insert_unc_anchor(uv1, 2));

    // `i_unc_first`: uncaught `{3}` arrives BEFORE normal `{1}` (via delta drain from `v1`).
    let uv2 = fg.intern_unc_vid(i_unc_first, 2);
    assert!(fg.insert_unc_anchor(uv2, 3));

    // `i_unc_only`: uncaught-only `{4}`.
    let uv3 = fg.intern_unc_vid(i_unc_only, 3);
    assert!(fg.insert_unc_anchor(uv3, 4));

    while let Some(vid) = fg.pop_work() {
        fg.drain_vertex_delta(vid, &mut scratch);
    }
    let (settled_nf, settled_anc, total_edges) = fg.into_settled();
    assert_eq!(
        settled_nf,
        vec![(i_norm_first, 1), (i_unc_first, 2), (i_unc_only, 3)]
    );
    assert_eq!(settled_anc[0].iter().collect::<Vec<_>>(), vec![1, 2]);
    assert_eq!(settled_anc[1].iter().collect::<Vec<_>>(), vec![1, 3]);
    assert_eq!(settled_anc[2].iter().collect::<Vec<_>>(), vec![4]);
    assert_eq!(total_edges, 5);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum HotCsrFact {
    Zero,
    EntryAnchor(u16),
    Derived(u16),
    OtherCalleeAnchor,
    UnusedAnchor,
}

struct HotNodeCsrProblem {
    root: FuncId,
    root_gen: InstId,
    hot_callee: FuncId,
    other_callee: FuncId,
    arm_hi_gen: InstId,
    arm_lo_gen: InstId,
}

impl IfdsProblem for HotNodeCsrProblem {
    type Fact = HotCsrFact;

    fn zero(&self) -> HotCsrFact {
        HotCsrFact::Zero
    }

    fn initial_seeds(&self) -> Vec<(FuncId, HotCsrFact)> {
        vec![(self.root, HotCsrFact::Zero)]
    }

    fn normal_flow_out(
        &self,
        _module: &Module,
        curr: InstId,
        _succ: InstId,
        _source_id: FactId,
        source: &HotCsrFact,
        out: &mut FlowSink<HotCsrFact>,
    ) {
        out.pass_through();
        if curr == self.root_gen && *source == HotCsrFact::Zero {
            // Pre-intern `Derived(0..80)` in ascending `FactId` order, plus anchors,
            // so `Derived(0..40)` have LOWER `FactId`s than `Derived(40..80)` even
            // though `hot_callee` will deliver `Derived(40..80)` BEFORE `Derived(0..40)`!
            for d in 0..80u16 {
                out.emit(HotCsrFact::Derived(d));
            }
            for a in 0..12u16 {
                out.emit(HotCsrFact::EntryAnchor(a));
            }
            out.emit(HotCsrFact::OtherCalleeAnchor);
            out.emit(HotCsrFact::UnusedAnchor);
        } else if curr == self.arm_hi_gen {
            match *source {
                HotCsrFact::Zero => {
                    out.emit(HotCsrFact::Derived(79));
                    out.emit(HotCsrFact::Derived(60));
                }
                HotCsrFact::EntryAnchor(a) => {
                    for step in 0..4u16 {
                        let d = 40 + ((a * 7 + step * 11) % 40);
                        out.emit(HotCsrFact::Derived(d));
                    }
                }
                _ => {}
            }
        } else if curr == self.arm_lo_gen {
            match *source {
                HotCsrFact::Zero => {
                    out.emit(HotCsrFact::Derived(0));
                    out.emit(HotCsrFact::Derived(19));
                }
                HotCsrFact::EntryAnchor(a) => {
                    for step in 0..4u16 {
                        let d = (a * 5 + step * 9) % 40;
                        out.emit(HotCsrFact::Derived(d));
                    }
                }
                _ => {}
            }
        }
    }

    fn call_flow_out(
        &self,
        _module: &Module,
        _call: InstId,
        callee: FuncId,
        _source_id: FactId,
        source: &HotCsrFact,
        out: &mut FlowSink<HotCsrFact>,
    ) {
        match *source {
            HotCsrFact::Zero => out.pass_through(),
            HotCsrFact::EntryAnchor(a) if callee == self.hot_callee && a < 10 => {
                // `EntryAnchor(10)` and `EntryAnchor(11)` stay out of `hot_callee`
                // (`EntryAnchor(10)` enters `other_callee`; `EntryAnchor(11)` enters none).
                out.pass_through();
            }
            HotCsrFact::EntryAnchor(10) | HotCsrFact::OtherCalleeAnchor
                if callee == self.other_callee =>
            {
                out.pass_through();
            }
            _ => {}
        }
    }

    fn return_flow_out(
        &self,
        _module: &Module,
        _call_site: Option<InstId>,
        _callee: FuncId,
        _exit: InstId,
        _return_site: Option<InstId>,
        _source_id: FactId,
        _source: &HotCsrFact,
        out: &mut FlowSink<HotCsrFact>,
    ) {
        out.pass_through();
    }

    fn call_to_return_flow_out(
        &self,
        _module: &Module,
        _call: InstId,
        _return_site: InstId,
        _source_id: FactId,
        _source: &HotCsrFact,
        out: &mut FlowSink<HotCsrFact>,
    ) {
        out.pass_through();
    }
}

#[test]
fn wave43_log_k_node_csr_and_single_pass_anchor_queries() {
    let mut m = mk_module();
    let (root, _) = add_static_fn(&mut m, "w43_root", 0);
    let (hot_callee, hot_params) = add_static_fn(&mut m, "w43_hot_callee", 1);
    let (other_callee, _) = add_static_fn(&mut m, "w43_other_callee", 0);
    let (dead_fn, _) = add_static_fn(&mut m, "w43_dead_fn", 0);

    let rb = entry_of(&m, root);
    let rc = load_num(&mut m, rb, 1.0);
    let root_gen = inst_of(&m, rc);
    let (cs_hot, _) = emit_call(&mut m, rb, rc);
    let (cs_other, rv) = emit_call(&mut m, rb, rc);
    emit_void(&mut m, rb, Op::Return { value: Some(rv) });

    // `hot_callee`: branches to `b_hi` FIRST (short 1-step arm generating high `FactId`s
    // `Derived(40..80)`) and `b_lo` SECOND (multi-step arm generating low `FactId`s
    // `Derived(0..40)` LATER in BFS worklist order!), merging at `b_join` (`hot_ret`) so
    // first-arrival order at `hot_ret` is strictly non-monotonic in `FactId`!
    let hb_entry = entry_of(&m, hot_callee);
    let b_hi = add_block(&mut m, hot_callee);
    let b_lo_pad = add_block(&mut m, hot_callee);
    let b_lo = add_block(&mut m, hot_callee);
    let b_join = add_block(&mut m, hot_callee);

    emit_void(
        &mut m,
        hb_entry,
        Op::CondBranch {
            cond: hot_params[3],
            true_dest: b_hi,
            false_dest: b_lo_pad,
        },
    );
    link(&mut m, hb_entry, b_hi);
    link(&mut m, hb_entry, b_lo_pad);

    let hi_v = load_num(&mut m, b_hi, 10.0);
    let arm_hi_gen = inst_of(&m, hi_v);
    emit_void(&mut m, b_hi, Op::Branch { dest: b_join });
    link(&mut m, b_hi, b_join);

    let _ = load_num(&mut m, b_lo_pad, 20.0);
    emit_void(&mut m, b_lo_pad, Op::Branch { dest: b_lo });
    link(&mut m, b_lo_pad, b_lo);

    let lo_v = load_num(&mut m, b_lo, 30.0);
    let arm_lo_gen = inst_of(&m, lo_v);
    emit_void(&mut m, b_lo, Op::Branch { dest: b_join });
    link(&mut m, b_lo, b_join);

    let jv = load_num(&mut m, b_join, 40.0);
    let hot_ret = emit_void(&mut m, b_join, Op::Return { value: Some(jv) });

    let ob = entry_of(&m, other_callee);
    let ov = load_num(&mut m, ob, 50.0);
    emit_void(&mut m, ob, Op::Return { value: Some(ov) });

    let db = entry_of(&m, dead_fn);
    let dv = load_num(&mut m, db, 60.0);
    let dead_ret = emit_void(&mut m, db, Op::Return { value: Some(dv) });

    let mut cg = MapCg::default();
    cg.add(cs_hot, hot_callee);
    cg.add(cs_other, other_callee);

    let prob = HotNodeCsrProblem {
        root,
        root_gen,
        hot_callee,
        other_callee,
        arm_hi_gen,
        arm_lo_gen,
    };
    let res = IfdsSolver::new(&m, &prob, &cg, IfdsConfig::default()).solve();

    // 1. Verify `>= 64` distinct facts reached `hot_ret` AND that first-arrival order is
    //    genuinely out-of-order relative to `FactId` while `facts_at` preserves exact
    //    first-arrival order (`N20`).
    let expected_first_arrival: Vec<HotCsrFact> = res
        .reached_node_facts()
        .iter()
        .filter(|&&(inst, _)| inst == hot_ret)
        .filter_map(|&(_, fid)| {
            let f = *res.fact_by_id(fid)?;
            (f != HotCsrFact::Zero).then_some(f)
        })
        .collect();
    assert!(
        expected_first_arrival.len() >= 64,
        "expected >= 64 non-zero facts at hot_ret, got {}",
        expected_first_arrival.len()
    );
    let arrival_fids: Vec<u32> = expected_first_arrival
        .iter()
        .map(|f| res.id_of_fact(f).unwrap())
        .collect();
    assert!(
        arrival_fids.windows(2).any(|w| w[0] > w[1]),
        "first-arrival FactIds at hot_ret must not be monotonically sorted"
    );
    assert_eq!(
        res.facts_at(hot_ret, &HotCsrFact::Zero),
        expected_first_arrival
    );

    // 2. Verify `O(log K)` `is_reached` across all candidate facts and unreached nodes.
    assert!(res.is_reached(hot_ret, &HotCsrFact::Zero));
    for d in 0..80u16 {
        let f = HotCsrFact::Derived(d);
        let exp = expected_first_arrival.contains(&f);
        assert_eq!(res.is_reached(hot_ret, &f), exp);
    }
    assert!(!res.is_reached(hot_ret, &HotCsrFact::OtherCalleeAnchor));
    assert!(!res.is_reached(hot_ret, &HotCsrFact::Derived(999)));
    assert!(!res.is_reached(dead_ret, &HotCsrFact::Zero));
    assert!(!res.is_reached(InstId::new(u32::MAX), &HotCsrFact::Zero));

    // 3. Build ground-truth `(src_fid, dst_fid)` relation at `hot_ret` from `raw_path_edges`
    //    and exhaustively cross-check `has_anchor_at`, `for_each_anchor_at`,
    //    `has_any_fact_with_anchor_at`, and `for_each_fact_with_anchor_at`!
    let mut gt_by_dst: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    let mut gt_pairs: BTreeSet<(u32, u32)> = BTreeSet::new();
    for &(src_fid, inst, dst_fid) in res.raw_path_edges() {
        if inst == hot_ret {
            gt_by_dst.entry(dst_fid).or_default().push(src_fid);
            gt_pairs.insert((src_fid, dst_fid));
        }
    }
    let hot_arrival_all_fids: Vec<u32> = res
        .reached_node_facts()
        .iter()
        .filter_map(|&(inst, fid)| (inst == hot_ret).then_some(fid))
        .collect();

    let max_fid = res.facts.len() as u32;
    for src_fid in 0..(max_fid + 4) {
        let mut expected_dsts_in_arrival_order = Vec::new();
        for &dst_fid in &hot_arrival_all_fids {
            let exp = gt_pairs.contains(&(src_fid, dst_fid));
            assert_eq!(res.has_anchor_at(hot_ret, dst_fid, src_fid), exp);
            if exp {
                expected_dsts_in_arrival_order.push(dst_fid);
            }
        }
        // Unreached `target_fact_id`s at `hot_ret` (including gaps between min/max FactId)
        // must return `false` from `O(log K)` `partition_point` lookup.
        for unreached_dst in [max_fid, max_fid + 7, u32::MAX] {
            assert!(!res.has_anchor_at(hot_ret, unreached_dst, src_fid));
            let mut none_srcs = Vec::new();
            res.for_each_anchor_at(hot_ret, unreached_dst, |s| none_srcs.push(s));
            assert!(none_srcs.is_empty());
        }

        assert_eq!(
            res.has_any_fact_with_anchor_at(hot_ret, src_fid),
            !expected_dsts_in_arrival_order.is_empty()
        );
        let mut got_dsts = Vec::new();
        res.for_each_fact_with_anchor_at(hot_ret, src_fid, |dst_fid| got_dsts.push(dst_fid));
        assert_eq!(got_dsts, expected_dsts_in_arrival_order);
    }

    for (&dst_fid, exp_srcs) in &gt_by_dst {
        let mut got_srcs = Vec::new();
        res.for_each_anchor_at(hot_ret, dst_fid, |s| got_srcs.push(s));
        assert_eq!(&got_srcs, exp_srcs);
    }

    // Explicitly verify cross-function anchors (`OtherCalleeAnchor`, `EntryAnchor(10)`)
    // and never-anchor facts (`UnusedAnchor`) reject in `O(1)` at `hot_ret` and `dead_ret`.
    let other_anc_fid = res.id_of_fact(&HotCsrFact::OtherCalleeAnchor).unwrap();
    let e10_fid = res.id_of_fact(&HotCsrFact::EntryAnchor(10)).unwrap();
    let unused_fid = res.id_of_fact(&HotCsrFact::UnusedAnchor).unwrap();
    for &foreign_fid in &[other_anc_fid, e10_fid, unused_fid] {
        assert!(!res.has_any_fact_with_anchor_at(hot_ret, foreign_fid));
        let mut dsts = Vec::new();
        res.for_each_fact_with_anchor_at(hot_ret, foreign_fid, |d| dsts.push(d));
        assert!(dsts.is_empty());
    }
    let zero_fid = res.id_of_fact(&HotCsrFact::Zero).unwrap();
    assert!(!res.has_any_fact_with_anchor_at(dead_ret, zero_fid));
}
