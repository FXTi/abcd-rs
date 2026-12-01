//! Unit tests for the monotone global state-channel lane (`global_lane.rs`, `#99`, `N20`):
//! 1. Direct publisher -> reader routing skipping intermediate conduit functions
//!    (`0` vertices at `mid1`/`mid2` before unbalanced return, `0` global-fact
//!    vertices outside reader instructions), deriving a `Local` return value that
//!    unbalanced-returns through `mid2() -> mid1()` back to `main()`, with exact
//!    [`GlobalOrigin`] provenance.
//! 2. Multi-scope `(fact_id, scope_key)` publication deduplication (`Some(1)` then
//!    `Some(2)`, duplicate scope elision, and `None` dead-publication dropping).
//! 3. Zero-reader published global facts preserved in [`IfdsResult::path_edges`] /
//!    [`IfdsResult::raw_path_edges`] via [`GlobalOrigin`] while
//!    [`IfdsResult::facts_at`] remains empty at non-reader and publisher nodes.
//! 4. Deterministic `step_budget` capping (`N20`) when `GlobalLane` is active.
//! 5. Reader at function `start_point` (`sp` fast-skip bypass), `Op::Call` reader
//!    `can_global_fact_derive_callee_entry` fast guard, `Op::Throw` exit reader
//!    immediate `seeded_or_unbalanced` unwinding, return-flow global publication,
//!    and configuration gate (`follow_returns_past_seeds && sparse_enabled`).

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};

use super::*;
use crate::callgraph::CallGraph;
use crate::testutil::*;
use erek_ir::{BlockId, CallKind, ClassId, FunctionKind, Modifiers, Op, ValueDef, ValueId};

fn add_static_fn(m: &mut Module, name: &str, formals: u16) -> (FuncId, Vec<ValueId>) {
    let f = add_func_named(m, name);
    m.func_mut(f).unwrap().modifiers = Modifiers::STATIC;
    let mut params = Vec::new();
    for idx in 0..(3 + formals) {
        params.push(add_param(m, f, idx));
    }
    (f, params)
}

fn add_external_fn(m: &mut Module, name: &str) -> FuncId {
    let sym = m.sym.intern(name);
    let id = FuncId::new(m.functions.len() as u32);
    let mut fd = erek_ir::FunctionData::new(ClassId::new(0), sym, FunctionKind::Function);
    fd.is_external = true;
    m.functions.push(fd);
    m.classes[0].methods.push(id);
    id
}

fn inst_of(m: &Module, v: ValueId) -> InstId {
    match m.value(v).expect("value").def {
        ValueDef::Inst(i) => i,
        other => panic!("expected ValueDef::Inst, got {other:?}"),
    }
}

fn load_num_inst(m: &mut Module, b: BlockId, x: f64) -> InstId {
    let v = load_number(m, b, x);
    inst_of(m, v)
}

fn emit_static_call(m: &mut Module, b: BlockId, callee: FuncId, args: &[ValueId]) -> ValueId {
    let fn_ref = load_method_ref(m, b, callee);
    emit(
        m,
        b,
        Op::Call {
            callee: fn_ref,
            this: None,
            args: args.to_vec(),
            kind: CallKind::Direct,
        },
    )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ChannelFact {
    Zero,
    Local(ValueId),
    Global(u32),
}

struct GlobalLaneTestProblem {
    seeds: Vec<(FuncId, ChannelFact)>,
    sparse: bool,
    global_lane: bool,
    /// `inst -> ValueId` source minting `Local(v)` from `Zero`.
    gen_locals: BTreeMap<InstId, ValueId>,
    /// `(inst, src_local) -> global_id` store minting `Global(g)` from `Local(src_local)`.
    store_globals_from_local: BTreeMap<(InstId, ValueId), u32>,
    /// `inst -> global_id` store minting `Global(g)` directly from `Zero`.
    store_globals_from_zero: BTreeMap<InstId, u32>,
    /// `(reader_inst, global_id) -> dst_local` load minting `Local(dst_local)` from `Global(g)`.
    load_globals: BTreeMap<(InstId, u32), ValueId>,
    /// `(call_inst, global_id) -> dst_local` CTR minting `Local(dst_local)` from `Global(g)`.
    ctr_load_globals: BTreeMap<(InstId, u32), ValueId>,
    /// `(call_inst, global_id) -> chained_global_id` CTR minting a chained `Global`.
    ctr_chain_globals: BTreeMap<(InstId, u32), u32>,
    /// `(exit_inst, src_fact) -> global_id` return-flow minting `Global(g)`.
    return_publishes: BTreeMap<(InstId, ChannelFact), u32>,
    /// `publisher -> Option<scope_key>` override (`Some(0)` if absent).
    pub_scopes: BTreeMap<InstId, Option<u32>>,
    /// `(global_id, scope_key) -> readers` (possibly unsorted / with duplicates to test `N20` dedup).
    scoped_readers: BTreeMap<(u32, u32), Vec<InstId>>,
    /// Call instructions where `Zero -> Zero` is suppressed so intermediate callers stay unseeded.
    suppress_zero_calls: BTreeSet<InstId>,
    /// Call sites where `can_global_fact_derive_callee_entry` returns `false`.
    deny_global_callee_entry: BTreeSet<InstId>,
    /// Catch block -> exception parameter `ValueId` for `Op::Throw` -> `catch` transfer.
    catch_params: BTreeMap<BlockId, ValueId>,
    /// Observed `(global_id, scope_key)` queries to `collect_global_fact_readers`.
    reader_queries: RefCell<Vec<(u32, u32)>>,
    /// Count of `call_flow_out` evaluations on `ChannelFact::Global`.
    global_call_flow_evals: Cell<usize>,
    /// Optional `(global_id, scope_key) -> Vec<(projected_fact, scope_key)>` projections.
    projections: BTreeMap<(u32, u32), Vec<(ChannelFact, u32)>>,
    /// Count of `normal_flow_out` evaluations on `ChannelFact::Global`.
    reader_global_evals: Cell<usize>,
}

impl GlobalLaneTestProblem {
    fn new(seeds: Vec<(FuncId, ChannelFact)>) -> Self {
        Self {
            seeds,
            sparse: true,
            global_lane: true,
            gen_locals: BTreeMap::new(),
            store_globals_from_local: BTreeMap::new(),
            store_globals_from_zero: BTreeMap::new(),
            load_globals: BTreeMap::new(),
            ctr_load_globals: BTreeMap::new(),
            ctr_chain_globals: BTreeMap::new(),
            return_publishes: BTreeMap::new(),
            pub_scopes: BTreeMap::new(),
            scoped_readers: BTreeMap::new(),
            suppress_zero_calls: BTreeSet::new(),
            deny_global_callee_entry: BTreeSet::new(),
            catch_params: BTreeMap::new(),
            reader_queries: RefCell::new(Vec::new()),
            global_call_flow_evals: Cell::new(0),
            projections: BTreeMap::new(),
            reader_global_evals: Cell::new(0),
        }
    }
}

impl IfdsProblem for GlobalLaneTestProblem {
    type Fact = ChannelFact;

    fn zero(&self) -> ChannelFact {
        ChannelFact::Zero
    }

    fn initial_seeds(&self) -> Vec<(FuncId, ChannelFact)> {
        self.seeds.clone()
    }

    fn sparse_enabled(&self) -> bool {
        self.sparse
    }

    fn is_global_channel_fact(&self, _fact_id: FactId, fact: &ChannelFact) -> bool {
        self.global_lane && matches!(fact, ChannelFact::Global(_))
    }

    fn classify_global_publication(
        &self,
        _module: &Module,
        publisher: InstId,
        _fact_id: FactId,
        _fact: &ChannelFact,
    ) -> Option<u32> {
        self.pub_scopes.get(&publisher).copied().unwrap_or(Some(0))
    }

    fn collect_global_fact_readers(
        &self,
        _module: &Module,
        _publisher: InstId,
        scope_key: u32,
        _fact_id: FactId,
        fact: &ChannelFact,
        out: &mut Vec<InstId>,
    ) {
        if let ChannelFact::Global(gid) = *fact {
            self.reader_queries.borrow_mut().push((gid, scope_key));
            if let Some(readers) = self.scoped_readers.get(&(gid, scope_key)) {
                out.extend_from_slice(readers);
            }
        }
    }

    fn collect_global_channel_projections(
        &self,
        _module: &Module,
        _publisher: InstId,
        scope_key: u32,
        _fact_id: FactId,
        fact: &ChannelFact,
        out: &mut Vec<(ChannelFact, u32)>,
    ) {
        if let ChannelFact::Global(gid) = *fact
            && let Some(projs) = self.projections.get(&(gid, scope_key))
        {
            out.extend_from_slice(projs);
        }
    }

    fn can_global_fact_derive_callee_entry(
        &self,
        _module: &Module,
        call_site: InstId,
        _fact_id: FactId,
        _fact: &ChannelFact,
    ) -> bool {
        !self.deny_global_callee_entry.contains(&call_site)
    }

    fn propagate_zero_to_callee(&self, call: InstId, _callee: FuncId) -> bool {
        !self.suppress_zero_calls.contains(&call)
    }

    fn is_sparse_relevant(
        &self,
        module: &Module,
        _func: FuncId,
        inst_id: InstId,
        _fact_id: FactId,
        fact: &ChannelFact,
    ) -> bool {
        let Some(inst) = module.inst(inst_id) else {
            return true;
        };
        match *fact {
            ChannelFact::Zero => true,
            ChannelFact::Local(v) => {
                if self.store_globals_from_local.contains_key(&(inst_id, v)) {
                    return true;
                }
                match &inst.op {
                    Op::Mov { src } => *src == v,
                    Op::Call { args, .. } => args.contains(&v),
                    Op::Return { value: Some(rv) } => *rv == v,
                    Op::Throw { value } => *value == v,
                    _ => false,
                }
            }
            // Deliberately return `false` for `Global` when `global_lane` is active
            // so `sp_reader_call_guard_throw_exit_reader_and_return_publication`
            // proves `expand_vertex_once` does NOT skip a `start_point` reader!
            ChannelFact::Global(g) => {
                !self.global_lane
                    && (self.load_globals.contains_key(&(inst_id, g))
                        || self.ctr_load_globals.contains_key(&(inst_id, g))
                        || self.ctr_chain_globals.contains_key(&(inst_id, g)))
            }
        }
    }

    fn normal_flow_out(
        &self,
        module: &Module,
        curr: InstId,
        _succ: InstId,
        _source_id: FactId,
        source: &ChannelFact,
        out: &mut FlowSink<ChannelFact>,
    ) {
        match *source {
            ChannelFact::Zero => {
                out.pass_through();
                if let Some(&v) = self.gen_locals.get(&curr) {
                    out.emit(ChannelFact::Local(v));
                }
                if let Some(&g) = self.store_globals_from_zero.get(&curr) {
                    out.emit(ChannelFact::Global(g));
                }
            }
            ChannelFact::Local(v) => {
                out.pass_through();
                if let Some(&g) = self.store_globals_from_local.get(&(curr, v)) {
                    out.emit(ChannelFact::Global(g));
                }
                if let Some(inst) = module.inst(curr)
                    && let Op::Mov { src } = inst.op
                    && src == v
                    && let Some(dst) = inst.result
                {
                    out.emit(ChannelFact::Local(dst));
                }
            }
            ChannelFact::Global(g) => {
                self.reader_global_evals
                    .set(self.reader_global_evals.get() + 1);
                out.pass_through();
                if let Some(&dst) = self.load_globals.get(&(curr, g)) {
                    out.emit(ChannelFact::Local(dst));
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
        source: &ChannelFact,
        out: &mut FlowSink<ChannelFact>,
    ) {
        match *source {
            ChannelFact::Zero => {
                if self.propagate_zero_to_callee(call, callee) {
                    out.pass_through();
                }
            }
            ChannelFact::Local(v) => {
                if let Some(inst) = module.inst(call)
                    && let Op::Call { args, .. } = &inst.op
                    && let Some(fd) = module.func(callee)
                {
                    for (idx, &arg) in args.iter().enumerate() {
                        if arg == v
                            && let Some(&param) = fd.params.get(3 + idx)
                        {
                            out.emit(ChannelFact::Local(param));
                        }
                    }
                }
            }
            ChannelFact::Global(_) => {
                self.global_call_flow_evals
                    .set(self.global_call_flow_evals.get() + 1);
                out.pass_through();
            }
        }
    }

    fn call_to_return_flow_out(
        &self,
        _module: &Module,
        call: InstId,
        _return_site: InstId,
        _source_id: FactId,
        source: &ChannelFact,
        out: &mut FlowSink<ChannelFact>,
    ) {
        out.pass_through();
        if let ChannelFact::Global(g) = *source {
            if let Some(&dst) = self.ctr_load_globals.get(&(call, g)) {
                out.emit(ChannelFact::Local(dst));
            }
            if let Some(&g2) = self.ctr_chain_globals.get(&(call, g)) {
                out.emit(ChannelFact::Global(g2));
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
        source: &ChannelFact,
        out: &mut FlowSink<ChannelFact>,
    ) {
        if let Some(&g) = self.return_publishes.get(&(exit, *source)) {
            out.emit(ChannelFact::Global(g));
        }
        let Some(cs) = call_site else {
            return;
        };
        let Some(exit_inst) = module.inst(exit) else {
            return;
        };
        match (&exit_inst.op, *source) {
            (Op::Return { value: Some(rv) }, ChannelFact::Local(v)) if *rv == v => {
                if let Some(call_inst) = module.inst(cs)
                    && let Some(res) = call_inst.result
                {
                    out.emit(ChannelFact::Local(res));
                }
            }
            (Op::Throw { .. }, ChannelFact::Global(_)) => {
                if let Some(rs) = return_site
                    && let Some(rs_inst) = module.inst(rs)
                    && let Some(&exc_val) = self.catch_params.get(&rs_inst.block)
                {
                    out.emit(ChannelFact::Local(exc_val));
                }
            }
            _ => {}
        }
    }
}

#[test]
fn global_channel_skips_conduits_and_unbalanced_returns_with_origin() {
    let mut m = mk_module();
    let (main_fn, _) = add_static_fn(&mut m, "main", 0);
    let (conduit_w1, _) = add_static_fn(&mut m, "conduit_w1", 0);
    let (writer_fn, _) = add_static_fn(&mut m, "writer", 0);
    let (mid1_fn, _) = add_static_fn(&mut m, "mid1", 0);
    let (mid2_fn, _) = add_static_fn(&mut m, "mid2", 0);
    let (reader_fn, _) = add_static_fn(&mut m, "reader", 0);
    let sink_fn = add_external_fn(&mut m, "sink");

    let b_main = entry_of(&m, main_fn);
    let _cw1 = emit_static_call(&mut m, b_main, conduit_w1, &[]);
    let res_main = emit_static_call(&mut m, b_main, mid1_fn, &[]);
    let call_mid1 = inst_of(&m, res_main);
    let sink_res = emit_static_call(&mut m, b_main, sink_fn, &[res_main]);
    let call_sink = inst_of(&m, sink_res);
    let _ret_main = emit_void(&mut m, b_main, Op::Return { value: None });

    let b_cw1 = entry_of(&m, conduit_w1);
    let _cw = emit_static_call(&mut m, b_cw1, writer_fn, &[]);
    let cw1_after = load_num_inst(&mut m, b_cw1, 99.0);
    let ret_cw1 = emit_void(&mut m, b_cw1, Op::Return { value: None });

    let b_writer = entry_of(&m, writer_fn);
    let tainted_src = load_number(&mut m, b_writer, 42.0);
    let src_inst = inst_of(&m, tainted_src);
    let store_inst = load_num_inst(&mut m, b_writer, 1.0);
    let ret_writer = emit_void(&mut m, b_writer, Op::Return { value: None });

    let b_mid1 = entry_of(&m, mid1_fn);
    let m1_pre = load_num_inst(&mut m, b_mid1, 10.0);
    let res_m1 = emit_static_call(&mut m, b_mid1, mid2_fn, &[]);
    let call_mid2 = inst_of(&m, res_m1);
    let _ret_m1 = emit_void(
        &mut m,
        b_mid1,
        Op::Return {
            value: Some(res_m1),
        },
    );

    let b_mid2 = entry_of(&m, mid2_fn);
    let m2_pre = load_num_inst(&mut m, b_mid2, 20.0);
    let res_m2 = emit_static_call(&mut m, b_mid2, reader_fn, &[]);
    let call_reader = inst_of(&m, res_m2);
    let _ret_m2 = emit_void(
        &mut m,
        b_mid2,
        Op::Return {
            value: Some(res_m2),
        },
    );

    let b_reader = entry_of(&m, reader_fn);
    let reader_entry_dummy = load_num_inst(&mut m, b_reader, 30.0);
    let loaded_val = load_number(&mut m, b_reader, 31.0);
    let load_inst = inst_of(&m, loaded_val);
    let reader_after_dummy = load_num_inst(&mut m, b_reader, 32.0);
    let ret_reader = emit_void(
        &mut m,
        b_reader,
        Op::Return {
            value: Some(loaded_val),
        },
    );

    let cg = CallGraph::build(&m);
    let mut prob = GlobalLaneTestProblem::new(vec![(main_fn, ChannelFact::Zero)]);
    prob.gen_locals.insert(src_inst, tainted_src);
    prob.store_globals_from_local
        .insert((store_inst, tainted_src), 1);
    prob.load_globals.insert((load_inst, 1), loaded_val);
    prob.scoped_readers.insert((1, 0), vec![load_inst]);
    prob.suppress_zero_calls.insert(call_mid1);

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

    for untouched in [m1_pre, call_mid2, m2_pre, call_reader, reader_entry_dummy] {
        assert!(
            !res.has_any_fact_at(untouched),
            "conduit instruction {untouched:?} must have 0 vertices"
        );
    }

    let g1_id = res
        .id_of_fact(&ChannelFact::Global(1))
        .expect("interned Global(1)");
    let zero_id = res.id_of_fact(&ChannelFact::Zero).expect("interned Zero");
    let src_local_id = res
        .id_of_fact(&ChannelFact::Local(tainted_src))
        .expect("interned Local(tainted_src)");

    assert!(res.is_reached(load_inst, &ChannelFact::Global(1)));
    assert!(res.has_anchor_at(load_inst, g1_id, zero_id));
    for non_reader in [
        store_inst,
        ret_writer,
        cw1_after,
        ret_cw1,
        reader_after_dummy,
        ret_reader,
        call_sink,
    ] {
        assert!(
            !res.is_reached(non_reader, &ChannelFact::Global(1)),
            "Global(1) must not step to {non_reader:?}"
        );
    }

    assert!(res.is_reached(ret_reader, &ChannelFact::Local(loaded_val)));
    assert!(res.is_reached(call_sink, &ChannelFact::Local(res_main)));

    let expected_origin = GlobalOrigin {
        publisher: store_inst,
        pred_fact_id: src_local_id,
        is_initial_seed: false,
    };
    assert_eq!(res.global_fact_origin(g1_id), Some(expected_origin));
    assert_eq!(res.global_origins(), &[(g1_id, expected_origin)]);
    assert_eq!(res.path_edge_count(), res.raw_path_edges().len());
}

#[test]
fn multi_scope_publication_deduplicates_and_drops_none_scopes() {
    let mut m = mk_module();
    let (pub_fn, _) = add_static_fn(&mut m, "publisher_fn", 0);
    let (r1_fn, _) = add_static_fn(&mut m, "reader_s1", 0);
    let (r2_fn, _) = add_static_fn(&mut m, "reader_s2", 0);
    let (dead_fn, _) = add_static_fn(&mut m, "reader_dead", 0);

    let b_pub = entry_of(&m, pub_fn);
    let p_s1_first = load_num_inst(&mut m, b_pub, 1.0);
    let p_s1_dup = load_num_inst(&mut m, b_pub, 2.0);
    let p_none = load_num_inst(&mut m, b_pub, 3.0);
    let p_s2 = load_num_inst(&mut m, b_pub, 4.0);
    let p_dead_only = load_num_inst(&mut m, b_pub, 5.0);
    let _ = emit_void(&mut m, b_pub, Op::Return { value: None });

    let b_r1 = entry_of(&m, r1_fn);
    let v_r1 = load_number(&mut m, b_r1, 10.0);
    let r1_inst = inst_of(&m, v_r1);
    let ret_r1 = emit_void(&mut m, b_r1, Op::Return { value: Some(v_r1) });

    let b_r2 = entry_of(&m, r2_fn);
    let v_r2 = load_number(&mut m, b_r2, 20.0);
    let r2_inst = inst_of(&m, v_r2);
    let ret_r2 = emit_void(&mut m, b_r2, Op::Return { value: Some(v_r2) });

    let b_dead = entry_of(&m, dead_fn);
    let dead_inst = load_num_inst(&mut m, b_dead, 30.0);
    let _ = emit_void(&mut m, b_dead, Op::Return { value: None });

    let cg = CallGraph::build(&m);
    let mut prob = GlobalLaneTestProblem::new(vec![(pub_fn, ChannelFact::Zero)]);
    prob.store_globals_from_zero.insert(p_s1_first, 7);
    prob.store_globals_from_zero.insert(p_s1_dup, 7);
    prob.store_globals_from_zero.insert(p_none, 7);
    prob.store_globals_from_zero.insert(p_s2, 7);
    prob.store_globals_from_zero.insert(p_dead_only, 8);

    prob.pub_scopes.insert(p_s1_first, Some(1));
    prob.pub_scopes.insert(p_s1_dup, Some(1));
    prob.pub_scopes.insert(p_none, None);
    prob.pub_scopes.insert(p_s2, Some(2));
    prob.pub_scopes.insert(p_dead_only, None);

    prob.scoped_readers.insert((7, 1), vec![r1_inst, r1_inst]);
    prob.scoped_readers
        .insert((7, 2), vec![r2_inst, r1_inst, r2_inst]);
    prob.scoped_readers.insert((8, 0), vec![dead_inst]);
    prob.load_globals.insert((r1_inst, 7), v_r1);
    prob.load_globals.insert((r2_inst, 7), v_r2);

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

    assert_eq!(&*prob.reader_queries.borrow(), &[(7, 1), (7, 2)]);

    assert!(res.is_reached(ret_r1, &ChannelFact::Local(v_r1)));
    assert!(res.is_reached(ret_r2, &ChannelFact::Local(v_r2)));
    assert!(!res.has_any_fact_at(dead_inst));

    let zero_id = res.id_of_fact(&ChannelFact::Zero).unwrap();
    let g7_id = res.id_of_fact(&ChannelFact::Global(7)).unwrap();
    let g8_id = res.id_of_fact(&ChannelFact::Global(8)).unwrap();
    assert_eq!(
        res.global_fact_origin(g7_id),
        Some(GlobalOrigin {
            publisher: p_s1_first,
            pred_fact_id: zero_id,
            is_initial_seed: false,
        })
    );
    assert_eq!(
        res.global_fact_origin(g8_id),
        Some(GlobalOrigin {
            publisher: p_dead_only,
            pred_fact_id: zero_id,
            is_initial_seed: false,
        })
    );
}

#[test]
fn zero_reader_published_facts_appear_in_path_edges_without_polluting_facts_at() {
    let mut m = mk_module();
    let (entry_fn, _) = add_static_fn(&mut m, "entry", 0);
    let (other_fn, _) = add_static_fn(&mut m, "other", 0);

    let b_entry = entry_of(&m, entry_fn);
    let v_src = load_number(&mut m, b_entry, 1.0);
    let sp_entry = inst_of(&m, v_src);
    let pub_inst = load_num_inst(&mut m, b_entry, 2.0);
    let ret_entry = emit_void(&mut m, b_entry, Op::Return { value: None });

    let b_other = entry_of(&m, other_fn);
    let non_reader = load_num_inst(&mut m, b_other, 9.0);
    let _ = emit_void(&mut m, b_other, Op::Return { value: None });

    let cg = CallGraph::build(&m);
    let mut prob = GlobalLaneTestProblem::new(vec![
        (entry_fn, ChannelFact::Zero),
        (entry_fn, ChannelFact::Global(100)),
    ]);
    prob.gen_locals.insert(sp_entry, v_src);
    prob.store_globals_from_local.insert((pub_inst, v_src), 200);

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

    let zero_id = res.id_of_fact(&ChannelFact::Zero).unwrap();
    let v_src_id = res.id_of_fact(&ChannelFact::Local(v_src)).unwrap();
    let g100_id = res.id_of_fact(&ChannelFact::Global(100)).unwrap();
    let g200_id = res.id_of_fact(&ChannelFact::Global(200)).unwrap();

    assert_eq!(
        res.global_fact_origin(g100_id),
        Some(GlobalOrigin {
            publisher: sp_entry,
            pred_fact_id: zero_id,
            is_initial_seed: true,
        })
    );
    assert_eq!(
        res.global_fact_origin(g200_id),
        Some(GlobalOrigin {
            publisher: pub_inst,
            pred_fact_id: v_src_id,
            is_initial_seed: false,
        })
    );

    assert!(res.facts_at(non_reader, &ChannelFact::Zero).is_empty());
    for node in [sp_entry, pub_inst, ret_entry] {
        let facts = res.facts_at(node, &ChannelFact::Zero);
        assert!(!facts.contains(&ChannelFact::Global(100)));
        assert!(!facts.contains(&ChannelFact::Global(200)));
    }

    let edges = res.path_edges();
    assert_eq!(res.path_edge_count(), edges.len());
    assert_eq!(res.raw_path_edges().len(), edges.len());
    assert!(edges.contains(&PathEdge {
        source_fact: ChannelFact::Zero,
        target_node: sp_entry,
        target_fact: ChannelFact::Global(100),
    }));
    assert!(edges.contains(&PathEdge {
        source_fact: ChannelFact::Local(v_src),
        target_node: pub_inst,
        target_fact: ChannelFact::Global(200),
    }));

    let cloned = res.clone();
    assert_eq!(cloned.global_origins(), res.global_origins());
    assert_eq!(cloned.raw_path_edges(), res.raw_path_edges());
}

#[test]
fn step_budget_caps_deterministically_with_global_lane_active() {
    let mut m = mk_module();
    let (pub_fn, _) = add_static_fn(&mut m, "pub_fn", 0);
    let (r1_fn, _) = add_static_fn(&mut m, "r1_fn", 0);
    let (r2_fn, _) = add_static_fn(&mut m, "r2_fn", 0);
    let (caller_fn, _) = add_static_fn(&mut m, "caller_fn", 0);

    let b_caller = entry_of(&m, caller_fn);
    let res_c1 = emit_static_call(&mut m, b_caller, r1_fn, &[]);
    let res_c2 = emit_static_call(&mut m, b_caller, r2_fn, &[]);
    let _ = emit_void(
        &mut m,
        b_caller,
        Op::Return {
            value: Some(res_c2),
        },
    );
    let _ = res_c1;

    let b_pub = entry_of(&m, pub_fn);
    let p1 = load_num_inst(&mut m, b_pub, 1.0);
    let p2 = load_num_inst(&mut m, b_pub, 2.0);
    let _ = emit_void(&mut m, b_pub, Op::Return { value: None });

    let b_r1 = entry_of(&m, r1_fn);
    let v1 = load_number(&mut m, b_r1, 10.0);
    let r1 = inst_of(&m, v1);
    let _ = emit_void(&mut m, b_r1, Op::Return { value: Some(v1) });

    let b_r2 = entry_of(&m, r2_fn);
    let v2 = load_number(&mut m, b_r2, 20.0);
    let r2 = inst_of(&m, v2);
    let _ = emit_void(&mut m, b_r2, Op::Return { value: Some(v2) });

    let cg = CallGraph::build(&m);
    let build_prob = || {
        let mut prob = GlobalLaneTestProblem::new(vec![
            (pub_fn, ChannelFact::Zero),
            (pub_fn, ChannelFact::Global(1)),
        ]);
        prob.store_globals_from_zero.insert(p1, 2);
        prob.store_globals_from_zero.insert(p2, 3);
        prob.scoped_readers.insert((1, 0), vec![r1, r2]);
        prob.scoped_readers.insert((2, 0), vec![r1]);
        prob.scoped_readers.insert((3, 0), vec![r2]);
        prob.load_globals.insert((r1, 1), v1);
        prob.load_globals.insert((r2, 3), v2);
        prob
    };

    let full_prob = build_prob();
    let full = IfdsSolver::new(
        &m,
        &full_prob,
        &cg,
        IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: None,
        },
    )
    .solve();
    assert!(!full.is_capped());
    let full_steps = full.steps_taken();
    assert!(full_steps >= 6);

    for budget in 0..full_steps {
        let p_a = build_prob();
        let r_a = IfdsSolver::new(
            &m,
            &p_a,
            &cg,
            IfdsConfig {
                follow_returns_past_seeds: true,
                step_budget: Some(budget),
            },
        )
        .solve();
        let p_b = build_prob();
        let r_b = IfdsSolver::new(
            &m,
            &p_b,
            &cg,
            IfdsConfig {
                follow_returns_past_seeds: true,
                step_budget: Some(budget),
            },
        )
        .solve();

        assert!(r_a.is_capped(), "budget {budget} < {full_steps} must cap");
        assert_eq!(r_a.steps_taken(), budget);
        assert_eq!(r_a.reached_node_facts(), r_b.reached_node_facts());
        assert_eq!(r_a.global_origins(), r_b.global_origins());
        assert_eq!(r_a.raw_path_edges(), r_b.raw_path_edges());
        assert_eq!(r_a.path_edge_count(), r_a.raw_path_edges().len());
    }

    let p_exact = build_prob();
    let exact = IfdsSolver::new(
        &m,
        &p_exact,
        &cg,
        IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: Some(full_steps),
        },
    )
    .solve();
    assert!(!exact.is_capped());
    assert_eq!(exact.raw_path_edges(), full.raw_path_edges());
    assert_eq!(exact.global_origins(), full.global_origins());
}

#[test]
fn sp_reader_call_guard_throw_exit_reader_and_return_publication() {
    let mut m = mk_module();
    let (pub_fn, _) = add_static_fn(&mut m, "pub_fn", 0);
    let (sp_reader_fn, _) = add_static_fn(&mut m, "sp_reader_fn", 0);
    let (call_reader_fn, _) = add_static_fn(&mut m, "call_reader_fn", 0);
    let (helper_callee, _) = add_static_fn(&mut m, "helper_callee", 0);
    let (throw_reader_fn, _) = add_static_fn(&mut m, "throw_reader_fn", 0);
    let (catcher_fn, _) = add_static_fn(&mut m, "catcher_fn", 0);
    let (final_reader_fn, _) = add_static_fn(&mut m, "final_reader_fn", 0);

    let b_pub = entry_of(&m, pub_fn);
    let _ = load_number(&mut m, b_pub, 1.0);
    let ret_pub = emit_void(&mut m, b_pub, Op::Return { value: None });

    let b_sp = entry_of(&m, sp_reader_fn);
    let v_sp = load_number(&mut m, b_sp, 2.0);
    let sp_reader_inst = inst_of(&m, v_sp);
    let ret_sp_reader = emit_void(&mut m, b_sp, Op::Return { value: Some(v_sp) });

    let b_cr = entry_of(&m, call_reader_fn);
    let call_res = emit_static_call(&mut m, b_cr, helper_callee, &[]);
    let call_reader_inst = inst_of(&m, call_res);
    let ret_cr = emit_void(
        &mut m,
        b_cr,
        Op::Return {
            value: Some(call_res),
        },
    );

    let b_hc = entry_of(&m, helper_callee);
    let hc_sp = load_num_inst(&mut m, b_hc, 3.0);
    let _ = emit_void(&mut m, b_hc, Op::Return { value: None });

    let b_thr = entry_of(&m, throw_reader_fn);
    let thr_val = const_undefined(&mut m);
    let throw_inst = emit_void(&mut m, b_thr, Op::Throw { value: thr_val });

    let b_catch_entry = entry_of(&m, catcher_fn);
    let b_catch_handler = add_block(&mut m, catcher_fn);
    let exc_param = add_exception_param(&mut m, b_catch_handler);
    add_try(
        &mut m,
        catcher_fn,
        vec![b_catch_entry],
        b_catch_handler,
        exc_param,
    );
    let _ = emit_static_call(&mut m, b_catch_entry, throw_reader_fn, &[]);
    let _ = emit_void(&mut m, b_catch_entry, Op::Return { value: None });
    let ret_handler = emit_void(
        &mut m,
        b_catch_handler,
        Op::Return {
            value: Some(exc_param),
        },
    );

    let b_fin = entry_of(&m, final_reader_fn);
    let v_fin = load_number(&mut m, b_fin, 99.0);
    let fin_inst = inst_of(&m, v_fin);
    let ret_fin = emit_void(&mut m, b_fin, Op::Return { value: Some(v_fin) });

    let (top_fn, _) = add_static_fn(&mut m, "top_fn", 0);
    let b_top = entry_of(&m, top_fn);
    let _ = emit_static_call(&mut m, b_top, catcher_fn, &[]);
    let _ = emit_void(&mut m, b_top, Op::Return { value: None });

    let cg = CallGraph::build(&m);
    let mut prob = GlobalLaneTestProblem::new(vec![(pub_fn, ChannelFact::Zero)]);
    prob.return_publishes
        .insert((ret_pub, ChannelFact::Zero), 10);
    prob.return_publishes
        .insert((ret_handler, ChannelFact::Local(exc_param)), 30);
    prob.scoped_readers
        .insert((10, 0), vec![sp_reader_inst, call_reader_inst]);
    prob.scoped_readers.insert((20, 0), vec![throw_inst]);
    prob.scoped_readers.insert((30, 0), vec![fin_inst]);

    prob.load_globals.insert((sp_reader_inst, 10), v_sp);
    prob.deny_global_callee_entry.insert(call_reader_inst);
    prob.ctr_load_globals
        .insert((call_reader_inst, 10), call_res);
    prob.ctr_chain_globals.insert((call_reader_inst, 10), 20);
    prob.catch_params.insert(b_catch_handler, exc_param);
    prob.load_globals.insert((fin_inst, 30), v_fin);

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

    assert_eq!(prob.global_call_flow_evals.get(), 0);
    assert!(!res.has_any_fact_at(hc_sp));

    assert!(res.is_reached(ret_sp_reader, &ChannelFact::Local(v_sp)));
    assert!(res.is_reached(ret_cr, &ChannelFact::Local(call_res)));
    assert!(res.is_reached(ret_handler, &ChannelFact::Local(exc_param)));
    assert!(res.is_reached(ret_fin, &ChannelFact::Local(v_fin)));

    let g10_id = res.id_of_fact(&ChannelFact::Global(10)).unwrap();
    let g20_id = res.id_of_fact(&ChannelFact::Global(20)).unwrap();
    let g30_id = res.id_of_fact(&ChannelFact::Global(30)).unwrap();
    let zero_id = res.id_of_fact(&ChannelFact::Zero).unwrap();
    let exc_id = res.id_of_fact(&ChannelFact::Local(exc_param)).unwrap();

    assert_eq!(
        res.global_fact_origin(g10_id),
        Some(GlobalOrigin {
            publisher: ret_pub,
            pred_fact_id: zero_id,
            is_initial_seed: false,
        })
    );
    assert_eq!(
        res.global_fact_origin(g20_id),
        Some(GlobalOrigin {
            publisher: call_reader_inst,
            pred_fact_id: g10_id,
            is_initial_seed: false,
        })
    );
    assert_eq!(
        res.global_fact_origin(g30_id),
        Some(GlobalOrigin {
            publisher: ret_handler,
            pred_fact_id: exc_id,
            is_initial_seed: false,
        })
    );

    let mut disabled_prob = GlobalLaneTestProblem::new(vec![
        (pub_fn, ChannelFact::Zero),
        (pub_fn, ChannelFact::Global(10)),
    ]);
    disabled_prob.scoped_readers.insert((10, 0), vec![fin_inst]);
    let res_disabled = IfdsSolver::new(
        &m,
        &disabled_prob,
        &cg,
        IfdsConfig {
            follow_returns_past_seeds: false,
            step_budget: None,
        },
    )
    .solve();
    assert!(res_disabled.global_origins().is_empty());
    assert!(!res_disabled.has_any_fact_at(fin_inst));
}

#[test]
fn global_channel_projections_dedup_100_keys_to_single_wildcard() {
    let mut m = mk_module();
    let (pub_fn, _) = add_static_fn(&mut m, "pub_fn", 0);
    let (reader_fn, _) = add_static_fn(&mut m, "reader_fn", 0);
    let b_pub = entry_of(&m, pub_fn);
    let src_v = load_number(&mut m, b_pub, 0.5);
    let pubs: Vec<InstId> = (0..100)
        .map(|i| load_num_inst(&mut m, b_pub, f64::from(i + 1)))
        .collect();
    let _ = emit_void(&mut m, b_pub, Op::Return { value: None });

    let b_r = entry_of(&m, reader_fn);
    let v_out = load_number(&mut m, b_r, 999.0);
    let reader_inst = inst_of(&m, v_out);
    let ret_reader = emit_void(&mut m, b_r, Op::Return { value: Some(v_out) });

    let cg = CallGraph::build(&m);
    let build_prob = || {
        let mut prob = GlobalLaneTestProblem::new(vec![(pub_fn, ChannelFact::Zero)]);
        prob.gen_locals.insert(inst_of(&m, src_v), src_v);
        prob.store_globals_from_local.insert((pubs[0], src_v), 1);
        for (i, &p) in pubs.iter().enumerate().skip(1) {
            prob.store_globals_from_zero.insert(p, (i + 1) as u32);
        }
        for (&p, gid) in pubs.iter().zip(1..=100u32) {
            prob.pub_scopes.insert(p, Some(7));
            prob.projections.insert(
                (gid, 7),
                vec![(ChannelFact::Global(999), 7), (ChannelFact::Zero, 7)],
            );
        }
        prob.scoped_readers.insert((999, 7), vec![reader_inst]);
        prob.load_globals.insert((reader_inst, 999), v_out);
        prob
    };
    let cfg = IfdsConfig {
        follow_returns_past_seeds: true,
        step_budget: None,
    };
    let (p1, p2) = (build_prob(), build_prob());
    let r1 = IfdsSolver::new(&m, &p1, &cg, cfg).solve();
    let r2 = IfdsSolver::new(&m, &p2, &cg, cfg).solve();

    let wc_queries = p1
        .reader_queries
        .borrow()
        .iter()
        .filter(|&&q| q == (999, 7))
        .count();
    assert_eq!(wc_queries, 1);
    assert_eq!(p1.reader_global_evals.get(), 1);
    assert_eq!(
        r1.facts_at(reader_inst, &ChannelFact::Zero),
        vec![ChannelFact::Global(999)]
    );
    assert!(r1.is_reached(ret_reader, &ChannelFact::Local(v_out)));
    let w_id = r1.id_of_fact(&ChannelFact::Global(999)).unwrap();
    let src_id = r1.id_of_fact(&ChannelFact::Local(src_v)).unwrap();
    assert_eq!(
        r1.global_fact_origin(w_id),
        Some(GlobalOrigin {
            publisher: pubs[0],
            pred_fact_id: src_id,
            is_initial_seed: false
        })
    );
    assert_eq!(r1.reached_node_facts(), r2.reached_node_facts());
    assert_eq!(r1.global_origins(), r2.global_origins());
    assert_eq!(r1.raw_path_edges(), r2.raw_path_edges());
}

#[test]
fn consecutive_identical_projected_facts_cached_without_reinterning() {
    use std::hash::Hasher;
    thread_local! {
        static PROJ_HASHES: Cell<usize> = const { Cell::new(0) };
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct CountedFact(u32);
    impl Hash for CountedFact {
        fn hash<H: Hasher>(&self, state: &mut H) {
            if self.0 == 999 {
                PROJ_HASHES.with(|c| c.set(c.get() + 1));
            }
            self.0.hash(state);
        }
    }
    struct MultiScopeProjProblem(FuncId, InstId);
    impl IfdsProblem for MultiScopeProjProblem {
        type Fact = CountedFact;
        fn zero(&self) -> CountedFact {
            CountedFact(0)
        }
        fn initial_seeds(&self) -> Vec<(FuncId, CountedFact)> {
            vec![(self.0, CountedFact(1))]
        }
        fn sparse_enabled(&self) -> bool {
            true
        }
        fn is_global_channel_fact(&self, _id: FactId, f: &CountedFact) -> bool {
            f.0 != 0
        }
        fn collect_global_channel_projections(
            &self,
            _m: &Module,
            _pub_inst: InstId,
            _scope: u32,
            _id: FactId,
            fact: &CountedFact,
            out: &mut Vec<(CountedFact, u32)>,
        ) {
            if fact.0 == 1 {
                out.extend((1..=120u32).map(|s| (CountedFact(999), s)));
            }
        }
        fn collect_global_fact_readers(
            &self,
            _m: &Module,
            _pub_inst: InstId,
            scope: u32,
            _id: FactId,
            fact: &CountedFact,
            out: &mut Vec<InstId>,
        ) {
            if fact.0 == 999 && scope == 120 {
                out.push(self.1);
            }
        }
    }

    let mut m = mk_module();
    let (pub_fn, _) = add_static_fn(&mut m, "pub_fn", 0);
    let (reader_fn, _) = add_static_fn(&mut m, "reader_fn", 0);
    let b_pub = entry_of(&m, pub_fn);
    let b_r = entry_of(&m, reader_fn);
    let _ = emit_void(&mut m, b_pub, Op::Return { value: None });
    let r_inst = emit_void(&mut m, b_r, Op::Return { value: None });
    let cg = CallGraph::build(&m);
    PROJ_HASHES.with(|c| c.set(0));
    let res = IfdsSolver::new(
        &m,
        &MultiScopeProjProblem(pub_fn, r_inst),
        &cg,
        IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: None,
        },
    )
    .solve();
    let hashes_during_solve = PROJ_HASHES.with(Cell::get);
    assert!(res.is_reached(r_inst, &CountedFact(999)));
    // Without `last_proj` caching, 120 identical projections hash `CountedFact(999)` >= 121 times;
    // with `last_proj` caching, `intern_fact` runs once (`get` miss + `insert` = 2 hashes).
    assert_eq!(hashes_during_solve, 2);
}
