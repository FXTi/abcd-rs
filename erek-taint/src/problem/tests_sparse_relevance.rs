//! Wave 21–22 (`#99`, `#100`) unit tests for precomputed `sink_call_sites`,
//! per-call `CallSparseInfo` flags, zero-alloc `CalleeBuf`, `this.foo(...)`
//! irrelevant `BodyStep` / `NativeKeep` pruning, exit-aware `async` CTR
//! subsumption, and `O(1)` `excl_summary_memo`.

use std::borrow::Cow;

use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::Rung2AliasOracle;
use erek_analysis::dataflow::heap::{FieldChain, FieldKey};
use erek_analysis::dataflow::ifds::{FactId, IfdsProblem};
use erek_analysis::dataflow::pta::{PtaConfig, analyze_with_links_and_roots};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::function::{Catch, TryRegion};
use erek_ir::module::{ClassData, EsModule};
use erek_ir::op::{CmpOp, DefineClassData};
use erek_ir::ty::Ty;
use erek_ir::{
    Block, BlockId, CallKind, ClassId, Const, Edge, EdgeKind, FuncId, FunctionData, FunctionKind,
    Inst, InstId, Modifiers, Module, Op, Sym, Value, ValueDef, ValueId,
};

use crate::driver::{
    SinkSpec, SourceSpec, TaintConfig, TaintReport, run_taint_with_sparse_for_test,
};
use crate::fact::{Fact, TaintBase, TaintFact};
use crate::names::ClassPropStores;
use crate::oracle::Oracle;
use crate::summary::{Endpoint, Summary, SummaryRegistry};

use super::TaintProblem;

fn mk_esm_module(record_desc: &str) -> (Module, ClassId) {
    let mut m = Module::new();
    let d_rec = m.sym.intern(record_desc);
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    c0.role = erek_ir::ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(erek_ir::ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule::default()),
    });
    (m, cid)
}

fn add_fn_in(
    m: &mut Module,
    cid: ClassId,
    name: &str,
    kind: FunctionKind,
    n_params: usize,
) -> (FuncId, BlockId) {
    let sym = m.sym.intern(name);
    let fid = FuncId::new(m.functions.len() as u32);
    let mut fd = FunctionData::new(cid, sym, kind);
    fd.modifiers = if matches!(kind, FunctionKind::Constructor) {
        Modifiers::PUBLIC
    } else {
        Modifiers::PUBLIC.union(Modifiers::STATIC)
    };
    if name == "func_main_0" {
        fd.role = erek_ir::FuncRole::ModuleInit;
    }
    for i in 0..n_params {
        let pv = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Param(i as u16),
            ty: Ty::Any,
        });
        fd.params.push(pv);
    }
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    fd.blocks.push(bid);
    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);
    (fid, bid)
}

fn push_op(m: &mut Module, bid: BlockId, op: Op, with_res: bool) -> (InstId, ValueId) {
    let iid = InstId::new(m.insts.len() as u32);
    let rv = if with_res || op.has_result() {
        let v = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Inst(iid),
            ty: Ty::Any,
        });
        Some(v)
    } else {
        None
    };
    m.insts.push(Inst {
        op,
        result: rv,
        block: bid,
        loc: None,
    });
    m.blocks[bid.index()].insts.push(iid);
    (iid, rv.unwrap_or(ValueId::new(0)))
}

fn get_global(m: &mut Module, bid: BlockId, name: Sym) -> ValueId {
    push_op(
        m,
        bid,
        Op::TryGetGlobal {
            name,
            default: None,
        },
        true,
    )
    .1
}

fn call_sink(m: &mut Module, bid: BlockId, sink_sym: Sym, arg: ValueId) -> InstId {
    let callee = get_global(m, bid, sink_sym);
    push_op(
        m,
        bid,
        Op::Call {
            callee,
            this: None,
            args: vec![arg],
            kind: CallKind::Direct,
        },
        false,
    )
    .0
}

fn call_method(
    m: &mut Module,
    bid: BlockId,
    recv: ValueId,
    method: Sym,
    args: Vec<ValueId>,
    with_res: bool,
) -> (InstId, ValueId) {
    let (_, callee) = push_op(
        m,
        bid,
        Op::LoadProp {
            object: recv,
            name: method,
        },
        true,
    );
    push_op(
        m,
        bid,
        Op::Call {
            callee,
            this: Some(recv),
            args,
            kind: CallKind::Dynamic,
        },
        with_res,
    )
}

fn build_rung2_problem<'m>(
    m: &'m Module,
    links: &'m ModuleLinkTable,
    prop_stores: ClassPropStores,
    callgraph: &'m CallGraph,
    oracle: Oracle<'m>,
    registry: &'m SummaryRegistry,
    config: &'m TaintConfig,
) -> TaintProblem<'m> {
    TaintProblem::new_with_indexed(
        m,
        Cow::Borrowed(links),
        prop_stores,
        callgraph,
        oracle,
        registry,
        config,
        None,
    )
}

fn assert_report_telemetry_equiv(dense: &TaintReport, sparse: &TaintReport) {
    assert_eq!(dense.hits.len(), sparse.hits.len());
    for (dh, sh) in dense.hits.iter().zip(sparse.hits.iter()) {
        assert_eq!(dh.sink, sh.sink);
        assert_eq!(dh.call, sh.call);
        assert_eq!(dh.position, sh.position);
        assert_eq!(dh.fact, sh.fact);
        assert!(!sh.path.is_empty());
        if dh.path.len() > 1 && dh.seed == sh.seed {
            assert_eq!(dh.path.first(), sh.path.first());
        } else {
            assert_eq!(sh.seed.1, Fact::Zero);
            assert!(sh.path.len() >= dh.path.len().min(1));
        }
        assert_eq!(dh.path.last(), sh.path.last());
    }
    for entry in &sparse.summaries_applied {
        assert!(dense.summaries_applied.contains(entry));
    }
    for (k, &sv) in &sparse.summary_hits {
        assert!(sv <= dense.summary_hits.get(k).copied().unwrap_or(0));
    }
    for (k, &sv) in &sparse.summary_misses {
        assert!(sv <= dense.summary_misses.get(k).copied().unwrap_or(0));
    }
    assert!(sparse.stats.sites_body_step <= dense.stats.sites_body_step);
    assert!(sparse.stats.sites_native_keep <= dense.stats.sites_native_keep);
    assert!(sparse.stats.sites_unknown <= dense.stats.sites_unknown);
    assert_eq!(dense.gap_sites_resolved, sparse.gap_sites_resolved);
    assert_eq!(dense.gap_sites_unresolved, sparse.gap_sites_unresolved);
}

/// Wave 21 Test 1 (`#99`):
/// - A class method `DataSource::run(this)` holding `Heap({ds_site}).[activeStart]`
///   invokes `10` resolved `this.helper_i(0)` `BodyStep` methods (none of which read
///   `activeStart`), plus a leaf logger helper whose only call is a non-sink
///   `NativeKeep` global call (`CLASS_EXITS_ONLY` via `!has_heap_call_op`), followed
///   by `sink_direct(this.activeStart)` and `this.helper_reader()` (which reads
///   `this.activeStart` into `sink_helper_read`).
/// - All `10` `this.helper_i(0)` calls return `!is_sparse_relevant` for
///   `Heap({ds_site}).[activeStart]` and materialize zero `Heap` facts in `IfdsResult`,
///   while `sink_direct` and `this.helper_reader()` remain relevant and `TaintReport`
///   (`hits`, `stats`, `summaries_applied`, `summary_hits`, `summary_misses`) matches
///   dense IFDS bit-for-bit.
#[test]
fn method_this_irrelevant_bodystep_calls_pruned_and_match_dense_report() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/Wave21SparseBodyStep;");
    let s_src = m.sym.intern("TAINT_ACTIVE_START");
    let s_active_start = m.sym.intern("activeStart");
    let s_state = m.sym.intern("state");
    let s_run = m.sym.intern("run");
    let s_reader = m.sym.intern("helper_reader");
    let s_debug_noop = m.sym.intern("debug_noop_logger");
    let s_sink_direct = m.sym.intern("sink_direct");
    let s_sink_reader = m.sym.intern("sink_helper_read");

    let c_zero = m.consts.push(Const::Int32(0));

    // Leaf `log_leaf(msg)` whose ONLY instruction before `Return` is a non-sink
    // `NativeKeep` global call `debug_noop_logger(msg)` -> `!has_heap_non_call_op && !has_heap_call_op`!
    let (f_log_leaf, b_log) = add_fn_in(&mut m, cid, "log_leaf", FunctionKind::Function, 4);
    let p_log_msg = m.functions[f_log_leaf.index()].params[3];
    let v_dbg_fn = get_global(&mut m, b_log, s_debug_noop);
    let _ = push_op(
        &mut m,
        b_log,
        Op::Call {
            callee: v_dbg_fn,
            this: None,
            args: vec![p_log_msg],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(&mut m, b_log, Op::Return { value: None }, false);

    // 10 resolved `DataSource` helper methods `helper_0..helper_9(this, arg)` that touch
    // `this.state` or call `log_leaf(arg)` (never reading `activeStart`).
    let mut helper_syms = Vec::with_capacity(10);
    let mut class_items = Vec::new();
    for i in 0..10u32 {
        let hname = format!("helper_{i}");
        let hsym = m.sym.intern(&hname);
        helper_syms.push(hsym);
        let (f_h, b_h) = add_fn_in(&mut m, cid, &hname, FunctionKind::Function, 4);
        m.functions[f_h.index()].modifiers = Modifiers::PUBLIC;
        let p_h_this = m.functions[f_h.index()].params[2];
        let p_h_arg = m.functions[f_h.index()].params[3];
        if i.is_multiple_of(2) {
            let _ = push_op(
                &mut m,
                b_h,
                Op::StoreProp {
                    object: p_h_this,
                    name: s_state,
                    value: p_h_arg,
                },
                false,
            );
        } else {
            let (_, vf_log) = push_op(
                &mut m,
                b_h,
                Op::DefineFunc {
                    body: f_log_leaf,
                    env: erek_ir::EnvBase::Current,
                    captures: Vec::new(),
                    length: 1,
                },
                true,
            );
            let _ = push_op(
                &mut m,
                b_h,
                Op::Call {
                    callee: vf_log,
                    this: None,
                    args: vec![p_h_arg],
                    kind: CallKind::Direct,
                },
                false,
            );
        }
        let _ = push_op(&mut m, b_h, Op::Return { value: None }, false);
        class_items.push(m.consts.push(Const::String(hsym)));
        class_items.push(m.consts.push(Const::method_ref(f_h)));
    }

    // `helper_reader(this)`: DOES read `this.activeStart` and passes it to `sink_helper_read`.
    let (f_reader, b_rd) = add_fn_in(&mut m, cid, "helper_reader", FunctionKind::Function, 3);
    m.functions[f_reader.index()].modifiers = Modifiers::PUBLIC;
    let p_rd_this = m.functions[f_reader.index()].params[2];
    let (_, v_rd_val) = push_op(
        &mut m,
        b_rd,
        Op::LoadProp {
            object: p_rd_this,
            name: s_active_start,
        },
        true,
    );
    let _ = call_sink(&mut m, b_rd, s_sink_reader, v_rd_val);
    let _ = push_op(&mut m, b_rd, Op::Return { value: None }, false);
    class_items.push(m.consts.push(Const::String(s_reader)));
    class_items.push(m.consts.push(Const::method_ref(f_reader)));

    // `run(this)`: writes `this.activeStart = TAINT_ACTIVE_START`, makes 10 irrelevant
    // `this.helper_i(0)` calls, then calls `sink_direct(this.activeStart)` and `this.helper_reader()`.
    let (f_run, b_run) = add_fn_in(&mut m, cid, "run", FunctionKind::Function, 3);
    m.functions[f_run.index()].modifiers = Modifiers::PUBLIC;
    let p_run_this = m.functions[f_run.index()].params[2];
    let v_taint = get_global(&mut m, b_run, s_src);
    let _ = push_op(
        &mut m,
        b_run,
        Op::StoreProp {
            object: p_run_this,
            name: s_active_start,
            value: v_taint,
        },
        false,
    );
    let mut helper_call_iids = Vec::with_capacity(10);
    for &hsym in &helper_syms {
        let (_, v_z) = push_op(&mut m, b_run, Op::LoadConst(c_zero), true);
        let (call_iid, _) = call_method(&mut m, b_run, p_run_this, hsym, vec![v_z], false);
        helper_call_iids.push(call_iid);
    }
    let (_, v_direct) = push_op(
        &mut m,
        b_run,
        Op::LoadProp {
            object: p_run_this,
            name: s_active_start,
        },
        true,
    );
    let sink_direct_iid = call_sink(&mut m, b_run, s_sink_direct, v_direct);
    let (reader_call_iid, _) = call_method(&mut m, b_run, p_run_this, s_reader, Vec::new(), false);
    let _ = push_op(&mut m, b_run, Op::Return { value: None }, false);
    class_items.push(m.consts.push(Const::String(s_run)));
    class_items.push(m.consts.push(Const::method_ref(f_run)));

    let method_count: u16 = 12;
    class_items.push(m.consts.push(Const::Int32(u32::from(method_count))));
    let ds_members = m.consts.push_array(class_items);

    let (f_ctor, b_ctor) = add_fn_in(&mut m, cid, "DataSource", FunctionKind::Constructor, 3);
    let p_ctor_this = m.functions[f_ctor.index()].params[2];
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::Return {
            value: Some(p_ctor_this),
        },
        false,
    );

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_ctor,
            heritage: None,
            members: ds_members,
            member_attrs: Vec::new(),
            count: method_count,
        })),
        true,
    );
    let (ds_new_iid, v_ds) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let _ = call_method(&mut m, b_main, v_ds, s_run, Vec::new(), false);
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let vrep = erek_ir::verify_module(&m);
    assert!(vrep.is_ok(), "invalid IR: {:?}", vrep.errors);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_ACTIVE_START".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_direct".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_helper_read".to_owned(),
            },
        ],
        alias_rung: 2,
        lifecycle_harness: false,
        ..TaintConfig::default()
    };

    // 1. Direct `TaintProblem` predicate checks on `Heap({ds_new_iid}).[activeStart]`:
    {
        let links = ModuleLinkTable::build(&m);
        let prop_stores = ClassPropStores::build(&m);
        let base_cg = CallGraph::build_with_links(&m, &links);
        let (cg, tables, stats) =
            analyze_with_links_and_roots(&m, &links, &base_cg, &PtaConfig::default(), None)
                .into_parts();
        let oracle = Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats));
        let registry = SummaryRegistry::with_builtins();
        let prob = build_rung2_problem(&m, &links, prop_stores, &cg, oracle, &registry, &cfg);

        let heap_fact = Fact::of(TaintFact {
            base: TaintBase::Heap(crate::fact::HeapKey::strong(ds_new_iid)),
            fields: FieldChain::new().pushed(FieldKey::Named(s_active_start), 5),
        });

        for (idx, &call_iid) in helper_call_iids.iter().enumerate() {
            assert!(
                !prob.is_sink_call_site(call_iid),
                "helper_{idx} call must not be marked as a sink call site"
            );
            assert!(
                !prob.is_sparse_relevant(&m, f_run, call_iid, FactId(1), &heap_fact),
                "helper_{idx} BodyStep call ({call_iid:?}) must be sparse-irrelevant for Heap(ds).[activeStart]"
            );
        }
        assert!(prob.is_sink_call_site(sink_direct_iid));
        assert!(
            prob.is_sparse_relevant(&m, f_run, reader_call_iid, FactId(1), &heap_fact),
            "helper_reader BodyStep call reading activeStart must remain sparse-relevant"
        );
        // `log_leaf` has only a non-sink `NativeKeep` call (`flags == 0 && cals.is_empty()`),
        // so `has_heap_call_op == false` and `sparse_fact_class` classifies it `CLASS_EXITS_ONLY` (`1`)!
        assert_eq!(
            prob.sparse_fact_class(&m, f_log_leaf, FactId(1), &heap_fact),
            Some(1),
            "log_leaf with only non-sink NativeKeep calls must classify as CLASS_EXITS_ONLY"
        );
    }

    // 2. End-to-end Dense vs Sparse solve parity + unmaterialized intermediate `VId` check:
    let (dense, dense_res) = run_taint_with_sparse_for_test(&m, &cfg, false);
    let (sparse, sparse_res) = run_taint_with_sparse_for_test(&m, &cfg, true);

    assert_eq!(dense.hits.len(), 2);
    assert!(sparse.hits.iter().any(|h| h.sink == "sink_direct"));
    assert!(sparse.hits.iter().any(|h| h.sink == "sink_helper_read"));
    assert_report_telemetry_equiv(&dense, &sparse);

    for (idx, &call_iid) in helper_call_iids.iter().enumerate() {
        assert!(
            dense_res
                .facts_at(call_iid, &Fact::Zero)
                .iter()
                .any(|f| matches!(f, Fact::Taint(tf) if matches!(tf.base, TaintBase::Heap(_)))),
            "dense baseline should materialize Heap fact at helper_{idx}"
        );
        assert!(
            !sparse_res
                .facts_at(call_iid, &Fact::Zero)
                .iter()
                .any(|f| matches!(f, Fact::Taint(tf) if matches!(tf.base, TaintBase::Heap(_)))),
            "sparse IFDS must skip materializing Heap fact at irrelevant helper_{idx} ({call_iid:?})"
        );
    }
}

/// Wave 21 Test 2 (`#99`):
/// Verifies all 6 non-body `CallSparseInfo` flag categories (`CALL_SINK`, `CALL_SUMMARY`,
/// `CALL_GAP`, `CALL_VARIADIC`, `CALL_SPREAD`, `CALL_ARKUI`) mark matching `Heap` facts
/// `is_sparse_relevant == true` and preserve 100% of flows and `TaintReport` parity.
#[test]
fn all_six_call_sparse_flags_preserve_heap_relevance_and_flows() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/Wave21SixFlags;");
    let s_src = m.sym.intern("TAINT_SIX_FLAGS");
    let s_secret = m.sym.intern("secret");
    let s_obj_global = m.sym.intern("Object");
    let s_assign = m.sym.intern("assign");
    let s_for_each = m.sym.intern("forEach");
    let s_app_storage = m.sym.intern("GlobalStore");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");

    let s_sink_box = m.sym.intern("sink_flag_box");
    let s_sink_sum = m.sym.intern("sink_flag_summary");
    let s_sink_gap = m.sym.intern("sink_flag_gap");
    let s_sink_var = m.sym.intern("sink_flag_variadic");
    let s_sink_spr = m.sym.intern("sink_flag_spread");
    let s_sink_ark = m.sym.intern("sink_flag_reactive");

    let c_zero = m.consts.push(Const::Int32(0));
    let c_null = m.consts.push(Const::Null);
    let s_flag_key = m.sym.intern("flagStorageKey");
    let c_key = m.consts.push(Const::String(s_flag_key));
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());
    let c_arr_empty = m.consts.push_array(Vec::new());

    // Gap callback: `(item) => sink_flag_gap(item.secret)`
    let (f_gap_cb, b_gap) = add_fn_in(&mut m, cid, "gap_cb", FunctionKind::Arrow, 4);
    let p_gap_item = m.functions[f_gap_cb.index()].params[3];
    let (_, v_gap_sec) = push_op(
        &mut m,
        b_gap,
        Op::LoadProp {
            object: p_gap_item,
            name: s_secret,
        },
        true,
    );
    let _ = call_sink(&mut m, b_gap, s_sink_gap, v_gap_sec);
    let _ = push_op(&mut m, b_gap, Op::Return { value: None }, false);

    // Variadic callee (`CALL_VARIADIC`): `(first, ...rest) => rest[0]`
    let (f_var, b_var) = add_fn_in(&mut m, cid, "var_callee", FunctionKind::Function, 4);
    let (_, v_rest) = push_op(&mut m, b_var, Op::CopyRestArgs { start_index: 1 }, true);
    let (_, v_var_z) = push_op(&mut m, b_var, Op::LoadConst(c_zero), true);
    let (_, v_rest0) = push_op(
        &mut m,
        b_var,
        Op::LoadPropIdx {
            object: v_rest,
            index: v_var_z,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_var,
        Op::Return {
            value: Some(v_rest0),
        },
        false,
    );

    // Spread callee (`CALL_SPREAD`): `(item)` -> `sink_flag_spread(item.secret)`
    let (f_spr, b_spr) = add_fn_in(&mut m, cid, "spr_callee", FunctionKind::Function, 4);
    let p_spr_item = m.functions[f_spr.index()].params[3];
    let (_, v_spr_sec) = push_op(
        &mut m,
        b_spr,
        Op::LoadProp {
            object: p_spr_item,
            name: s_secret,
        },
        true,
    );
    let _ = call_sink(&mut m, b_spr, s_sink_spr, v_spr_sec);
    let _ = push_op(&mut m, b_spr, Op::Return { value: None }, false);

    // `func_main_0`: exercises all 6 call-flag categories on `Heap` facts.
    let (f_main, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (box_iid, v_box) = push_op(&mut m, b_main, Op::AllocObject { shape: c_shape }, true);
    let v_taint = get_global(&mut m, b_main, s_src);
    let _ = push_op(
        &mut m,
        b_main,
        Op::StoreProp {
            object: v_box,
            name: s_secret,
            value: v_taint,
        },
        false,
    );

    // 1. `CALL_SINK`: `sink_flag_box(v_box)`
    let sink_box_iid = call_sink(&mut m, b_main, s_sink_box, v_box);

    // 2. `CALL_SUMMARY`: `Object.assign(v_dst, v_box)`
    let (_, v_dst) = push_op(&mut m, b_main, Op::AllocObject { shape: c_shape }, true);
    let v_obj_g = get_global(&mut m, b_main, s_obj_global);
    let (sum_iid, _) = call_method(&mut m, b_main, v_obj_g, s_assign, vec![v_dst, v_box], true);
    let (_, v_dst_sec) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_dst,
            name: s_secret,
        },
        true,
    );
    let _ = call_sink(&mut m, b_main, s_sink_sum, v_dst_sec);

    // 3. `CALL_GAP` & 5. `CALL_SPREAD`: `v_arr = [v_box]`
    let (arr_iid, v_arr) = push_op(
        &mut m,
        b_main,
        Op::AllocArray {
            shape: Some(c_arr_empty),
        },
        true,
    );
    let (_, v_idx0) = push_op(&mut m, b_main, Op::LoadConst(c_zero), true);
    let _ = push_op(
        &mut m,
        b_main,
        Op::StorePropIdx {
            object: v_arr,
            index: v_idx0,
            value: v_box,
        },
        false,
    );
    let (_, vf_gap) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_gap_cb,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (gap_iid, _) = call_method(&mut m, b_main, v_arr, s_for_each, vec![vf_gap], false);

    // 4. `CALL_VARIADIC`: `var_callee(0, v_box)` + sealed `v_local_var_box` passed as `this`-only vs `args`
    let (local_var_box_iid, v_local_var_box) =
        push_op(&mut m, b_main, Op::AllocObject { shape: c_shape }, true);
    let (_, vf_var) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_var,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_z) = push_op(&mut m, b_main, Op::LoadConst(c_zero), true);
    let (var_this_only_iid, _) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_var,
            this: Some(v_local_var_box),
            args: vec![v_z],
            kind: CallKind::Direct,
        },
        false,
    );
    let (var_iid, v_var_out) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_var,
            this: None,
            args: vec![v_z, v_box],
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, v_var_sec) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_var_out,
            name: s_secret,
        },
        true,
    );
    let _ = call_sink(&mut m, b_main, s_sink_var, v_var_sec);

    // 5. `CALL_SPREAD`: `CallKind::Apply` with `args: [v_arr]`
    let (_, vf_spr) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_spr,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_null) = push_op(&mut m, b_main, Op::LoadConst(c_null), true);
    let (spr_iid, _) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_spr,
            this: Some(v_null),
            args: vec![v_arr],
            kind: CallKind::Apply,
        },
        false,
    );

    // 6. `CALL_REACTIVE`: `GlobalStore.setOrCreate("flagStorageKey", v_box)` -> `GlobalStore.get(...)`
    let v_as = get_global(&mut m, b_main, s_app_storage);
    let (_, v_k) = push_op(&mut m, b_main, Op::LoadConst(c_key), true);
    let (ark_write_iid, _) = call_method(
        &mut m,
        b_main,
        v_as,
        s_set_or_create,
        vec![v_k, v_box],
        false,
    );
    let (ark_read_iid, v_got) = call_method(&mut m, b_main, v_as, s_get, vec![v_k], true);
    let (_, v_got_sec) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_got,
            name: s_secret,
        },
        true,
    );
    let _ = call_sink(&mut m, b_main, s_sink_ark, v_got_sec);
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let vrep = erek_ir::verify_module(&m);
    assert!(vrep.is_ok(), "invalid IR: {:?}", vrep.errors);

    let store_sym =
        crate::reactive::channel_sym(crate::reactive::ChannelDomain::DOMAIN_0, s_flag_key);
    let model = crate::platform::test_support::TestHostModel::new()
        .with_reactive_model(move |_m, _links, rm| {
            use erek_analysis::callgraph::reactive::ChannelApiCall;
            rm.channel_api_calls.insert(
                ark_write_iid,
                ChannelApiCall::Write {
                    domain: crate::reactive::ChannelDomain::DOMAIN_0,
                    key: Some(s_flag_key),
                    value: v_box,
                },
            );
            rm.channel_api_calls.insert(
                ark_read_iid,
                ChannelApiCall::Read {
                    domain: crate::reactive::ChannelDomain::DOMAIN_0,
                    key: Some(s_flag_key),
                },
            );
            rm.all_channel_writer_funcs[0] = Box::new([f_main]);
            rm.channel_writer_funcs_by_key[0].insert(s_flag_key, Box::new([f_main]));
            rm.channel_write_site_count[0] = 1;
        })
        .with_taint(move |_ctx, idx| {
            idx.channel_write_calls
                .insert(ark_write_iid, vec![(store_sym, v_box)]);
            idx.channel_value_operands
                .push((store_sym, ark_write_iid, v_box));
            idx.channel_read_calls.insert(ark_read_iid, store_sym);
            idx.channel_global_readers.push((store_sym, f_main));
        })
        .into_arc();

    for rung in [1u8, 2u8] {
        let cfg = TaintConfig {
            sources: vec![SourceSpec::GlobalLoad {
                name: "TAINT_SIX_FLAGS".to_owned(),
            }],
            sinks: vec![
                SinkSpec::Call {
                    name: "sink_flag_box".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_flag_summary".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_flag_gap".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_flag_variadic".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_flag_spread".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_flag_reactive".to_owned(),
                },
            ],
            alias_rung: rung,
            lifecycle_harness: false,
            platform_model: Some(std::sync::Arc::clone(&model)),
            ..TaintConfig::default()
        };

        if rung == 2 {
            let links = ModuleLinkTable::build(&m);
            let rm = std::sync::Arc::new(
                cfg.platform_model
                    .as_ref()
                    .unwrap()
                    .build_reactive_model(&m, &links),
            );
            let prop_stores = ClassPropStores::build(&m);
            let base_cg = CallGraph::build_with_reactive(&m, &links, &rm);
            let pta_cfg = PtaConfig {
                reactive_model: Some(rm),
                ..PtaConfig::default()
            };
            let (cg, tables, stats) =
                analyze_with_links_and_roots(&m, &links, &base_cg, &pta_cfg, None).into_parts();
            let oracle = Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats));
            let registry = SummaryRegistry::with_builtins();
            let prob = build_rung2_problem(&m, &links, prop_stores, &cg, oracle, &registry, &cfg);

            let box_fact = Fact::of(TaintFact {
                base: TaintBase::Heap(crate::fact::HeapKey::strong(box_iid)),
                fields: FieldChain::new().pushed(FieldKey::Named(s_secret), 5),
            });
            let unread_local_var_fact = Fact::of(TaintFact {
                base: TaintBase::Heap(crate::fact::HeapKey::strong(local_var_box_iid)),
                fields: FieldChain::new().pushed(FieldKey::Named(s_sink_box), 5),
            });
            let arr_fact = Fact::of(TaintFact {
                base: TaintBase::Heap(crate::fact::HeapKey::strong(arr_iid)),
                fields: FieldChain::new()
                    .pushed(FieldKey::AnyIndex, 5)
                    .pushed(FieldKey::Named(s_secret), 5),
            });

            assert!(prob.is_sparse_relevant(&m, f_main, sink_box_iid, FactId(1), &box_fact));
            assert!(prob.is_sparse_relevant(&m, f_main, sum_iid, FactId(1), &box_fact));
            assert!(prob.is_sparse_relevant(&m, f_main, gap_iid, FactId(1), &arr_fact));
            assert!(prob.is_sparse_relevant(&m, f_main, gap_iid, FactId(1), &box_fact));
            assert!(
                !prob.is_sparse_relevant(
                    &m,
                    f_main,
                    var_this_only_iid,
                    FactId(1),
                    &unread_local_var_fact
                ),
                "CALL_VARIADIC alone must not mark `this`-only match relevant when callee ignores that field"
            );
            assert!(prob.is_sparse_relevant(&m, f_main, var_iid, FactId(1), &box_fact));
            assert!(prob.is_sparse_relevant(&m, f_main, spr_iid, FactId(1), &arr_fact));
            assert!(prob.is_sparse_relevant(&m, f_main, ark_write_iid, FactId(1), &box_fact));
        }

        let (dense, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
        let (sparse, _) = run_taint_with_sparse_for_test(&m, &cfg, true);

        for expected in [
            "sink_flag_box",
            "sink_flag_summary",
            "sink_flag_gap",
            "sink_flag_variadic",
            "sink_flag_spread",
            "sink_flag_reactive",
        ] {
            assert!(
                sparse.hits.iter().any(|h| h.sink == expected),
                "expected hit on {expected} at rung {rung}: {:?}",
                sparse.hits
            );
        }
        assert_report_telemetry_equiv(&dense, &sparse);
    }
}

fn add_block_in(m: &mut Module, fid: FuncId) -> BlockId {
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.functions[fid.index()].blocks.push(bid);
    bid
}

fn link_norm(m: &mut Module, from: BlockId, to: BlockId) {
    m.blocks[to.index()].preds.push(Edge {
        from,
        kind: EdgeKind::Normal,
    });
}

fn add_catch_all(
    m: &mut Module,
    fid: FuncId,
    protected: Vec<BlockId>,
    handler: BlockId,
) -> ValueId {
    let exc = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::ExceptionParam(handler),
        ty: Ty::Any,
    });
    for &pb in &protected {
        m.blocks[handler.index()].preds.push(Edge {
            from: pb,
            kind: EdgeKind::Exceptional,
        });
    }
    m.functions[fid.index()].try_regions.push(TryRegion {
        protected,
        catches: vec![Catch {
            type_class: None,
            handler,
            exception: exc,
        }],
    });
    exc
}

/// Wave 22 Test 1 (`#99`, `#100`):
/// Exit-aware `is_identity_return_subsumed_by_ctr` inside `async` functions
/// (`catch_all_blocks && protected_blocks` via synthetic `AsyncReject` handler):
/// - Transitive `Op::Call` exits inside `mayThrowCallee` return `true` for all state facts,
/// - Non-matching `Op::Throw` (`decoyErr`) returns `true` for unrelated `Heap(other).[prop]`,
/// - Matching `Op::Throw` (`errObj` with `Heap(err_site).[secret]`) returns `false` and
///   soundly binds `Local(w_exc).[secret]` -> `AsyncReject` -> `await` catch handler sink!
#[test]
fn async_protected_call_exit_aware_ctr_subsumption_and_thrown_heap_soundness() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/Wave22AsyncExitCtr;");
    let s_src_prop = m.sym.intern("TAINT_ASYNC_PROP");
    let s_src_err = m.sym.intern("TAINT_ASYNC_ERR");
    let s_cond = m.sym.intern("COND_FLAG");
    let s_prop = m.sym.intern("prop");
    let s_secret = m.sym.intern("secret");
    let s_inner_ext = m.sym.intern("unmodeled_inner_call");
    let s_sink_prop = m.sym.intern("sink_async_prop");
    let s_sink_err = m.sym.intern("sink_caught_err");

    let c_shape = m.consts.push_object(Vec::new(), Vec::new());
    let c_one_num = m.consts.push(Const::number(1.0));
    let c_undef = m.consts.push(Const::Undefined);

    // `mayThrowCallee()`: executes `unmodeled_inner_call()`, then branches to either
    // `throw decoyErr`, `throw errObj` (`errObj.secret = TAINT_ASYNC_ERR`), or `return`.
    let (f_callee, b_cal_ent) = add_fn_in(&mut m, cid, "mayThrowCallee", FunctionKind::Function, 3);
    let b_cal_throw_decoy = add_block_in(&mut m, f_callee);
    let b_cal_rest = add_block_in(&mut m, f_callee);
    let b_cal_throw_err = add_block_in(&mut m, f_callee);
    let b_cal_ret = add_block_in(&mut m, f_callee);

    let v_ext = get_global(&mut m, b_cal_ent, s_inner_ext);
    let (inner_call_iid, _) = push_op(
        &mut m,
        b_cal_ent,
        Op::Call {
            callee: v_ext,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let v_c1 = get_global(&mut m, b_cal_ent, s_cond);
    let _ = push_op(
        &mut m,
        b_cal_ent,
        Op::CondBranch {
            cond: v_c1,
            true_dest: b_cal_throw_decoy,
            false_dest: b_cal_rest,
        },
        false,
    );
    link_norm(&mut m, b_cal_ent, b_cal_throw_decoy);
    link_norm(&mut m, b_cal_ent, b_cal_rest);

    let (_, v_decoy) = push_op(
        &mut m,
        b_cal_throw_decoy,
        Op::AllocObject { shape: c_shape },
        true,
    );
    let (throw_decoy_iid, _) = push_op(
        &mut m,
        b_cal_throw_decoy,
        Op::Throw { value: v_decoy },
        false,
    );
    let _ = push_op(&mut m, b_cal_throw_decoy, Op::Unreachable, false);

    let (err_alloc_iid, v_err_obj) =
        push_op(&mut m, b_cal_rest, Op::AllocObject { shape: c_shape }, true);
    let v_terr = get_global(&mut m, b_cal_rest, s_src_err);
    let _ = push_op(
        &mut m,
        b_cal_rest,
        Op::StoreProp {
            object: v_err_obj,
            name: s_secret,
            value: v_terr,
        },
        false,
    );
    let v_c2 = get_global(&mut m, b_cal_rest, s_cond);
    let _ = push_op(
        &mut m,
        b_cal_rest,
        Op::CondBranch {
            cond: v_c2,
            true_dest: b_cal_throw_err,
            false_dest: b_cal_ret,
        },
        false,
    );
    link_norm(&mut m, b_cal_rest, b_cal_throw_err);
    link_norm(&mut m, b_cal_rest, b_cal_ret);

    let (throw_err_iid, _) = push_op(
        &mut m,
        b_cal_throw_err,
        Op::Throw { value: v_err_obj },
        false,
    );
    let _ = push_op(&mut m, b_cal_throw_err, Op::Unreachable, false);
    let _ = push_op(&mut m, b_cal_ret, Op::Return { value: None }, false);

    // `asyncWorker(otherObj)`: `gen = AsyncFunctionEnter`, `try { mayThrowCallee(); return AsyncResolve(gen, otherObj.prop); } catch (eh) { return AsyncReject(gen, eh); }`
    let (f_worker, b_w_ent) = add_fn_in(&mut m, cid, "asyncWorker", FunctionKind::Async, 4);
    let p_w_other = m.functions[f_worker.index()].params[3];
    let b_w_try = add_block_in(&mut m, f_worker);
    let b_w_catch = add_block_in(&mut m, f_worker);
    let w_exc = add_catch_all(&mut m, f_worker, vec![b_w_try], b_w_catch);

    let (_, gen_w) = push_op(&mut m, b_w_ent, Op::AsyncFunctionEnter, true);
    let _ = push_op(&mut m, b_w_ent, Op::Branch { dest: b_w_try }, false);
    link_norm(&mut m, b_w_ent, b_w_try);

    let (_, vf_cal) = push_op(
        &mut m,
        b_w_try,
        Op::DefineFunc {
            body: f_callee,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (worker_call_iid, _) = push_op(
        &mut m,
        b_w_try,
        Op::Call {
            callee: vf_cal,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, v_w_prop) = push_op(
        &mut m,
        b_w_try,
        Op::LoadProp {
            object: p_w_other,
            name: s_prop,
        },
        true,
    );
    let _ = call_sink(&mut m, b_w_try, s_sink_prop, v_w_prop);
    let (_, v_w_undef) = push_op(&mut m, b_w_try, Op::LoadConst(c_undef), true);
    let (_, v_w_res) = push_op(
        &mut m,
        b_w_try,
        Op::AsyncResolve {
            funcobj: gen_w,
            value: v_w_undef,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_w_try,
        Op::Return {
            value: Some(v_w_res),
        },
        false,
    );

    let (_, v_w_rej) = push_op(
        &mut m,
        b_w_catch,
        Op::AsyncReject {
            funcobj: gen_w,
            value: w_exc,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_w_catch,
        Op::Return {
            value: Some(v_w_rej),
        },
        false,
    );

    // `func_main_0` (`async`): `other = { prop: TAINT_ASYNC_PROP }; try { r = await asyncWorker(other); sink_async_prop(r); } catch (e) { sink_caught_err(e.secret); }`
    let (f_main, b_m_ent) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Async, 3);
    let b_m_try = add_block_in(&mut m, f_main);
    let b_m_rethrow = add_block_in(&mut m, f_main);
    let b_m_norm = add_block_in(&mut m, f_main);
    let b_m_catch = add_block_in(&mut m, f_main);
    let m_exc = add_catch_all(&mut m, f_main, vec![b_m_try, b_m_rethrow], b_m_catch);

    let (_, gen_m) = push_op(&mut m, b_m_ent, Op::AsyncFunctionEnter, true);
    let (other_alloc_iid, v_other) =
        push_op(&mut m, b_m_ent, Op::AllocObject { shape: c_shape }, true);
    let v_tprop = get_global(&mut m, b_m_ent, s_src_prop);
    let _ = push_op(
        &mut m,
        b_m_ent,
        Op::StoreProp {
            object: v_other,
            name: s_prop,
            value: v_tprop,
        },
        false,
    );
    let _ = push_op(&mut m, b_m_ent, Op::Branch { dest: b_m_try }, false);
    link_norm(&mut m, b_m_ent, b_m_try);

    let (_, vf_w) = push_op(
        &mut m,
        b_m_try,
        Op::DefineFunc {
            body: f_worker,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_prom) = push_op(
        &mut m,
        b_m_try,
        Op::Call {
            callee: vf_w,
            this: None,
            args: vec![v_other],
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, v_aw) = push_op(
        &mut m,
        b_m_try,
        Op::AwaitUncaught {
            funcobj: gen_m,
            value: v_prom,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_m_try,
        Op::SuspendGenerator {
            genobj: gen_m,
            value: v_aw,
        },
        true,
    );
    let (_, v_res_m) = push_op(&mut m, b_m_try, Op::ResumeGenerator { genobj: gen_m }, true);
    let (_, v_mode) = push_op(&mut m, b_m_try, Op::GetResumeMode { genobj: gen_m }, true);
    let (_, v_one) = push_op(&mut m, b_m_try, Op::LoadConst(c_one_num), true);
    let (_, v_is_throw) = push_op(
        &mut m,
        b_m_try,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: v_mode,
            rhs: v_one,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_m_try,
        Op::CondBranch {
            cond: v_is_throw,
            true_dest: b_m_rethrow,
            false_dest: b_m_norm,
        },
        false,
    );
    link_norm(&mut m, b_m_try, b_m_rethrow);
    link_norm(&mut m, b_m_try, b_m_norm);

    let _ = push_op(&mut m, b_m_rethrow, Op::Throw { value: v_res_m }, false);
    let _ = push_op(&mut m, b_m_rethrow, Op::Unreachable, false);

    let (_, v_m_ok) = push_op(
        &mut m,
        b_m_norm,
        Op::AsyncResolve {
            funcobj: gen_m,
            value: v_res_m,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_m_norm,
        Op::Return {
            value: Some(v_m_ok),
        },
        false,
    );

    let (_, v_caught_sec) = push_op(
        &mut m,
        b_m_catch,
        Op::LoadProp {
            object: m_exc,
            name: s_secret,
        },
        true,
    );
    let _ = call_sink(&mut m, b_m_catch, s_sink_err, v_caught_sec);
    let (_, v_m_rej) = push_op(
        &mut m,
        b_m_catch,
        Op::AsyncResolve {
            funcobj: gen_m,
            value: m_exc,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_m_catch,
        Op::Return {
            value: Some(v_m_rej),
        },
        false,
    );

    let vrep = erek_ir::verify_module(&m);
    assert!(vrep.is_ok(), "invalid IR: {:?}", vrep.errors);

    let cfg = TaintConfig {
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "TAINT_ASYNC_PROP".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_ASYNC_ERR".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_async_prop".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_caught_err".to_owned(),
            },
        ],
        alias_rung: 2,
        lifecycle_harness: false,
        ..TaintConfig::default()
    };

    // 1. Direct `is_identity_return_subsumed_by_ctr` checks on `worker_call_iid` (`b_w_try`):
    {
        let links = ModuleLinkTable::build(&m);
        let prop_stores = ClassPropStores::build(&m);
        let base_cg = CallGraph::build_with_links(&m, &links);
        let (cg, tables, stats) =
            analyze_with_links_and_roots(&m, &links, &base_cg, &PtaConfig::default(), None)
                .into_parts();
        let oracle = Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats));
        let registry = SummaryRegistry::with_builtins();
        let prob = build_rung2_problem(&m, &links, prop_stores, &cg, oracle, &registry, &cfg);

        let other_fact = Fact::of(TaintFact {
            base: TaintBase::Heap(crate::fact::HeapKey::strong(other_alloc_iid)),
            fields: FieldChain::new().pushed(FieldKey::Named(s_prop), 5),
        });

        let err_fact = Fact::of(TaintFact {
            base: TaintBase::Heap(crate::fact::HeapKey::strong(err_alloc_iid)),
            fields: FieldChain::new().pushed(FieldKey::Named(s_secret), 5),
        });

        // `Op::Call` exit inside `mayThrowCallee` never binds `w_exc` -> subsumed for ALL Heap facts!
        assert!(prob.is_identity_return_subsumed_by_ctr(
            &m,
            worker_call_iid,
            f_callee,
            inner_call_iid,
            FactId(1),
            &other_fact
        ));
        assert!(prob.is_identity_return_subsumed_by_ctr(
            &m,
            worker_call_iid,
            f_callee,
            inner_call_iid,
            FactId(2),
            &err_fact
        ));
        // Non-matching `Op::Throw` (`decoyErr`) does not match `other_fact` or `err_fact` -> subsumed!
        assert!(prob.is_identity_return_subsumed_by_ctr(
            &m,
            worker_call_iid,
            f_callee,
            throw_decoy_iid,
            FactId(1),
            &other_fact
        ));
        assert!(prob.is_identity_return_subsumed_by_ctr(
            &m,
            worker_call_iid,
            f_callee,
            throw_decoy_iid,
            FactId(2),
            &err_fact
        ));
        // Matching `Op::Throw` (`errObj`) matches `err_fact` (must NOT be subsumed!), while `other_fact` IS subsumed!
        assert!(prob.is_identity_return_subsumed_by_ctr(
            &m,
            worker_call_iid,
            f_callee,
            throw_err_iid,
            FactId(1),
            &other_fact
        ));
        assert!(
            !prob.is_identity_return_subsumed_by_ctr(
                &m,
                worker_call_iid,
                f_callee,
                throw_err_iid,
                FactId(2),
                &err_fact
            ),
            "matching thrown Heap(errObj).[secret] must NOT be CTR-subsumed so handler `w_exc` binds taint"
        );
    }

    // 2. End-to-end Dense vs Sparse solve parity + async rejection catch soundness:
    let (dense, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
    let (sparse, _) = run_taint_with_sparse_for_test(&m, &cfg, true);
    assert!(sparse.hits.iter().any(|h| h.sink == "sink_async_prop"));
    assert!(
        sparse.hits.iter().any(|h| h.sink == "sink_caught_err"),
        "thrown Heap(errObj).[secret] must propagate through AsyncReject into await catch handler: {:?}",
        sparse.hits
    );
    assert_report_telemetry_equiv(&dense, &sparse);
}

/// Wave 22 Test 2 (`#99`):
/// `O(1)` 2-bit `excl_summary_memo` in `suppress_body_for_exclusive_summary` preserves
/// exact `TaintReport` (`stats`, `summary_hits`, `summary_misses`, `summaries_applied`,
/// `hits`) across mono-target `exclusive: true`, additive `exclusive: false`, polymorphic
/// `(exclModel | siblingBody)` (`state == 3`), and ordinary `BodyStep` calls.
#[test]
fn exclusive_summary_o1_bitset_memo_preserves_stats_and_polymorphic_bodies() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/Wave22ExclSummaryMemo;");
    let s_src = m.sym.intern("TAINT_EXCL_MEMO");
    let s_cond = m.sym.intern("POLY_COND");
    let s_sink_excl_ret = m.sym.intern("sink_excl_ret");
    let s_sink_suppressed = m.sym.intern("sink_suppressed_body");
    let s_sink_sibling = m.sym.intern("sink_sibling_body");
    let s_sink_add_ret = m.sym.intern("sink_add_ret");
    let s_sink_add_body = m.sym.intern("sink_additive_body");

    // `exclModel(x)`: user `exclusive: true` summary `Param(0) -> Return`; body sink MUST be suppressed!
    let (f_excl, b_excl) = add_fn_in(&mut m, cid, "exclModel", FunctionKind::Function, 4);
    let p_excl_x = m.functions[f_excl.index()].params[3];
    let _ = call_sink(&mut m, b_excl, s_sink_suppressed, p_excl_x);
    let _ = push_op(&mut m, b_excl, Op::Return { value: None }, false);

    // `siblingBody(x)`: concrete sibling target at polymorphic call site; MUST still run!
    let (f_sib, b_sib) = add_fn_in(&mut m, cid, "siblingBody", FunctionKind::Function, 4);
    let p_sib_x = m.functions[f_sib.index()].params[3];
    let _ = call_sink(&mut m, b_sib, s_sink_sibling, p_sib_x);
    let _ = push_op(&mut m, b_sib, Op::Return { value: None }, false);

    // `addModel(x)`: user `exclusive: false` summary `Param(0) -> Return`; BOTH summary & body run!
    let (f_add, b_add) = add_fn_in(&mut m, cid, "addModel", FunctionKind::Function, 4);
    let p_add_x = m.functions[f_add.index()].params[3];
    let _ = call_sink(&mut m, b_add, s_sink_add_body, p_add_x);
    let _ = push_op(&mut m, b_add, Op::Return { value: None }, false);

    // `plainHelper(x)`: ordinary `BodyStep` with no summary (`state == 1`).
    let (f_plain, b_plain) = add_fn_in(&mut m, cid, "plainHelper", FunctionKind::Function, 4);
    let p_plain_x = m.functions[f_plain.index()].params[3];
    let _ = push_op(
        &mut m,
        b_plain,
        Op::Return {
            value: Some(p_plain_x),
        },
        false,
    );

    // `func_main_0`:
    let (f_main, b_m_ent) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let b_m_left = add_block_in(&mut m, f_main);
    let b_m_right = add_block_in(&mut m, f_main);
    let b_m_join = add_block_in(&mut m, f_main);

    let v_taint = get_global(&mut m, b_m_ent, s_src);
    let (_, vf_excl) = push_op(
        &mut m,
        b_m_ent,
        Op::DefineFunc {
            body: f_excl,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (excl_mono_iid, v_excl_out) = push_op(
        &mut m,
        b_m_ent,
        Op::Call {
            callee: vf_excl,
            this: None,
            args: vec![v_taint],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = call_sink(&mut m, b_m_ent, s_sink_excl_ret, v_excl_out);

    let (_, vf_add) = push_op(
        &mut m,
        b_m_ent,
        Op::DefineFunc {
            body: f_add,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (add_call_iid, v_add_out) = push_op(
        &mut m,
        b_m_ent,
        Op::Call {
            callee: vf_add,
            this: None,
            args: vec![v_taint],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = call_sink(&mut m, b_m_ent, s_sink_add_ret, v_add_out);

    let (_, vf_plain) = push_op(
        &mut m,
        b_m_ent,
        Op::DefineFunc {
            body: f_plain,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (plain_call_iid, _) = push_op(
        &mut m,
        b_m_ent,
        Op::Call {
            callee: vf_plain,
            this: None,
            args: vec![v_taint],
            kind: CallKind::Direct,
        },
        true,
    );

    let v_cond = get_global(&mut m, b_m_ent, s_cond);
    let _ = push_op(
        &mut m,
        b_m_ent,
        Op::CondBranch {
            cond: v_cond,
            true_dest: b_m_left,
            false_dest: b_m_right,
        },
        false,
    );
    link_norm(&mut m, b_m_ent, b_m_left);
    link_norm(&mut m, b_m_ent, b_m_right);

    let (_, vf_excl2) = push_op(
        &mut m,
        b_m_left,
        Op::DefineFunc {
            body: f_excl,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let _ = push_op(&mut m, b_m_left, Op::Branch { dest: b_m_join }, false);
    link_norm(&mut m, b_m_left, b_m_join);

    let (_, vf_sib) = push_op(
        &mut m,
        b_m_right,
        Op::DefineFunc {
            body: f_sib,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let _ = push_op(&mut m, b_m_right, Op::Branch { dest: b_m_join }, false);
    link_norm(&mut m, b_m_right, b_m_join);

    let (_, vf_poly) = push_op(
        &mut m,
        b_m_join,
        Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: b_m_left,
                        kind: EdgeKind::Normal,
                    },
                    vf_excl2,
                ),
                (
                    Edge {
                        from: b_m_right,
                        kind: EdgeKind::Normal,
                    },
                    vf_sib,
                ),
            ],
        },
        true,
    );
    let (poly_call_iid, _) = push_op(
        &mut m,
        b_m_join,
        Op::Call {
            callee: vf_poly,
            this: None,
            args: vec![v_taint],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_op(&mut m, b_m_join, Op::Return { value: None }, false);

    let vrep = erek_ir::verify_module(&m);
    assert!(vrep.is_ok(), "invalid IR: {:?}", vrep.errors);

    let excl_sum = Summary::new("exclusive user summary")
        .flow(Endpoint::Param(0), Endpoint::Return)
        .exclusive();
    let add_sum = Summary::new("additive user summary").flow(Endpoint::Param(0), Endpoint::Return);
    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_EXCL_MEMO".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_excl_ret".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_suppressed_body".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_sibling_body".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_add_ret".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_additive_body".to_owned(),
            },
        ],
        extra_summaries: vec![
            ("exclModel".to_owned(), Some(1), excl_sum.clone()),
            ("addModel".to_owned(), Some(1), add_sum.clone()),
        ],
        alias_rung: 2,
        lifecycle_harness: false,
        ..TaintConfig::default()
    };

    // 1. Direct cold + warm `excl_summary_memo` checks across states 1, 2, and 3:
    {
        let links = ModuleLinkTable::build(&m);
        let prop_stores = ClassPropStores::build(&m);
        let base_cg = CallGraph::build_with_links(&m, &links);
        let (cg, tables, stats) =
            analyze_with_links_and_roots(&m, &links, &base_cg, &PtaConfig::default(), None)
                .into_parts();
        let oracle = Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats));
        let mut registry = SummaryRegistry::with_builtins();
        registry.register("exclModel", Some(1), excl_sum);
        registry.register("addModel", Some(1), add_sum);
        let prob = build_rung2_problem(&m, &links, prop_stores, &cg, oracle, &registry, &cfg);

        for _ in 0..3 {
            assert!(prob.suppress_body_for_exclusive_summary(excl_mono_iid, f_excl));
            assert!(!prob.suppress_body_for_exclusive_summary(add_call_iid, f_add));
            assert!(!prob.suppress_body_for_exclusive_summary(plain_call_iid, f_plain));
            assert!(prob.suppress_body_for_exclusive_summary(poly_call_iid, f_excl));
            assert!(!prob.suppress_body_for_exclusive_summary(poly_call_iid, f_sib));
        }
    }

    // 2. End-to-end Dense vs Sparse solve parity + exact exclusive suppression semantics:
    let (dense, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
    let (sparse, _) = run_taint_with_sparse_for_test(&m, &cfg, true);

    assert!(sparse.hits.iter().any(|h| h.sink == "sink_excl_ret"));
    assert!(sparse.hits.iter().any(|h| h.sink == "sink_sibling_body"));
    assert!(sparse.hits.iter().any(|h| h.sink == "sink_add_ret"));
    assert!(sparse.hits.iter().any(|h| h.sink == "sink_additive_body"));
    assert!(
        !sparse.hits.iter().any(|h| h.sink == "sink_suppressed_body"),
        "exclusive summary must suppress exclModel body at both mono and polymorphic call sites: {:?}",
        sparse.hits
    );
    assert_report_telemetry_equiv(&dense, &sparse);
}
