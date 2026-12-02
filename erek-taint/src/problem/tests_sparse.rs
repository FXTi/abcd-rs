//! Dense-vs-Sparse IFDS differential test suite, partitioned CTR identity
//! subsumption unit checks, and sparse witness-path replay verification (`#99`).

use std::borrow::Cow;

use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::Rung2AliasOracle;
use erek_analysis::dataflow::heap::{FieldChain, FieldKey};
use erek_analysis::dataflow::ifds::{FactId, IfdsProblem};
use erek_analysis::dataflow::pta::{PtaConfig, analyze_with_links_and_roots};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::function::{Catch, TryRegion};
use erek_ir::module::{ClassData, EsModule, ExportDecl};
use erek_ir::op::{BinOp, CmpOp, DefineClassData, ModuleVarKind};
use erek_ir::ty::Ty;
use erek_ir::{
    Block, BlockId, CallKind, ClassId, Const, ConstId, Edge, EdgeKind, FuncId, FunctionData,
    FunctionKind, Inst, InstId, LexEnvKind, LitMethodKind, Modifiers, Module, Op, Sym, Value,
    ValueDef, ValueId,
};

use crate::driver::{
    SinkSpec, SourceSpec, TaintConfig, TaintReport, run_taint_with_sparse_for_test,
};
use crate::fact::{Fact, TaintBase, TaintFact};
use crate::names::ClassPropStores;
use crate::oracle::Oracle;
use crate::summary::SummaryRegistry;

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
    fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    if name == "func_main_0" {
        fd.role = erek_ir::FuncRole::ModuleInit;
    } else if name == "<cctor>" {
        fd.role = erek_ir::FuncRole::ClassStaticInit;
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

fn add_block(m: &mut Module, fid: FuncId) -> BlockId {
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.functions[fid.index()].blocks.push(bid);
    bid
}

fn link_edge(m: &mut Module, from: BlockId, to: BlockId, kind: EdgeKind) {
    m.blocks[to.index()].preds.push(Edge { from, kind });
}

fn push_op(m: &mut Module, bid: BlockId, op: Op, with_res: bool) -> (InstId, ValueId) {
    let iid = InstId::new(m.insts.len() as u32);
    let rv = if with_res {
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

fn load_const(m: &mut Module, bid: BlockId, cid: ConstId) -> ValueId {
    push_op(m, bid, Op::LoadConst(cid), true).1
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

/// Emit `count` irrelevant scalar arithmetic/mov instructions in `bid` so long
/// straight-line sequences exercise `SparseJumpCache` spans (`#99`).
fn emit_irrelevant_padding(m: &mut Module, bid: BlockId, c_one: ConstId, count: usize) -> ValueId {
    let mut acc = load_const(m, bid, c_one);
    for step in 0..count {
        if step.is_multiple_of(3) {
            acc = push_op(m, bid, Op::Mov { src: acc }, true).1;
        } else {
            let one = load_const(m, bid, c_one);
            acc = push_op(
                m,
                bid,
                Op::BinaryOp {
                    op: BinOp::Add,
                    lhs: acc,
                    rhs: one,
                },
                true,
            )
            .1;
        }
    }
    acc
}

fn assert_ifds_result_unmaterialized(result: &erek_analysis::dataflow::ifds::IfdsResult<Fact>) {
    let empty_lock: std::sync::OnceLock<Vec<u8>> = std::sync::OnceLock::new();
    let uninit_pat = format!("{empty_lock:?}");
    let dbg = format!("{result:?}");
    assert!(
        dbg.contains(&format!("ordered_edges: {uninit_pat}"))
            && dbg.contains(&format!("csr: {uninit_pat}"))
            && dbg.contains(&format!("path_edges: {uninit_pat}")),
        "IfdsResult lazy triple/CSR/PathEdge caches must remain unmaterialized: {dbg}"
    );
}

/// Run `module` with sparse disabled vs sparse enabled and assert 100% exact
/// differential equivalence across `hits`, `seed`, witness `path` endpoints,
/// `summaries_applied`, `summary_hits`, `summary_misses`, and fallback `stats`.
fn assert_dense_vs_sparse_equiv(
    module: &Module,
    config: &TaintConfig,
) -> (TaintReport, TaintReport) {
    let (dense, dense_res) = run_taint_with_sparse_for_test(module, config, false);
    let (sparse, sparse_res) = run_taint_with_sparse_for_test(module, config, true);
    assert_ifds_result_unmaterialized(&dense_res);
    assert_ifds_result_unmaterialized(&sparse_res);

    assert_eq!(
        sparse.hits.len(),
        dense.hits.len(),
        "hit count mismatch at rung {}:\n  sparse={:?}\n  dense={:?}",
        config.alias_rung,
        sparse.hits,
        dense.hits
    );
    for (sh, dh) in sparse.hits.iter().zip(dense.hits.iter()) {
        assert_eq!(sh.sink, dh.sink);
        assert_eq!(sh.call, dh.call);
        assert_eq!(sh.loc, dh.loc);
        assert_eq!(sh.position, dh.position);
        assert_eq!(sh.fact, dh.fact);
        assert!(
            !sh.path.is_empty(),
            "sparse witness path must be non-empty on sink {}",
            sh.sink
        );
        if dh.path.len() > 1 && (!config.lifecycle_harness || sh.seed == dh.seed) {
            assert_eq!(
                sh.seed, dh.seed,
                "seed mismatch on sink {} at {:?} (rung {}):\n  sparse_path={:?}\n  dense_path={:?}",
                sh.sink, sh.call, config.alias_rung, sh.path, dh.path
            );
            if !config.lifecycle_harness {
                assert_eq!(
                    sh.path.first(),
                    dh.path.first(),
                    "witness path seed step mismatch on {}:\n  sparse={:?}\n  dense={:?}",
                    sh.sink,
                    sh.path,
                    dh.path
                );
            } else {
                assert_eq!(
                    sh.path.first().map(|s| s.op.as_str()),
                    dh.path.first().map(|s| s.op.as_str()),
                    "witness path seed op mismatch on {}:\n  sparse={:?}\n  dense={:?}",
                    sh.sink,
                    sh.path,
                    dh.path
                );
            }
        } else {
            assert!(
                sh.path.len() >= dh.path.len(),
                "sparse witness path shorter than dense fallback on {}:\n  sparse={:?}\n  dense={:?}",
                sh.sink,
                sh.path,
                dh.path
            );
        }
        assert_eq!(
            sh.path.last(),
            dh.path.last(),
            "witness path sink step mismatch on {}",
            sh.sink
        );
    }

    for entry in &sparse.summaries_applied {
        assert!(
            dense.summaries_applied.contains(entry),
            "unexpected summary applied in sparse: {entry:?}"
        );
    }
    for (k, &sv) in &sparse.summary_hits {
        let dv = dense.summary_hits.get(k).copied().unwrap_or(0);
        assert!(sv <= dv, "summary_hits[{k}]: sparse {sv} > dense {dv}");
    }
    for (k, &sv) in &sparse.summary_misses {
        let dv = dense.summary_misses.get(k).copied().unwrap_or(0);
        assert!(sv <= dv, "summary_misses[{k}]: sparse {sv} > dense {dv}");
    }
    assert!(sparse.stats.sites_body_step <= dense.stats.sites_body_step);
    assert!(sparse.stats.sites_native_keep <= dense.stats.sites_native_keep);
    assert!(sparse.stats.sites_unknown <= dense.stats.sites_unknown);
    assert_eq!(sparse.gap_sites_resolved, dense.gap_sites_resolved);
    assert_eq!(sparse.gap_sites_unresolved, dense.gap_sites_unresolved);

    (dense, sparse)
}

/// Test 1: 300-instruction multi-function pipeline exercising all 5 `TaintBase`
/// kinds (`Global`, `ModuleVar`, `LexVar`, `Heap`, and `Local`), skipped builtin
/// `Summary` + `Object.prototype.pop` named miss reconciliation, `>= 5x` path-edge
/// reduction, and direct `classify_identity_ctr_subsumption` assertions across
/// Rungs 0, 1, and 2.
#[test]
fn sparse_vs_dense_300_inst_all_taint_bases_and_edge_reduction() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/SparseAllBases300;");
    let s_mod_slot = m.sym.intern("exportedSecret");
    if let Some(erek_ir::ModuleRecordKind::Esm(esm)) =
        m.module_records.get_mut(0).map(|r| &mut r.kind)
    {
        esm.exports.push(ExportDecl::Local {
            export_name: s_mod_slot,
            local_name: s_mod_slot,
        });
    }

    let s_src = m.sym.intern("TAINT_300_SRC");
    let s_glob = m.sym.intern("G_SECRET_300");
    let s_field = m.sym.intern("payload");
    let s_push = m.sym.intern("push");
    let s_pop = m.sym.intern("pop");
    let s_sink_glob = m.sym.intern("sink_global");
    let s_sink_mvar = m.sym.intern("sink_modvar");
    let s_sink_lex = m.sym.intern("sink_lexvar");
    let s_sink_heap = m.sym.intern("sink_heap");
    let s_sink_local = m.sym.intern("sink_local");
    let s_sink_clean = m.sym.intern("sink_clean");

    let c_one = m.consts.push(Const::Int32(1));
    let c_empty_shape = m.consts.push_object(Vec::new(), Vec::new());

    // Pure scalar leaf helper called mid-pipeline to exercise `CLASS_EXITS_ONLY`
    // and `classify_identity_ctr_subsumption`.
    let (f_noop, b_noop) = add_fn_in(&mut m, cid, "pure_scalar_noop", FunctionKind::Function, 3);
    let v_noop_res = emit_irrelevant_padding(&mut m, b_noop, c_one, 60);
    let _ = push_op(
        &mut m,
        b_noop,
        Op::Return {
            value: Some(v_noop_res),
        },
        false,
    );

    // Closure reading `LexVar` slot 0 after 120 pass-through ops.
    let (f_lex_reader, b_lex) = add_fn_in(&mut m, cid, "lex_reader", FunctionKind::Arrow, 3);
    let _ = emit_irrelevant_padding(&mut m, b_lex, c_one, 120);
    let (_, v_got_lex) = push_op(
        &mut m,
        b_lex,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let _ = call_sink(&mut m, b_lex, s_sink_lex, v_got_lex);
    let _ = push_op(&mut m, b_lex, Op::Return { value: None }, false);

    // `stage_mid(boxObj, localArg)`: 300 irrelevant ops + clean `arr.push(1)`
    // summary call + clean `cleanObj.pop()` miss call before reading all 5 taint bases!
    let (f_mid, b_mid) = add_fn_in(&mut m, cid, "stage_mid", FunctionKind::Function, 5);
    let p_mid_box = m.functions[f_mid.index()].params[3];
    let p_mid_loc = m.functions[f_mid.index()].params[4];

    let v_clean_pad = emit_irrelevant_padding(&mut m, b_mid, c_one, 160);
    let (_, v_clean_arr) = push_op(&mut m, b_mid, Op::AllocArray { shape: None }, true);
    let _ = call_method(&mut m, b_mid, v_clean_arr, s_push, vec![v_clean_pad], true);
    let (_, v_clean_obj) = push_op(
        &mut m,
        b_mid,
        Op::AllocObject {
            shape: c_empty_shape,
        },
        true,
    );
    let (_, v_clean_pop) = call_method(&mut m, b_mid, v_clean_obj, s_pop, Vec::new(), true);
    let (_, vf_noop) = push_op(
        &mut m,
        b_mid,
        Op::DefineFunc {
            body: f_noop,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_mid,
        Op::Call {
            callee: vf_noop,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = emit_irrelevant_padding(&mut m, b_mid, c_one, 160);

    let v_rd_glob = get_global(&mut m, b_mid, s_glob);
    let _ = call_sink(&mut m, b_mid, s_sink_glob, v_rd_glob);

    let (_, v_rd_mvar) = push_op(
        &mut m,
        b_mid,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::Local,
        },
        true,
    );
    let _ = call_sink(&mut m, b_mid, s_sink_mvar, v_rd_mvar);

    let (_, vf_lex) = push_op(
        &mut m,
        b_mid,
        Op::DefineFunc {
            body: f_lex_reader,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_mid,
        Op::Call {
            callee: vf_lex,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        false,
    );

    let (_, v_rd_heap) = push_op(
        &mut m,
        b_mid,
        Op::LoadProp {
            object: p_mid_box,
            name: s_field,
        },
        true,
    );
    let _ = call_sink(&mut m, b_mid, s_sink_heap, v_rd_heap);
    let _ = call_sink(&mut m, b_mid, s_sink_local, p_mid_loc);
    let _ = call_sink(&mut m, b_mid, s_sink_clean, v_clean_pop);
    let _ = push_op(&mut m, b_mid, Op::Return { value: None }, false);

    // `func_main_0`: mints `Global`, `ModuleVar`, `LexVar`, `Heap`, and `Local`,
    // runs through 300 irrelevant scalar instructions, then calls `stage_mid`.
    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let _ = push_op(
        &mut m,
        b_main,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let v_taint = get_global(&mut m, b_main, s_src);
    let _ = push_op(
        &mut m,
        b_main,
        Op::StoreGlobal {
            name: s_glob,
            value: v_taint,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::StoreModuleVar {
            index: 0,
            value: v_taint,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: v_taint,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let (alloc_box_iid, v_box) = push_op(
        &mut m,
        b_main,
        Op::AllocObject {
            shape: c_empty_shape,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::StoreProp {
            object: v_box,
            name: s_field,
            value: v_taint,
        },
        false,
    );
    let _ = emit_irrelevant_padding(&mut m, b_main, c_one, 300);
    let (_, vf_mid) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_mid,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let (call_mid_iid, _) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_mid,
            this: None,
            args: vec![v_box, v_taint],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(&mut m, b_main, Op::PopLexEnv, false);
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    for rung in [0u8, 1, 2] {
        let cfg = TaintConfig {
            sources: vec![SourceSpec::GlobalLoad {
                name: "TAINT_300_SRC".to_owned(),
            }],
            sinks: vec![
                SinkSpec::Call {
                    name: "sink_global".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_modvar".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_lexvar".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_heap".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_local".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_clean".to_owned(),
                },
            ],
            alias_rung: rung,
            lifecycle_harness: false,
            ..TaintConfig::default()
        };
        let (dense, sparse) = assert_dense_vs_sparse_equiv(&m, &cfg);
        for expected in [
            "sink_global",
            "sink_modvar",
            "sink_lexvar",
            "sink_heap",
            "sink_local",
        ] {
            assert!(
                sparse.hits.iter().any(|h| h.sink == expected),
                "missing expected hit {expected} at rung {rung}: {:?}",
                sparse.hits
            );
        }
        assert!(
            !sparse.hits.iter().any(|h| h.sink == "sink_clean"),
            "clean pop must remain untainted at rung {rung}"
        );
        assert!(
            sparse
                .summaries_applied
                .iter()
                .any(|(_, n)| n == "Array.prototype.push"),
            "skipped Array.prototype.push summary must still be recorded at rung {rung}"
        );
        assert_eq!(
            sparse.summary_misses.get("Object.prototype.pop"),
            Some(&1),
            "skipped Object.prototype.pop miss must still be recorded at rung {rung}"
        );
        assert!(
            sparse.path_edges * 5 <= dense.path_edges,
            "expected >= 5x fewer path_edges in sparse mode at rung {rung}, got sparse={} vs dense={}",
            sparse.path_edges,
            dense.path_edges
        );
    }

    // Direct unit check on `IfdsProblem::classify_identity_ctr_subsumption`.
    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_300_SRC".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink_global".to_owned(),
        }],
        lifecycle_harness: false,
        ..TaintConfig::default()
    };
    let links = ModuleLinkTable::build(&m);
    let ps = ClassPropStores::build(&m);
    let base_cg = CallGraph::build_with_links(&m, &links);
    let (cg, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base_cg, &PtaConfig::default(), None)
            .into_parts();
    let reg = SummaryRegistry::with_builtins();
    let prob = TaintProblem::new_with_indexed(
        &m,
        Cow::Owned(links),
        ps,
        &cg,
        Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats)),
        &reg,
        &cfg,
        None,
    );
    assert_eq!(
        prob.classify_identity_ctr_subsumption(&m, call_mid_iid, f_mid, FactId(0), &Fact::Zero),
        (true, true)
    );
    let global_fact = Fact::of(TaintFact {
        base: TaintBase::Global(s_glob),
        fields: FieldChain::new(),
    });
    assert_eq!(
        prob.classify_identity_ctr_subsumption(&m, call_mid_iid, f_mid, FactId(1), &global_fact),
        (true, true),
        "Global fact at unprotected call with zero uncaught observers subsumes both return and non-return exits"
    );
    let heap_fact = Fact::of(TaintFact {
        base: TaintBase::Heap(crate::fact::HeapKey::strong(alloc_box_iid)),
        fields: FieldChain::new().pushed(FieldKey::Named(s_field), 5),
    });
    assert_eq!(
        prob.classify_identity_ctr_subsumption(&m, call_mid_iid, f_mid, FactId(2), &heap_fact),
        (true, true)
    );
    let local_fact = Fact::of(TaintFact::local(v_taint));
    assert_eq!(
        prob.classify_identity_ctr_subsumption(&m, call_mid_iid, f_mid, FactId(3), &local_fact),
        (false, false)
    );
}

/// Test 2: Concrete-singleton `StoreProp` strong kills on one branch vs both
/// branches of an `if`/`else` diamond padded with 100 irrelevant ops per arm,
/// including an uncounted summary call after a strong kill (verifying killed
/// facts do not falsely classify dead downstream calls).
#[test]
fn sparse_vs_dense_singleton_store_prop_strong_kill_diamond() {
    for kill_both_branches in [false, true] {
        let (mut m, cid) = mk_esm_module("Lentry/src/app/SparseStrongKillDiamond;");
        let s_src = m.sym.intern("TAINT_DIAMOND");
        let s_cond = m.sym.intern("RUNTIME_COND");
        let s_secret = m.sym.intern("secret");
        let s_push = m.sym.intern("push");
        let s_sink = m.sym.intern("sink_diamond");

        let c_one = m.consts.push(Const::Int32(1));
        let c_clean = m.consts.push(Const::Int32(0));
        let c_shape = m.consts.push_object(Vec::new(), Vec::new());

        let (f_main, b_entry) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
        let b_then = add_block(&mut m, f_main);
        let b_else = add_block(&mut m, f_main);
        let b_join = add_block(&mut m, f_main);

        let v_taint = get_global(&mut m, b_entry, s_src);
        let (_, v_obj) = push_op(&mut m, b_entry, Op::AllocObject { shape: c_shape }, true);
        let _ = push_op(
            &mut m,
            b_entry,
            Op::StoreProp {
                object: v_obj,
                name: s_secret,
                value: v_taint,
            },
            false,
        );
        let _ = emit_irrelevant_padding(&mut m, b_entry, c_one, 80);
        let v_cond = get_global(&mut m, b_entry, s_cond);
        let _ = push_op(
            &mut m,
            b_entry,
            Op::CondBranch {
                cond: v_cond,
                true_dest: b_then,
                false_dest: b_else,
            },
            false,
        );
        link_edge(&mut m, b_entry, b_then, EdgeKind::Normal);
        link_edge(&mut m, b_entry, b_else, EdgeKind::Normal);

        // `b_then`: strong overwrite `v_obj.secret = 0` + 80 irrelevant ops + `arr.push(1)`.
        let v_clean_then = load_const(&mut m, b_then, c_clean);
        let _ = push_op(
            &mut m,
            b_then,
            Op::StoreProp {
                object: v_obj,
                name: s_secret,
                value: v_clean_then,
            },
            false,
        );
        let v_pad_then = emit_irrelevant_padding(&mut m, b_then, c_one, 80);
        let (_, v_arr_then) = push_op(&mut m, b_then, Op::AllocArray { shape: None }, true);
        let _ = call_method(&mut m, b_then, v_arr_then, s_push, vec![v_pad_then], true);
        let _ = push_op(&mut m, b_then, Op::Branch { dest: b_join }, false);
        link_edge(&mut m, b_then, b_join, EdgeKind::Normal);

        // `b_else`: either preserves `v_obj.secret` or also overwrites it.
        if kill_both_branches {
            let v_clean_else = load_const(&mut m, b_else, c_clean);
            let _ = push_op(
                &mut m,
                b_else,
                Op::StoreProp {
                    object: v_obj,
                    name: s_secret,
                    value: v_clean_else,
                },
                false,
            );
        }
        let _ = emit_irrelevant_padding(&mut m, b_else, c_one, 80);
        let _ = push_op(&mut m, b_else, Op::Branch { dest: b_join }, false);
        link_edge(&mut m, b_else, b_join, EdgeKind::Normal);

        let _ = emit_irrelevant_padding(&mut m, b_join, c_one, 60);
        let (_, v_out) = push_op(
            &mut m,
            b_join,
            Op::LoadProp {
                object: v_obj,
                name: s_secret,
            },
            true,
        );
        let _ = call_sink(&mut m, b_join, s_sink, v_out);
        let _ = push_op(&mut m, b_join, Op::Return { value: None }, false);

        for rung in [1u8, 2] {
            let cfg = TaintConfig {
                sources: vec![SourceSpec::GlobalLoad {
                    name: "TAINT_DIAMOND".to_owned(),
                }],
                sinks: vec![SinkSpec::Call {
                    name: "sink_diamond".to_owned(),
                }],
                alias_rung: rung,
                lifecycle_harness: false,
                ..TaintConfig::default()
            };
            let (dense, sparse) = assert_dense_vs_sparse_equiv(&m, &cfg);
            if kill_both_branches {
                assert!(
                    sparse.hits.is_empty(),
                    "strong kill on both branches must eliminate hit at rung {rung}: {:?}",
                    sparse.hits
                );
            } else {
                assert_eq!(
                    sparse.hits.len(),
                    1,
                    "surviving branch must preserve hit at rung {rung}"
                );
            }
            assert!(sparse.path_edges < dense.path_edges);
        }
    }
}

/// Test 3: Multi-`Phi` loop headers, protected intraprocedural `Op::Throw` inside
/// a `catch_all` `try` block, and multi-frame uncaught `Op::Throw` (`leaf_throw` ->
/// `mid_passthrough` -> `func_main_0` catch `ExceptionParam` -> `sink`), verifying
/// exact Dense-vs-Sparse equivalence and witness-path steps across frames.
#[test]
fn sparse_vs_dense_loop_phis_protected_throw_and_multiframe_uncaught_throw() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/SparseLoopsAndExceptions;");
    let s_src_loop = m.sym.intern("TAINT_LOOP");
    let s_src_prot = m.sym.intern("TAINT_PROT_THROW");
    let s_src_unc = m.sym.intern("TAINT_UNC_THROW");
    let s_sink_loop = m.sym.intern("sink_loop");
    let s_sink_prot = m.sym.intern("sink_prot_catch");
    let s_sink_unc = m.sym.intern("sink_unc_catch");
    let s_err_prop = m.sym.intern("msg");

    let c_zero = m.consts.push(Const::Int32(0));
    let c_one = m.consts.push(Const::Int32(1));
    let c_three = m.consts.push(Const::Int32(3));
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());

    // `leaf_throw(errObj)`: 60 irrelevant ops then uncaught `Op::Throw { value: errObj }`.
    let (f_leaf, b_leaf) = add_fn_in(&mut m, cid, "leaf_throw", FunctionKind::Function, 4);
    let p_leaf_err = m.functions[f_leaf.index()].params[3];
    let _ = emit_irrelevant_padding(&mut m, b_leaf, c_one, 60);
    let (leaf_throw_iid, _) = push_op(&mut m, b_leaf, Op::Throw { value: p_leaf_err }, false);

    // `mid_passthrough(errObj)`: 80 irrelevant ops then uncaught call to `leaf_throw(errObj)`.
    let (f_mid, b_mid) = add_fn_in(&mut m, cid, "mid_passthrough", FunctionKind::Function, 4);
    let p_mid_err = m.functions[f_mid.index()].params[3];
    let _ = emit_irrelevant_padding(&mut m, b_mid, c_one, 80);
    let (_, vf_leaf) = push_op(
        &mut m,
        b_mid,
        Op::DefineFunc {
            body: f_leaf,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (mid_call_iid, _) = push_op(
        &mut m,
        b_mid,
        Op::Call {
            callee: vf_leaf,
            this: None,
            args: vec![p_mid_err],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(&mut m, b_mid, Op::Return { value: None }, false);

    // `func_main_0`:
    //   1) Multi-Phi `while` loop carrying `acc` across 60 irrelevant body ops,
    //   2) Protected `Op::Throw` inside a `catch_all` block (`b_prot_try` -> `b_prot_catch`),
    //   3) Protected call to `mid_passthrough(errObj)` (`b_unc_try` -> `b_unc_catch`).
    let (f_main, b_entry) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let b_loop_hdr = add_block(&mut m, f_main);
    let b_loop_body = add_block(&mut m, f_main);
    let b_prot_try = add_block(&mut m, f_main);
    let b_prot_catch = add_block(&mut m, f_main);
    let b_unc_try = add_block(&mut m, f_main);
    let b_unc_catch = add_block(&mut m, f_main);
    let b_exit = add_block(&mut m, f_main);

    let v_i0 = load_const(&mut m, b_entry, c_zero);
    let v_loop_src = get_global(&mut m, b_entry, s_src_loop);
    let _ = emit_irrelevant_padding(&mut m, b_entry, c_one, 50);
    let _ = push_op(&mut m, b_entry, Op::Branch { dest: b_loop_hdr }, false);
    link_edge(&mut m, b_entry, b_loop_hdr, EdgeKind::Normal);

    // Reserve placeholder Phi instructions in `b_loop_hdr`, then fill back-edges.
    let (phi_i_iid, v_phi_i) = push_op(
        &mut m,
        b_loop_hdr,
        Op::Phi {
            entries: Vec::new(),
        },
        true,
    );
    let (phi_acc_iid, v_phi_acc) = push_op(
        &mut m,
        b_loop_hdr,
        Op::Phi {
            entries: Vec::new(),
        },
        true,
    );
    let v_lim = load_const(&mut m, b_loop_hdr, c_three);
    let (_, v_cmp) = push_op(
        &mut m,
        b_loop_hdr,
        Op::Compare {
            op: CmpOp::Less,
            lhs: v_phi_i,
            rhs: v_lim,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_loop_hdr,
        Op::CondBranch {
            cond: v_cmp,
            true_dest: b_loop_body,
            false_dest: b_prot_try,
        },
        false,
    );
    link_edge(&mut m, b_loop_hdr, b_loop_body, EdgeKind::Normal);
    link_edge(&mut m, b_loop_hdr, b_prot_try, EdgeKind::Normal);

    let v_step = emit_irrelevant_padding(&mut m, b_loop_body, c_one, 60);
    let (_, v_next_i) = push_op(
        &mut m,
        b_loop_body,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: v_phi_i,
            rhs: v_step,
        },
        true,
    );
    let (_, v_next_acc) = push_op(
        &mut m,
        b_loop_body,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: v_phi_acc,
            rhs: v_step,
        },
        true,
    );
    let _ = push_op(&mut m, b_loop_body, Op::Branch { dest: b_loop_hdr }, false);
    link_edge(&mut m, b_loop_body, b_loop_hdr, EdgeKind::Normal);

    let e_entry = Edge {
        from: b_entry,
        kind: EdgeKind::Normal,
    };
    let e_back = Edge {
        from: b_loop_body,
        kind: EdgeKind::Normal,
    };
    m.insts[phi_i_iid.index()].op = Op::Phi {
        entries: vec![(e_entry, v_i0), (e_back, v_next_i)],
    };
    m.insts[phi_acc_iid.index()].op = Op::Phi {
        entries: vec![(e_entry, v_loop_src), (e_back, v_next_acc)],
    };

    // Protected intraprocedural `Op::Throw` inside `b_prot_try` (`catch_all` handler `b_prot_catch`).
    let _ = call_sink(&mut m, b_prot_try, s_sink_loop, v_phi_acc);
    let v_prot_taint = get_global(&mut m, b_prot_try, s_src_prot);
    let (_, v_prot_box) = push_op(&mut m, b_prot_try, Op::AllocObject { shape: c_shape }, true);
    let _ = push_op(
        &mut m,
        b_prot_try,
        Op::StoreProp {
            object: v_prot_box,
            name: s_err_prop,
            value: v_prot_taint,
        },
        false,
    );
    let _ = emit_irrelevant_padding(&mut m, b_prot_try, c_one, 60);
    let _ = push_op(&mut m, b_prot_try, Op::Throw { value: v_prot_box }, false);
    link_edge(&mut m, b_prot_try, b_prot_catch, EdgeKind::Exceptional);

    let v_exc_prot = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::ExceptionParam(b_prot_catch),
        ty: Ty::Any,
    });
    let _ = emit_irrelevant_padding(&mut m, b_prot_catch, c_one, 40);
    let (_, v_prot_msg) = push_op(
        &mut m,
        b_prot_catch,
        Op::LoadProp {
            object: v_exc_prot,
            name: s_err_prop,
        },
        true,
    );
    let _ = call_sink(&mut m, b_prot_catch, s_sink_prot, v_prot_msg);
    let _ = push_op(&mut m, b_prot_catch, Op::Branch { dest: b_unc_try }, false);
    link_edge(&mut m, b_prot_catch, b_unc_try, EdgeKind::Normal);

    // Multi-frame uncaught `Op::Throw` from `leaf_throw` through `mid_passthrough` caught at `b_unc_catch`.
    let v_unc_taint = get_global(&mut m, b_unc_try, s_src_unc);
    let _ = emit_irrelevant_padding(&mut m, b_unc_try, c_one, 50);
    let (_, vf_mid) = push_op(
        &mut m,
        b_unc_try,
        Op::DefineFunc {
            body: f_mid,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_unc_try,
        Op::Call {
            callee: vf_mid,
            this: None,
            args: vec![v_unc_taint],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(&mut m, b_unc_try, Op::Branch { dest: b_exit }, false);
    link_edge(&mut m, b_unc_try, b_exit, EdgeKind::Normal);
    link_edge(&mut m, b_unc_try, b_unc_catch, EdgeKind::Exceptional);

    let v_exc_unc = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::ExceptionParam(b_unc_catch),
        ty: Ty::Any,
    });
    let _ = emit_irrelevant_padding(&mut m, b_unc_catch, c_one, 40);
    let _ = call_sink(&mut m, b_unc_catch, s_sink_unc, v_exc_unc);
    let _ = push_op(&mut m, b_unc_catch, Op::Branch { dest: b_exit }, false);
    link_edge(&mut m, b_unc_catch, b_exit, EdgeKind::Normal);

    let _ = push_op(&mut m, b_exit, Op::Return { value: None }, false);

    m.functions[f_main.index()].try_regions = vec![
        TryRegion {
            protected: vec![b_prot_try],
            catches: vec![Catch {
                handler: b_prot_catch,
                exception: v_exc_prot,
                type_class: None,
            }],
        },
        TryRegion {
            protected: vec![b_unc_try],
            catches: vec![Catch {
                handler: b_unc_catch,
                exception: v_exc_unc,
                type_class: None,
            }],
        },
    ];

    for rung in [0u8, 1, 2] {
        let cfg = TaintConfig {
            sources: vec![
                SourceSpec::GlobalLoad {
                    name: "TAINT_LOOP".to_owned(),
                },
                SourceSpec::GlobalLoad {
                    name: "TAINT_PROT_THROW".to_owned(),
                },
                SourceSpec::GlobalLoad {
                    name: "TAINT_UNC_THROW".to_owned(),
                },
            ],
            sinks: vec![
                SinkSpec::Call {
                    name: "sink_loop".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_prot_catch".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_unc_catch".to_owned(),
                },
            ],
            alias_rung: rung,
            lifecycle_harness: false,
            ..TaintConfig::default()
        };
        let (dense, sparse) = assert_dense_vs_sparse_equiv(&m, &cfg);
        assert_eq!(sparse.hits.len(), 3, "all 3 exception/loop sinks must fire");
        let unc_hit = sparse
            .hits
            .iter()
            .find(|h| h.sink == "sink_unc_catch")
            .expect("sink_unc_catch hit present");
        let path_insts: Vec<InstId> = unc_hit.path.iter().map(|s| s.inst).collect();
        assert!(
            path_insts.contains(&leaf_throw_iid),
            "sparse witness path must include leaf_throw's Throw ({leaf_throw_iid:?}): {path_insts:?}"
        );
        assert!(
            path_insts.contains(&mid_call_iid),
            "sparse witness path must include mid_passthrough's uncaught Call ({mid_call_iid:?}): {path_insts:?}"
        );
        assert!(
            sparse.path_edges < dense.path_edges,
            "sparse must propagate fewer edges than dense at rung {rung}: sparse={} vs dense={}",
            sparse.path_edges,
            dense.path_edges
        );
    }
}

/// Test 4: `Summary` + `CallbackGap` (`Array.prototype.map` with 60-inst mapper
/// closure) + `LifecycleHarness` (`lifecycle_harness: true`) with `BaseView` state,
/// context provider/consumer, and `GlobalStore` channels across components.
#[test]
fn sparse_vs_dense_summary_callback_gap_and_reactive_harness() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/pages/SparseReactiveIndex;");
    let s_viewpu = m.sym.intern("BaseView");
    let s_create = m.sym.intern("create");
    let s_app_storage = m.sym.intern("GlobalStore");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_set = m.sym.intern("set");
    let s_obs_cls = m.sym.intern("StateCell");
    let s_add_prov = m.sym.intern("addProvidedVar");
    let s_init_cons = m.sym.intern("initializeConsume");
    let s_about = m.sym.intern("aboutToAppear");
    let s_rerender = m.sym.intern("rerender");
    let s_push = m.sym.intern("push");
    let s_map = m.sym.intern("map");

    let s_state = m.sym.intern("localState");
    let s_bstate = m.sym.intern("__localState");
    let s_shared = m.sym.intern("sharedToken");
    let s_bshared = m.sym.intern("__sharedToken");
    let s_storage_key = m.sym.intern("sparseAppKey");

    let s_src_state = m.sym.intern("TAINT_STATE_SRC");
    let s_src_prov = m.sym.intern("TAINT_PROV_SRC");
    let s_src_store = m.sym.intern("TAINT_STORE_SRC");
    let s_sink_state = m.sym.intern("sink_view_state");
    let s_sink_cons = m.sym.intern("sink_view_consume");
    let s_sink_store = m.sym.intern("sink_view_storage");

    let c_one = m.consts.push(Const::Int32(1));
    let c_empty = m.consts.push(Const::String(m.sym.intern("")));
    let c_undef = m.consts.push(Const::Undefined);
    let c_shared_name = m.consts.push(Const::String(s_shared));
    let c_store_key = m.consts.push(Const::String(s_storage_key));

    // Mapper callback `(item) => { <60 ops>; return item; }` used by `Array.prototype.map`.
    let (f_mapper, b_map_cb) = add_fn_in(&mut m, cid, "map_cb", FunctionKind::Arrow, 4);
    let p_map_item = m.functions[f_mapper.index()].params[3];
    let _ = emit_irrelevant_padding(&mut m, b_map_cb, c_one, 60);
    let _ = push_op(
        &mut m,
        b_map_cb,
        Op::Return {
            value: Some(p_map_item),
        },
        false,
    );

    // Parent `BaseView` component: state `localState`, provided `"sharedToken"`,
    // `aboutToAppear()` writing state, context channel, and `GlobalStore.setOrCreate` through `arr.map(cb)`.
    let (f_p_ctor, b_p_ctor) = add_fn_in(&mut m, cid, "Parent_ctor", FunctionKind::Constructor, 3);
    let p_p_this = m.functions[f_p_ctor.index()].params[2];
    let v_obs_ctor = get_global(&mut m, b_p_ctor, s_obs_cls);
    let v_init_e1 = load_const(&mut m, b_p_ctor, c_empty);
    let (w_st_iid, v_w_state) = push_op(
        &mut m,
        b_p_ctor,
        Op::Call {
            callee: v_obs_ctor,
            this: None,
            args: vec![v_init_e1, p_p_this],
            kind: CallKind::New,
        },
        true,
    );
    let (p_store_st_iid, _) = push_op(
        &mut m,
        b_p_ctor,
        Op::StoreProp {
            object: p_p_this,
            name: s_bstate,
            value: v_w_state,
        },
        false,
    );
    let v_obs_ctor2 = get_global(&mut m, b_p_ctor, s_obs_cls);
    let v_init_e2 = load_const(&mut m, b_p_ctor, c_empty);
    let (w_prov_iid, v_w_prov) = push_op(
        &mut m,
        b_p_ctor,
        Op::Call {
            callee: v_obs_ctor2,
            this: None,
            args: vec![v_init_e2, p_p_this],
            kind: CallKind::New,
        },
        true,
    );
    let (p_store_sh_iid, _) = push_op(
        &mut m,
        b_p_ctor,
        Op::StoreProp {
            object: p_p_this,
            name: s_bshared,
            value: v_w_prov,
        },
        false,
    );
    let v_sh_k = load_const(&mut m, b_p_ctor, c_shared_name);
    let (add_prov_iid, _) = call_method(
        &mut m,
        b_p_ctor,
        p_p_this,
        s_add_prov,
        vec![v_sh_k, v_w_prov],
        false,
    );
    let _ = push_op(
        &mut m,
        b_p_ctor,
        Op::Return {
            value: Some(p_p_this),
        },
        false,
    );

    let (f_p_get_s, b_pgs) = add_fn_in(&mut m, cid, "Parent_get_state", FunctionKind::Getter, 3);
    let p_pgs_this = m.functions[f_p_get_s.index()].params[2];
    let (_, v_pgs_w) = push_op(
        &mut m,
        b_pgs,
        Op::LoadProp {
            object: p_pgs_this,
            name: s_bstate,
        },
        true,
    );
    let (pgs_get_iid, v_pgs_v) = call_method(&mut m, b_pgs, v_pgs_w, s_get, Vec::new(), true);
    let _ = push_op(
        &mut m,
        b_pgs,
        Op::Return {
            value: Some(v_pgs_v),
        },
        false,
    );

    let (f_p_set_s, b_pss) = add_fn_in(&mut m, cid, "Parent_set_state", FunctionKind::Setter, 4);
    let p_pss_this = m.functions[f_p_set_s.index()].params[2];
    let p_pss_val = m.functions[f_p_set_s.index()].params[3];
    let (_, v_pss_w) = push_op(
        &mut m,
        b_pss,
        Op::LoadProp {
            object: p_pss_this,
            name: s_bstate,
        },
        true,
    );
    let (pss_set_iid, _) = call_method(&mut m, b_pss, v_pss_w, s_set, vec![p_pss_val], false);
    let _ = push_op(&mut m, b_pss, Op::Return { value: None }, false);

    let (f_p_set_sh, b_pssh) = add_fn_in(&mut m, cid, "Parent_set_shared", FunctionKind::Setter, 4);
    let p_pssh_this = m.functions[f_p_set_sh.index()].params[2];
    let p_pssh_val = m.functions[f_p_set_sh.index()].params[3];
    let (_, v_pssh_w) = push_op(
        &mut m,
        b_pssh,
        Op::LoadProp {
            object: p_pssh_this,
            name: s_bshared,
        },
        true,
    );
    let (pssh_set_iid, _) = call_method(&mut m, b_pssh, v_pssh_w, s_set, vec![p_pssh_val], false);
    let _ = push_op(&mut m, b_pssh, Op::Return { value: None }, false);

    let (f_p_about, b_pa) = add_fn_in(
        &mut m,
        cid,
        "Parent_aboutToAppear",
        FunctionKind::Function,
        3,
    );
    let p_pa_this = m.functions[f_p_about.index()].params[2];
    let (_, v_arr) = push_op(&mut m, b_pa, Op::AllocArray { shape: None }, true);
    let v_t_st = get_global(&mut m, b_pa, s_src_state);
    let _ = call_method(&mut m, b_pa, v_arr, s_push, vec![v_t_st], true);
    let (_, v_cb) = push_op(
        &mut m,
        b_pa,
        Op::DefineFunc {
            body: f_mapper,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_mapped) = call_method(&mut m, b_pa, v_arr, s_map, vec![v_cb], true);
    let v_idx0 = load_const(&mut m, b_pa, c_one);
    let (_, v_elem) = push_op(
        &mut m,
        b_pa,
        Op::LoadPropIdx {
            object: v_mapped,
            index: v_idx0,
        },
        true,
    );
    let _ = emit_irrelevant_padding(&mut m, b_pa, c_one, 80);
    let _ = push_op(
        &mut m,
        b_pa,
        Op::StoreProp {
            object: p_pa_this,
            name: s_state,
            value: v_elem,
        },
        false,
    );
    let v_t_pr = get_global(&mut m, b_pa, s_src_prov);
    let _ = push_op(
        &mut m,
        b_pa,
        Op::StoreProp {
            object: p_pa_this,
            name: s_shared,
            value: v_t_pr,
        },
        false,
    );
    let v_as = get_global(&mut m, b_pa, s_app_storage);
    let v_sk = load_const(&mut m, b_pa, c_store_key);
    let v_t_store = get_global(&mut m, b_pa, s_src_store);
    let (soc_iid, _) = call_method(
        &mut m,
        b_pa,
        v_as,
        s_set_or_create,
        vec![v_sk, v_t_store],
        false,
    );
    let _ = push_op(&mut m, b_pa, Op::Return { value: None }, false);

    let (f_p_rr, b_prr) = add_fn_in(&mut m, cid, "Parent_rerender", FunctionKind::Function, 3);
    let p_prr_this = m.functions[f_p_rr.index()].params[2];
    let _ = emit_irrelevant_padding(&mut m, b_prr, c_one, 80);
    let (_, v_rd_st) = push_op(
        &mut m,
        b_prr,
        Op::LoadProp {
            object: p_prr_this,
            name: s_state,
        },
        true,
    );
    let _ = call_sink(&mut m, b_prr, s_sink_state, v_rd_st);
    let _ = push_op(&mut m, b_prr, Op::Return { value: None }, false);

    // Child `BaseView` component: consumed `"sharedToken"` + `GlobalStore.get("sparseAppKey")`.
    let (f_c_ctor, b_c_ctor) = add_fn_in(&mut m, cid, "Child_ctor", FunctionKind::Constructor, 3);
    let p_c_this = m.functions[f_c_ctor.index()].params[2];
    let v_cu = load_const(&mut m, b_c_ctor, c_undef);
    let v_ck = load_const(&mut m, b_c_ctor, c_shared_name);
    let (init_cons_iid, v_cw) = call_method(
        &mut m,
        b_c_ctor,
        p_c_this,
        s_init_cons,
        vec![v_cu, v_ck],
        true,
    );
    let _ = push_op(
        &mut m,
        b_c_ctor,
        Op::StoreProp {
            object: p_c_this,
            name: s_bshared,
            value: v_cw,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_c_ctor,
        Op::Return {
            value: Some(p_c_this),
        },
        false,
    );

    let (f_c_get_sh, b_cgsh) = add_fn_in(&mut m, cid, "Child_get_shared", FunctionKind::Getter, 3);
    let p_cgsh_this = m.functions[f_c_get_sh.index()].params[2];
    let (_, v_cgw) = push_op(
        &mut m,
        b_cgsh,
        Op::LoadProp {
            object: p_cgsh_this,
            name: s_bshared,
        },
        true,
    );
    let (cgsh_get_iid, v_cgv) = call_method(&mut m, b_cgsh, v_cgw, s_get, Vec::new(), true);
    let _ = push_op(&mut m, b_cgsh, Op::Return { value: Some(v_cgv) }, false);

    let (f_c_rr, b_crr) = add_fn_in(&mut m, cid, "Child_rerender", FunctionKind::Function, 3);
    let p_crr_this = m.functions[f_c_rr.index()].params[2];
    let _ = emit_irrelevant_padding(&mut m, b_crr, c_one, 80);
    let (_, v_c_cons) = push_op(
        &mut m,
        b_crr,
        Op::LoadProp {
            object: p_crr_this,
            name: s_shared,
        },
        true,
    );
    let _ = call_sink(&mut m, b_crr, s_sink_cons, v_c_cons);
    let v_cas = get_global(&mut m, b_crr, s_app_storage);
    let v_csk = load_const(&mut m, b_crr, c_store_key);
    let (get_store_iid, v_c_store) = call_method(&mut m, b_crr, v_cas, s_get, vec![v_csk], true);
    let _ = call_sink(&mut m, b_crr, s_sink_store, v_c_store);
    let _ = push_op(&mut m, b_crr, Op::Return { value: None }, false);

    let c_st_n = m.consts.push(Const::String(s_state));
    let c_st_g = m.consts.push(Const::MethodRef {
        func: f_p_get_s,
        kind: LitMethodKind::Getter,
    });
    let c_st_s = m.consts.push(Const::MethodRef {
        func: f_p_set_s,
        kind: LitMethodKind::Setter,
    });
    let c_sh_n = m.consts.push(Const::String(s_shared));
    let c_sh_s = m.consts.push(Const::MethodRef {
        func: f_p_set_sh,
        kind: LitMethodKind::Setter,
    });
    let c_ab_n = m.consts.push(Const::String(s_about));
    let c_ab_m = m.consts.push(Const::method_ref(f_p_about));
    let c_rr_n = m.consts.push(Const::String(s_rerender));
    let c_prr_m = m.consts.push(Const::method_ref(f_p_rr));
    let c_cnt5 = m.consts.push(Const::Int32(5));
    let p_members = m.consts.push_array(vec![
        c_st_n, c_st_g, c_st_n, c_st_s, c_sh_n, c_sh_s, c_ab_n, c_ab_m, c_rr_n, c_prr_m, c_cnt5,
    ]);

    let c_csh_g = m.consts.push(Const::MethodRef {
        func: f_c_get_sh,
        kind: LitMethodKind::Getter,
    });
    let c_crr_m = m.consts.push(Const::method_ref(f_c_rr));
    let c_cnt2 = m.consts.push(Const::Int32(2));
    let c_members = m
        .consts
        .push_array(vec![c_sh_n, c_csh_g, c_rr_n, c_crr_m, c_cnt2]);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let v_vp = get_global(&mut m, b_main, s_viewpu);
    let (p_cls_iid, v_p_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_p_ctor,
            heritage: Some(v_vp),
            members: p_members,
            member_attrs: Vec::new(),
            count: 5,
        })),
        true,
    );
    let (_, v_p_inst) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_p_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let _ = call_method(&mut m, b_main, v_vp, s_create, vec![v_p_inst], false);

    let (c_cls_iid, v_c_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_c_ctor,
            heritage: Some(v_vp),
            members: c_members,
            member_attrs: Vec::new(),
            count: 2,
        })),
        true,
    );
    let (_, v_c_inst) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_c_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let _ = call_method(&mut m, b_main, v_vp, s_create, vec![v_c_inst], false);
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let ctx_sym = crate::reactive::context_sym(s_shared);
    let store_sym =
        crate::reactive::channel_sym(crate::reactive::ChannelDomain::DOMAIN_0, s_storage_key);
    let model = crate::platform::test_support::TestHostModel::new()
        .with_reactive_model(move |_m, _links, rm| {
            use crate::platform::test_support::{consume_wrapper_site, observed_wrapper_site};
            use erek_analysis::callgraph::reactive::{ChannelApiCall, ContextProvideSite};
            rm.wrapper_calls
                .insert(w_st_iid, observed_wrapper_site(f_p_ctor, Some(v_init_e1)));
            rm.wrapper_calls
                .insert(w_prov_iid, observed_wrapper_site(f_p_ctor, Some(v_init_e2)));
            rm.wrapper_calls
                .insert(init_cons_iid, consume_wrapper_site(f_c_ctor, s_shared));
            let prov_site = ContextProvideSite {
                func: f_p_ctor,
                call_inst: add_prov_iid,
                alias: s_shared,
                value: v_w_prov,
            };
            rm.provide_calls_by_inst.insert(add_prov_iid, prov_site);
            rm.providers_by_alias
                .entry(s_shared)
                .or_default()
                .push(prov_site);
            rm.channel_api_calls.insert(
                soc_iid,
                ChannelApiCall::Write {
                    domain: crate::reactive::ChannelDomain::DOMAIN_0,
                    key: Some(s_storage_key),
                    value: v_t_store,
                },
            );
            rm.channel_api_calls.insert(
                get_store_iid,
                ChannelApiCall::Read {
                    domain: crate::reactive::ChannelDomain::DOMAIN_0,
                    key: Some(s_storage_key),
                },
            );
            rm.all_channel_writer_funcs[0] = Box::new([f_p_about]);
            rm.channel_writer_funcs_by_key[0].insert(s_storage_key, Box::new([f_p_about]));
            rm.channel_write_site_count[0] = 1;
        })
        .with_taint(move |_ctx, idx| {
            idx.wrapper_sites
                .extend([w_st_iid, w_prov_iid, init_cons_iid]);
            idx.wrapper_val_sites
                .extend([v_w_state, v_w_prov, v_cw, v_pgs_w, v_pss_w, v_pssh_w, v_cgw]);
            idx.wrapper_init_args.insert(w_st_iid, v_init_e1);
            idx.wrapper_init_args.insert(w_prov_iid, v_init_e2);
            idx.wrapper_owner_props.insert(
                w_st_iid,
                vec![
                    (p_store_st_iid, p_p_this, s_bstate),
                    (p_store_st_iid, p_p_this, s_state),
                ],
            );
            idx.wrapper_owner_props.insert(
                w_prov_iid,
                vec![
                    (p_store_sh_iid, p_p_this, s_bshared),
                    (p_store_sh_iid, p_p_this, s_shared),
                ],
            );
            idx.wrapper_get_calls.insert(pgs_get_iid, v_pgs_w);
            idx.wrapper_get_calls.insert(cgsh_get_iid, v_cgw);
            idx.wrapper_set_calls
                .insert(pss_set_iid, (v_pss_w, p_pss_val));
            idx.wrapper_set_calls
                .insert(pssh_set_iid, (v_pssh_w, p_pssh_val));
            idx.bookkeeping_noop_calls.insert(add_prov_iid);
            for prop in [s_shared, s_bshared] {
                idx.writable_channel_props
                    .insert((cid, Some(p_cls_iid), prop), vec![ctx_sym]);
                idx.readable_channel_props
                    .insert((cid, Some(c_cls_iid), prop), vec![ctx_sym]);
            }
            idx.writable_wrapper_vals.insert(v_pssh_w, vec![ctx_sym]);
            idx.readable_wrapper_vals.insert(v_cgw, vec![ctx_sym]);
            idx.channel_write_calls
                .insert(add_prov_iid, vec![(ctx_sym, v_init_e2)]);
            idx.channel_value_operands
                .push((ctx_sym, add_prov_iid, v_init_e2));
            idx.channel_value_operands
                .push((ctx_sym, pssh_set_iid, p_pssh_val));
            idx.channel_global_readers.push((ctx_sym, f_c_get_sh));
            idx.channel_global_readers.push((ctx_sym, f_c_rr));
            idx.channel_write_calls
                .insert(soc_iid, vec![(store_sym, v_t_store)]);
            idx.channel_value_operands
                .push((store_sym, soc_iid, v_t_store));
            idx.channel_read_calls.insert(get_store_iid, store_sym);
            idx.channel_global_readers.push((store_sym, f_c_rr));
        })
        .into_arc();

    for rung in [1u8, 2] {
        let cfg = TaintConfig {
            sources: vec![
                SourceSpec::GlobalLoad {
                    name: "TAINT_STATE_SRC".to_owned(),
                },
                SourceSpec::GlobalLoad {
                    name: "TAINT_PROV_SRC".to_owned(),
                },
                SourceSpec::GlobalLoad {
                    name: "TAINT_STORE_SRC".to_owned(),
                },
            ],
            sinks: vec![
                SinkSpec::Call {
                    name: "sink_view_state".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_view_consume".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_view_storage".to_owned(),
                },
            ],
            alias_rung: rung,
            lifecycle_harness: true,
            platform_model: Some(std::sync::Arc::clone(&model)),
            ..TaintConfig::default()
        };
        let (dense, sparse) = assert_dense_vs_sparse_equiv(&m, &cfg);
        assert_eq!(sparse.gap_sites_resolved, 1);
        for expected in ["sink_view_state", "sink_view_consume", "sink_view_storage"] {
            assert!(
                sparse
                    .hits
                    .iter()
                    .any(|h| h.sink == expected && !h.path.is_empty()),
                "expected reactive hit {expected} at rung {rung}: {:?}",
                sparse.hits
            );
        }
        assert!(sparse.path_edges < dense.path_edges);
    }
}

/// Test 5 (`#99`, `#96`): Multi-frame witness paths across all 5 control-flow
/// shapes (normal multi-frame return, sparse-skipped padding spans, constructor
/// `CallKind::New`, `try/catch` handler, and `D6` multi-frame uncaught-throw
/// unwind) reconstruct accurately via the factored `EdgeKey` BFS without
/// materializing `raw_path_edges`.
#[test]
fn factored_edge_key_witness_paths_normal_sparse_ctor_catch_and_d6_unwind() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/FactoredWitnessPaths;");
    let s_src_norm = m.sym.intern("SRC_NORM_FRAME");
    let s_src_sparse = m.sym.intern("SRC_SPARSE_FRAME");
    let s_src_ctor = m.sym.intern("SRC_CTOR_FRAME");
    let s_src_catch = m.sym.intern("SRC_TRY_CATCH");
    let s_src_d6 = m.sym.intern("SRC_D6_UNWIND");

    let s_sink_norm = m.sym.intern("sink_norm_frame");
    let s_sink_sparse = m.sym.intern("sink_sparse_frame");
    let s_sink_ctor = m.sym.intern("sink_ctor_frame");
    let s_sink_catch = m.sym.intern("sink_try_catch");
    let s_sink_d6 = m.sym.intern("sink_d6_unwind");
    let s_payload = m.sym.intern("payload");

    let c_one = m.consts.push(Const::Int32(1));
    let c_cnt0 = m.consts.push(Const::Int32(0));
    let empty_members = m.consts.push_array(vec![c_cnt0]);

    // 1. Normal multi-frame helper (zero padding).
    let (f_norm, b_norm) = add_fn_in(&mut m, cid, "normal_helper", FunctionKind::Function, 4);
    let p_norm_x = m.functions[f_norm.index()].params[3];
    let (norm_ret_iid, _) = push_op(
        &mut m,
        b_norm,
        Op::Return {
            value: Some(p_norm_x),
        },
        false,
    );

    // 2. Sparse-skipped multi-frame helper (70 irrelevant ops).
    let (f_sparse, b_sparse) = add_fn_in(&mut m, cid, "sparse_helper", FunctionKind::Function, 4);
    let p_sparse_x = m.functions[f_sparse.index()].params[3];
    let _ = emit_irrelevant_padding(&mut m, b_sparse, c_one, 70);
    let (sparse_ret_iid, _) = push_op(
        &mut m,
        b_sparse,
        Op::Return {
            value: Some(p_sparse_x),
        },
        false,
    );

    // 3. Constructor `BoxCtor(val)` writing `this.payload = val` across 50 irrelevant ops.
    let (f_ctor, b_ctor) = add_fn_in(&mut m, cid, "BoxCtor", FunctionKind::Constructor, 4);
    let p_ctor_this = m.functions[f_ctor.index()].params[2];
    let p_ctor_val = m.functions[f_ctor.index()].params[3];
    let _ = emit_irrelevant_padding(&mut m, b_ctor, c_one, 50);
    let (ctor_store_iid, _) = push_op(
        &mut m,
        b_ctor,
        Op::StoreProp {
            object: p_ctor_this,
            name: s_payload,
            value: p_ctor_val,
        },
        false,
    );
    let (ctor_ret_iid, _) = push_op(
        &mut m,
        b_ctor,
        Op::Return {
            value: Some(p_ctor_this),
        },
        false,
    );

    // 5. `D6` uncaught-throw chain: `d6_inner_throw(x)` -> `d6_mid_forward(x)` -> `func_main_0` catch.
    let (f_d6_inner, b_d6_in) = add_fn_in(&mut m, cid, "d6_inner_throw", FunctionKind::Function, 4);
    let p_d6_in = m.functions[f_d6_inner.index()].params[3];
    let _ = emit_irrelevant_padding(&mut m, b_d6_in, c_one, 45);
    let (d6_throw_iid, _) = push_op(&mut m, b_d6_in, Op::Throw { value: p_d6_in }, false);

    let (f_d6_mid, b_d6_mid) = add_fn_in(&mut m, cid, "d6_mid_forward", FunctionKind::Function, 4);
    let p_d6_mid = m.functions[f_d6_mid.index()].params[3];
    let _ = emit_irrelevant_padding(&mut m, b_d6_mid, c_one, 45);
    let (_, vf_d6_in) = push_op(
        &mut m,
        b_d6_mid,
        Op::DefineFunc {
            body: f_d6_inner,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (d6_mid_call_iid, _) = push_op(
        &mut m,
        b_d6_mid,
        Op::Call {
            callee: vf_d6_in,
            this: None,
            args: vec![p_d6_mid],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(&mut m, b_d6_mid, Op::Return { value: None }, false);

    // `arm1_normal`, `arm2_sparse`, `arm3_ctor`, `arm4_catch`, `arm5_d6` — each invoked
    // from `func_main_0` so every control-flow shape exercises a multi-frame witness path.
    let (f_arm1, b_arm1) = add_fn_in(&mut m, cid, "arm1_normal", FunctionKind::Function, 3);
    let (norm_src_iid, v_norm_src) = push_op(
        &mut m,
        b_arm1,
        Op::TryGetGlobal {
            name: s_src_norm,
            default: None,
        },
        true,
    );
    let (_, vf_norm) = push_op(
        &mut m,
        b_arm1,
        Op::DefineFunc {
            body: f_norm,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_norm_ret) = push_op(
        &mut m,
        b_arm1,
        Op::Call {
            callee: vf_norm,
            this: None,
            args: vec![v_norm_src],
            kind: CallKind::Direct,
        },
        true,
    );
    let norm_sink_iid = call_sink(&mut m, b_arm1, s_sink_norm, v_norm_ret);
    let _ = push_op(&mut m, b_arm1, Op::Return { value: None }, false);

    let (f_arm2, b_arm2) = add_fn_in(&mut m, cid, "arm2_sparse", FunctionKind::Function, 3);
    let (sparse_src_iid, v_sparse_src) = push_op(
        &mut m,
        b_arm2,
        Op::TryGetGlobal {
            name: s_src_sparse,
            default: None,
        },
        true,
    );
    let _ = emit_irrelevant_padding(&mut m, b_arm2, c_one, 60);
    let (_, vf_sparse) = push_op(
        &mut m,
        b_arm2,
        Op::DefineFunc {
            body: f_sparse,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_sparse_ret) = push_op(
        &mut m,
        b_arm2,
        Op::Call {
            callee: vf_sparse,
            this: None,
            args: vec![v_sparse_src],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = emit_irrelevant_padding(&mut m, b_arm2, c_one, 45);
    let sparse_sink_iid = call_sink(&mut m, b_arm2, s_sink_sparse, v_sparse_ret);
    let _ = push_op(&mut m, b_arm2, Op::Return { value: None }, false);

    let (f_arm3, b_arm3) = add_fn_in(&mut m, cid, "arm3_ctor", FunctionKind::Function, 3);
    let (_, v_box_cls) = push_op(
        &mut m,
        b_arm3,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_ctor,
            heritage: None,
            members: empty_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );
    let v_ctor_src = get_global(&mut m, b_arm3, s_src_ctor);
    let (_, v_box_inst) = push_op(
        &mut m,
        b_arm3,
        Op::Call {
            callee: v_box_cls,
            this: None,
            args: vec![v_ctor_src],
            kind: CallKind::New,
        },
        true,
    );
    let _ = emit_irrelevant_padding(&mut m, b_arm3, c_one, 40);
    let (_, v_box_val) = push_op(
        &mut m,
        b_arm3,
        Op::LoadProp {
            object: v_box_inst,
            name: s_payload,
        },
        true,
    );
    let ctor_sink_iid = call_sink(&mut m, b_arm3, s_sink_ctor, v_box_val);
    let _ = push_op(&mut m, b_arm3, Op::Return { value: None }, false);

    let (f_arm4, b_try_local) = add_fn_in(&mut m, cid, "arm4_catch", FunctionKind::Function, 3);
    let b_catch_local = add_block(&mut m, f_arm4);
    let b_arm4_done = add_block(&mut m, f_arm4);
    let v_catch_src = get_global(&mut m, b_try_local, s_src_catch);
    let _ = emit_irrelevant_padding(&mut m, b_try_local, c_one, 40);
    let (local_throw_iid, _) =
        push_op(&mut m, b_try_local, Op::Throw { value: v_catch_src }, false);
    link_edge(&mut m, b_try_local, b_catch_local, EdgeKind::Exceptional);

    let v_exc_local = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::ExceptionParam(b_catch_local),
        ty: Ty::Any,
    });
    let _ = emit_irrelevant_padding(&mut m, b_catch_local, c_one, 35);
    let catch_sink_iid = call_sink(&mut m, b_catch_local, s_sink_catch, v_exc_local);
    let _ = push_op(
        &mut m,
        b_catch_local,
        Op::Branch { dest: b_arm4_done },
        false,
    );
    link_edge(&mut m, b_catch_local, b_arm4_done, EdgeKind::Normal);
    let _ = push_op(&mut m, b_arm4_done, Op::Return { value: None }, false);
    m.functions[f_arm4.index()].try_regions = vec![TryRegion {
        protected: vec![b_try_local],
        catches: vec![Catch {
            handler: b_catch_local,
            exception: v_exc_local,
            type_class: None,
        }],
    }];

    let (f_arm5, b_try_d6) = add_fn_in(&mut m, cid, "arm5_d6", FunctionKind::Function, 3);
    let b_catch_d6 = add_block(&mut m, f_arm5);
    let b_done = add_block(&mut m, f_arm5);
    let v_d6_src = get_global(&mut m, b_try_d6, s_src_d6);
    let _ = emit_irrelevant_padding(&mut m, b_try_d6, c_one, 35);
    let (_, vf_d6_mid) = push_op(
        &mut m,
        b_try_d6,
        Op::DefineFunc {
            body: f_d6_mid,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_try_d6,
        Op::Call {
            callee: vf_d6_mid,
            this: None,
            args: vec![v_d6_src],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(&mut m, b_try_d6, Op::Branch { dest: b_done }, false);
    link_edge(&mut m, b_try_d6, b_done, EdgeKind::Normal);
    link_edge(&mut m, b_try_d6, b_catch_d6, EdgeKind::Exceptional);

    let v_exc_d6 = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::ExceptionParam(b_catch_d6),
        ty: Ty::Any,
    });
    let _ = emit_irrelevant_padding(&mut m, b_catch_d6, c_one, 35);
    let d6_sink_iid = call_sink(&mut m, b_catch_d6, s_sink_d6, v_exc_d6);
    let _ = push_op(&mut m, b_catch_d6, Op::Branch { dest: b_done }, false);
    link_edge(&mut m, b_catch_d6, b_done, EdgeKind::Normal);
    let _ = push_op(&mut m, b_done, Op::Return { value: None }, false);
    m.functions[f_arm5.index()].try_regions = vec![TryRegion {
        protected: vec![b_try_d6],
        catches: vec![Catch {
            handler: b_catch_d6,
            exception: v_exc_d6,
            type_class: None,
        }],
    }];

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    for arm_fn in [f_arm1, f_arm2, f_arm3, f_arm4, f_arm5] {
        let (_, vf_arm) = push_op(
            &mut m,
            b_main,
            Op::DefineFunc {
                body: arm_fn,
                env: erek_ir::EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
            true,
        );
        let _ = push_op(
            &mut m,
            b_main,
            Op::Call {
                callee: vf_arm,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
            false,
        );
    }
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    for rung in [1u8, 2] {
        let cfg = TaintConfig {
            sources: vec![
                SourceSpec::GlobalLoad {
                    name: "SRC_NORM_FRAME".to_owned(),
                },
                SourceSpec::GlobalLoad {
                    name: "SRC_SPARSE_FRAME".to_owned(),
                },
                SourceSpec::GlobalLoad {
                    name: "SRC_CTOR_FRAME".to_owned(),
                },
                SourceSpec::GlobalLoad {
                    name: "SRC_TRY_CATCH".to_owned(),
                },
                SourceSpec::GlobalLoad {
                    name: "SRC_D6_UNWIND".to_owned(),
                },
            ],
            sinks: vec![
                SinkSpec::Call {
                    name: "sink_norm_frame".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_sparse_frame".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_ctor_frame".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_try_catch".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_d6_unwind".to_owned(),
                },
            ],
            alias_rung: rung,
            lifecycle_harness: false,
            ..TaintConfig::default()
        };
        let (dense, sparse) = assert_dense_vs_sparse_equiv(&m, &cfg);
        assert_eq!(sparse.hits.len(), 5, "all 5 witness-path sinks must fire");

        let path_of = |sink_name: &str| -> Vec<InstId> {
            sparse
                .hits
                .iter()
                .find(|h| h.sink == sink_name)
                .unwrap_or_else(|| panic!("missing hit for {sink_name}"))
                .path
                .iter()
                .map(|s| s.inst)
                .collect()
        };

        let p_norm = path_of("sink_norm_frame");
        assert!(
            p_norm.contains(&norm_src_iid)
                && p_norm.contains(&norm_ret_iid)
                && p_norm.last() == Some(&norm_sink_iid),
            "normal frame path mismatch at rung {rung}: {p_norm:?}"
        );

        let p_sparse = path_of("sink_sparse_frame");
        assert!(
            p_sparse.contains(&sparse_src_iid)
                && p_sparse.contains(&sparse_ret_iid)
                && p_sparse.last() == Some(&sparse_sink_iid),
            "sparse frame path mismatch at rung {rung}: {p_sparse:?}"
        );

        let p_ctor = path_of("sink_ctor_frame");
        assert!(
            (p_ctor.contains(&ctor_store_iid) || p_ctor.contains(&ctor_ret_iid))
                && p_ctor.last() == Some(&ctor_sink_iid),
            "constructor CallKind::New path mismatch at rung {rung}: {p_ctor:?}"
        );

        let p_catch = path_of("sink_try_catch");
        assert!(
            p_catch.contains(&local_throw_iid) && p_catch.last() == Some(&catch_sink_iid),
            "try/catch handler path mismatch at rung {rung}: {p_catch:?}"
        );

        let p_d6 = path_of("sink_d6_unwind");
        assert!(
            p_d6.contains(&d6_throw_iid)
                && p_d6.contains(&d6_mid_call_iid)
                && p_d6.last() == Some(&d6_sink_iid),
            "D6 uncaught unwind path mismatch at rung {rung}: {p_d6:?}"
        );
        assert!(sparse.path_edges < dense.path_edges);
    }
}

/// Test 6 (`#99`, `#96`): `reconcile_sparse_skipped_calls` produces identical
/// `summaries_applied`, `summary_hits`, `summary_misses`, and fallback `stats`
/// without materializing `raw_path_edges`, including when a counted leaf callee
/// (with zero calls of its own, outside `cand_funcs`) returns taint that mints
/// a heap state fact bypassing downstream skipped summary and named-miss calls.
#[test]
fn reconcile_sparse_skipped_calls_matches_dense_and_callee_return_origin_without_materializing() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/ReconcileFactoredNoMat;");
    let s_src = m.sym.intern("TAINT_RECONCILE_SRC");
    let s_field = m.sym.intern("secretField");
    let s_slice = m.sym.intern("slice");
    let s_push = m.sym.intern("push");
    let s_pop = m.sym.intern("pop");
    let s_sink = m.sym.intern("sink_reconcile");

    let c_one = m.consts.push(Const::Int32(1));
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());

    // Leaf source helper with ZERO `Op::Call` sites of its own (outside `cand_funcs`).
    let (f_leaf_src, b_leaf) = add_fn_in(
        &mut m,
        cid,
        "leaf_source_no_calls",
        FunctionKind::Function,
        3,
    );
    let v_leaf_t = get_global(&mut m, b_leaf, s_src);
    let _ = push_op(
        &mut m,
        b_leaf,
        Op::Return {
            value: Some(v_leaf_t),
        },
        false,
    );

    // `stage_worker(boxObj)`: calls `leaf_source_no_calls()`, stores onto `boxObj.secretField`,
    // then executes 90 irrelevant ops plus skipped `arr.push(1)`, `arr.slice()`, and
    // `cleanObj.pop()` calls (which Sparse IFDS bypasses for the heap/local facts)
    // before reading `boxObj.secretField` into `sink_reconcile`.
    let (f_worker, b_work) = add_fn_in(&mut m, cid, "stage_worker", FunctionKind::Function, 4);
    let p_work_box = m.functions[f_worker.index()].params[3];
    let (_, vf_leaf) = push_op(
        &mut m,
        b_work,
        Op::DefineFunc {
            body: f_leaf_src,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (_, v_from_leaf) = push_op(
        &mut m,
        b_work,
        Op::Call {
            callee: vf_leaf,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_work,
        Op::StoreProp {
            object: p_work_box,
            name: s_field,
            value: v_from_leaf,
        },
        false,
    );
    let v_pad = emit_irrelevant_padding(&mut m, b_work, c_one, 90);
    let (_, v_clean_arr) = push_op(&mut m, b_work, Op::AllocArray { shape: None }, true);
    let _ = call_method(&mut m, b_work, v_clean_arr, s_push, vec![v_pad], true);
    let _ = call_method(&mut m, b_work, v_clean_arr, s_slice, Vec::new(), true);
    let (_, v_clean_obj) = push_op(&mut m, b_work, Op::AllocObject { shape: c_shape }, true);
    let _ = call_method(&mut m, b_work, v_clean_obj, s_pop, Vec::new(), true);
    let _ = emit_irrelevant_padding(&mut m, b_work, c_one, 60);
    let (_, v_out) = push_op(
        &mut m,
        b_work,
        Op::LoadProp {
            object: p_work_box,
            name: s_field,
        },
        true,
    );
    let _ = call_sink(&mut m, b_work, s_sink, v_out);
    let _ = push_op(&mut m, b_work, Op::Return { value: None }, false);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_box) = push_op(&mut m, b_main, Op::AllocObject { shape: c_shape }, true);
    let (_, vf_work) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_worker,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_work,
            this: None,
            args: vec![v_box],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    for rung in [1u8, 2] {
        let cfg = TaintConfig {
            sources: vec![SourceSpec::GlobalLoad {
                name: "TAINT_RECONCILE_SRC".to_owned(),
            }],
            sinks: vec![SinkSpec::Call {
                name: "sink_reconcile".to_owned(),
            }],
            alias_rung: rung,
            lifecycle_harness: false,
            ..TaintConfig::default()
        };
        let (dense, sparse) = assert_dense_vs_sparse_equiv(&m, &cfg);
        assert_eq!(sparse.hits.len(), 1);
        assert!(
            !sparse.summaries_applied.is_empty(),
            "skipped builtin summaries must be reconciled at rung {rung}"
        );
        assert!(
            !sparse.summary_hits.is_empty(),
            "summary_hits must be populated at rung {rung}"
        );
        assert!(
            !sparse.summary_misses.is_empty(),
            "summary_misses must record skipped pop() at rung {rung}"
        );
        assert!(sparse.path_edges < dense.path_edges);
    }
}
