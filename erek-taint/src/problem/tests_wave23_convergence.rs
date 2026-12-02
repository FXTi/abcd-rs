//! Wave 23 (`#97`, `#98`, `#99`, `#100`, `N20`) unit tests for:
//! 1. Partially-unknown receiver & `New`-only constructor Rung-2 store heap
//!    classification (`Oracle::classify_rung2_store_heap`), eliminating `AlbumInfo`
//!    `count.count.count.start` combinatorial access-path wrapping while preserving
//!    `sink(album.count)` and `sink(unknownExternalRecv.count)` (`Local(this)`) soundness.
//! 2. `has_dyn_global_store` refinement (`StorePropDyn` constant string keys on
//!    `globalThis`, sealed `Math`/`Date`/`Number` `FieldKey::AnyIndex` classification,
//!    ECMA-262 immutable numeric constants `Number.NaN` / `Math.PI`, and explicit
//!    `StoreGlobal("Number", taintedObj)` soundness + witness replay).
//! 3. `Op::GetResumeMode` untainted integer semantics (`0 | 1 | 2`) with `sparse == dense`.

use std::borrow::Cow;

use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::Rung2AliasOracle;
use erek_analysis::dataflow::heap::FieldKey;
use erek_analysis::dataflow::ifds::{FactId, IfdsProblem};
use erek_analysis::dataflow::pta::{PtaConfig, analyze_with_links_and_roots};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::module::{ClassData, ClassRole, EsModule, FuncRole, ModuleRecord, ModuleRecordKind};
use erek_ir::op::{CmpOp, DefineClassData, EnvBase};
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
use crate::summary::SummaryRegistry;

use super::TaintProblem;

fn mk_esm_module(record_desc: &str) -> (Module, ClassId) {
    let mut m = Module::new();
    let d_rec = m.sym.intern(record_desc);
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    c0.role = ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule::default()),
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
        fd.role = FuncRole::ModuleInit;
        if let Some(mrid) = m.classes[cid.index()].module_record
            && let Some(rec) = m.module_record_mut(mrid)
        {
            rec.entry_func = Some(fid);
        }
    } else if name == "<cctor>" {
        fd.role = FuncRole::ClassStaticInit;
    } else if name == "__erek_ohos_harness__" {
        fd.role = FuncRole::SyntheticHarness;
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

fn link_norm(m: &mut Module, from: BlockId, to: BlockId) {
    m.blocks[to.index()].preds.push(Edge {
        from,
        kind: EdgeKind::Normal,
    });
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
        assert_eq!(dh.seed, sh.seed);
        assert_eq!(dh.path.first(), sh.path.first());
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

/// Wave 23 Test 1 (`#98`, `#99`):
/// - `AlbumInfo` class escapes to an external host hook (`registerAlbumClass(AlbumInfo)`),
///   so inside `copyFrom(this, src)` (`this.count = src.count; this.videoCount = src.count`
///   in a loop) `this` is partially unknown (`has_unknown == true`, `!precise_for_keying()`)
///   with known Rung-2 allocation sites `S = { s_a1, s_a2 }`, while `pts(src.count)`
///   intersects `S`.
/// - Also exercises `CallKind::New`-only constructor `AlbumClone_ctor(this, src)` executing
///   `this.count = src.count` when its `New` call site is already in `vs`.
/// - Verifies `Oracle::classify_rung2_store_heap` suppresses `Heap(S).[count, count, ...]`
///   and `Heap(S).[videoCount, count, ...]` self-wrapping at Rung 2 while preserving both
///   `sink_album_count(a1.count.start)` / `sink_album_obj(a1.count)` and
///   `sink_ext_recv_count(unknownExternalRecv.count.start)` (`Local(this)`) soundness,
///   with `sparse == dense` equivalence.
#[test]
fn partially_unknown_receiver_and_new_ctor_rung2_store_heap_subsumed_preserve_soundness() {
    // Part A: `AlbumInfo` partially-unknown receiver (`has_unknown == true`, `!precise_for_keying()`)
    // with known Rung-2 sites `S = { s_a1, s_a2 }` and `this.count = src.count` in a loop.
    let (mut m, cid) = mk_esm_module("Lentry/src/main/ets/Wave23AlbumInfoSubsumption;");
    let s_src = m.sym.intern("TAINT_ALBUM_START");
    let s_ext_hook = m.sym.intern("registerAlbumClass");
    let s_ext_recv = m.sym.intern("EXT_UNKNOWN_ALBUM");
    let s_init_start = m.sym.intern("initStart");
    let s_copy_from = m.sym.intern("copyFrom");
    let s_count = m.sym.intern("count");
    let s_video_count = m.sym.intern("videoCount");
    let s_start = m.sym.intern("start");
    let s_sink_known_start = m.sym.intern("sink_album_count_start");
    let s_sink_known_obj = m.sym.intern("sink_album_count_obj");
    let s_sink_ext_start = m.sym.intern("sink_ext_recv_count_start");

    let c_zero = m.consts.push(Const::Int32(0));

    // `AlbumInfo` constructor: `function AlbumInfo(this) { return this; }`
    let (f_album_ctor, b_ac) = add_fn_in(&mut m, cid, "AlbumInfo", FunctionKind::Constructor, 3);
    let p_ac_this = m.functions[f_album_ctor.index()].params[2];
    let _ = push_op(
        &mut m,
        b_ac,
        Op::Return {
            value: Some(p_ac_this),
        },
        false,
    );

    // `AlbumInfo.prototype.initStart(this, val)`: `this.start = val` on partially-unknown `this`,
    // minting `Heap(S = {s_a1, s_a2}).[start]` directly!
    let (f_init_start, b_is) = add_fn_in(&mut m, cid, "initStart", FunctionKind::Function, 4);
    m.functions[f_init_start.index()].modifiers = Modifiers::PUBLIC;
    let p_is_this = m.functions[f_init_start.index()].params[2];
    let p_is_val = m.functions[f_init_start.index()].params[3];
    let _ = push_op(
        &mut m,
        b_is,
        Op::StoreProp {
            object: p_is_this,
            name: s_start,
            value: p_is_val,
        },
        false,
    );
    let _ = push_op(&mut m, b_is, Op::Return { value: None }, false);

    // `AlbumInfo.prototype.copyFrom(this, src, flag)` with loop:
    // `while (flag) { this.count = src.count; this.videoCount = src.count; }`
    let (f_copy, b_cp_entry) = add_fn_in(&mut m, cid, "copyFrom", FunctionKind::Function, 5);
    m.functions[f_copy.index()].modifiers = Modifiers::PUBLIC;
    let p_cp_this = m.functions[f_copy.index()].params[2];
    let p_cp_src = m.functions[f_copy.index()].params[3];
    let p_cp_flag = m.functions[f_copy.index()].params[4];
    let b_cp_loop = add_block(&mut m, f_copy);
    let b_cp_exit = add_block(&mut m, f_copy);
    let _ = push_op(&mut m, b_cp_entry, Op::Branch { dest: b_cp_loop }, false);
    link_norm(&mut m, b_cp_entry, b_cp_loop);

    let (_, v_src_cnt) = push_op(
        &mut m,
        b_cp_loop,
        Op::LoadProp {
            object: p_cp_src,
            name: s_count,
        },
        true,
    );
    let (store_cnt_iid, _) = push_op(
        &mut m,
        b_cp_loop,
        Op::StoreProp {
            object: p_cp_this,
            name: s_count,
            value: v_src_cnt,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_cp_loop,
        Op::StoreProp {
            object: p_cp_this,
            name: s_video_count,
            value: v_src_cnt,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_cp_loop,
        Op::CondBranch {
            cond: p_cp_flag,
            true_dest: b_cp_loop,
            false_dest: b_cp_exit,
        },
        false,
    );
    link_norm(&mut m, b_cp_loop, b_cp_loop);
    link_norm(&mut m, b_cp_loop, b_cp_exit);
    let _ = push_op(&mut m, b_cp_exit, Op::Return { value: None }, false);

    let c_is_name = m.consts.push(Const::String(s_init_start));
    let c_is_ref = m.consts.push(Const::method_ref(f_init_start));
    let c_cp_name = m.consts.push(Const::String(s_copy_from));
    let c_cp_ref = m.consts.push(Const::method_ref(f_copy));
    let c_cnt2 = m.consts.push(Const::Int32(2));
    let album_members = m
        .consts
        .push_array(vec![c_is_name, c_is_ref, c_cp_name, c_cp_ref, c_cnt2]);

    // `func_main_0`:
    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_album_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_album_ctor,
            heritage: None,
            members: album_members,
            member_attrs: Vec::new(),
            count: 2,
        })),
        true,
    );

    // Escape `AlbumInfo` class to an external host hook so `copyFrom`'s `this` has
    // `has_unknown == true` (`!precise_for_keying()`) alongside known sites `{s_a1, s_a2}`!
    let v_reg_hook = get_global(&mut m, b_main, s_ext_hook);
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_reg_hook,
            this: None,
            args: vec![v_album_cls],
            kind: CallKind::Direct,
        },
        false,
    );

    let (s_a1, v_a1) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_album_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let (s_a2, v_a2) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_album_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );

    // Wire `a1.count = a2; a2.count = a1;` first so `pts(src.count) == {s_a1, s_a2}`.
    let _ = push_op(
        &mut m,
        b_main,
        Op::StoreProp {
            object: v_a1,
            name: s_count,
            value: v_a2,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::StoreProp {
            object: v_a2,
            name: s_count,
            value: v_a1,
        },
        false,
    );

    // Seed `Heap(S = {s_a1, s_a2}).[start]` via `a1.initStart(TAINT_ALBUM_START)`.
    let v_taint = get_global(&mut m, b_main, s_src);
    let (_, fn_is) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_a1,
            name: s_init_start,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: fn_is,
            this: Some(v_a1),
            args: vec![v_taint],
            kind: CallKind::Dynamic,
        },
        false,
    );

    let (_, v_zero) = push_op(&mut m, b_main, Op::LoadConst(c_zero), true);
    let (_, fn_cp1) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_a1,
            name: s_copy_from,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: fn_cp1,
            this: Some(v_a1),
            args: vec![v_a2, v_zero],
            kind: CallKind::Dynamic,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: fn_cp1,
            this: Some(v_a2),
            args: vec![v_a1, v_zero],
            kind: CallKind::Dynamic,
        },
        false,
    );

    // Also invoke `copyFrom` with a genuine unknown external receiver (`Local(this)` soundness)!
    let v_ext_recv = get_global(&mut m, b_main, s_ext_recv);
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: fn_cp1,
            this: Some(v_ext_recv),
            args: vec![v_a1, v_zero],
            kind: CallKind::Dynamic,
        },
        false,
    );

    // Known-receiver sinks: `sink(a1.count.start)` and `sink(a1.count)`.
    let (_, v_a1_cnt) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_a1,
            name: s_count,
        },
        true,
    );
    let (_, v_a1_cnt_start) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_a1_cnt,
            name: s_start,
        },
        true,
    );
    let _ = call_sink(&mut m, b_main, s_sink_known_start, v_a1_cnt_start);
    let _ = call_sink(&mut m, b_main, s_sink_known_obj, v_a1_cnt);

    // Unknown external receiver sink: `sink(extRecv.count.start)`.
    let (_, v_ext_cnt) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_ext_recv,
            name: s_count,
        },
        true,
    );
    let (_, v_ext_cnt_start) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_ext_cnt,
            name: s_start,
        },
        true,
    );
    let probe_iid = call_sink(&mut m, b_main, s_sink_ext_start, v_ext_cnt_start);
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_ALBUM_START".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_album_count_start".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_album_count_obj".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_ext_recv_count_start".to_owned(),
            },
        ],
        alias_rung: 2,
        ohos_lifecycle: false,
        ..TaintConfig::default()
    };

    // Directly verify `rung2_store_self_subsumed == false` (because `p_cp_this` has
    // `has_unknown == true`) while `rung2_store_site_subsumed == true`!
    let links = ModuleLinkTable::build(&m);
    let base_cg = CallGraph::build_with_links(&m, &links);
    let (_cg, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base_cg, &PtaConfig::default(), None)
            .into_parts();
    let oracle = Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats));
    assert!(
        oracle.site_info_at(p_cp_this, store_cnt_iid).has_unknown,
        "p_cp_this must have has_unknown == true from escaped AlbumInfo + EXT_UNKNOWN_ALBUM"
    );
    assert!(
        !oracle.rung2_store_self_subsumed(
            s_a1,
            p_cp_this,
            FieldKey::Named(s_count),
            v_src_cnt,
            store_cnt_iid,
        ),
        "rung2_store_self_subsumed must be false when receiver has_unknown == true"
    );
    assert!(
        oracle.rung2_store_site_subsumed(
            s_a1,
            s_a2,
            p_cp_this,
            FieldKey::Named(s_count),
            v_src_cnt,
            store_cnt_iid,
        ),
        "rung2_store_site_subsumed must hold across concrete sites s_a1 -> s_a2"
    );

    let (dense, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
    let (sparse, res) = run_taint_with_sparse_for_test(&m, &cfg, true);
    for dh in &dense.hits {
        assert!(
            sparse.hits.iter().any(|sh| {
                sh.sink == dh.sink
                    && sh.call == dh.call
                    && sh.position == dh.position
                    && sh.fact == dh.fact
            }),
            "sparse missed dense hit {dh:?}; sparse={:?}",
            sparse.hits
        );
    }
    let dense_sites: std::collections::BTreeSet<(&str, InstId, &str)> = dense
        .hits
        .iter()
        .map(|h| (h.sink.as_str(), h.call, h.position.as_str()))
        .collect();
    let sparse_sites: std::collections::BTreeSet<(&str, InstId, &str)> = sparse
        .hits
        .iter()
        .map(|h| (h.sink.as_str(), h.call, h.position.as_str()))
        .collect();
    assert_eq!(dense_sites, sparse_sites);

    for expected in [
        "sink_album_count_start",
        "sink_album_count_obj",
        "sink_ext_recv_count_start",
    ] {
        assert!(
            sparse
                .hits
                .iter()
                .any(|h| h.sink == expected && !h.path.is_empty()),
            "expected hit with witness path on {expected}, got {:?}",
            sparse.hits
        );
    }

    // Verify no `Heap` fact ever self-wraps repeated `[count, count, ...]` or `[videoCount, videoCount, ...]`!
    for fid_raw in res
        .reached_node_facts()
        .iter()
        .map(|&(_, f)| f)
        .chain(res.global_origins().iter().map(|&(f, _)| f))
    {
        if let Some(Fact::Taint(tf)) = res.fact_by_id(fid_raw)
            && matches!(tf.base, TaintBase::Heap(_))
        {
            let elems = tf.fields.elements();
            let cnt_n = elems
                .iter()
                .filter(|&&k| k == FieldKey::Named(s_count))
                .count();
            let vid_n = elems
                .iter()
                .filter(|&&k| k == FieldKey::Named(s_video_count))
                .count();
            assert!(
                elems.len() <= 2 && cnt_n <= 1 && vid_n <= 1,
                "Heap fact must not self-wrap count/videoCount chains: {tf:?} (probe={probe_iid:?})"
            );
        }
    }

    // Part B: `CallKind::New`-only constructor `AlbumClone(this, box)` where `ctor_sites <= vs`.
    {
        let (mut mc, cid_c) = mk_esm_module("Lentry/src/main/ets/Wave23NewCtorSubsumption;");
        let s_c_src = mc.sym.intern("TAINT_CLONE_START");
        let s_c_cnt = mc.sym.intern("count");
        let s_c_start = mc.sym.intern("start");
        let s_c_sink = mc.sym.intern("sink_clone_count_start");
        let c_c0 = mc.consts.push(Const::Int32(0));
        let c_shape = mc.consts.push_object(Vec::new(), Vec::new());

        let (f_cctor, b_cc) = add_fn_in(&mut mc, cid_c, "AlbumClone", FunctionKind::Constructor, 4);
        let p_cc_this = mc.functions[f_cctor.index()].params[2];
        let p_cc_box = mc.functions[f_cctor.index()].params[3];
        let (_, v_cc_cnt) = push_op(
            &mut mc,
            b_cc,
            Op::LoadProp {
                object: p_cc_box,
                name: s_c_cnt,
            },
            true,
        );
        let _ = push_op(
            &mut mc,
            b_cc,
            Op::StoreProp {
                object: p_cc_this,
                name: s_c_cnt,
                value: v_cc_cnt,
            },
            false,
        );
        let _ = push_op(
            &mut mc,
            b_cc,
            Op::Return {
                value: Some(p_cc_this),
            },
            false,
        );

        let (f_make, b_mk) = add_fn_in(&mut mc, cid_c, "makeClone", FunctionKind::Function, 5);
        let p_mk_cls = mc.functions[f_make.index()].params[3];
        let p_mk_box = mc.functions[f_make.index()].params[4];
        let (_, v_new_c) = push_op(
            &mut mc,
            b_mk,
            Op::Call {
                callee: p_mk_cls,
                this: None,
                args: vec![p_mk_box],
                kind: CallKind::New,
            },
            true,
        );
        let _ = push_op(
            &mut mc,
            b_mk,
            Op::Return {
                value: Some(v_new_c),
            },
            false,
        );

        let empty_m = mc.consts.push_array(vec![c_c0]);
        let (_, b_cm) = add_fn_in(&mut mc, cid_c, "func_main_0", FunctionKind::Function, 3);
        let (_, v_ccls) = push_op(
            &mut mc,
            b_cm,
            Op::DefineClass(Box::new(DefineClassData {
                ctor: f_cctor,
                heritage: None,
                members: empty_m,
                member_attrs: Vec::new(),
                count: 0,
            })),
            true,
        );
        let (_, fn_mk) = push_op(
            &mut mc,
            b_cm,
            Op::DefineFunc {
                body: f_make,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 2,
            },
            true,
        );
        let (_, v_box) = push_op(&mut mc, b_cm, Op::AllocObject { shape: c_shape }, true);
        let (_, v_c1) = push_op(
            &mut mc,
            b_cm,
            Op::Call {
                callee: fn_mk,
                this: None,
                args: vec![v_ccls, v_box],
                kind: CallKind::Direct,
            },
            true,
        );
        let _ = push_op(
            &mut mc,
            b_cm,
            Op::StoreProp {
                object: v_box,
                name: s_c_cnt,
                value: v_c1,
            },
            false,
        );
        let v_ct = get_global(&mut mc, b_cm, s_c_src);
        let _ = push_op(
            &mut mc,
            b_cm,
            Op::StoreProp {
                object: v_c1,
                name: s_c_start,
                value: v_ct,
            },
            false,
        );
        let (_, v_c2) = push_op(
            &mut mc,
            b_cm,
            Op::Call {
                callee: fn_mk,
                this: None,
                args: vec![v_ccls, v_box],
                kind: CallKind::Direct,
            },
            true,
        );
        let (_, v_c2_cnt) = push_op(
            &mut mc,
            b_cm,
            Op::LoadProp {
                object: v_c2,
                name: s_c_cnt,
            },
            true,
        );
        let (_, v_c2_start) = push_op(
            &mut mc,
            b_cm,
            Op::LoadProp {
                object: v_c2_cnt,
                name: s_c_start,
            },
            true,
        );
        let _ = call_sink(&mut mc, b_cm, s_c_sink, v_c2_start);
        let _ = push_op(&mut mc, b_cm, Op::Return { value: None }, false);

        let cfg_ct = TaintConfig {
            sources: vec![SourceSpec::GlobalLoad {
                name: "TAINT_CLONE_START".to_owned(),
            }],
            sinks: vec![SinkSpec::Call {
                name: "sink_clone_count_start".to_owned(),
            }],
            alias_rung: 2,
            ohos_lifecycle: false,
            ..TaintConfig::default()
        };
        let (dense_ct, _) = run_taint_with_sparse_for_test(&mc, &cfg_ct, false);
        let (sparse_ct, res_ct) = run_taint_with_sparse_for_test(&mc, &cfg_ct, true);
        assert_report_telemetry_equiv(&dense_ct, &sparse_ct);
        assert!(
            sparse_ct
                .hits
                .iter()
                .any(|h| h.sink == "sink_clone_count_start" && !h.path.is_empty()),
            "expected sink_clone_count_start hit: {:?}",
            sparse_ct.hits
        );
        for fid_raw in res_ct
            .reached_node_facts()
            .iter()
            .map(|&(_, f)| f)
            .chain(res_ct.global_origins().iter().map(|&(f, _)| f))
        {
            if let Some(Fact::Taint(tf)) = res_ct.fact_by_id(fid_raw)
                && matches!(tf.base, TaintBase::Heap(_))
            {
                assert!(
                    !tf.fields.elements().contains(&FieldKey::Named(s_c_cnt)),
                    "New-only ctor subsumption must suppress Heap({{s_clone}}).[count, start]: {tf:?}"
                );
            }
        }
    }
}

/// Wave 23 Test 2 (`#97`, `#98`, `#99`):
/// - Constant-string `globalThis["STATIC_PROP"] = v` (`StorePropDyn`) records `STATIC_PROP`
///   in `global_stores` without setting `has_dyn_global_store = true`.
/// - Under `has_dyn_global_store == true` (`globalThis[DYN_KEY] = "ok"`):
///   1) `arr[Math.min(i, n)] = item` and `arr[Number.parseInt(s)]` classify as
///      `FieldKey::AnyIndex` (not `FieldKey::AnyDynamic`), preventing `arr[Math.min(i, n)] = taint`
///      from cross-tainting `arr.namedMeta`;
///   2) `this.count = Number.NaN` and `this.ratio = Math.PI` stay completely untainted even
///      when a host-escaped object carries `Heap({s_esc}).[AnyDynamic, secret]`;
///   3) `String(x)` (`cannot_be_user_heap_site`) and `console.info(...)` (`is_known_non_escaping_void_call`)
///      stay recognized under `has_dyn_global_store == true`;
///   4) Explicit `StoreGlobal("Number", taintedNumberObj)` still propagates `Number.NaN`
///      taint with a complete witness path (`sparse == dense`).
#[test]
fn dyn_global_store_preserves_math_any_index_and_immutable_nan_while_honoring_number_shadowing() {
    // Part A: constant-string `globalThis["STATIC_PROP"] = "ok"` keeps `has_dyn_global_store == false`.
    {
        let (mut m_const, cid_c) = mk_esm_module("Lentry/src/main/ets/Wave23ConstGlobalDyn;");
        let s_static = m_const.sym.intern("STATIC_PROP");
        let c_static = m_const.consts.push(Const::String(s_static));
        let c_ok = m_const.consts.push(Const::Int32(1));
        let (_, b_mc) = add_fn_in(
            &mut m_const,
            cid_c,
            "func_main_0",
            FunctionKind::Function,
            3,
        );
        let (_, v_g) = push_op(&mut m_const, b_mc, Op::LoadGlobalObject, true);
        let (_, v_k) = push_op(&mut m_const, b_mc, Op::LoadConst(c_static), true);
        let (_, v_v) = push_op(&mut m_const, b_mc, Op::LoadConst(c_ok), true);
        let _ = push_op(
            &mut m_const,
            b_mc,
            Op::StorePropDyn {
                object: v_g,
                key: v_k,
                value: v_v,
            },
            false,
        );
        let _ = push_op(&mut m_const, b_mc, Op::Return { value: None }, false);

        let cfg_c = TaintConfig {
            ohos_lifecycle: false,
            ..TaintConfig::default()
        };
        let links_c = ModuleLinkTable::build(&m_const);
        let ps_c = ClassPropStores::build(&m_const);
        let base_cg_c = CallGraph::build_with_links(&m_const, &links_c);
        let (cg_c, tables_c, stats_c) = analyze_with_links_and_roots(
            &m_const,
            &links_c,
            &base_cg_c,
            &PtaConfig::default(),
            None,
        )
        .into_parts();
        let reg_c = SummaryRegistry::with_builtins();
        let prob_c = build_rung2_problem(
            &m_const,
            &links_c,
            ps_c,
            &cg_c,
            Oracle::rung2(Rung2AliasOracle::new(&m_const, tables_c, stats_c)),
            &reg_c,
            &cfg_c,
        );
        assert!(
            !prob_c.has_dyn_global_store,
            "constant-string StorePropDyn on globalThis must not set has_dyn_global_store"
        );
        assert!(
            prob_c.global_stores.contains_key(&s_static),
            "constant-string StorePropDyn on globalThis must record STATIC_PROP in global_stores"
        );
    }

    // Part B: `globalThis[DYN_KEY] = "ok"` (`has_dyn_global_store == true`) with `Math.min`,
    // `Number.NaN`, `Math.PI`, `String(...)`, and `console.info(...)`.
    let (mut m, cid) = mk_esm_module("Lentry/src/main/ets/Wave23DynGlobalPrecision;");
    let s_dyn_key = m.sym.intern("DYN_KEY");
    let s_taint_elem = m.sym.intern("TAINT_ELEM");
    let s_taint_esc = m.sym.intern("TAINT_ESC_SECRET");
    let s_escape_host = m.sym.intern("escapeToHost");
    let s_math = m.sym.intern("Math");
    let s_min = m.sym.intern("min");
    let s_pi = m.sym.intern("PI");
    let s_number = m.sym.intern("Number");
    let s_nan = m.sym.intern("NaN");
    let s_parse_int = m.sym.intern("parseInt");
    let s_string = m.sym.intern("String");
    let s_console = m.sym.intern("console");
    let s_info = m.sym.intern("info");
    let s_named_meta = m.sym.intern("namedMeta");
    let s_secret = m.sym.intern("secret");
    let s_count = m.sym.intern("count");
    let s_ratio = m.sym.intern("ratio");
    let s_ok = m.sym.intern("ok");
    let s_sink_elem = m.sym.intern("sink_arr_elem");
    let s_sink_meta = m.sym.intern("sink_arr_named_meta");
    let s_sink_nan = m.sym.intern("sink_nan");
    let s_sink_nan_sec = m.sym.intern("sink_nan_secret");
    let s_sink_pi = m.sym.intern("sink_pi");

    let c_ok = m.consts.push(Const::String(s_ok));
    let c_zero = m.consts.push(Const::Int32(0));
    let c_five = m.consts.push(Const::Int32(5));
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());

    let (f_main, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    // `globalThis[DYN_KEY] = "ok"` -> `has_dyn_global_store == true`.
    let (_, v_gobj) = push_op(&mut m, b_main, Op::LoadGlobalObject, true);
    let v_dk = get_global(&mut m, b_main, s_dyn_key);
    let (_, v_ok) = push_op(&mut m, b_main, Op::LoadConst(c_ok), true);
    let _ = push_op(
        &mut m,
        b_main,
        Op::StorePropDyn {
            object: v_gobj,
            key: v_dk,
            value: v_ok,
        },
        false,
    );

    // Host-escaped object carrying `[AnyDynamic, secret]`:
    let (_, v_esc_outer) = push_op(&mut m, b_main, Op::AllocObject { shape: c_shape }, true);
    let (_, v_esc_inner) = push_op(&mut m, b_main, Op::AllocObject { shape: c_shape }, true);
    let v_t_esc = get_global(&mut m, b_main, s_taint_esc);
    let _ = push_op(
        &mut m,
        b_main,
        Op::StoreProp {
            object: v_esc_inner,
            name: s_secret,
            value: v_t_esc,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::StorePropDyn {
            object: v_esc_outer,
            key: v_dk,
            value: v_esc_inner,
        },
        false,
    );
    let v_esc_fn = get_global(&mut m, b_main, s_escape_host);
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_esc_fn,
            this: None,
            args: vec![v_esc_outer],
            kind: CallKind::Direct,
        },
        false,
    );

    // `idx = Math.min(0, 5); idx2 = Number.parseInt("ok"); arr[idx] = TAINT_ELEM;`
    let v_math = get_global(&mut m, b_main, s_math);
    let (_, fn_min) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_math,
            name: s_min,
        },
        true,
    );
    let (_, v_i0) = push_op(&mut m, b_main, Op::LoadConst(c_zero), true);
    let (_, v_i5) = push_op(&mut m, b_main, Op::LoadConst(c_five), true);
    let (_, v_math_min) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: fn_min,
            this: Some(v_math),
            args: vec![v_i0, v_i5],
            kind: CallKind::Dynamic,
        },
        true,
    );

    let v_num = get_global(&mut m, b_main, s_number);
    let (_, fn_pint) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_num,
            name: s_parse_int,
        },
        true,
    );
    let (_, v_num_pint) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: fn_pint,
            this: Some(v_num),
            args: vec![v_ok],
            kind: CallKind::Dynamic,
        },
        true,
    );

    let (_, v_arr) = push_op(&mut m, b_main, Op::AllocArray { shape: None }, true);
    let v_t_elem = get_global(&mut m, b_main, s_taint_elem);
    let _ = push_op(
        &mut m,
        b_main,
        Op::StorePropDyn {
            object: v_arr,
            key: v_math_min,
            value: v_t_elem,
        },
        false,
    );
    let (_, v_elem0) = push_op(
        &mut m,
        b_main,
        Op::LoadPropIdx {
            object: v_arr,
            index: v_i0,
        },
        true,
    );
    let (_, v_meta) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_arr,
            name: s_named_meta,
        },
        true,
    );
    let _ = call_sink(&mut m, b_main, s_sink_elem, v_elem0);
    let _ = call_sink(&mut m, b_main, s_sink_meta, v_meta);

    // `album = {}; album.count = Number.NaN; album.ratio = globalThis.Math.PI;`
    let (_, v_album) = push_op(&mut m, b_main, Op::AllocObject { shape: c_shape }, true);
    let (nan_load_iid, v_nan) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_num,
            name: s_nan,
        },
        true,
    );
    let (_, v_gmath) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_gobj,
            name: s_math,
        },
        true,
    );
    let (pi_load_iid, v_pi) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_gmath,
            name: s_pi,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::StoreProp {
            object: v_album,
            name: s_count,
            value: v_nan,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::StoreProp {
            object: v_album,
            name: s_ratio,
            value: v_pi,
        },
        false,
    );

    // Exercise `String(v_ok)` + `console.info(v_album)` under `has_dyn_global_store == true`.
    let v_str_fn = get_global(&mut m, b_main, s_string);
    let (_, v_coerced_str) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_str_fn,
            this: None,
            args: vec![v_ok],
            kind: CallKind::Direct,
        },
        true,
    );
    let v_con = get_global(&mut m, b_main, s_console);
    let (_, fn_cinfo) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_con,
            name: s_info,
        },
        true,
    );
    let (console_call_iid, _) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: fn_cinfo,
            this: Some(v_con),
            args: vec![v_ok],
            kind: CallKind::Dynamic,
        },
        false,
    );

    let (_, v_cnt_out) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_album,
            name: s_count,
        },
        true,
    );
    let (_, v_nan_sec) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_nan,
            name: s_secret,
        },
        true,
    );
    let (_, v_rat_out) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_album,
            name: s_ratio,
        },
        true,
    );
    let _ = call_sink(&mut m, b_main, s_sink_nan, v_cnt_out);
    let _ = call_sink(&mut m, b_main, s_sink_nan_sec, v_nan_sec);
    let _ = call_sink(&mut m, b_main, s_sink_pi, v_rat_out);
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let cfg = TaintConfig {
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "TAINT_ELEM".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_ESC_SECRET".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_arr_elem".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_arr_named_meta".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_nan".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_nan_secret".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_pi".to_owned(),
            },
        ],
        alias_rung: 2,
        ohos_lifecycle: false,
        ..TaintConfig::default()
    };

    let links = ModuleLinkTable::build(&m);
    let ps = ClassPropStores::build(&m);
    let base_cg = CallGraph::build_with_links(&m, &links);
    let (cg, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base_cg, &PtaConfig::default(), None)
            .into_parts();
    let reg = SummaryRegistry::with_builtins();
    let prob = build_rung2_problem(
        &m,
        &links,
        ps,
        &cg,
        Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats)),
        &reg,
        &cfg,
    );
    assert!(prob.has_dyn_global_store);
    assert_eq!(
        prob.classify_dyn_prop_key_precise(v_math_min),
        FieldKey::AnyIndex
    );
    assert_eq!(
        prob.classify_dyn_prop_key_precise(v_num_pint),
        FieldKey::AnyIndex
    );
    assert!(prob.is_immutable_builtin_numeric_load(nan_load_iid));
    assert!(prob.is_immutable_builtin_numeric_load(pi_load_iid));
    assert!(prob.cannot_be_user_heap_site(v_nan));
    assert!(prob.cannot_be_user_heap_site(v_pi));
    assert!(prob.cannot_be_user_heap_site(v_coerced_str));
    assert!(prob.is_known_non_escaping_void_call(
        f_main,
        console_call_iid,
        &m.insts[console_call_iid.index()]
    ));

    let (dense, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
    let (sparse, _) = run_taint_with_sparse_for_test(&m, &cfg, true);
    assert_report_telemetry_equiv(&dense, &sparse);

    assert!(
        sparse
            .hits
            .iter()
            .any(|h| h.sink == "sink_arr_elem" && !h.path.is_empty()),
        "expected arr[Math.min(0, 5)] hit on sink_arr_elem: {:?}",
        sparse.hits
    );
    for clean_sink in [
        "sink_arr_named_meta",
        "sink_nan",
        "sink_nan_secret",
        "sink_pi",
    ] {
        assert!(
            !sparse.hits.iter().any(|h| h.sink == clean_sink),
            "unexpected false positive on {clean_sink} under has_dyn_global_store: {:?}",
            sparse.hits
        );
    }

    // Part C (Soundness control): explicit `StoreGlobal("Number", taintedNumberObj)` MUST
    // still propagate `Number.NaN` taint and reconstruct a non-empty witness path!
    {
        let (mut m_sh, cid_sh) = mk_esm_module("Lentry/src/main/ets/Wave23ShadowedNumber;");
        let s_dk = m_sh.sym.intern("DYN_KEY");
        let s_num_sh = m_sh.sym.intern("Number");
        let s_nan_sh = m_sh.sym.intern("NaN");
        let s_taint_nan = m_sh.sym.intern("TAINT_CUSTOM_NAN");
        let s_sink_sh = m_sh.sym.intern("sink_shadowed_nan");
        let c_sh_shape = m_sh.consts.push_object(Vec::new(), Vec::new());
        let c_sh_ok = m_sh.consts.push(Const::Int32(1));

        let (_, b_sh) = add_fn_in(&mut m_sh, cid_sh, "func_main_0", FunctionKind::Function, 3);
        let (_, v_g_sh) = push_op(&mut m_sh, b_sh, Op::LoadGlobalObject, true);
        let v_dk_sh = get_global(&mut m_sh, b_sh, s_dk);
        let (_, v_ok_sh) = push_op(&mut m_sh, b_sh, Op::LoadConst(c_sh_ok), true);
        let _ = push_op(
            &mut m_sh,
            b_sh,
            Op::StorePropDyn {
                object: v_g_sh,
                key: v_dk_sh,
                value: v_ok_sh,
            },
            false,
        );

        let (_, v_fake_num) = push_op(&mut m_sh, b_sh, Op::AllocObject { shape: c_sh_shape }, true);
        let v_t_nan = get_global(&mut m_sh, b_sh, s_taint_nan);
        let _ = push_op(
            &mut m_sh,
            b_sh,
            Op::StoreProp {
                object: v_fake_num,
                name: s_nan_sh,
                value: v_t_nan,
            },
            false,
        );
        let _ = push_op(
            &mut m_sh,
            b_sh,
            Op::StoreGlobal {
                name: s_num_sh,
                value: v_fake_num,
            },
            false,
        );

        let v_got_num = get_global(&mut m_sh, b_sh, s_num_sh);
        let (_, v_got_nan) = push_op(
            &mut m_sh,
            b_sh,
            Op::LoadProp {
                object: v_got_num,
                name: s_nan_sh,
            },
            true,
        );
        let _ = call_sink(&mut m_sh, b_sh, s_sink_sh, v_got_nan);
        let _ = push_op(&mut m_sh, b_sh, Op::Return { value: None }, false);

        let cfg_sh = TaintConfig {
            sources: vec![SourceSpec::GlobalLoad {
                name: "TAINT_CUSTOM_NAN".to_owned(),
            }],
            sinks: vec![SinkSpec::Call {
                name: "sink_shadowed_nan".to_owned(),
            }],
            alias_rung: 2,
            ohos_lifecycle: false,
            ..TaintConfig::default()
        };
        let (dense_sh, _) = run_taint_with_sparse_for_test(&m_sh, &cfg_sh, false);
        let (sparse_sh, _) = run_taint_with_sparse_for_test(&m_sh, &cfg_sh, true);
        assert_report_telemetry_equiv(&dense_sh, &sparse_sh);
        assert!(
            sparse_sh
                .hits
                .iter()
                .any(|h| h.sink == "sink_shadowed_nan" && h.path.len() >= 2),
            "StoreGlobal(\"Number\", fakeNum) must taint Number.NaN with full witness path: {:?}",
            sparse_sh.hits
        );
    }
}

/// Wave 23 Test 3 (`#100`, `#99`):
/// - `Op::GetResumeMode { genobj }` returns integer `0 | 1 | 2`, so it stays untainted
///   even when `genobj` itself is directly tainted, classifies as `FieldKey::AnyIndex`,
///   satisfies `cannot_be_user_heap_site`, is not sparse-relevant for heap/unrelated local
///   facts, and preserves `sparse == dense` equivalence (including when `GetResumeMode`
///   is the final use of `genobj`).
#[test]
fn get_resume_mode_stays_untainted_with_tainted_genobj_and_matches_dense() {
    let (mut m, cid) = mk_esm_module("Lentry/src/main/ets/Wave23GetResumeMode;");
    let s_taint_gen = m.sym.intern("TAINT_GENOBJ");
    let s_sink_mode = m.sym.intern("sink_resume_mode");
    let s_sink_cmp = m.sym.intern("sink_resume_cmp");
    let s_sink_gen = m.sym.intern("sink_genobj_direct");

    let c_one = m.consts.push(Const::Int32(1));

    let (f_main, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let v_gen = get_global(&mut m, b_main, s_taint_gen);
    let (_, v_one) = push_op(&mut m, b_main, Op::LoadConst(c_one), true);
    let (mode_iid, v_mode) = push_op(&mut m, b_main, Op::GetResumeMode { genobj: v_gen }, true);
    let (_, v_cmp) = push_op(
        &mut m,
        b_main,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: v_mode,
            rhs: v_one,
        },
        true,
    );
    let _ = call_sink(&mut m, b_main, s_sink_mode, v_mode);
    let _ = call_sink(&mut m, b_main, s_sink_cmp, v_cmp);
    let _ = call_sink(&mut m, b_main, s_sink_gen, v_gen);
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_GENOBJ".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_resume_mode".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_resume_cmp".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_genobj_direct".to_owned(),
            },
        ],
        alias_rung: 2,
        ohos_lifecycle: false,
        ..TaintConfig::default()
    };

    let links = ModuleLinkTable::build(&m);
    let ps = ClassPropStores::build(&m);
    let base_cg = CallGraph::build_with_links(&m, &links);
    let (cg, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base_cg, &PtaConfig::default(), None)
            .into_parts();
    let reg = SummaryRegistry::with_builtins();
    let prob = build_rung2_problem(
        &m,
        &links,
        ps,
        &cg,
        Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats)),
        &reg,
        &cfg,
    );
    assert!(prob.cannot_be_user_heap_site(v_mode));
    assert_eq!(
        prob.classify_dyn_prop_key_precise(v_mode),
        FieldKey::AnyIndex
    );
    assert!(
        !prob.is_sparse_relevant(
            &m,
            f_main,
            mode_iid,
            FactId(1),
            &Fact::of(TaintFact::local(v_one)),
        ),
        "GetResumeMode must not be sparse-relevant for unrelated local facts"
    );

    let (dense, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
    let (sparse, _) = run_taint_with_sparse_for_test(&m, &cfg, true);
    assert_report_telemetry_equiv(&dense, &sparse);

    assert!(
        !sparse.hits.iter().any(|h| h.sink == "sink_resume_mode"),
        "GetResumeMode must stay untainted when genobj is tainted: {:?}",
        sparse.hits
    );
    assert!(
        !sparse.hits.iter().any(|h| h.sink == "sink_resume_cmp"),
        "Compare on GetResumeMode must stay untainted: {:?}",
        sparse.hits
    );
    assert!(
        sparse
            .hits
            .iter()
            .any(|h| h.sink == "sink_genobj_direct" && !h.path.is_empty()),
        "expected control hit on sink_genobj_direct: {:?}",
        sparse.hits
    );
}
