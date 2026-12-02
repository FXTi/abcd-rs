//! Wave 24–26 (`#98`, `#99`, `N20`) unit tests for single-graph `G_store_all`
//! iterative Tarjan SCC + per-`(c_all, prop_sym)` Rung-2 store-heap widening:
//! 1. `GlobalStore` mega-canary (`70 > 64` `setOrCreate`) + `1 ⊂ 2 ⊂ 4 ⊂ 7`
//!    cyclic `AlbumInfo.count` ladder + one-way upward DAG container isolation
//!    (`PhotoBrowserView.album = album`, `Page.view = view`, `views[0] = view`);
//! 2. Cross-property (`.albums`) + dynamic map (`map[dynKey]`) + indexed array
//!    (`arr[0]`) + `new AlbumInfo(album)` constructor `is_local_value` return cycle
//!    widening `.count` across `PhotoAlbum(4) ∪ AlbumInfo(3) = 7` sites on hop 1;
//! 3. OO back-pointer isolation (`View <-> Ctrl <-> DataSource <-> Album` sharing
//!    `c_all`, while `(c_all, "count")` contains `0` `View`/`Ctrl`/`DataSource` sites);
//! 4. Multi-property cycle (`a0/a1.f = b; b0/b1.g = a`): `.f` widens to `S_a` (`len == 2`)
//!    and `.g` widens to `S_b` (`len == 2`) without mixing `S_a` and `S_b`, while
//!    repeated `b.g = a; a.f = b` chains collapse at `len <= 4` under `max_field_chain = 8`.

use std::borrow::Cow;

use erek_analysis::callgraph::{CallGraph, ClosedDispatchOracle};
use erek_analysis::dataflow::Rung2AliasOracle;
use erek_analysis::dataflow::heap::{AllocSiteSet, FieldChain, FieldKey};
use erek_analysis::dataflow::ifds::IfdsResult;
use erek_analysis::dataflow::pta::{PtaConfig, analyze_with_links_and_roots};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::module::{ClassData, ClassRole, EsModule, FuncRole, ModuleRecord, ModuleRecordKind};
use erek_ir::op::{DefineClassData, EnvBase, OwnStoreKind};
use erek_ir::ty::Ty;
use erek_ir::{
    Block, BlockId, CallKind, ClassId, Const, ConstId, Edge, EdgeKind, FuncId, FunctionData,
    FunctionKind, Inst, InstId, Modifiers, Module, Op, Sym, Value, ValueDef, ValueId,
};

use crate::driver::{
    SinkSpec, SourceSpec, TaintConfig, TaintReport, run_taint_with_sparse_for_test,
};
use crate::fact::{Fact, HeapKey, TaintBase, TaintFact};
use crate::names::ClassPropStores;
use crate::oracle::Oracle;
use crate::summary::SummaryRegistry;

use super::TaintProblem;

fn syms<const N: usize>(m: &mut Module, names: [&str; N]) -> [Sym; N] {
    names.map(|s| m.sym.intern(s))
}

fn user_params<const N: usize>(m: &Module, f: FuncId) -> [ValueId; N] {
    std::array::from_fn(|i| m.functions[f.index()].params[3 + i])
}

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
    } else if name == "__erek_lifecycle_harness__" {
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
    let edge = Edge {
        from,
        kind: EdgeKind::Normal,
    };
    m.blocks[to.index()].preds.push(edge);
}

fn push_op(m: &mut Module, bid: BlockId, op: Op, with_res: bool) -> (InstId, ValueId) {
    let iid = InstId::new(m.insts.len() as u32);
    let rv = (with_res || op.has_result()).then(|| {
        let v = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Inst(iid),
            ty: Ty::Any,
        });
        v
    });
    m.insts.push(Inst {
        op,
        result: rv,
        block: bid,
        loc: None,
    });
    m.blocks[bid.index()].insts.push(iid);
    (iid, rv.unwrap_or(ValueId::new(0)))
}

fn br_to(m: &mut Module, from: BlockId, dest: BlockId) {
    let _ = push_op(m, from, Op::Branch { dest }, false);
    link_norm(m, from, dest);
}

fn cond_br(m: &mut Module, from: BlockId, cond: ValueId, t_dst: BlockId, f_dst: BlockId) {
    let op = Op::CondBranch {
        cond,
        true_dest: t_dst,
        false_dest: f_dst,
    };
    let _ = push_op(m, from, op, false);
    link_norm(m, from, t_dst);
    link_norm(m, from, f_dst);
}

fn ret(m: &mut Module, bid: BlockId, value: Option<ValueId>) {
    let _ = push_op(m, bid, Op::Return { value }, false);
}

fn phi2(
    m: &mut Module,
    bid: BlockId,
    b1: BlockId,
    v1: ValueId,
    b2: BlockId,
    v2: ValueId,
) -> ValueId {
    let e1 = Edge {
        from: b1,
        kind: EdgeKind::Normal,
    };
    let e2 = Edge {
        from: b2,
        kind: EdgeKind::Normal,
    };
    push_op(
        m,
        bid,
        Op::Phi {
            entries: vec![(e1, v1), (e2, v2)],
        },
        true,
    )
    .1
}

fn alloc_obj(m: &mut Module, bid: BlockId, shape: ConstId) -> (InstId, ValueId) {
    push_op(m, bid, Op::AllocObject { shape }, true)
}

fn alloc_arr(m: &mut Module, bid: BlockId) -> (InstId, ValueId) {
    push_op(m, bid, Op::AllocArray { shape: None }, true)
}

fn def_cls(m: &mut Module, bid: BlockId, ctor: FuncId, members: ConstId, count: u16) -> ValueId {
    let data = DefineClassData {
        ctor,
        heritage: None,
        members,
        member_attrs: Vec::new(),
        count,
    };
    push_op(m, bid, Op::DefineClass(Box::new(data)), true).1
}

fn def_fn(m: &mut Module, bid: BlockId, body: FuncId, length: u16) -> ValueId {
    let op = Op::DefineFunc {
        body,
        env: EnvBase::Current,
        length,
        captures: Vec::new(),
    };
    push_op(m, bid, op, true).1
}

fn get_global(m: &mut Module, bid: BlockId, name: Sym) -> ValueId {
    let op = Op::TryGetGlobal {
        name,
        default: None,
    };
    push_op(m, bid, op, true).1
}

fn get_global_or(m: &mut Module, bid: BlockId, name: Sym, default: ValueId) -> ValueId {
    let op = Op::TryGetGlobal {
        name,
        default: Some(default),
    };
    push_op(m, bid, op, true).1
}

fn load_prop(m: &mut Module, bid: BlockId, object: ValueId, name: Sym) -> ValueId {
    push_op(m, bid, Op::LoadProp { object, name }, true).1
}

fn store_prop(m: &mut Module, bid: BlockId, object: ValueId, name: Sym, value: ValueId) -> InstId {
    let op = Op::StoreProp {
        object,
        name,
        value,
    };
    push_op(m, bid, op, false).0
}

fn call_dyn(
    m: &mut Module,
    bid: BlockId,
    callee: ValueId,
    this: Option<ValueId>,
    args: Vec<ValueId>,
    with_res: bool,
) -> (InstId, ValueId) {
    let op = Op::Call {
        callee,
        this,
        args,
        kind: CallKind::Dynamic,
    };
    push_op(m, bid, op, with_res)
}

fn call_new(
    m: &mut Module,
    bid: BlockId,
    callee: ValueId,
    args: Vec<ValueId>,
) -> (InstId, ValueId) {
    let op = Op::Call {
        callee,
        this: None,
        args,
        kind: CallKind::New,
    };
    push_op(m, bid, op, true)
}

fn new_n(
    m: &mut Module,
    bid: BlockId,
    cls: ValueId,
    arg: ValueId,
    n: usize,
) -> (Vec<InstId>, Vec<ValueId>) {
    let (mut sites, mut vals) = (Vec::with_capacity(n), Vec::with_capacity(n));
    for _ in 0..n {
        let (s, v) = call_new(m, bid, cls, vec![arg]);
        sites.push(s);
        vals.push(v);
    }
    (sites, vals)
}

fn call_sink(m: &mut Module, bid: BlockId, sink_sym: Sym, arg: ValueId) -> InstId {
    let callee = get_global(m, bid, sink_sym);
    let op = Op::Call {
        callee,
        this: None,
        args: vec![arg],
        kind: CallKind::Direct,
    };
    push_op(m, bid, op, false).0
}

fn call_m0(m: &mut Module, bid: BlockId, recv: ValueId, method: Sym, args: Vec<ValueId>) {
    let fn_v = load_prop(m, bid, recv, method);
    let _ = call_dyn(m, bid, fn_v, Some(recv), args, false);
}

fn call_m1(
    m: &mut Module,
    bid: BlockId,
    recv: ValueId,
    method: Sym,
    args: Vec<ValueId>,
) -> ValueId {
    let fn_v = load_prop(m, bid, recv, method);
    call_dyn(m, bid, fn_v, Some(recv), args, true).1
}

fn seed_box_leaf(
    m: &mut Module,
    bid: BlockId,
    shape: ConstId,
    taint_sym: Sym,
    leaf_sym: Sym,
    dst: ValueId,
    prop_sym: Sym,
) {
    let v_taint = get_global(m, bid, taint_sym);
    let (_, v_box) = alloc_obj(m, bid, shape);
    let _ = store_prop(m, bid, v_box, leaf_sym, v_taint);
    let _ = store_prop(m, bid, dst, prop_sym, v_box);
}

fn mk_trivial_ctor(m: &mut Module, cid: ClassId, name: &str) -> FuncId {
    let (f, b) = add_fn_in(m, cid, name, FunctionKind::Constructor, 3);
    let p_this = m.functions[f.index()].params[2];
    ret(m, b, Some(p_this));
    f
}

fn mk_copy_prop_method(
    m: &mut Module,
    cid: ClassId,
    name: &str,
    prop: Sym,
) -> (FuncId, ValueId, ValueId, InstId) {
    let (f, b) = add_fn_in(m, cid, name, FunctionKind::Function, 4);
    let p_dst = m.functions[f.index()].params[2];
    let p_src = m.functions[f.index()].params[3];
    let v_val = load_prop(m, b, p_src, prop);
    let st_iid = store_prop(m, b, p_dst, prop, v_val);
    ret(m, b, None);
    (f, p_dst, v_val, st_iid)
}

fn mk_methods_buf(m: &mut Module, methods: &[(Sym, FuncId)]) -> ConstId {
    let mut elems = Vec::with_capacity(methods.len() * 2 + 1);
    for &(s, f) in methods {
        elems.push(m.consts.push(Const::String(s)));
        elems.push(m.consts.push(Const::method_ref(f)));
    }
    elems.push(m.consts.push(Const::Int32(methods.len() as u32)));
    m.consts.push_array(elems)
}

fn mk_cfg(sources: &[&str], sinks: &[&str], max_field_chain: usize) -> TaintConfig {
    TaintConfig {
        sources: sources
            .iter()
            .map(|&s| SourceSpec::GlobalLoad { name: s.to_owned() })
            .collect(),
        sinks: sinks
            .iter()
            .map(|&s| SinkSpec::Call { name: s.to_owned() })
            .collect(),
        alias_rung: 2,
        max_field_chain,
        lifecycle_harness: false,
        ..TaintConfig::default()
    }
}

fn build_rung2_oracle<'m>(
    m: &'m Module,
    links: &ModuleLinkTable,
    cfg: &TaintConfig,
) -> (
    CallGraph,
    Oracle<'m>,
    Option<std::sync::Arc<erek_analysis::callgraph::ReactiveModelIndex>>,
) {
    let rm = cfg
        .platform_model
        .as_ref()
        .map(|pm| std::sync::Arc::new(pm.build_reactive_model(m, links)));
    let base_cg = match &rm {
        Some(r) => CallGraph::build_with_reactive(m, links, r),
        None => CallGraph::build_with_links(m, links),
    };
    let pta_cfg = PtaConfig {
        reactive_model: rm.clone(),
        ..PtaConfig::default()
    };
    let (cg, tables, stats) =
        analyze_with_links_and_roots(m, links, &base_cg, &pta_cfg, None).into_parts();
    assert!(!stats.capped && !stats.root_sliced);
    (
        cg,
        Oracle::rung2(Rung2AliasOracle::new(m, tables, stats)),
        rm,
    )
}

fn call_fn(m: &mut Module, bid: BlockId, body: FuncId, length: u16, args: Vec<ValueId>) {
    let fn_v = def_fn(m, bid, body, length);
    let _ = call_dyn(m, bid, fn_v, None, args, false);
}

fn with_prob(m: &Module, cfg: &TaintConfig, f: impl FnOnce(&Oracle<'_>, &TaintProblem<'_>)) {
    let links = ModuleLinkTable::build(m);
    let ps = ClassPropStores::build(m);
    let (cg, oracle, rm) = build_rung2_oracle(m, &links, cfg);
    let reg = SummaryRegistry::with_builtins();
    let prob = TaintProblem::new_with_indexed_and_reactive(
        m,
        Cow::Borrowed(&links),
        ps,
        &cg,
        oracle,
        &reg,
        cfg,
        None,
        rm,
    );
    let o_ref = prob.oracle.borrow();
    f(&o_ref, &prob);
}

fn assert_hits(rep: &TaintReport, sinks: &[&str]) {
    for &expected in sinks {
        assert!(
            rep.hits
                .iter()
                .any(|h| h.sink == expected && !h.path.is_empty()),
            "expected hit with non-empty witness path on {expected}, got {:?}",
            rep.hits
        );
    }
}

fn assert_report_telemetry_equiv(dense: &TaintReport, sparse: &TaintReport) {
    assert_eq!(dense.hits.len(), sparse.hits.len());
    for (dh, sh) in dense.hits.iter().zip(sparse.hits.iter()) {
        assert_eq!(dh.sink, sh.sink);
        assert_eq!(dh.call, sh.call);
        assert_eq!(dh.position, sh.position);
        assert_eq!(dh.fact, sh.fact);
        assert_eq!(dh.seed, sh.seed);
        assert_eq!(
            dh.path.first().map(|s| s.op.as_str()),
            sh.path.first().map(|s| s.op.as_str()),
        );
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
    assert_eq!(dense.gap_sites_resolved, sparse.gap_sites_resolved);
    assert_eq!(dense.gap_sites_unresolved, sparse.gap_sites_unresolved);
}

fn run_and_check(m: &Module, cfg: &TaintConfig, sinks: &[&str]) -> (TaintReport, IfdsResult<Fact>) {
    let (dense, _) = run_taint_with_sparse_for_test(m, cfg, false);
    let (sparse, res) = run_taint_with_sparse_for_test(m, cfg, true);
    assert_report_telemetry_equiv(&dense, &sparse);
    assert_hits(&sparse, sinks);
    (sparse, res)
}

fn assert_count_cap_and_disjoint(res: &IfdsResult<Fact>, s_count: Sym, forbidden: &[InstId]) {
    let fk_cnt = FieldKey::Named(s_count);
    for &(_, fid_raw) in res.reached_node_facts() {
        if let Some(Fact::Taint(tf)) = res.fact_by_id(fid_raw)
            && let TaintBase::Heap(sites) = &tf.base
        {
            let depth = tf
                .fields
                .elements()
                .iter()
                .filter(|&&k| k == fk_cnt)
                .count();
            assert!(depth <= 2, "expected count_depth <= 2, got {tf:?}");
            if tf.fields.elements().first() == Some(&fk_cnt) {
                for &bad in forbidden {
                    assert!(!sites.contains(bad), "unexpected {bad:?} in {tf:?}");
                }
            }
        }
    }
}

#[test]
fn wave24_mega_storage_canary_scc_ladder_widen_and_one_way_dag_view_isolation() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/Wave24AlbumInfoSccWiden;");
    let [s_app_storage, s_set_or_create, s_get] =
        syms(&mut m, ["GlobalStore", "setOrCreate", "get"]);
    let [s_dyn_storage_key, s_taint_start] = syms(&mut m, ["DYN_STORAGE_KEY", "TAINT_ALBUM_START"]);
    let [s_taint_leaf, s_ext_recv] = syms(&mut m, ["TAINT_COUNT_LEAF", "EXT_UNKNOWN_ALBUM"]);
    let [s_loop_cond, s_json, s_stringify] = syms(&mut m, ["LOOP_COND", "JSON", "stringify"]);
    let [s_init_seed, s_set_count] = syms(&mut m, ["initSeed", "setCount"]);
    let [s_update_size, s_trans_param] = syms(&mut m, ["updateSize", "transSearchParam"]);
    let [s_count, s_start, s_leaf] = syms(&mut m, ["count", "start", "leaf"]);
    let [s_album, s_sec_album] = syms(&mut m, ["album", "secondaryAlbum"]);
    let [s_view_prop, s_title] = syms(&mut m, ["view", "title"]);
    let [s_sink_json, s_sink_start] = syms(&mut m, ["sink_json_new_album", "sink_new_album_start"]);
    let [s_sink_ext, s_sink_view_start] =
        syms(&mut m, ["sink_ext_obj_count", "sink_view_album_start"]);
    let [s_sink_view_json, s_sink_page_json] =
        syms(&mut m, ["sink_view_json", "sink_page_view_json"]);

    let c_undef = m.consts.push(Const::Undefined);
    let c_zero = m.consts.push(Const::Int32(0));
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());

    let (f_album_ctor, b_ac_entry) =
        add_fn_in(&mut m, cid, "AlbumInfo", FunctionKind::Constructor, 4);
    let p_ac_this = m.functions[f_album_ctor.index()].params[2];
    let [p_ac_src] = user_params(&m, f_album_ctor);
    let b_ac_copy = add_block(&mut m, f_album_ctor);
    let b_ac_ret = add_block(&mut m, f_album_ctor);
    cond_br(&mut m, b_ac_entry, p_ac_src, b_ac_copy, b_ac_ret);
    let v_ac_st = load_prop(&mut m, b_ac_copy, p_ac_src, s_start);
    let _ = store_prop(&mut m, b_ac_copy, p_ac_this, s_start, v_ac_st);
    let v_ac_cnt = load_prop(&mut m, b_ac_copy, p_ac_src, s_count);
    let ctor_store_cnt_iid = store_prop(&mut m, b_ac_copy, p_ac_this, s_count, v_ac_cnt);
    br_to(&mut m, b_ac_copy, b_ac_ret);
    ret(&mut m, b_ac_ret, Some(p_ac_this));

    let (f_view_ctor, b_vc) = add_fn_in(
        &mut m,
        cid,
        "PhotoBrowserView",
        FunctionKind::Constructor,
        4,
    );
    let p_vc_this = m.functions[f_view_ctor.index()].params[2];
    let [p_vc_album] = user_params(&m, f_view_ctor);
    let _ = store_prop(&mut m, b_vc, p_vc_this, s_album, p_vc_album);
    ret(&mut m, b_vc, Some(p_vc_this));

    let (f_init_seed, b_is) = add_fn_in(&mut m, cid, "initSeed", FunctionKind::Function, 4);
    let p_is_this = m.functions[f_init_seed.index()].params[2];
    let [p_is_leaf] = user_params(&m, f_init_seed);
    let _ = store_prop(&mut m, b_is, p_is_this, s_leaf, p_is_leaf);
    ret(&mut m, b_is, None);

    let (f_set_cnt, _, v_sc_cnt, sc_store_cnt_iid) =
        mk_copy_prop_method(&mut m, cid, "setCount", s_count);
    let (f_upd_size, p_us_this, v_us_cnt, us_store_cnt_iid) =
        mk_copy_prop_method(&mut m, cid, "updateSize", s_count);

    let (f_trans, b_tr_entry) =
        add_fn_in(&mut m, cid, "transSearchParam", FunctionKind::Function, 7);
    let [p_tr_dst, p_tr_conc, p_tr_dyn, p_tr_cond] = user_params(&m, f_trans);
    let (b_tr_l, b_tr_r, b_tr_j) = (
        add_block(&mut m, f_trans),
        add_block(&mut m, f_trans),
        add_block(&mut m, f_trans),
    );
    cond_br(&mut m, b_tr_entry, p_tr_cond, b_tr_l, b_tr_r);
    br_to(&mut m, b_tr_l, b_tr_j);
    br_to(&mut m, b_tr_r, b_tr_j);
    let v_tr_merged = phi2(&mut m, b_tr_j, b_tr_l, p_tr_conc, b_tr_r, p_tr_dyn);
    let _ = store_prop(&mut m, b_tr_j, p_tr_dst, s_count, v_tr_merged);
    ret(&mut m, b_tr_j, None);

    let (f_do_act, b_da_entry) = add_fn_in(&mut m, cid, "doAction", FunctionKind::Function, 11);
    let da_p: [ValueId; 8] = user_params(&m, f_do_act);
    let (p_da_a0, p_da_a1, p_da_a2, p_da_a3) = (da_p[0], da_p[1], da_p[2], da_p[3]);
    let (p_da_cls, p_da_view_cls, p_da_ext, p_da_cond) = (da_p[4], da_p[5], da_p[6], da_p[7]);
    let (b_da_loop, b_da_exit) = (add_block(&mut m, f_do_act), add_block(&mut m, f_do_act));
    br_to(&mut m, b_da_entry, b_da_loop);
    call_m0(&mut m, b_da_loop, p_da_a1, s_set_count, vec![p_da_a0]);
    call_m0(&mut m, b_da_loop, p_da_a2, s_update_size, vec![p_da_a0]);
    cond_br(&mut m, b_da_loop, p_da_cond, b_da_loop, b_da_exit);

    let fn_exit_us = load_prop(&mut m, b_da_exit, p_da_a2, s_update_size);
    let _ = call_dyn(
        &mut m,
        b_da_exit,
        fn_exit_us,
        Some(p_da_ext),
        vec![p_da_a0],
        false,
    );
    let (s_new_widened_leaf, v_new_leaf) = call_new(&mut m, b_da_exit, p_da_cls, vec![p_da_a3]);
    let _ = load_prop(&mut m, b_da_exit, v_new_leaf, s_leaf);
    let (s_new_widened_start, v_new_start) = call_new(&mut m, b_da_exit, p_da_cls, vec![p_da_a0]);

    let (s_view, v_view) = call_new(&mut m, b_da_exit, p_da_view_cls, vec![v_new_start]);
    let _ = store_prop(&mut m, b_da_exit, v_view, s_sec_album, v_new_leaf);
    let (s_page, v_page) = alloc_obj(&mut m, b_da_exit, c_shape);
    let _ = store_prop(&mut m, b_da_exit, v_page, s_view_prop, v_view);
    let (_, v_views_arr) = alloc_arr(&mut m, b_da_exit);
    let (_, v_idx0) = push_op(&mut m, b_da_exit, Op::LoadConst(c_zero), true);
    let _ = push_op(
        &mut m,
        b_da_exit,
        Op::StorePropIdx {
            object: v_views_arr,
            index: v_idx0,
            value: v_view,
        },
        false,
    );

    let v_json_obj = get_global(&mut m, b_da_exit, s_json);
    let v_ser_album = call_m1(&mut m, b_da_exit, v_json_obj, s_stringify, vec![v_new_leaf]);
    let _ = call_sink(&mut m, b_da_exit, s_sink_json, v_ser_album);
    let v_new_st_val = load_prop(&mut m, b_da_exit, v_new_start, s_start);
    let _ = call_sink(&mut m, b_da_exit, s_sink_start, v_new_st_val);
    let v_ext_cnt_val = load_prop(&mut m, b_da_exit, p_da_ext, s_count);
    let _ = call_sink(&mut m, b_da_exit, s_sink_ext, v_ext_cnt_val);
    let v_view_album = load_prop(&mut m, b_da_exit, v_view, s_album);
    let v_view_album_start = load_prop(&mut m, b_da_exit, v_view_album, s_start);
    let _ = call_sink(&mut m, b_da_exit, s_sink_view_start, v_view_album_start);
    let v_ser_view = call_m1(&mut m, b_da_exit, v_json_obj, s_stringify, vec![v_view]);
    let _ = call_sink(&mut m, b_da_exit, s_sink_view_json, v_ser_view);
    let v_ser_page = call_m1(&mut m, b_da_exit, v_json_obj, s_stringify, vec![v_page]);
    let _ = call_sink(&mut m, b_da_exit, s_sink_page_json, v_ser_page);
    ret(&mut m, b_da_exit, None);

    let album_members = mk_methods_buf(
        &mut m,
        &[
            (s_init_seed, f_init_seed),
            (s_set_count, f_set_cnt),
            (s_update_size, f_upd_size),
            (s_trans_param, f_trans),
        ],
    );
    let empty_members = m.consts.push_array(vec![c_zero]);

    let (f_main, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_undef) = push_op(&mut m, b_main, Op::LoadConst(c_undef), true);
    let (_, v_zero) = push_op(&mut m, b_main, Op::LoadConst(c_zero), true);

    let mut mega_writes: Vec<(InstId, Sym, ValueId)> = Vec::with_capacity(70);
    for i in 0..70 {
        let k_sym = m.sym.intern(&format!("mega_k_{i}"));
        let k_cid = m.consts.push(Const::String(k_sym));
        let (_, k_val) = push_op(&mut m, b_main, Op::LoadConst(k_cid), true);
        let (_, st_obj) = alloc_obj(&mut m, b_main, c_shape);
        let _ = store_prop(&mut m, b_main, st_obj, s_title, v_zero);
        let v_app_st = get_global_or(&mut m, b_main, s_app_storage, v_undef);
        let fn_soc = load_prop(&mut m, b_main, v_app_st, s_set_or_create);
        let (w_iid, _) = call_dyn(
            &mut m,
            b_main,
            fn_soc,
            Some(v_app_st),
            vec![k_val, st_obj],
            false,
        );
        mega_writes.push((w_iid, k_sym, st_obj));
    }

    let v_dyn_k = get_global(&mut m, b_main, s_dyn_storage_key);
    let v_app_st_r = get_global_or(&mut m, b_main, s_app_storage, v_undef);
    let fn_get_r = load_prop(&mut m, b_main, v_app_st_r, s_get);
    let (dyn_get_iid, v_dyn_info) = call_dyn(
        &mut m,
        b_main,
        fn_get_r,
        Some(v_app_st_r),
        vec![v_dyn_k],
        true,
    );

    let v_album_cls = def_cls(&mut m, b_main, f_album_ctor, album_members, 4);
    let v_view_cls = def_cls(&mut m, b_main, f_view_ctor, empty_members, 0);

    let (mut album_sites, album_vals) = new_n(&mut m, b_main, v_album_cls, v_undef, 5);
    album_sites.extend([s_new_widened_leaf, s_new_widened_start]);
    assert_eq!(album_sites.len(), 7);

    let v_cond = get_global(&mut m, b_main, s_loop_cond);
    let fn_trans = load_prop(&mut m, b_main, album_vals[0], s_trans_param);
    for (i, &av) in album_vals.iter().enumerate().take(2) {
        let args = vec![av, album_vals[0], v_dyn_info, v_cond];
        let _ = call_dyn(&mut m, b_main, fn_trans, Some(album_vals[0]), args, false);
        call_m0(&mut m, b_main, av, s_init_seed, vec![v_undef]);
        call_m0(
            &mut m,
            b_main,
            av,
            s_set_count,
            vec![album_vals[(i + 1) % 2]],
        );
    }
    for &av in &album_vals[..4] {
        call_m0(&mut m, b_main, av, s_update_size, vec![album_vals[0]]);
    }

    let (s_self_box, v_self_box) = alloc_obj(&mut m, b_main, c_shape);
    let _ = store_prop(&mut m, b_main, album_vals[1], s_count, v_self_box);
    let v_carrier_cnt = load_prop(&mut m, b_main, album_vals[1], s_count);
    let self_box_store_iid = store_prop(&mut m, b_main, v_self_box, s_count, v_carrier_cnt);

    let v_taint_st = get_global(&mut m, b_main, s_taint_start);
    let _ = store_prop(&mut m, b_main, album_vals[0], s_start, v_taint_st);
    seed_box_leaf(
        &mut m,
        b_main,
        c_shape,
        s_taint_leaf,
        s_leaf,
        album_vals[0],
        s_count,
    );

    let v_ext = get_global(&mut m, b_main, s_ext_recv);
    let mut da_args = album_vals[..4].to_vec();
    da_args.extend([v_album_cls, v_view_cls, v_ext, v_cond]);
    call_fn(&mut m, b_main, f_do_act, 8, da_args);
    ret(&mut m, b_main, None);

    let expected_sinks = [
        "sink_json_new_album",
        "sink_new_album_start",
        "sink_ext_obj_count",
        "sink_view_album_start",
        "sink_view_json",
        "sink_page_view_json",
    ];
    let mega_writes_taint = mega_writes.clone();
    let mega_model = crate::platform::test_support::TestHostModel::new()
        .with_reactive_model(move |_m, _links, rm| {
            use erek_analysis::callgraph::reactive::ChannelApiCall;
            for &(wiid, k_sym, st_obj) in &mega_writes {
                rm.channel_api_calls.insert(
                    wiid,
                    ChannelApiCall::Write {
                        domain: crate::reactive::ChannelDomain::DOMAIN_0,
                        key: Some(k_sym),
                        value: st_obj,
                    },
                );
                rm.channel_writer_funcs_by_key[0].insert(k_sym, Box::new([f_main]));
            }
            rm.channel_api_calls.insert(
                dyn_get_iid,
                ChannelApiCall::Read {
                    domain: crate::reactive::ChannelDomain::DOMAIN_0,
                    key: None,
                },
            );
            rm.all_channel_writer_funcs[0] = Box::new([f_main]);
            rm.has_any_dyn_channel_read[0] = true;
            rm.channel_write_site_count[0] = mega_writes.len();
        })
        .with_taint(move |_ctx, idx| {
            let d0 = crate::reactive::ChannelDomain::DOMAIN_0;
            for &(wiid, k_sym, st_obj) in &mega_writes_taint {
                let csym = crate::reactive::channel_sym(d0, k_sym);
                idx.channel_write_calls.insert(wiid, vec![(csym, st_obj)]);
                idx.channel_value_operands.push((csym, wiid, st_obj));
            }
            idx.channel_read_calls
                .insert(dyn_get_iid, crate::reactive::DOMAIN_0_ANY_SYM);
            idx.channel_global_readers
                .push((crate::reactive::DOMAIN_0_ANY_SYM, f_main));
        })
        .into_arc();

    let mut cfg = mk_cfg(
        &["TAINT_ALBUM_START", "TAINT_COUNT_LEAF"],
        &expected_sinks,
        7,
    );
    cfg.platform_model = Some(std::sync::Arc::clone(&mega_model));
    let s1 = AllocSiteSet::one(album_sites[0]);
    let s2 = AllocSiteSet::from_iter(album_sites[..2].iter().copied());
    let fk_count = FieldKey::Named(s_count);

    with_prob(&m, &cfg, |oracle, prob| {
        for (val, at) in [
            (v_carrier_cnt, self_box_store_iid),
            (v_sc_cnt, sc_store_cnt_iid),
            (v_us_cnt, us_store_cnt_iid),
            (v_ac_cnt, ctor_store_cnt_iid),
        ] {
            assert_eq!(
                ClosedDispatchOracle::known_sites_ignoring_unknown(oracle, val, at),
                None
            );
        }
        assert!(oracle.rung2_scanned_contains_site(v_sc_cnt, &s1, album_sites[0]));
        assert!(!oracle.rung2_scanned_contains_site(v_sc_cnt, &s2, album_sites[1]));
        assert!(oracle.rung2_store_self_subsumed(
            s_self_box,
            v_self_box,
            fk_count,
            v_carrier_cnt,
            self_box_store_iid
        ));
        assert!(oracle.rung2_store_site_subsumed(
            album_sites[0],
            album_sites[2],
            p_us_this,
            fk_count,
            v_us_cnt,
            us_store_cnt_iid
        ));
        assert!(oracle.rung2_store_site_subsumed(
            album_sites[0],
            album_sites[5],
            p_ac_this,
            fk_count,
            v_ac_cnt,
            ctor_store_cnt_iid
        ));
        assert!(prob.in_same_store_cycle(album_sites[0], album_sites[0]));
        assert!(!prob.in_same_store_cycle(album_sites[0], album_sites[6]));
        assert!(!prob.in_same_store_cycle(album_sites[0], s_view));
        assert!(!prob.in_same_store_cycle(s_view, s_page));
    });

    let (_, res) = run_and_check(&m, &cfg, &expected_sinks);
    assert_count_cap_and_disjoint(&res, s_count, &[s_view, s_page]);
    let (mut saw_view_heap, mut saw_page_heap) = (false, false);
    for &(_, fid_raw) in res.reached_node_facts() {
        if let Some(Fact::Taint(tf)) = res.fact_by_id(fid_raw)
            && let TaintBase::Heap(hk) = tf.base
        {
            if hk.contains(s_view) {
                saw_view_heap = true;
                assert_eq!(hk.site(), Some(s_view));
            }
            if hk.contains(s_page) {
                saw_page_heap = true;
                assert_eq!(hk.site(), Some(s_page));
            }
        }
    }
    for &(fid_raw, _) in res.global_origins() {
        if let Some(Fact::Taint(tf)) = res.fact_by_id(fid_raw)
            && let TaintBase::Heap(hk) = tf.base
        {
            if hk.contains(s_view) {
                saw_view_heap = true;
                assert_eq!(hk.site(), Some(s_view));
            }
            if hk.contains(s_page) {
                saw_page_heap = true;
                assert_eq!(hk.site(), Some(s_page));
            }
        }
    }
    assert!(saw_view_heap && saw_page_heap);

    let mut cfg_leaf = mk_cfg(&["TAINT_COUNT_LEAF"], &expected_sinks, 7);
    cfg_leaf.platform_model = Some(mega_model);
    let (dense_lf, _) = run_taint_with_sparse_for_test(&m, &cfg_leaf, false);
    let (sparse_lf, _) = run_taint_with_sparse_for_test(&m, &cfg_leaf, true);
    assert_report_telemetry_equiv(&dense_lf, &sparse_lf);
    for clean in ["sink_new_album_start", "sink_view_album_start"] {
        assert!(!sparse_lf.hits.iter().any(|h| h.sink == clean));
    }
    for widened_sink in [
        "sink_json_new_album",
        "sink_view_json",
        "sink_page_view_json",
        "sink_ext_obj_count",
    ] {
        let hit_from_leaf = sparse_lf.hits.iter().any(|h| {
            h.sink == widened_sink
                && h.path.first().is_some_and(|first| {
                    matches!(
                        m.inst(first.inst).map(|i| &i.op),
                        Some(Op::TryGetGlobal { name, .. }) if *name == s_taint_leaf
                    )
                })
        });
        assert!(hit_from_leaf, "missing witness path on {widened_sink}");
    }
}

/// Wave 26 Test (`a`): Separate `PhotoAlbum` (`4` sites, `1 ⊂ 2 ⊂ 4`) and `AlbumInfo`
/// (`3` `CallKind::New` sites: `this.count = album.count`) where `AlbumInfo` returns to
/// `PhotoAlbum` solely via dynamic map (`map[dynKey] = ai`), indexed array (`arr[0] = ai`),
/// and cross-property `.albums` (`holder.albums = map[dynKey]`).
#[test]
fn cross_prop_dyn_map_and_new_ctor_return_cycle_widens_first_hop() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/Wave26AlbumInfoCrossPropDynCycle;");
    let [s_taint, s_dyn_k] = syms(&mut m, ["TAINT_AI_COUNT_LEAF", "DYN_ALBUM_KEY"]);
    let [s_cond, s_json, s_stringify] = syms(&mut m, ["AI_COND", "JSON", "stringify"]);
    let [s_count, s_albums, s_leaf] = syms(&mut m, ["count", "albums", "leaf"]);
    let [s_set_count, s_update_size] = syms(&mut m, ["setCount", "updateSize"]);
    let [s_sink_ai_json, s_sink_ai_leaf] = syms(&mut m, ["sink_ai_json", "sink_ai_count_leaf"]);
    let c_undef = m.consts.push(Const::Undefined);
    let c_zero = m.consts.push(Const::Int32(0));
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());

    let f_pa_ctor = mk_trivial_ctor(&mut m, cid, "PhotoAlbum");
    let (f_ai_ctor, b_ai_entry) = add_fn_in(&mut m, cid, "AlbumInfo", FunctionKind::Constructor, 4);
    let p_ai_this = m.functions[f_ai_ctor.index()].params[2];
    let [p_ai_src] = user_params(&m, f_ai_ctor);
    let (b_ai_cp, b_ai_ret) = (add_block(&mut m, f_ai_ctor), add_block(&mut m, f_ai_ctor));
    cond_br(&mut m, b_ai_entry, p_ai_src, b_ai_cp, b_ai_ret);
    let v_ai_cnt = load_prop(&mut m, b_ai_cp, p_ai_src, s_count);
    let _ = store_prop(&mut m, b_ai_cp, p_ai_this, s_count, v_ai_cnt);
    br_to(&mut m, b_ai_cp, b_ai_ret);
    ret(&mut m, b_ai_ret, Some(p_ai_this));

    let (f_sc, _, _, _) = mk_copy_prop_method(&mut m, cid, "setCount", s_count);
    let (f_us, _, _, _) = mk_copy_prop_method(&mut m, cid, "updateSize", s_count);

    let (f_flow, b_f_entry) = add_fn_in(&mut m, cid, "runAlbumFlow", FunctionKind::Function, 9);
    let [p_f_pa0, p_f_pa1, p_f_pa2, p_f_ai_cls, p_f_ai_peer, p_f_cond] = user_params(&m, f_flow);
    let (s_ai_flow, _) = call_new(&mut m, b_f_entry, p_f_ai_cls, vec![p_f_pa0]);
    let mut b_cur = b_f_entry;
    for _ in 0..3 {
        let (b_step, b_next) = (add_block(&mut m, f_flow), add_block(&mut m, f_flow));
        cond_br(&mut m, b_cur, p_f_cond, b_step, b_next);
        call_m0(&mut m, b_step, p_f_pa1, s_set_count, vec![p_f_pa0]);
        call_m0(&mut m, b_step, p_f_pa2, s_update_size, vec![p_f_pa1]);
        br_to(&mut m, b_step, b_next);
        b_cur = b_next;
    }
    let b_f_exit = b_cur;
    let v_peer_cnt = load_prop(&mut m, b_f_exit, p_f_ai_peer, s_count);
    let v_peer_lf = load_prop(&mut m, b_f_exit, v_peer_cnt, s_leaf);
    let _ = call_sink(&mut m, b_f_exit, s_sink_ai_leaf, v_peer_lf);
    let v_json = get_global(&mut m, b_f_exit, s_json);
    let v_ser = call_m1(&mut m, b_f_exit, v_json, s_stringify, vec![p_f_ai_peer]);
    let _ = call_sink(&mut m, b_f_exit, s_sink_ai_json, v_ser);
    ret(&mut m, b_f_exit, None);

    let pa_mem = mk_methods_buf(&mut m, &[(s_set_count, f_sc), (s_update_size, f_us)]);
    let empty_mem = m.consts.push_array(vec![c_zero]);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_undef) = push_op(&mut m, b_main, Op::LoadConst(c_undef), true);
    let (_, v_zero) = push_op(&mut m, b_main, Op::LoadConst(c_zero), true);
    let v_pa_cls = def_cls(&mut m, b_main, f_pa_ctor, pa_mem, 2);
    let v_ai_cls = def_cls(&mut m, b_main, f_ai_ctor, empty_mem, 0);

    let (pa_sites, pa_vals) = new_n(&mut m, b_main, v_pa_cls, v_undef, 4);
    let (s_ai0, v_ai0) = call_new(&mut m, b_main, v_ai_cls, vec![v_undef]);
    let (s_ai1, v_ai1) = call_new(&mut m, b_main, v_ai_cls, vec![v_undef]);

    let v_dyn_k = get_global(&mut m, b_main, s_dyn_k);
    let (s_map, v_map) = alloc_obj(&mut m, b_main, c_shape);
    let op_sd = Op::StorePropDyn {
        object: v_map,
        key: v_dyn_k,
        value: v_ai0,
    };
    let _ = push_op(&mut m, b_main, op_sd, false);
    let (s_arr, v_arr) = alloc_arr(&mut m, b_main);
    let op_si = Op::StoreOwnPropIdx {
        object: v_arr,
        index: v_zero,
        value: v_ai1,
        kind: OwnStoreKind::OwnProp,
    };
    let _ = push_op(&mut m, b_main, op_si, false);
    let (_, v_from_map) = push_op(
        &mut m,
        b_main,
        Op::LoadPropDyn {
            object: v_map,
            key: v_dyn_k,
        },
        true,
    );
    let (_, v_from_arr) = push_op(
        &mut m,
        b_main,
        Op::LoadPropIdx {
            object: v_arr,
            index: v_zero,
        },
        true,
    );
    let (s_holder, v_holder) = alloc_obj(&mut m, b_main, c_shape);
    let _ = store_prop(&mut m, b_main, v_holder, s_albums, v_from_map);
    let _ = store_prop(&mut m, b_main, v_holder, s_albums, v_from_arr);
    let v_back = load_prop(&mut m, b_main, v_holder, s_albums);
    let _ = store_prop(&mut m, b_main, pa_vals[0], s_count, v_back);
    let _ = store_prop(&mut m, b_main, pa_vals[0], s_count, pa_vals[0]);
    for (i, &pv) in pa_vals.iter().enumerate().take(2) {
        let peer = vec![pa_vals[(i + 1) % 2]];
        call_m0(&mut m, b_main, pv, s_set_count, peer);
    }
    for &pv in &pa_vals {
        call_m0(&mut m, b_main, pv, s_update_size, vec![pa_vals[0]]);
    }

    seed_box_leaf(
        &mut m, b_main, c_shape, s_taint, s_leaf, pa_vals[0], s_count,
    );
    let v_cond = get_global(&mut m, b_main, s_cond);
    let flow_args = vec![pa_vals[0], pa_vals[1], pa_vals[2], v_ai_cls, v_ai1, v_cond];
    call_fn(&mut m, b_main, f_flow, 6, flow_args);
    ret(&mut m, b_main, None);

    let ai_sinks = ["sink_ai_json", "sink_ai_count_leaf"];
    let cfg = mk_cfg(&["TAINT_AI_COUNT_LEAF"], &ai_sinks, 7);
    with_prob(&m, &cfg, |_, prob| {
        assert!(prob.in_same_store_cycle(pa_sites[0], s_ai0));
        assert!(prob.in_same_store_cycle(pa_sites[0], s_ai1));
        assert!(!prob.in_same_store_cycle(pa_sites[0], s_ai_flow));
    });

    let (_, res) = run_and_check(&m, &cfg, &ai_sinks);
    assert_count_cap_and_disjoint(&res, s_count, &[s_map, s_arr, s_holder]);
}

/// Wave 26 Test (`b`): OO back-pointer isolation (`View.ctrl = ctrl; ctrl.view = view;
/// ctrl.ds = ds; ds.ctrl = ctrl; ctrl.album = album; album.ctrl = ctrl; album.owner = view`)
/// where `BrowserView`/`BrowserCtrl`/`DataSource` share `c_all` with `Album`, yet
/// `(c_all, "count")` contains `0` UI/controller/datasource sites.
#[test]
fn oo_backpointer_cycle_does_not_pollute_album_count_scc() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/Wave26BackpointerIsolation;");
    let [s_taint, s_cond] = syms(&mut m, ["TAINT_BP_LEAF", "BP_LOOP_COND"]);
    let [s_json, s_stringify] = syms(&mut m, ["JSON", "stringify"]);
    let [s_ctrl, s_view, s_ds] = syms(&mut m, ["ctrl", "view", "ds"]);
    let [s_album, s_owner, s_count, s_leaf] = syms(&mut m, ["album", "owner", "count", "leaf"]);
    let [s_set_count, s_update_size] = syms(&mut m, ["setCount", "updateSize"]);
    let [s_sink_album, s_sink_view] = syms(&mut m, ["sink_bp_album", "sink_bp_view"]);
    let c_undef = m.consts.push(Const::Undefined);
    let c_zero = m.consts.push(Const::Int32(0));
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());

    let f_album_ctor = mk_trivial_ctor(&mut m, cid, "Album");
    let f_view_ctor = mk_trivial_ctor(&mut m, cid, "BrowserView");
    let f_ctrl_ctor = mk_trivial_ctor(&mut m, cid, "BrowserCtrl");
    let f_ds_ctor = mk_trivial_ctor(&mut m, cid, "DataSource");
    let (f_sc, _, _, _) = mk_copy_prop_method(&mut m, cid, "setCount", s_count);
    let (f_us, _, v_us_cnt, _) = mk_copy_prop_method(&mut m, cid, "updateSize", s_count);

    let (f_run, b_r_entry) = add_fn_in(&mut m, cid, "runBp", FunctionKind::Function, 9);
    let [p_r_a0, p_r_a1, p_r_a2, p_r_a3, p_r_view, p_r_cond] = user_params(&m, f_run);
    let mut b_cur = b_r_entry;
    for _ in 0..4 {
        let (b_step, b_next) = (add_block(&mut m, f_run), add_block(&mut m, f_run));
        cond_br(&mut m, b_cur, p_r_cond, b_step, b_next);
        call_m0(&mut m, b_step, p_r_a1, s_set_count, vec![p_r_a0]);
        call_m0(&mut m, b_step, p_r_a2, s_update_size, vec![p_r_a1]);
        call_m0(&mut m, b_step, p_r_a3, s_update_size, vec![p_r_a2]);
        br_to(&mut m, b_step, b_next);
        b_cur = b_next;
    }
    let b_r_exit = b_cur;
    let _ = load_prop(&mut m, b_r_exit, p_r_a3, s_leaf);
    let _ = load_prop(&mut m, b_r_exit, p_r_view, s_ctrl);
    let v_json = get_global(&mut m, b_r_exit, s_json);
    let v_ser_a3 = call_m1(&mut m, b_r_exit, v_json, s_stringify, vec![p_r_a3]);
    let _ = call_sink(&mut m, b_r_exit, s_sink_album, v_ser_a3);
    let v_ser_vw = call_m1(&mut m, b_r_exit, v_json, s_stringify, vec![p_r_view]);
    let _ = call_sink(&mut m, b_r_exit, s_sink_view, v_ser_vw);
    ret(&mut m, b_r_exit, None);

    let album_mem = mk_methods_buf(&mut m, &[(s_set_count, f_sc), (s_update_size, f_us)]);
    let empty_mem = m.consts.push_array(vec![c_zero]);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_undef) = push_op(&mut m, b_main, Op::LoadConst(c_undef), true);
    let v_acls = def_cls(&mut m, b_main, f_album_ctor, album_mem, 2);
    let v_vcls = def_cls(&mut m, b_main, f_view_ctor, empty_mem, 0);
    let v_ccls = def_cls(&mut m, b_main, f_ctrl_ctor, empty_mem, 0);
    let v_dcls = def_cls(&mut m, b_main, f_ds_ctor, empty_mem, 0);

    let (a_sites, a_vals) = new_n(&mut m, b_main, v_acls, v_undef, 4);
    let (s_view_inst, v_view_inst) = call_new(&mut m, b_main, v_vcls, vec![v_undef]);
    let (s_ctrl_inst, v_ctrl_inst) = call_new(&mut m, b_main, v_ccls, vec![v_undef]);
    let (s_ds_inst, v_ds_inst) = call_new(&mut m, b_main, v_dcls, vec![v_undef]);

    let _ = store_prop(&mut m, b_main, v_view_inst, s_ctrl, v_ctrl_inst);
    let _ = store_prop(&mut m, b_main, v_ctrl_inst, s_view, v_view_inst);
    let _ = store_prop(&mut m, b_main, v_ctrl_inst, s_ds, v_ds_inst);
    let _ = store_prop(&mut m, b_main, v_ds_inst, s_ctrl, v_ctrl_inst);
    let _ = store_prop(&mut m, b_main, v_ctrl_inst, s_album, a_vals[0]);
    let _ = store_prop(&mut m, b_main, a_vals[0], s_ctrl, v_ctrl_inst);
    let _ = store_prop(&mut m, b_main, a_vals[0], s_owner, v_view_inst);

    let _ = store_prop(&mut m, b_main, a_vals[0], s_count, a_vals[0]);
    for (i, &av) in a_vals.iter().enumerate().take(2) {
        let peer = vec![a_vals[(i + 1) % 2]];
        call_m0(&mut m, b_main, av, s_set_count, peer);
    }
    for &av in &a_vals {
        call_m0(&mut m, b_main, av, s_update_size, vec![a_vals[0]]);
    }

    seed_box_leaf(&mut m, b_main, c_shape, s_taint, s_leaf, a_vals[0], s_count);
    let _ = store_prop(&mut m, b_main, v_ctrl_inst, s_album, a_vals[0]);
    let _ = store_prop(&mut m, b_main, v_view_inst, s_ctrl, v_ctrl_inst);
    let v_cond = get_global(&mut m, b_main, s_cond);
    let mut run_args = a_vals.clone();
    run_args.extend([v_view_inst, v_cond]);
    call_fn(&mut m, b_main, f_run, 6, run_args);
    ret(&mut m, b_main, None);

    let bp_sinks = ["sink_bp_album", "sink_bp_view"];
    let cfg = mk_cfg(&["TAINT_BP_LEAF"], &bp_sinks, 7);
    let _ = v_us_cnt;
    with_prob(&m, &cfg, |_, prob| {
        assert!(prob.in_same_store_cycle(a_sites[0], a_sites[0]));
        assert!(!prob.in_same_store_cycle(a_sites[0], a_sites[1]));
        assert!(!prob.in_same_store_cycle(a_sites[0], a_sites[3]));
        assert!(prob.in_same_store_cycle(a_sites[0], s_ctrl_inst));
        assert!(!prob.in_same_store_cycle(a_sites[0], InstId::new(10_000)));
    });

    let (_, res) = run_and_check(&m, &cfg, &bp_sinks);
    assert_count_cap_and_disjoint(&res, s_count, &[s_view_inst, s_ctrl_inst, s_ds_inst]);
}

/// Wave 26 Test (`c`): Multi-property cycle (`a0/a1.f = b; b0/b1.g = a`).
/// Verifies `(c_all, "f")` widens `.f` strictly to `S_a` (`len == 2`) and `(c_all, "g")`
/// widens `.g` strictly to `S_b` (`len == 2`) without mixing `S_a` and `S_b`, while
/// repeated `b.g = a; a.f = b` chains collapse at `len <= 4` under `max_field_chain = 8`.
#[test]
fn multi_property_cycle_fg_collapses() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/Wave26MultiPropCycleFG;");
    let [s_taint, s_cond] = syms(&mut m, ["TAINT_FG_LEAF", "FG_COND"]);
    let [s_json, s_stringify] = syms(&mut m, ["JSON", "stringify"]);
    let [s_f, s_g, s_cur_a, s_cur_b, s_leaf] = syms(&mut m, ["f", "g", "curA", "curB", "leaf"]);
    let [s_sink_f_peer, s_sink_g_peer] = syms(&mut m, ["sink_f_peer_leaf", "sink_g_peer_leaf"]);
    let [s_sink_leaf, s_sink_json] = syms(&mut m, ["sink_fg_leaf", "sink_fg_json"]);
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());

    let (f_set_f, b_sf) = add_fn_in(&mut m, cid, "setF", FunctionKind::Function, 5);
    let [p_sf_dst, p_sf_holder] = user_params(&m, f_set_f);
    let v_sf_b = load_prop(&mut m, b_sf, p_sf_holder, s_cur_b);
    let _ = store_prop(&mut m, b_sf, p_sf_dst, s_f, v_sf_b);
    ret(&mut m, b_sf, None);

    let (f_set_g, b_sg) = add_fn_in(&mut m, cid, "setG", FunctionKind::Function, 5);
    let [p_sg_dst, p_sg_holder] = user_params(&m, f_set_g);
    let v_sg_a = load_prop(&mut m, b_sg, p_sg_holder, s_cur_a);
    let _ = store_prop(&mut m, b_sg, p_sg_dst, s_g, v_sg_a);
    ret(&mut m, b_sg, None);

    let (f_loop, b_entry) = add_fn_in(&mut m, cid, "loopFG", FunctionKind::Function, 9);
    let [p_a0, p_a1, p_b0, p_b1, p_holder, p_cond] = user_params(&m, f_loop);

    call_fn(&mut m, b_entry, f_set_f, 2, vec![p_a0, p_holder]);
    call_fn(&mut m, b_entry, f_set_g, 2, vec![p_b0, p_holder]);

    let v_a1_f = load_prop(&mut m, b_entry, p_a1, s_f);
    let v_a1_f_lf = load_prop(&mut m, b_entry, v_a1_f, s_leaf);
    let _ = call_sink(&mut m, b_entry, s_sink_f_peer, v_a1_f_lf);
    let v_b1_g = load_prop(&mut m, b_entry, p_b1, s_g);
    let v_b1_g_lf = load_prop(&mut m, b_entry, v_b1_g, s_leaf);
    let _ = call_sink(&mut m, b_entry, s_sink_g_peer, v_b1_g_lf);

    let (b_l, b_r, b_join) = (
        add_block(&mut m, f_loop),
        add_block(&mut m, f_loop),
        add_block(&mut m, f_loop),
    );
    cond_br(&mut m, b_entry, p_cond, b_l, b_r);
    br_to(&mut m, b_l, b_join);
    br_to(&mut m, b_r, b_join);
    let v_a = phi2(&mut m, b_join, b_l, p_a0, b_r, p_a1);
    let v_b = phi2(&mut m, b_join, b_l, p_b0, b_r, p_b1);
    let mut b_cur = b_join;
    for _ in 0..5 {
        let (b_step, b_next) = (add_block(&mut m, f_loop), add_block(&mut m, f_loop));
        cond_br(&mut m, b_cur, p_cond, b_step, b_next);
        let _ = store_prop(&mut m, b_step, v_b, s_g, v_a);
        let _ = store_prop(&mut m, b_step, v_a, s_f, v_b);
        br_to(&mut m, b_step, b_next);
        b_cur = b_next;
    }
    let b_exit = b_cur;

    let t1 = load_prop(&mut m, b_exit, v_b, s_g);
    let t2 = load_prop(&mut m, b_exit, t1, s_f);
    let t3 = load_prop(&mut m, b_exit, t2, s_leaf);
    let _ = call_sink(&mut m, b_exit, s_sink_leaf, t3);
    let v_json = get_global(&mut m, b_exit, s_json);
    let v_ser = call_m1(&mut m, b_exit, v_json, s_stringify, vec![v_b]);
    let _ = call_sink(&mut m, b_exit, s_sink_json, v_ser);
    ret(&mut m, b_exit, None);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (s_a0, v_a0) = alloc_obj(&mut m, b_main, c_shape);
    let (s_a1, v_a1) = alloc_obj(&mut m, b_main, c_shape);
    let (s_b0, v_b0) = alloc_obj(&mut m, b_main, c_shape);
    let (s_b1, v_b1) = alloc_obj(&mut m, b_main, c_shape);
    let (_, v_holder) = alloc_obj(&mut m, b_main, c_shape);
    let v_taint = get_global(&mut m, b_main, s_taint);
    let _ = store_prop(&mut m, b_main, v_a0, s_leaf, v_taint);
    let _ = store_prop(&mut m, b_main, v_b0, s_leaf, v_taint);
    let _ = store_prop(&mut m, b_main, v_holder, s_cur_a, v_a0);
    let _ = store_prop(&mut m, b_main, v_holder, s_cur_b, v_b0);
    let v_cond = get_global(&mut m, b_main, s_cond);
    call_fn(
        &mut m,
        b_main,
        f_loop,
        6,
        vec![v_a0, v_a1, v_b0, v_b1, v_holder, v_cond],
    );
    ret(&mut m, b_main, None);

    let fg_sinks = ["sink_fg_leaf", "sink_fg_json"];
    let _ = (p_sf_dst, v_sf_b, p_sg_dst, v_sg_a);
    let cfg = mk_cfg(&["TAINT_FG_LEAF"], &fg_sinks, 8);
    let s_a = AllocSiteSet::from_iter([s_a0, s_a1]);
    let s_b = AllocSiteSet::from_iter([s_b0, s_b1]);
    let ch_f_leaf = FieldChain::new()
        .pushed(FieldKey::Named(s_f), 8)
        .pushed(FieldKey::Named(s_leaf), 8);
    let ch_g_leaf = FieldChain::new()
        .pushed(FieldKey::Named(s_g), 8)
        .pushed(FieldKey::Named(s_leaf), 8);

    with_prob(&m, &cfg, |_, prob| {
        assert!(prob.in_same_store_cycle(s_a0, s_b0));
        assert!(prob.in_same_store_cycle(s_a1, s_b1));
    });

    let (_, res) = run_and_check(&m, &cfg, &fg_sinks);
    let (mut saw_clean_sa_f, mut saw_clean_sb_g) = (false, false);
    let mut inspect_hk = |hk: HeapKey, fields: &FieldChain| {
        assert!(
            fields.len() <= 2,
            "expected len <= 2, got {hk:?}.{fields:?}"
        );
        if fields.elements().first() == Some(&FieldKey::Named(s_f)) {
            assert!(!hk.intersects(&s_b), "s_b must not carry .f: {hk:?}");
        }
        if fields.elements().first() == Some(&FieldKey::Named(s_g)) {
            assert!(!hk.intersects(&s_a), "s_a must not carry .g: {hk:?}");
        }
        saw_clean_sa_f |= *fields == ch_f_leaf && hk.intersects(&s_a);
        saw_clean_sb_g |= *fields == ch_g_leaf && hk.intersects(&s_b);
    };
    for &(_, fid_raw) in res.reached_node_facts() {
        if let Some(Fact::Taint(TaintFact {
            base: TaintBase::Heap(hk),
            fields,
        })) = res.fact_by_id(fid_raw)
        {
            inspect_hk(*hk, fields);
        }
    }
    for &(fid_raw, _) in res.global_origins() {
        if let Some(Fact::Taint(TaintFact {
            base: TaintBase::Heap(hk),
            fields,
        })) = res.fact_by_id(fid_raw)
        {
            inspect_hk(*hk, fields);
        }
    }
    assert!(saw_clean_sa_f && saw_clean_sb_g);
}
