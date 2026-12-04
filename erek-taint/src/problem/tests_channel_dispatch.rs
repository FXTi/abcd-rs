//! Wave 27 (`#98`, `#99`, `N20`) unit tests for atomic `HeapKey`, `StrongKillIndex`,
//! `ChannelObserverIndex`, `IfdsProblem` global-channel routing, and witness replay:
//! 1. `D5` concrete-singleton strong-kill (`weak: false` on flow-sensitive ICFG lane)
//!    vs `weak: true` multi-site atom survival (`let x = cond ? a : b; x.p = src; a.p = clean`);
//! 2. Conduit frame elimination (`writer()` + `c1 -> c2 -> c3 -> reader()` -> `0` state
//!    vertices in `c1`/`c2`/`c3`, unbalanced return, and `[source, store, load, sink]` path);
//! 3. Cross-harness component isolation (`Heap` local, `LexVar`, `HeapKey::Unknown`
//!    never leak across `__erek_lifecycle_harness__` to sibling `BaseView`, while escaped/global
//!    channels cross steady-state and respect module-init entry order);
//! 4. Large cyclic store SCC (`300 > 256` concrete sites across 3 tiers `a.f = b; b.g = c; c.h = a`)
//!    collapsing cyclic chains to `[key, FieldKey::AnyDynamic]` (`fields.len() <= 2`).

use std::borrow::Cow;

use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::Rung2AliasOracle;
use erek_analysis::dataflow::heap::{FieldChain, FieldKey};
use erek_analysis::dataflow::ifds::{FactId, IfdsProblem};
use erek_analysis::dataflow::pta::{PtaConfig, analyze_with_links_and_roots};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::module::{ClassData, ClassRole, EsModule, FuncRole, ModuleRecord, ModuleRecordKind};
use erek_ir::op::{DefineClassData, EnvBase};
use erek_ir::ty::Ty;
use erek_ir::{
    Block, BlockId, CallKind, ClassId, Const, ConstId, Edge, EdgeKind, FuncId, FunctionData,
    FunctionKind, Inst, InstId, LexEnvKind, Modifiers, Module, ModuleVarKind, Op, Sym, Value,
    ValueDef, ValueId,
};

use crate::driver::{SinkSpec, SourceSpec, TaintConfig, run_taint_with_sparse_for_test};
use crate::fact::{Fact, HeapKey, TaintBase, TaintFact};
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
    fd.modifiers = if matches!(kind, FunctionKind::Constructor) {
        Modifiers::PUBLIC
    } else {
        Modifiers::PUBLIC.union(Modifiers::STATIC)
    };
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

fn get_global(m: &mut Module, bid: BlockId, name: Sym) -> (InstId, ValueId) {
    let op = Op::TryGetGlobal {
        name,
        default: None,
    };
    push_op(m, bid, op, true)
}

fn store_glob(m: &mut Module, bid: BlockId, name: Sym, value: ValueId) -> InstId {
    push_op(m, bid, Op::StoreGlobal { name, value }, false).0
}

fn load_prop(m: &mut Module, bid: BlockId, object: ValueId, name: Sym) -> (InstId, ValueId) {
    push_op(m, bid, Op::LoadProp { object, name }, true)
}

fn store_prop(m: &mut Module, bid: BlockId, object: ValueId, name: Sym, value: ValueId) -> InstId {
    let op = Op::StoreProp {
        object,
        name,
        value,
    };
    push_op(m, bid, op, false).0
}

fn alloc_obj(m: &mut Module, bid: BlockId, shape: ConstId) -> (InstId, ValueId) {
    push_op(m, bid, Op::AllocObject { shape }, true)
}

fn call_sink(m: &mut Module, bid: BlockId, sink_sym: Sym, arg: ValueId) -> InstId {
    let (_, callee) = get_global(m, bid, sink_sym);
    let op = Op::Call {
        callee,
        this: None,
        args: vec![arg],
        kind: CallKind::Direct,
    };
    push_op(m, bid, op, false).0
}

fn call_direct(
    m: &mut Module,
    bid: BlockId,
    fn_fid: FuncId,
    args: Vec<ValueId>,
    with_res: bool,
) -> (InstId, ValueId) {
    let def_op = Op::DefineFunc {
        body: fn_fid,
        env: EnvBase::Current,
        captures: Vec::new(),
        length: args.len() as u16,
    };
    let (_, vf) = push_op(m, bid, def_op, true);
    let call_op = Op::Call {
        callee: vf,
        this: None,
        args,
        kind: CallKind::Direct,
    };
    push_op(m, bid, call_op, with_res)
}

fn mk_cfg(sources: &[&str], sinks: &[&str], lifecycle_harness: bool) -> TaintConfig {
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
        lifecycle_harness,
        platform_model: lifecycle_harness.then(crate::platform::test_support::TestHostModel::arc),
        ..TaintConfig::default()
    }
}

fn with_prob(m: &Module, cfg: &TaintConfig, f: impl FnOnce(&TaintProblem<'_>)) {
    let links = ModuleLinkTable::build(m);
    let ps = ClassPropStores::build(m);
    let base_cg = CallGraph::build_with_links(m, &links);
    let (cg, tables, stats) =
        analyze_with_links_and_roots(m, &links, &base_cg, &PtaConfig::default(), None).into_parts();
    let oracle = Oracle::rung2(Rung2AliasOracle::new(m, tables, stats));
    let reg = SummaryRegistry::with_builtins();
    let prob =
        TaintProblem::new_with_indexed(m, Cow::Borrowed(&links), ps, &cg, oracle, &reg, cfg, None);
    f(&prob);
}

/// Test 1: `D5` concrete-singleton strong-kill (`weak: false` routed to ICFG lane)
/// vs `weak: true` multi-site atom survival (`let x = cond ? a : b; x.p = src; a.p = "clean"; sink(a.p)`).
#[test]
fn d5_singleton_strong_kill_vs_weak_multi_site_survival() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/Wave27D5StrongVsWeak;");
    let s_src = m.sym.intern("TAINT_D5_SRC");
    let s_cond = m.sym.intern("D5_COND");
    let s_p = m.sym.intern("p");
    let s_keep = m.sym.intern("keep");
    let s_sink_single = m.sym.intern("sink_singleton_killed");
    let s_sink_multi = m.sym.intern("sink_multisite_survives");
    let c_clean = m.consts.push(Const::String(m.sym.intern("clean")));
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());

    let (f_main, b_entry) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_src) = get_global(&mut m, b_entry, s_src);
    let (_, v_clean) = push_op(&mut m, b_entry, Op::LoadConst(c_clean), true);

    // Part A: Singleton `s_single`: `single.p = src; single.p = "clean"; sink_singleton_killed(single.p)`
    let (s_single, v_single) = alloc_obj(&mut m, b_entry, c_shape);
    let _ = store_prop(&mut m, b_entry, v_single, s_p, v_src);
    let _ = store_prop(&mut m, b_entry, v_single, s_p, v_clean);
    let (_, v_single_p) = load_prop(&mut m, b_entry, v_single, s_p);
    let _ = call_sink(&mut m, b_entry, s_sink_single, v_single_p);

    // Part B: Multi-site `{s_a, s_b}`: `let x = cond ? a : b; x.p = src; a.p = "clean"; sink_multisite_survives(a.p)`
    let (s_a, v_a) = alloc_obj(&mut m, b_entry, c_shape);
    let (s_b, v_b) = alloc_obj(&mut m, b_entry, c_shape);
    let (_, v_cond) = get_global(&mut m, b_entry, s_cond);
    let (b_t, b_f, b_join) = (
        add_block(&mut m, f_main),
        add_block(&mut m, f_main),
        add_block(&mut m, f_main),
    );
    cond_br(&mut m, b_entry, v_cond, b_t, b_f);
    br_to(&mut m, b_t, b_join);
    br_to(&mut m, b_f, b_join);
    let e_t = Edge {
        from: b_t,
        kind: EdgeKind::Normal,
    };
    let e_f = Edge {
        from: b_f,
        kind: EdgeKind::Normal,
    };
    let (_, v_x) = push_op(
        &mut m,
        b_join,
        Op::Phi {
            entries: vec![(e_t, v_a), (e_f, v_b)],
        },
        true,
    );
    let _ = store_prop(&mut m, b_join, v_x, s_p, v_src);
    let _ = store_prop(&mut m, b_join, v_a, s_p, v_clean);
    let (_, v_a_p) = load_prop(&mut m, b_join, v_a, s_p);
    let _ = call_sink(&mut m, b_join, s_sink_multi, v_a_p);
    ret(&mut m, b_join, None);

    assert!(erek_ir::verify_module(&m).is_ok());

    let cfg = mk_cfg(
        &["TAINT_D5_SRC"],
        &["sink_singleton_killed", "sink_multisite_survives"],
        false,
    );
    with_prob(&m, &cfg, |prob| {
        let ch_p = FieldChain::new().pushed(FieldKey::Named(s_p), 5);
        let ch_keep = FieldChain::new().pushed(FieldKey::Named(s_keep), 5);
        let strong_killed = Fact::of(TaintFact {
            base: TaintBase::Heap(HeapKey::strong(s_single)),
            fields: ch_p.clone(),
        });
        let strong_unkilled = Fact::of(TaintFact {
            base: TaintBase::Heap(HeapKey::strong(s_single)),
            fields: ch_keep,
        });
        let weak_a = Fact::of(TaintFact {
            base: TaintBase::Heap(HeapKey::weak(s_a)),
            fields: ch_p.clone(),
        });
        let weak_b = Fact::of(TaintFact {
            base: TaintBase::Heap(HeapKey::weak(s_b)),
            fields: ch_p,
        });
        assert!(!prob.is_global_channel_fact(FactId(1), &strong_killed));
        assert!(prob.is_global_channel_fact(FactId(2), &strong_unkilled));
        assert!(prob.is_global_channel_fact(FactId(3), &weak_a));
        assert!(prob.is_global_channel_fact(FactId(4), &weak_b));
    });

    let (dense, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
    let (sparse, _) = run_taint_with_sparse_for_test(&m, &cfg, true);
    assert_eq!(dense.hits.len(), 1);
    assert_eq!(sparse.hits.len(), 1);
    assert_eq!(sparse.hits[0].sink, "sink_multisite_survives");
    assert!(!sparse.hits[0].path.is_empty());
}

/// Test 2: Conduit frame elimination (`c1 -> c2 -> c3 -> reader`), unbalanced return
/// from leaf `writer(box)`, and `[source, store, load, sink]` witness path replay
/// across `Heap`, `Global`, and `ModuleVar` channels.
#[test]
fn conduit_frame_elimination_unbalanced_return_and_witness_replay() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/Wave27ConduitChannel;");
    let s_src = m.sym.intern("TAINT_CONDUIT_SRC");
    let s_secret = m.sym.intern("secret");
    let s_gchan = m.sym.intern("G_CONDUIT_CHAN");
    let s_sink_heap = m.sym.intern("sink_conduit_heap");
    let s_sink_glob = m.sym.intern("sink_conduit_glob");
    let s_sink_mod = m.sym.intern("sink_conduit_mod");
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());

    let (f_writer, b_w) = add_fn_in(&mut m, cid, "writer", FunctionKind::Function, 4);
    let p_w_box = m.functions[f_writer.index()].params[3];
    let (src_iid, v_t) = get_global(&mut m, b_w, s_src);
    let store_heap_iid = store_prop(&mut m, b_w, p_w_box, s_secret, v_t);
    let store_glob_iid = store_glob(&mut m, b_w, s_gchan, v_t);
    let (store_mod_iid, _) = push_op(
        &mut m,
        b_w,
        Op::StoreModuleVar {
            index: 0,
            value: v_t,
        },
        false,
    );
    ret(&mut m, b_w, None);

    let (f_reader, b_r) = add_fn_in(&mut m, cid, "reader", FunctionKind::Function, 4);
    let p_r_box = m.functions[f_reader.index()].params[3];
    let (load_glob_iid, v_rg) = get_global(&mut m, b_r, s_gchan);
    let sink_glob_iid = call_sink(&mut m, b_r, s_sink_glob, v_rg);
    let (load_mod_iid, v_rm) = push_op(
        &mut m,
        b_r,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::Local,
        },
        true,
    );
    let sink_mod_iid = call_sink(&mut m, b_r, s_sink_mod, v_rm);
    let (load_heap_iid, v_rh) = load_prop(&mut m, b_r, p_r_box, s_secret);
    ret(&mut m, b_r, Some(v_rh));

    let (f_c3, b_c3) = add_fn_in(&mut m, cid, "c3", FunctionKind::Function, 4);
    let p_c3 = m.functions[f_c3.index()].params[3];
    let (_, v_c3_ret) = call_direct(&mut m, b_c3, f_reader, vec![p_c3], true);
    ret(&mut m, b_c3, Some(v_c3_ret));

    let (f_c2, b_c2) = add_fn_in(&mut m, cid, "c2", FunctionKind::Function, 4);
    let p_c2 = m.functions[f_c2.index()].params[3];
    let (_, v_c2_ret) = call_direct(&mut m, b_c2, f_c3, vec![p_c2], true);
    ret(&mut m, b_c2, Some(v_c2_ret));

    let (f_c1, b_c1) = add_fn_in(&mut m, cid, "c1", FunctionKind::Function, 4);
    let p_c1 = m.functions[f_c1.index()].params[3];
    let (_, v_c1_ret) = call_direct(&mut m, b_c1, f_c2, vec![p_c1], true);
    ret(&mut m, b_c1, Some(v_c1_ret));

    let (_f_main, b_m) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_box) = alloc_obj(&mut m, b_m, c_shape);
    let _ = call_direct(&mut m, b_m, f_writer, vec![v_box], false);
    let (_, v_res) = call_direct(&mut m, b_m, f_c1, vec![v_box], true);
    let sink_heap_iid = call_sink(&mut m, b_m, s_sink_heap, v_res);
    ret(&mut m, b_m, None);

    assert!(erek_ir::verify_module(&m).is_ok());

    let cfg = mk_cfg(
        &["TAINT_CONDUIT_SRC"],
        &["sink_conduit_heap", "sink_conduit_glob", "sink_conduit_mod"],
        false,
    );
    let (dense, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
    let (sparse, res) = run_taint_with_sparse_for_test(&m, &cfg, true);
    assert_eq!(dense.hits.len(), 3);
    assert_eq!(sparse.hits.len(), 3);

    let links = ModuleLinkTable::build(&m);
    for &(node, d2) in res.reached_node_facts() {
        let Some(fid) = links.inst_func(&m, node) else {
            continue;
        };
        if [f_c1, f_c2, f_c3].contains(&fid)
            && let Some(Fact::Taint(tf)) = res.fact_by_id(d2)
        {
            assert!(
                !tf.is_state_base(),
                "conduit frame {fid:?} materialized state vertex {tf:?} at {node:?}"
            );
        }
    }

    let check_subseq = |sink_name: &str, expected: &[InstId]| {
        let hit = sparse
            .hits
            .iter()
            .find(|h| h.sink == sink_name)
            .unwrap_or_else(|| panic!("missing hit for {sink_name}"));
        let insts: Vec<InstId> = hit.path.iter().map(|s| s.inst).collect();
        let mut cur = 0usize;
        for &want in expected {
            let rel = insts[cur..]
                .iter()
                .position(|&x| x == want)
                .unwrap_or_else(|| {
                    panic!("missing {want:?} after idx {cur} in {sink_name} path: {insts:?}")
                });
            cur += rel + 1;
        }
    };
    check_subseq(
        "sink_conduit_heap",
        &[src_iid, store_heap_iid, load_heap_iid, sink_heap_iid],
    );
    check_subseq(
        "sink_conduit_glob",
        &[src_iid, store_glob_iid, load_glob_iid, sink_glob_iid],
    );
    check_subseq(
        "sink_conduit_mod",
        &[src_iid, store_mod_iid, load_mod_iid, sink_mod_iid],
    );
}

/// Test 3: Cross-harness component isolation (`Heap` local, `LexVar`, and
/// `HeapKey::Unknown` do NOT leak across `__erek_lifecycle_harness__` to unrelated `BaseView`
/// components) + steady-state global crossing + `b_entry` module-init ordering.
#[test]
fn cross_harness_component_isolation_and_module_init_order() {
    let mut m = Module::new();
    let cid_a = ClassId::new(0);
    let d_a = m.sym.intern("Lentry/src/app/pages/CompA;");
    let mut ca = ClassData::new(d_a, d_a);
    ca.role = ClassRole::ModuleRecord;
    m.classes.push(ca);
    m.add_module_record(ModuleRecord {
        name: d_a,
        owner_class: Some(cid_a),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule::default()),
    });

    let cid_b = ClassId::new(1);
    let d_b = m.sym.intern("Lentry/src/app/pages/CompB;");
    let mut cb = ClassData::new(d_b, d_b);
    cb.role = ClassRole::ModuleRecord;
    m.classes.push(cb);
    m.add_module_record(ModuleRecord {
        name: d_b,
        owner_class: Some(cid_b),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule::default()),
    });

    let s_src_a = m.sym.intern("TAINT_COMP_A");
    let s_src_early = m.sym.intern("TAINT_INIT_EARLY");
    let s_src_late = m.sym.intern("TAINT_INIT_LATE");
    let s_k = m.sym.intern("k");
    let s_shared_g = m.sym.intern("SHARED_STEADY_GLOBAL");
    let s_early_g = m.sym.intern("EARLY_TO_LATE_GLOBAL");
    let s_late_g = m.sym.intern("LATE_TO_EARLY_GLOBAL");
    let s_view_pu = m.sym.intern("BaseView");
    let s_init_render = m.sym.intern("initialRender");

    let s_sink_a_own = m.sym.intern("sink_comp_a_own");
    let s_sink_b_leak = m.sym.intern("sink_comp_b_leak");
    let s_sink_b_shared = m.sym.intern("sink_comp_b_shared");
    let s_sink_init_ok = m.sym.intern("sink_init_early_to_late");
    let s_sink_init_bad = m.sym.intern("sink_init_late_to_early");
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());
    let c_render_str = m.consts.push(Const::String(s_init_render));
    let c_one = m.consts.push(Const::Int32(1));

    let (f_ca_ctor, b_ca_ctor) = add_fn_in(&mut m, cid_a, "CompA", FunctionKind::Constructor, 3);
    let p_ca_this = m.functions[f_ca_ctor.index()].params[2];
    ret(&mut m, b_ca_ctor, Some(p_ca_this));

    let (f_ca_render, b_ca_r) =
        add_fn_in(&mut m, cid_a, "initialRender", FunctionKind::Function, 4);
    let p_ca_unk = m.functions[f_ca_render.index()].params[3];
    let (_, v_ta) = get_global(&mut m, b_ca_r, s_src_a);
    let (_, v_loc_a) = alloc_obj(&mut m, b_ca_r, c_shape);
    let _ = store_prop(&mut m, b_ca_r, v_loc_a, s_k, v_ta);
    let (_, v_loc_read) = load_prop(&mut m, b_ca_r, v_loc_a, s_k);
    let _ = call_sink(&mut m, b_ca_r, s_sink_a_own, v_loc_read);
    let _ = push_op(
        &mut m,
        b_ca_r,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 2,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_ca_r,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: v_ta,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let _ = store_prop(&mut m, b_ca_r, p_ca_unk, s_k, v_ta);
    let _ = store_glob(&mut m, b_ca_r, s_shared_g, v_ta);
    ret(&mut m, b_ca_r, None);

    let (_, b_main_a) = add_fn_in(&mut m, cid_a, "func_main_0", FunctionKind::Function, 3);
    let (_, v_vp_a) = get_global(&mut m, b_main_a, s_view_pu);
    let c_ca_ref = m.consts.push(Const::method_ref(f_ca_render));
    let mem_a = m.consts.push_array(vec![c_render_str, c_ca_ref, c_one]);
    let _ = push_op(
        &mut m,
        b_main_a,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_ca_ctor,
            heritage: Some(v_vp_a),
            members: mem_a,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (_, v_te) = get_global(&mut m, b_main_a, s_src_early);
    let _ = store_glob(&mut m, b_main_a, s_early_g, v_te);
    let (_, v_late_in_a) = get_global(&mut m, b_main_a, s_late_g);
    let _ = call_sink(&mut m, b_main_a, s_sink_init_bad, v_late_in_a);
    ret(&mut m, b_main_a, None);

    let (f_cb_ctor, b_cb_ctor) = add_fn_in(&mut m, cid_b, "CompB", FunctionKind::Constructor, 3);
    let p_cb_this = m.functions[f_cb_ctor.index()].params[2];
    ret(&mut m, b_cb_ctor, Some(p_cb_this));

    let (f_cb_render, b_cb_r) =
        add_fn_in(&mut m, cid_b, "initialRender", FunctionKind::Function, 4);
    let p_cb_unk = m.functions[f_cb_render.index()].params[3];
    let (_, v_unk_k) = load_prop(&mut m, b_cb_r, p_cb_unk, s_k);
    let _ = call_sink(&mut m, b_cb_r, s_sink_b_leak, v_unk_k);
    let (_, v_lex_b) = push_op(
        &mut m,
        b_cb_r,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let _ = call_sink(&mut m, b_cb_r, s_sink_b_leak, v_lex_b);
    let (_, v_sg_b) = get_global(&mut m, b_cb_r, s_shared_g);
    let _ = call_sink(&mut m, b_cb_r, s_sink_b_shared, v_sg_b);
    ret(&mut m, b_cb_r, None);

    let (_, b_main_b) = add_fn_in(&mut m, cid_b, "func_main_0", FunctionKind::Function, 3);
    let (_, v_vp_b) = get_global(&mut m, b_main_b, s_view_pu);
    let c_cb_ref = m.consts.push(Const::method_ref(f_cb_render));
    let mem_b = m.consts.push_array(vec![c_render_str, c_cb_ref, c_one]);
    let _ = push_op(
        &mut m,
        b_main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_cb_ctor,
            heritage: Some(v_vp_b),
            members: mem_b,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (_, v_early_in_b) = get_global(&mut m, b_main_b, s_early_g);
    let _ = call_sink(&mut m, b_main_b, s_sink_init_ok, v_early_in_b);
    let (_, v_tl) = get_global(&mut m, b_main_b, s_src_late);
    let _ = store_glob(&mut m, b_main_b, s_late_g, v_tl);
    ret(&mut m, b_main_b, None);

    assert!(erek_ir::verify_module(&m).is_ok());

    let cfg = mk_cfg(
        &["TAINT_COMP_A", "TAINT_INIT_EARLY", "TAINT_INIT_LATE"],
        &[
            "sink_comp_a_own",
            "sink_comp_b_leak",
            "sink_comp_b_shared",
            "sink_init_early_to_late",
            "sink_init_late_to_early",
        ],
        true,
    );

    let (dense, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
    let (sparse, _) = run_taint_with_sparse_for_test(&m, &cfg, true);
    assert_eq!(dense.hits.len(), sparse.hits.len());

    let hit_sinks: Vec<&str> = sparse.hits.iter().map(|h| h.sink.as_str()).collect();
    assert!(hit_sinks.contains(&"sink_comp_a_own"), "{hit_sinks:?}");
    assert!(hit_sinks.contains(&"sink_comp_b_shared"), "{hit_sinks:?}");
    assert!(
        hit_sinks.contains(&"sink_init_early_to_late"),
        "{hit_sinks:?}"
    );
    assert!(
        !hit_sinks.contains(&"sink_comp_b_leak"),
        "CompA local Heap/LexVar/Unknown must never leak across harness to CompB: {hit_sinks:?}"
    );
    assert!(
        !hit_sinks.contains(&"sink_init_late_to_early"),
        "Later func_main_0 init write must not flow backward to earlier func_main_0 reader: {hit_sinks:?}"
    );
}

/// Test 4: Large cyclic store SCC (`300 > 256` concrete sites across 3 tiers
/// `a.f = b; b.g = c; c.h = a`) converges to canonical 2-element `[key, AnyDynamic]`
/// chains (`fields.len() <= 2`) without length-3/4/5/6/7 combinatorics while retaining
/// `100%` sink recall.
#[test]
fn large_cyclic_store_scc_over_256_sites_collapses_chains() {
    const TIER: usize = 100;
    let (mut m, cid) = mk_esm_module("Lentry/src/app/Wave27Large300SiteCycle;");
    let s_src = m.sym.intern("TAINT_300_SRC");
    let s_f = m.sym.intern("f");
    let s_g = m.sym.intern("g");
    let s_h = m.sym.intern("h");
    let s_leaf = m.sym.intern("leaf");
    let s_json = m.sym.intern("JSON");
    let s_stringify = m.sym.intern("stringify");
    let s_sink_chain = m.sym.intern("sink_300_chain");
    let s_sink_json = m.sym.intern("sink_300_json");
    let c_shape: ConstId = m.consts.push_object(Vec::new(), Vec::new());

    let (f_step, b_st) = add_fn_in(&mut m, cid, "stepCycle", FunctionKind::Function, 6);
    let (pa, pb, pc) = (
        m.functions[f_step.index()].params[3],
        m.functions[f_step.index()].params[4],
        m.functions[f_step.index()].params[5],
    );
    let _ = store_prop(&mut m, b_st, pa, s_f, pb);
    let _ = store_prop(&mut m, b_st, pb, s_g, pc);
    let _ = store_prop(&mut m, b_st, pc, s_h, pa);
    ret(&mut m, b_st, None);

    let (f_main, b_m) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let s_loop_cond = m.sym.intern("LOOP_300_COND");
    let mut a_vals = Vec::with_capacity(TIER);
    let mut b_vals = Vec::with_capacity(TIER);
    let mut c_vals = Vec::with_capacity(TIER);
    let mut a_sites = Vec::with_capacity(TIER);
    let mut c_sites = Vec::with_capacity(TIER);
    for _ in 0..TIER {
        let (sa, va) = alloc_obj(&mut m, b_m, c_shape);
        let (_, vb) = alloc_obj(&mut m, b_m, c_shape);
        let (sc, vc) = alloc_obj(&mut m, b_m, c_shape);
        a_sites.push(sa);
        c_sites.push(sc);
        a_vals.push(va);
        b_vals.push(vb);
        c_vals.push(vc);
    }

    let (_, v_t) = get_global(&mut m, b_m, s_src);
    let (_, v_lcond) = get_global(&mut m, b_m, s_loop_cond);
    let _ = store_prop(&mut m, b_m, a_vals[0], s_leaf, v_t);
    let (b_loop, b_after) = (add_block(&mut m, f_main), add_block(&mut m, f_main));
    br_to(&mut m, b_m, b_loop);
    for i in (0..TIER).rev() {
        let _ = store_prop(&mut m, b_loop, c_vals[i], s_h, a_vals[(i + 1) % TIER]);
        let _ = store_prop(&mut m, b_loop, b_vals[i], s_g, c_vals[i]);
        let _ = store_prop(&mut m, b_loop, a_vals[i], s_f, b_vals[i]);
    }
    for ((&av, &bv), &cv) in a_vals.iter().zip(&b_vals).zip(&c_vals).take(4) {
        let _ = call_direct(&mut m, b_loop, f_step, vec![av, bv, cv], false);
    }
    cond_br(&mut m, b_loop, v_lcond, b_loop, b_after);

    let (_, t_f) = load_prop(&mut m, b_after, a_vals[TIER - 1], s_f);
    let (_, t_fg) = load_prop(&mut m, b_after, t_f, s_g);
    let (_, t_fgh) = load_prop(&mut m, b_after, t_fg, s_h);
    let (_, t_leaf) = load_prop(&mut m, b_after, t_fgh, s_leaf);
    let _ = call_sink(&mut m, b_after, s_sink_chain, t_leaf);

    let (_, v_json) = get_global(&mut m, b_after, s_json);
    let (_, v_str_fn) = load_prop(&mut m, b_after, v_json, s_stringify);
    let (_, v_ser) = push_op(
        &mut m,
        b_after,
        Op::Call {
            callee: v_str_fn,
            this: Some(v_json),
            args: vec![c_vals[3]],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let _ = call_sink(&mut m, b_after, s_sink_json, v_ser);
    ret(&mut m, b_after, None);

    assert!(erek_ir::verify_module(&m).is_ok());

    let mut cfg = mk_cfg(
        &["TAINT_300_SRC"],
        &["sink_300_chain", "sink_300_json"],
        false,
    );
    cfg.max_field_chain = 7;

    with_prob(&m, &cfg, |prob| {
        assert!(prob.in_same_store_cycle(a_sites[0], c_sites[TIER - 1]));
    });

    let (sparse, res) = run_taint_with_sparse_for_test(&m, &cfg, true);
    assert!(sparse.hits.iter().any(|h| h.sink == "sink_300_chain"));
    assert!(sparse.hits.iter().any(|h| h.sink == "sink_300_json"));

    let check_fact = |f: &Fact| {
        if let Fact::Taint(tf) = f
            && let TaintBase::Heap(hk) = tf.base
        {
            assert!(hk.len() <= 1);
            assert!(
                tf.fields.len() <= 2,
                "300-site cyclic store SCC must collapse Heap chains to len <= 2, got {tf:?}"
            );
        }
    };
    for &(_, d2) in res.reached_node_facts() {
        if let Some(f) = res.fact_by_id(d2) {
            check_fact(f);
        }
    }
    for &(d2, _) in res.global_origins() {
        if let Some(f) = res.fact_by_id(d2) {
            check_fact(f);
        }
    }
}

/// Test 5 (Wave 28): `BaseView` `declareWatch` / `ForEach` / `observeComponentCreation2`
/// custom-call gating (verifying `observeComponentCreation2` is NOT falsely seeded as a
/// direct heap observer), `GlobalStore` heap-object channel reads via
/// `for_each_channel_write_heap_site`, and `FieldKey::AnyIndex` unknown-escaped array
/// reader separation (`unk[0]` / `unk."0"` hit while `unk.unrelatedMeta` stays clean).
#[test]
fn reactive_custom_calls_global_store_heap_and_any_index_channel() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/pages/Wave28ReactiveChannel;");
    let s_src = m.sym.intern("TAINT_WAVE28");
    let s_view_pu = m.sym.intern("BaseView");
    let s_app_storage = m.sym.intern("GlobalStore");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_foreach_upd = m.sym.intern("forEachUpdateFunction");
    let s_create = m.sym.intern("create");
    let s_obs_comp = m.sym.intern("observeComponentCreation2");
    let s_decl_watch = m.sym.intern("declareWatch");
    let s_init_render = m.sym.intern("initialRender");
    let s_on_watch = m.sym.intern("onItemWatch");
    let s_item = m.sym.intern("item");
    let s_secret = m.sym.intern("secret");
    let s_shared_k = m.sym.intern("sharedCard");
    let s_zero_prop = m.sym.intern("0");
    let s_unrel = m.sym.intern("unrelatedMeta");
    let s_host_esc = m.sym.intern("hostEscape");
    let s_get_host_arr = m.sym.intern("getHostArr");
    let s_sink_watch = m.sym.intern("sink_w28_watch");
    let s_sink_fe = m.sym.intern("sink_w28_foreach");
    let s_sink_storage = m.sym.intern("sink_w28_storage_heap");
    let s_sink_idx = m.sym.intern("sink_w28_any_idx");
    let s_sink_named0 = m.sym.intern("sink_w28_any_named0");
    let s_sink_unrel = m.sym.intern("sink_w28_unrel");

    let c_shape = m.consts.push_object(Vec::new(), Vec::new());
    let c_empty_arr = m.consts.push(Const::ArrayLiteral(Vec::new()));
    let c_zero = m.consts.push(Const::Int32(0));
    let c_two = m.consts.push(Const::Int32(2));
    let c_item_s = m.consts.push(Const::String(s_item));
    let c_watch_s = m.consts.push(Const::String(s_on_watch));
    let c_render_s = m.consts.push(Const::String(s_init_render));
    let c_shared_s = m.consts.push(Const::String(s_shared_k));

    // `@Watch` method `onItemWatch(this, propName)`: reads `this.item.secret` -> `sink_w28_watch`.
    let (f_watch, b_w) = add_fn_in(&mut m, cid, "onItemWatch", FunctionKind::Function, 4);
    let p_w_this = m.functions[f_watch.index()].params[2];
    let (_, w_item) = load_prop(&mut m, b_w, p_w_this, s_item);
    let (_, w_sec) = load_prop(&mut m, b_w, w_item, s_secret);
    let _ = call_sink(&mut m, b_w, s_sink_watch, w_sec);
    ret(&mut m, b_w, None);

    // `ForEach` item generator `(el, index) => sink_w28_foreach(el)`.
    let (f_fe_gen, b_fg) = add_fn_in(&mut m, cid, "feGen", FunctionKind::Arrow, 5);
    let p_fg_el = m.functions[f_fe_gen.index()].params[3];
    let _ = call_sink(&mut m, b_fg, s_sink_fe, p_fg_el);
    ret(&mut m, b_fg, None);

    // `observeComponentCreation2` render closure `(elmtId, isInitialRender) => { this.forEachUpdateFunction(...) }`.
    let (f_rc, b_rc) = add_fn_in(&mut m, cid, "renderRow", FunctionKind::Arrow, 5);
    let (_, v_rc_this) = push_op(
        &mut m,
        b_rc,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let (_, rc_taint) = get_global(&mut m, b_rc, s_src);
    let (_, rc_arr) = push_op(
        &mut m,
        b_rc,
        Op::AllocArray {
            shape: Some(c_empty_arr),
        },
        true,
    );
    let (_, rc_z) = push_op(&mut m, b_rc, Op::LoadConst(c_zero), true);
    let _ = push_op(
        &mut m,
        b_rc,
        Op::StorePropIdx {
            object: rc_arr,
            index: rc_z,
            value: rc_taint,
        },
        false,
    );
    let (_, v_fg_clo) = push_op(
        &mut m,
        b_rc,
        Op::DefineFunc {
            body: f_fe_gen,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let (_, fn_fe_upd) = load_prop(&mut m, b_rc, v_rc_this, s_foreach_upd);
    let (fe_upd_iid, _) = push_op(
        &mut m,
        b_rc,
        Op::Call {
            callee: fn_fe_upd,
            this: Some(v_rc_this),
            args: vec![rc_z, rc_arr, v_fg_clo],
            kind: CallKind::Dynamic,
        },
        false,
    );
    ret(&mut m, b_rc, None);

    // `BaseView` constructor registering `this.declareWatch("item", this.onItemWatch)`.
    let (f_ctor, b_ctor) = add_fn_in(&mut m, cid, "Wave28Comp", FunctionKind::Constructor, 3);
    m.functions[f_ctor.index()].modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    let p_c_this = m.functions[f_ctor.index()].params[2];
    let (_, v_t0) = get_global(&mut m, b_ctor, s_src);
    let (_, v_item_obj) = alloc_obj(&mut m, b_ctor, c_shape);
    let _ = store_prop(&mut m, b_ctor, v_item_obj, s_secret, v_t0);
    let _ = store_prop(&mut m, b_ctor, p_c_this, s_item, v_item_obj);
    let (_, fn_dw) = load_prop(&mut m, b_ctor, p_c_this, s_decl_watch);
    let (_, v_item_k) = push_op(&mut m, b_ctor, Op::LoadConst(c_item_s), true);
    let (_, fn_ow) = load_prop(&mut m, b_ctor, p_c_this, s_on_watch);
    let (dw_iid, _) = push_op(
        &mut m,
        b_ctor,
        Op::Call {
            callee: fn_dw,
            this: Some(p_c_this),
            args: vec![v_item_k, fn_ow],
            kind: CallKind::Dynamic,
        },
        false,
    );
    ret(&mut m, b_ctor, None);

    // `initialRender(this)`: captures `this` into lex slot 0 and calls `this.observeComponentCreation2(renderRow, BaseView)`.
    let (f_render, b_r) = add_fn_in(&mut m, cid, "initialRender", FunctionKind::Function, 3);
    let p_r_this = m.functions[f_render.index()].params[2];
    let _ = push_op(
        &mut m,
        b_r,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_r,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: p_r_this,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let (_, fn_occ) = load_prop(&mut m, b_r, p_r_this, s_obs_comp);
    let (_, v_rc_clo) = push_op(
        &mut m,
        b_r,
        Op::DefineFunc {
            body: f_rc,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let (_, v_vp_dummy) = get_global(&mut m, b_r, s_view_pu);
    let occ_call_iid = push_op(
        &mut m,
        b_r,
        Op::Call {
            callee: fn_occ,
            this: Some(p_r_this),
            args: vec![v_rc_clo, v_vp_dummy],
            kind: CallKind::Dynamic,
        },
        false,
    )
    .0;
    ret(&mut m, b_r, None);

    // `func_main_0`: Define & mount `Wave28Comp extends BaseView`, test `GlobalStore` heap-object read
    // (`obj = {}; GlobalStore.setOrCreate("sharedCard", obj); obj.secret = TAINT; got = GlobalStore.get("sharedCard"); sink(got.secret)`),
    // and test escaped `AnyIndex` array (`esc = []; esc[0] = TAINT; hostEscape(esc); unk = getHostArr()`).
    let (f_main_m, b_m) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_vp) = get_global(&mut m, b_m, s_view_pu);
    let c_w_ref = m.consts.push(Const::method_ref(f_watch));
    let c_r_ref = m.consts.push(Const::method_ref(f_render));
    let mem = m.consts.push_array(vec![
        c_watch_s, c_w_ref, c_two, c_render_s, c_r_ref, c_two, c_two,
    ]);
    let (_, v_view_cls) = push_op(
        &mut m,
        b_m,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_ctor,
            heritage: Some(v_vp),
            members: mem,
            member_attrs: Vec::new(),
            count: 2,
        })),
        true,
    );
    let (_, v_view_inst) = push_op(
        &mut m,
        b_m,
        Op::Call {
            callee: v_view_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let (_, fn_vp_create) = load_prop(&mut m, b_m, v_vp, s_create);
    let _ = push_op(
        &mut m,
        b_m,
        Op::Call {
            callee: fn_vp_create,
            this: Some(v_vp),
            args: vec![v_view_inst],
            kind: CallKind::Dynamic,
        },
        false,
    );

    let (_, v_tm) = get_global(&mut m, b_m, s_src);
    let (card_site, v_card) = alloc_obj(&mut m, b_m, c_shape);
    let (_, v_as) = get_global(&mut m, b_m, s_app_storage);
    let (_, fn_soc) = load_prop(&mut m, b_m, v_as, s_set_or_create);
    let (_, v_sk) = push_op(&mut m, b_m, Op::LoadConst(c_shared_s), true);
    let (soc_iid, _) = push_op(
        &mut m,
        b_m,
        Op::Call {
            callee: fn_soc,
            this: Some(v_as),
            args: vec![v_sk, v_card],
            kind: CallKind::Dynamic,
        },
        false,
    );
    // Post-registration heap mutation on `v_card`: routed via `Heap(card_site).[secret]`
    // and matched at `GlobalStore.get("sharedCard")` via `for_each_channel_write_heap_site`!
    let _ = store_prop(&mut m, b_m, v_card, s_secret, v_tm);
    let (_, fn_get) = load_prop(&mut m, b_m, v_as, s_get);
    let (get_card_iid, v_got_card) = push_op(
        &mut m,
        b_m,
        Op::Call {
            callee: fn_get,
            this: Some(v_as),
            args: vec![v_sk],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (_, v_got_sec) = load_prop(&mut m, b_m, v_got_card, s_secret);
    let _ = call_sink(&mut m, b_m, s_sink_storage, v_got_sec);

    // Escaped `AnyIndex` array:
    let (esc_arr_site, v_esc_arr) = push_op(
        &mut m,
        b_m,
        Op::AllocArray {
            shape: Some(c_empty_arr),
        },
        true,
    );
    let (_, v_idx0) = push_op(&mut m, b_m, Op::LoadConst(c_zero), true);
    let _ = push_op(
        &mut m,
        b_m,
        Op::StorePropIdx {
            object: v_esc_arr,
            index: v_idx0,
            value: v_tm,
        },
        false,
    );
    let (_, fn_esc) = get_global(&mut m, b_m, s_host_esc);
    let _ = push_op(
        &mut m,
        b_m,
        Op::Call {
            callee: fn_esc,
            this: None,
            args: vec![v_esc_arr],
            kind: CallKind::Direct,
        },
        false,
    );
    let (_, fn_get_unk) = get_global(&mut m, b_m, s_get_host_arr);
    let (_, v_unk) = push_op(
        &mut m,
        b_m,
        Op::Call {
            callee: fn_get_unk,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, v_u_idx) = push_op(
        &mut m,
        b_m,
        Op::LoadPropIdx {
            object: v_unk,
            index: v_idx0,
        },
        true,
    );
    let (_, v_u_named0) = load_prop(&mut m, b_m, v_unk, s_zero_prop);
    let (_, v_u_unrel) = load_prop(&mut m, b_m, v_unk, s_unrel);
    let _ = call_sink(&mut m, b_m, s_sink_idx, v_u_idx);
    let _ = call_sink(&mut m, b_m, s_sink_named0, v_u_named0);
    let _ = call_sink(&mut m, b_m, s_sink_unrel, v_u_unrel);
    ret(&mut m, b_m, None);

    assert!(erek_ir::verify_module(&m).is_ok());

    let mut cfg = mk_cfg(
        &["TAINT_WAVE28"],
        &[
            "sink_w28_watch",
            "sink_w28_foreach",
            "sink_w28_storage_heap",
            "sink_w28_any_idx",
            "sink_w28_any_named0",
            "sink_w28_unrel",
        ],
        true,
    );
    let card_sym =
        crate::reactive::channel_sym(crate::reactive::ChannelDomain::DOMAIN_0, s_shared_k);
    cfg.platform_model = Some(
        crate::platform::test_support::TestHostModel::new()
            .with_reactive_model(move |_m, _links, rm| {
                use erek_analysis::callgraph::reactive::{
                    ChannelApiCall, DeclareWatchCall, ViewRenderCall,
                };
                rm.declare_watch_calls.insert(
                    dw_iid,
                    DeclareWatchCall {
                        recv: p_c_this,
                        cb: fn_ow,
                    },
                );
                rm.view_render_calls.insert(
                    occ_call_iid,
                    ViewRenderCall::ObserveComponent {
                        cb: v_rc_clo,
                        view_class: Some(v_vp_dummy),
                    },
                );
                rm.view_render_calls.insert(
                    fe_upd_iid,
                    ViewRenderCall::ForEachUpdate {
                        arr: rc_arr,
                        generators: Box::new([v_fg_clo]),
                    },
                );
                rm.channel_api_calls.insert(
                    soc_iid,
                    ChannelApiCall::Write {
                        domain: crate::reactive::ChannelDomain::DOMAIN_0,
                        key: Some(s_shared_k),
                        value: v_card,
                    },
                );
                rm.channel_api_calls.insert(
                    get_card_iid,
                    ChannelApiCall::Read {
                        domain: crate::reactive::ChannelDomain::DOMAIN_0,
                        key: Some(s_shared_k),
                    },
                );
                rm.all_channel_writer_funcs[0] = Box::new([f_main_m]);
                rm.channel_writer_funcs_by_key[0].insert(s_shared_k, Box::new([f_main_m]));
                rm.channel_write_site_count[0] = 1;
            })
            .with_taint(move |_ctx, idx| {
                idx.channel_write_calls
                    .insert(soc_iid, vec![(card_sym, v_card)]);
                idx.channel_value_operands.push((card_sym, soc_iid, v_card));
                idx.channel_read_calls.insert(get_card_iid, card_sym);
                idx.channel_global_readers.push((card_sym, f_main_m));
            })
            .with_view_edges(move |_ctx, idx, gap_edges| {
                idx.declare_watch_calls.insert(
                    dw_iid,
                    crate::reactive::DeclareWatchInfo {
                        recv_this: p_c_this,
                        prop_arg: v_item_k,
                        watch_funcs: vec![f_watch],
                    },
                );
                idx.render_closure_calls.insert(
                    occ_call_iid,
                    crate::reactive::RenderClosureInfo {
                        kind: crate::reactive::RenderClosureKind::ObserveComponent,
                        cb_funcs: vec![f_rc],
                    },
                );
                idx.foreach_update_calls.insert(
                    fe_upd_iid,
                    crate::reactive::ForEachUpdateInfo {
                        arr: rc_arr,
                        gen_funcs: vec![f_fe_gen],
                    },
                );
                gap_edges.entry(dw_iid).or_default().push(f_watch);
                gap_edges.entry(occ_call_iid).or_default().push(f_rc);
                gap_edges.entry(fe_upd_iid).or_default().push(f_fe_gen);
            })
            .into_arc(),
    );

    let (dense, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
    let (sparse, res) = run_taint_with_sparse_for_test(&m, &cfg, true);

    for want in [
        "sink_w28_watch",
        "sink_w28_foreach",
        "sink_w28_storage_heap",
        "sink_w28_any_idx",
        "sink_w28_any_named0",
    ] {
        assert!(
            sparse
                .hits
                .iter()
                .any(|h| h.sink == want && !h.path.is_empty()),
            "expected hit with non-empty path on {want}, got {:?}",
            sparse.hits
        );
        assert!(
            dense.hits.iter().any(|h| h.sink == want),
            "expected dense hit on {want}, got {:?}",
            dense.hits
        );
    }
    assert!(
        !sparse.hits.iter().any(|h| h.sink == "sink_w28_unrel"),
        "AnyIndex array taint must NOT taint unrelated named property unk.unrelatedMeta: {:?}",
        sparse.hits
    );

    // Verify `observeComponentCreation2` was NOT materialized with global heap facts
    // (`card_site` / `esc_arr_site`) on `FactoredGraph`!
    assert!(
        !res.reached_node_facts().iter().any(|&(node, fid)| {
            node == occ_call_iid
                && matches!(
                    res.fact_by_id(fid),
                    Some(Fact::Taint(tf))
                        if matches!(
                            tf.base,
                            TaintBase::Heap(HeapKey::Site { site, .. })
                                if site == card_site || site == esc_arr_site
                        )
                )
        }),
        "observeComponentCreation2 must not materialize unrelated GlobalLane Heap facts"
    );
}

#[test]
fn escaped_site_wildcard_projection_deduplicates_unknown_readers_and_preserves_replay() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/Wave29WildcardProjection;");
    let s_src = m.sym.intern("TAINT_W29_SRC");
    let s_secret = m.sym.intern("secret");
    let s_host_esc = m.sym.intern("hostEscape");
    let s_get_unk = m.sym.intern("getHostObj");
    let s_sink_unk = m.sym.intern("sink_w29_unk");
    let s_sink_conc = m.sym.intern("sink_w29_conc");
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());

    let (f_pub, b_pub) = add_fn_in(&mut m, cid, "publishMany", FunctionKind::Function, 3);
    let (_, v_t) = get_global(&mut m, b_pub, s_src);
    let (_, fn_esc) = get_global(&mut m, b_pub, s_host_esc);
    let mut esc_sites = Vec::new();
    let mut first_obj = ValueId::new(0);
    for idx in 0..24 {
        let (site, v_obj) = alloc_obj(&mut m, b_pub, c_shape);
        if idx == 0 {
            first_obj = v_obj;
        }
        esc_sites.push(site);
        let _ = store_prop(&mut m, b_pub, v_obj, s_secret, v_t);
        let _ = push_op(
            &mut m,
            b_pub,
            Op::Call {
                callee: fn_esc,
                this: None,
                args: vec![v_obj],
                kind: CallKind::Direct,
            },
            false,
        );
    }
    ret(&mut m, b_pub, Some(first_obj));

    let (f_read, b_read) = add_fn_in(&mut m, cid, "readUnk", FunctionKind::Function, 3);
    let (_, fn_gu) = get_global(&mut m, b_read, s_get_unk);
    let (_, v_unk) = push_op(
        &mut m,
        b_read,
        Op::Call {
            callee: fn_gu,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let (load_unk_iid, v_u_sec) = load_prop(&mut m, b_read, v_unk, s_secret);
    let _ = call_sink(&mut m, b_read, s_sink_unk, v_u_sec);
    ret(&mut m, b_read, None);

    let (_, b_m) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_ret0) = call_direct(&mut m, b_m, f_pub, Vec::new(), true);
    let _ = call_direct(&mut m, b_m, f_read, Vec::new(), false);
    let (_, v_c_sec) = load_prop(&mut m, b_m, v_ret0, s_secret);
    let _ = call_sink(&mut m, b_m, s_sink_conc, v_c_sec);
    ret(&mut m, b_m, None);

    assert!(erek_ir::verify_module(&m).is_ok());
    let cfg = mk_cfg(
        &["TAINT_W29_SRC"],
        &["sink_w29_unk", "sink_w29_conc"],
        false,
    );
    let (dense, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
    let (sparse, res) = run_taint_with_sparse_for_test(&m, &cfg, true);
    assert_eq!(dense.hits.len(), 2);
    assert_eq!(sparse.hits.len(), 2);
    for h in &sparse.hits {
        assert!(h.path.len() >= 4, "expected full witness path, got {h:?}");
    }

    let heap_facts_at_unk_load: Vec<InstId> = res
        .reached_node_facts()
        .iter()
        .filter_map(|&(node, fid)| {
            (node == load_unk_iid)
                .then(|| res.fact_by_id(fid))
                .flatten()
                .and_then(|f| match f {
                    Fact::Taint(tf) => match tf.base {
                        TaintBase::Heap(HeapKey::Site { site, .. }) => Some(site),
                        _ => None,
                    },
                    Fact::Zero => None,
                })
        })
        .collect();
    assert_eq!(
        heap_facts_at_unk_load,
        vec![super::channel::ESCAPED_SITE_WILDCARD_ID],
        "24 escaped sites must factor onto a single ESCAPED_SITE_WILDCARD_ID vertex at load_unk_iid"
    );
}

struct Wave35Fixture {
    module: Module,
    s_g_chan: Sym,
    s_secret: Sym,
    f_shared_reader: FuncId,
    pub_early_iid: InstId,
    pub_late_iid: InstId,
    shared_load_iids: Vec<InstId>,
    unk_dyn_load_iid: InstId,
}

fn build_wave35_multi_root_fixture() -> Wave35Fixture {
    let mut m = Module::new();
    for desc in [
        "Lentry/src/app/pages/W35CompA;",
        "Lentry/src/app/pages/W35CompB;",
        "Lentry/src/app/pages/W35CompC;",
    ] {
        let d = m.sym.intern(desc);
        let cid = ClassId::new(m.classes.len() as u32);
        let mut cd = ClassData::new(d, d);
        cd.role = ClassRole::ModuleRecord;
        m.classes.push(cd);
        m.add_module_record(ModuleRecord {
            name: d,
            owner_class: Some(cid),
            entry_func: None,
            kind: ModuleRecordKind::Esm(EsModule::default()),
        });
    }
    let (cid_a, cid_b, cid_c) = (ClassId::new(0), ClassId::new(1), ClassId::new(2));
    let s_src_early = m.sym.intern("TAINT_W35_EARLY");
    let s_src_late = m.sym.intern("TAINT_W35_LATE");
    let s_g_chan = m.sym.intern("G_W35_CHAN");
    let s_g_late_only = m.sym.intern("G_W35_LATE_ONLY");
    let s_g_esc_bridge = m.sym.intern("G_W35_ESC_BRIDGE");
    let s_secret = m.sym.intern("secret");
    let s_host_esc = m.sym.intern("hostEscape");
    let s_get_unk = m.sym.intern("getHostObj");
    let s_view_pu = m.sym.intern("BaseView");
    let s_init_render = m.sym.intern("initialRender");
    let s_sink_early = m.sym.intern("sink_w35_early_unbal");
    let s_sink_unk = m.sym.intern("sink_w35_unk_wild");
    let s_sink_steady = m.sym.intern("sink_w35_steady");
    let s_sink_bad = m.sym.intern("sink_w35_late_to_early_bad");
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());
    let c_render_str = m.consts.push(Const::String(s_init_render));
    let c_one = m.consts.push(Const::Int32(1));

    let (f_shared_reader, b_sr) =
        add_fn_in(&mut m, cid_b, "sharedReader", FunctionKind::Function, 3);
    let mut shared_load_iids = Vec::with_capacity(36);
    let mut last_sr = ValueId::new(0);
    for _ in 0..36 {
        let (liid, vg) = get_global(&mut m, b_sr, s_g_chan);
        shared_load_iids.push(liid);
        last_sr = vg;
    }
    ret(&mut m, b_sr, Some(last_sr));

    let (f_late_reader, b_lr) =
        add_fn_in(&mut m, cid_b, "lateOnlyReader", FunctionKind::Function, 3);
    let mut last_lr = ValueId::new(0);
    for _ in 0..36 {
        let (_, vg) = get_global(&mut m, b_lr, s_g_late_only);
        last_lr = vg;
    }
    ret(&mut m, b_lr, Some(last_lr));

    let (f_hop4, b_h4) = add_fn_in(&mut m, cid_a, "hop4", FunctionKind::Function, 4);
    let p_h4 = m.functions[f_hop4.index()].params[3];
    let pub_early_iid = store_glob(&mut m, b_h4, s_g_chan, p_h4);
    let (_, v_esc_a) = alloc_obj(&mut m, b_h4, c_shape);
    let _ = store_prop(&mut m, b_h4, v_esc_a, s_secret, p_h4);
    let _ = store_glob(&mut m, b_h4, s_g_esc_bridge, v_esc_a);
    let (_, fn_esc_a) = get_global(&mut m, b_h4, s_host_esc);
    let _ = push_op(
        &mut m,
        b_h4,
        Op::Call {
            callee: fn_esc_a,
            this: None,
            args: vec![v_esc_a],
            kind: CallKind::Direct,
        },
        false,
    );
    ret(&mut m, b_h4, None);
    let mut next_hop = f_hop4;
    for hop_name in ["hop3", "hop2", "hop1"] {
        let (fh, bh) = add_fn_in(&mut m, cid_a, hop_name, FunctionKind::Function, 4);
        let ph = m.functions[fh.index()].params[3];
        let _ = call_direct(&mut m, bh, next_hop, vec![ph], false);
        ret(&mut m, bh, None);
        next_hop = fh;
    }
    let (_, b_ma) = add_fn_in(&mut m, cid_a, "func_main_0", FunctionKind::Function, 3);
    let (_, v_te) = get_global(&mut m, b_ma, s_src_early);
    let _ = call_direct(&mut m, b_ma, next_hop, vec![v_te], false);
    ret(&mut m, b_ma, None);

    let (f_cb_ctor, b_cb_c) = add_fn_in(&mut m, cid_b, "W35CompB", FunctionKind::Constructor, 3);
    let p_cb_this = m.functions[f_cb_ctor.index()].params[2];
    ret(&mut m, b_cb_c, Some(p_cb_this));
    let (f_cb_render, b_cb_r) =
        add_fn_in(&mut m, cid_b, "initialRender", FunctionKind::Function, 4);
    let p_dyn_k = m.functions[f_cb_render.index()].params[3];
    let _ = get_global(&mut m, b_cb_r, s_g_esc_bridge);
    let (_, fn_gu) = get_global(&mut m, b_cb_r, s_get_unk);
    let (_, v_unk) = push_op(
        &mut m,
        b_cb_r,
        Op::Call {
            callee: fn_gu,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let (unk_dyn_load_iid, v_ud) = push_op(
        &mut m,
        b_cb_r,
        Op::LoadPropDyn {
            object: v_unk,
            key: p_dyn_k,
        },
        true,
    );
    let _ = call_sink(&mut m, b_cb_r, s_sink_unk, v_ud);
    ret(&mut m, b_cb_r, None);

    let (_, b_mb) = add_fn_in(&mut m, cid_b, "func_main_0", FunctionKind::Function, 3);
    let (_, v_vp_b) = get_global(&mut m, b_mb, s_view_pu);
    let c_cb_ref = m.consts.push(Const::method_ref(f_cb_render));
    let mem_b = m.consts.push_array(vec![c_render_str, c_cb_ref, c_one]);
    let _ = push_op(
        &mut m,
        b_mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_cb_ctor,
            heritage: Some(v_vp_b),
            members: mem_b,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (_, v_sr_b) = call_direct(&mut m, b_mb, f_shared_reader, Vec::new(), true);
    let _ = call_sink(&mut m, b_mb, s_sink_early, v_sr_b);
    let (_, v_lr_b) = call_direct(&mut m, b_mb, f_late_reader, Vec::new(), true);
    let _ = call_sink(&mut m, b_mb, s_sink_bad, v_lr_b);
    ret(&mut m, b_mb, None);

    let (f_cc_ctor, b_cc_c) = add_fn_in(&mut m, cid_c, "W35CompC", FunctionKind::Constructor, 3);
    let p_cc_this = m.functions[f_cc_ctor.index()].params[2];
    ret(&mut m, b_cc_c, Some(p_cc_this));
    let (f_cc_render, b_cc_r) =
        add_fn_in(&mut m, cid_c, "initialRender", FunctionKind::Function, 3);
    let (_, v_tl) = get_global(&mut m, b_cc_r, s_src_late);
    let pub_late_iid = store_glob(&mut m, b_cc_r, s_g_chan, v_tl);
    let _ = store_glob(&mut m, b_cc_r, s_g_late_only, v_tl);
    let (_, v_esc_c) = alloc_obj(&mut m, b_cc_r, c_shape);
    let _ = store_prop(&mut m, b_cc_r, v_esc_c, s_secret, v_tl);
    let _ = store_glob(&mut m, b_cc_r, s_g_esc_bridge, v_esc_c);
    let (_, fn_esc_c) = get_global(&mut m, b_cc_r, s_host_esc);
    let _ = push_op(
        &mut m,
        b_cc_r,
        Op::Call {
            callee: fn_esc_c,
            this: None,
            args: vec![v_esc_c],
            kind: CallKind::Direct,
        },
        false,
    );
    let (_, v_sr_c) = call_direct(&mut m, b_cc_r, f_shared_reader, Vec::new(), true);
    let _ = call_sink(&mut m, b_cc_r, s_sink_steady, v_sr_c);
    let (_, v_lr_c) = call_direct(&mut m, b_cc_r, f_late_reader, Vec::new(), true);
    let _ = call_sink(&mut m, b_cc_r, s_sink_steady, v_lr_c);
    ret(&mut m, b_cc_r, None);

    let (_, b_mc) = add_fn_in(&mut m, cid_c, "func_main_0", FunctionKind::Function, 3);
    let (_, v_vp_c) = get_global(&mut m, b_mc, s_view_pu);
    let c_cc_ref = m.consts.push(Const::method_ref(f_cc_render));
    let mem_c = m.consts.push_array(vec![c_render_str, c_cc_ref, c_one]);
    let _ = push_op(
        &mut m,
        b_mc,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_cc_ctor,
            heritage: Some(v_vp_c),
            members: mem_c,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    ret(&mut m, b_mc, None);

    Wave35Fixture {
        module: m,
        s_g_chan,
        s_secret,
        f_shared_reader,
        pub_early_iid,
        pub_late_iid,
        shared_load_iids,
        unk_dyn_load_iid,
    }
}

#[test]
fn u_unk_cyclic_store_chain_canonicalizes_unknown_and_concrete_cycles() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/Wave29UnkCycle;");
    let s_src = m.sym.intern("TAINT_W29_CYC");
    let s_cond = m.sym.intern("W29_CYC_COND");
    let s_host_esc = m.sym.intern("hostEscape");
    let s_get_unk = m.sym.intern("getHostObj");
    let s_a = m.sym.intern("a");
    let s_b = m.sym.intern("b");
    let s_c = m.sym.intern("c");
    let s_leaf = m.sym.intern("leaf");
    let s_sink_w = m.sym.intern("sink_w29_w_cyc");
    let s_sink_u = m.sym.intern("sink_w29_u_cyc");
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());

    let (f_main, b_m) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_t) = get_global(&mut m, b_m, s_src);
    let (_, v_cond) = get_global(&mut m, b_m, s_cond);
    let (_, fn_esc) = get_global(&mut m, b_m, s_host_esc);
    let (_, fn_gu) = get_global(&mut m, b_m, s_get_unk);
    let (_, v_w) = alloc_obj(&mut m, b_m, c_shape);
    let _ = store_prop(&mut m, b_m, v_w, s_leaf, v_t);
    let _ = push_op(
        &mut m,
        b_m,
        Op::Call {
            callee: fn_esc,
            this: None,
            args: vec![v_w],
            kind: CallKind::Direct,
        },
        false,
    );
    let (_, v_u) = push_op(
        &mut m,
        b_m,
        Op::Call {
            callee: fn_gu,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );

    let (b_loop, b_after) = (add_block(&mut m, f_main), add_block(&mut m, f_main));
    br_to(&mut m, b_m, b_loop);
    let _ = store_prop(&mut m, b_loop, v_w, s_a, v_u);
    let _ = store_prop(&mut m, b_loop, v_w, s_b, v_u);
    let _ = store_prop(&mut m, b_loop, v_u, s_c, v_u);
    cond_br(&mut m, b_loop, v_cond, b_loop, b_after);

    let (_, r1) = load_prop(&mut m, b_after, v_w, s_a);
    let (_, r2) = load_prop(&mut m, b_after, r1, s_b);
    let (_, r3) = load_prop(&mut m, b_after, r2, s_leaf);
    let _ = call_sink(&mut m, b_after, s_sink_w, r3);

    let (_, u1) = load_prop(&mut m, b_after, v_u, s_c);
    let (_, u2) = load_prop(&mut m, b_after, u1, s_c);
    let (_, u3) = load_prop(&mut m, b_after, u2, s_leaf);
    let _ = call_sink(&mut m, b_after, s_sink_u, u3);
    ret(&mut m, b_after, None);

    assert!(erek_ir::verify_module(&m).is_ok());
    let mut cfg = mk_cfg(
        &["TAINT_W29_CYC"],
        &["sink_w29_w_cyc", "sink_w29_u_cyc"],
        false,
    );
    cfg.max_field_chain = 7;

    let (sparse, res) = run_taint_with_sparse_for_test(&m, &cfg, true);
    assert!(sparse.hits.iter().any(|h| h.sink == "sink_w29_w_cyc"));
    assert!(sparse.hits.iter().any(|h| h.sink == "sink_w29_u_cyc"));

    for fid in res
        .reached_node_facts()
        .iter()
        .map(|&(_, f)| f)
        .chain(res.global_origins().iter().map(|&(f, _)| f))
    {
        if let Some(Fact::Taint(tf)) = res.fact_by_id(fid)
            && matches!(tf.base, TaintBase::Heap(_))
        {
            assert!(
                tf.fields.len() <= 2,
                "u_unk cyclic store chain must canonicalize Heap fields to len <= 2, got {tf:?}"
            );
        }
    }
}

/// Wave 35: `FactChannelDelivery` incremental per-`FactId` profile deduplication
/// across multiple `EntryRoot`s (avoiding duplicate reader `InstId` emissions on
/// second publication while still lowering `min_seeded_pos` when a later publication
/// originates from an earlier `entry_call_pos`) + full hit & witness-path parity.
#[test]
fn fact_channel_delivery_deduplicates_readers_and_lowers_min_seeded_pos() {
    let fx = build_wave35_multi_root_fixture();
    assert!(erek_ir::verify_module(&fx.module).is_ok());
    let cfg = mk_cfg(
        &["TAINT_W35_EARLY", "TAINT_W35_LATE"],
        &[
            "sink_w35_early_unbal",
            "sink_w35_unk_wild",
            "sink_w35_steady",
            "sink_w35_late_to_early_bad",
        ],
        true,
    );

    let prepared = crate::driver::PreparedModule::borrowed(&fx.module, &cfg);
    let pm = prepared.module();
    let links = prepared.links();
    let hfid = prepared.harness().and_then(|h| h.func);
    let ps = ClassPropStores::build(pm);
    let base_cg = CallGraph::build_with_links(pm, links);
    let pta_cfg = PtaConfig {
        harness_func: hfid,
        ..PtaConfig::default()
    };
    let (cg, tables, stats) =
        analyze_with_links_and_roots(pm, links, &base_cg, &pta_cfg, None).into_parts();
    let oracle = Oracle::rung2(Rung2AliasOracle::new(pm, tables, stats));
    let reg = SummaryRegistry::with_builtins();
    let prob =
        TaintProblem::new_with_indexed(pm, Cow::Borrowed(links), ps, &cg, oracle, &reg, &cfg, hfid);

    // 1. Over-32-reader `Global` channel fact: publish late (`POST_ENTRY_POS`) first,
    //    then early (`entry_call_pos == 0`) second with the same `FactId`.
    let glob_fact = Fact::of(TaintFact {
        base: TaintBase::Global(fx.s_g_chan),
        fields: FieldChain::new(),
    });
    let fid_glob = FactId(77);
    let scope_late = prob
        .classify_global_publication(pm, fx.pub_late_iid, fid_glob, &glob_fact)
        .expect("late publication scope");
    let scope_early = prob
        .classify_global_publication(pm, fx.pub_early_iid, fid_glob, &glob_fact)
        .expect("early publication scope");
    assert_ne!(scope_late, scope_early);

    let mut out_late = Vec::new();
    prob.collect_global_fact_readers(
        pm,
        fx.pub_late_iid,
        scope_late,
        fid_glob,
        &glob_fact,
        &mut out_late,
    );
    for &liid in &fx.shared_load_iids {
        assert!(out_late.contains(&liid), "first pub must emit {liid:?}");
    }
    let pos_after_late = prob
        .channel_observer_index
        .borrow()
        .as_ref()
        .expect("channel index")
        .min_seeded_pos
        .borrow()[fx.f_shared_reader.index()];
    assert_eq!(pos_after_late, super::channel::POST_ENTRY_POS);

    let mut out_early = Vec::new();
    prob.collect_global_fact_readers(
        pm,
        fx.pub_early_iid,
        scope_early,
        fid_glob,
        &glob_fact,
        &mut out_early,
    );
    assert!(
        !out_early
            .iter()
            .any(|iid| fx.shared_load_iids.contains(iid)),
        "second pub must NOT re-emit already-delivered reader InstIds, got {out_early:?}"
    );
    let pos_after_early = prob
        .channel_observer_index
        .borrow()
        .as_ref()
        .expect("channel index")
        .min_seeded_pos
        .borrow()[fx.f_shared_reader.index()];
    assert_eq!(
        pos_after_early, 0,
        "earlier pub must lower min_seeded_pos to 0"
    );

    // 2. `grouped_buckets` wildcard (`ESCAPED_SITE_WILDCARD_ID`) deduplication across roots:
    let wild_fact = Fact::of(TaintFact {
        base: TaintBase::Heap(HeapKey::weak(super::channel::ESCAPED_SITE_WILDCARD_ID)),
        fields: FieldChain::new().pushed(FieldKey::Named(fx.s_secret), 5),
    });
    let fid_wild = FactId(78);
    let cb_render_roots = {
        let idx_b = prob.channel_observer_index.borrow();
        let idx = idx_b.as_ref().expect("channel index");
        let r_func = links
            .inst_func(pm, fx.unk_dyn_load_iid)
            .expect("cb render func");
        let rpid = idx.profile_of_func[r_func.index()];
        idx.profile_roots[rpid as usize][0]
    };
    let enter_scope = super::channel::HARNESS_ROOT_ENTER_TAG | cb_render_roots;
    let mut wild_out1 = Vec::new();
    prob.collect_global_fact_readers(
        pm,
        fx.pub_late_iid,
        enter_scope,
        fid_wild,
        &wild_fact,
        &mut wild_out1,
    );
    assert!(wild_out1.contains(&fx.unk_dyn_load_iid));
    let mut wild_out2 = Vec::new();
    prob.collect_global_fact_readers(
        pm,
        fx.pub_early_iid,
        scope_early,
        fid_wild,
        &wild_fact,
        &mut wild_out2,
    );
    assert!(
        !wild_out2.contains(&fx.unk_dyn_load_iid),
        "grouped_buckets wildcard reader must not be re-emitted on second publication"
    );

    // 3. End-to-end dense vs sparse parity + witness-path reconstruction:
    let (dense, _) = run_taint_with_sparse_for_test(&fx.module, &cfg, false);
    let (sparse, _) = run_taint_with_sparse_for_test(&fx.module, &cfg, true);
    assert_eq!(dense.hits.len(), sparse.hits.len());
    for want in [
        "sink_w35_early_unbal",
        "sink_w35_unk_wild",
        "sink_w35_steady",
    ] {
        assert!(
            sparse
                .hits
                .iter()
                .any(|h| h.sink == want && h.path.len() >= 3),
            "missing hit or witness path on {want}: {:?}",
            sparse.hits
        );
    }
    assert!(
        !sparse
            .hits
            .iter()
            .any(|h| h.sink == "sink_w35_late_to_early_bad"),
        "late-only steady-state publication must not flow backward into CompB::func_main_0: {:?}",
        sparse.hits
    );
}

/// Wave 36/38: Downward-cone-confined sites owned by `owner_a` factor onto
/// `ESCAPED_OWNER_WILDCARD_TAG | owner_a`, reach `callee_a` via `PidGroupedPostings` +
/// `downward_pids_bits_of(owner_a)` + `FactChannelDelivery`, do NOT leak to sibling
/// `callee_b`, globally escaped sites factor onto `ESCAPED_SITE_WILDCARD_ID`, and
/// `sparse_fact_class` encodes `TaintBase::Local` (`TAG_LOCAL`) and both wildcards.
#[test]
fn downward_cone_postings_confine_owner_wildcard_and_encode_sparse_classes() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/Wave36ConePostings;");
    let s_src = m.sym.intern("TAINT_W36_SRC");
    let s_secret = m.sym.intern("secret");
    let s_pub_secret = m.sym.intern("pubSecret");
    let s_push = m.sym.intern("push");
    let s_host_esc = m.sym.intern("hostEscape");
    let s_get_unk = m.sym.intern("getHostObj");
    let s_sink_cone = m.sym.intern("sink_w36_cone");
    let s_sink_outside = m.sym.intern("sink_w36_outside");
    let s_sink_global = m.sym.intern("sink_w36_global");
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());

    let (f_consume, b_con) = add_fn_in(&mut m, cid, "consumeDown", FunctionKind::Function, 4);
    ret(&mut m, b_con, None);

    let (f_callee_a, b_cr) = add_fn_in(&mut m, cid, "calleeA", FunctionKind::Function, 3);
    let (_, fn_gu1) = get_global(&mut m, b_cr, s_get_unk);
    let (_, v_unk1) = push_op(
        &mut m,
        b_cr,
        Op::Call {
            callee: fn_gu1,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let (load_cone_iid, v_c_sec) = load_prop(&mut m, b_cr, v_unk1, s_secret);
    let _ = call_sink(&mut m, b_cr, s_sink_cone, v_c_sec);
    ret(&mut m, b_cr, None);

    let (f_callee_b, b_or) = add_fn_in(&mut m, cid, "calleeB", FunctionKind::Function, 3);
    let (_, fn_gu2) = get_global(&mut m, b_or, s_get_unk);
    let (_, v_unk2) = push_op(
        &mut m,
        b_or,
        Op::Call {
            callee: fn_gu2,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let (load_out_iid, v_o_sec) = load_prop(&mut m, b_or, v_unk2, s_secret);
    let _ = call_sink(&mut m, b_or, s_sink_outside, v_o_sec);
    let (load_global_iid, v_g_sec) = load_prop(&mut m, b_or, v_unk2, s_pub_secret);
    let _ = call_sink(&mut m, b_or, s_sink_global, v_g_sec);
    ret(&mut m, b_or, None);

    let (f_owner_a, b_oa) = add_fn_in(&mut m, cid, "ownerA", FunctionKind::Function, 3);
    let (_, v_t) = get_global(&mut m, b_oa, s_src);
    let (_, v_arr) = push_op(&mut m, b_oa, Op::AllocArray { shape: None }, true);
    let (_, fn_push) = load_prop(&mut m, b_oa, v_arr, s_push);
    let mut owner_a_sites = Vec::new();
    for _ in 0..16 {
        let (site, v_obj) = alloc_obj(&mut m, b_oa, c_shape);
        owner_a_sites.push(site);
        let _ = store_prop(&mut m, b_oa, v_obj, s_secret, v_t);
        let _ = push_op(
            &mut m,
            b_oa,
            Op::Call {
                callee: fn_push,
                this: Some(v_arr),
                args: vec![v_obj],
                kind: CallKind::Dynamic,
            },
            false,
        );
        let _ = call_direct(&mut m, b_oa, f_consume, vec![v_obj], false);
    }
    let _ = call_direct(&mut m, b_oa, f_callee_a, Vec::new(), false);
    ret(&mut m, b_oa, None);

    let (f_global_pub, b_gp) = add_fn_in(&mut m, cid, "globalPub", FunctionKind::Function, 3);
    let (_, v_gt) = get_global(&mut m, b_gp, s_src);
    let (_, fn_esc) = get_global(&mut m, b_gp, s_host_esc);
    for _ in 0..8 {
        let (_, v_gobj) = alloc_obj(&mut m, b_gp, c_shape);
        let _ = store_prop(&mut m, b_gp, v_gobj, s_pub_secret, v_gt);
        let _ = push_op(
            &mut m,
            b_gp,
            Op::Call {
                callee: fn_esc,
                this: None,
                args: vec![v_gobj],
                kind: CallKind::Direct,
            },
            false,
        );
    }
    ret(&mut m, b_gp, None);

    let (_, b_m) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let _ = call_direct(&mut m, b_m, f_global_pub, Vec::new(), false);
    let _ = call_direct(&mut m, b_m, f_owner_a, Vec::new(), false);
    let _ = call_direct(&mut m, b_m, f_callee_b, Vec::new(), false);
    ret(&mut m, b_m, None);

    assert!(erek_ir::verify_module(&m).is_ok());
    let cfg = mk_cfg(
        &["TAINT_W36_SRC"],
        &["sink_w36_cone", "sink_w36_outside", "sink_w36_global"],
        false,
    );
    let (dense, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
    let (sparse, res) = run_taint_with_sparse_for_test(&m, &cfg, true);
    assert_eq!(dense.hits.len(), 2);
    assert_eq!(sparse.hits.len(), 2);
    assert!(
        sparse
            .hits
            .iter()
            .any(|h| h.sink == "sink_w36_cone" && h.path.len() >= 4)
    );
    assert!(
        sparse
            .hits
            .iter()
            .any(|h| h.sink == "sink_w36_global" && h.path.len() >= 4)
    );
    assert!(!sparse.hits.iter().any(|h| h.sink == "sink_w36_outside"));

    let sites_at = |target: InstId| -> Vec<InstId> {
        let mut sites: Vec<InstId> = res
            .reached_node_facts()
            .iter()
            .filter_map(|&(node, fid)| {
                (node == target)
                    .then(|| res.fact_by_id(fid))
                    .flatten()
                    .and_then(|f| match f {
                        Fact::Taint(tf) => match tf.base {
                            TaintBase::Heap(HeapKey::Site { site, .. }) => Some(site),
                            _ => None,
                        },
                        Fact::Zero => None,
                    })
            })
            .collect();
        sites.sort_by_key(|s| s.raw());
        sites
    };
    let expected_owner_wild =
        InstId::new(super::channel::ESCAPED_OWNER_WILDCARD_TAG | f_owner_a.raw());
    assert_eq!(
        super::channel::escaped_wildcard_owner(expected_owner_wild),
        Some(f_owner_a)
    );
    assert_eq!(sites_at(load_cone_iid), vec![expected_owner_wild]);
    assert!(!sites_at(load_cone_iid).contains(&super::channel::ESCAPED_SITE_WILDCARD_ID));
    assert_eq!(owner_a_sites.len(), 16);
    assert!(sites_at(load_out_iid).is_empty());
    assert_eq!(
        sites_at(load_global_iid),
        vec![super::channel::ESCAPED_SITE_WILDCARD_ID]
    );

    with_prob(&m, &cfg, |prob| {
        let f_loc_a = Fact::of(TaintFact::local(v_unk1));
        let f_loc_b = Fact::of(TaintFact::local(v_unk1).pushed(FieldKey::Named(s_secret), 5));
        let f_loc_b2 = Fact::of(
            TaintFact::local(v_unk1)
                .pushed(FieldKey::Named(s_secret), 5)
                .pushed(FieldKey::AnyDynamic, 5),
        );
        let cls_loc_a = prob.sparse_fact_class(&m, f_callee_a, FactId(10), &f_loc_a);
        let cls_loc_b = prob.sparse_fact_class(&m, f_callee_a, FactId(11), &f_loc_b);
        let cls_loc_b2 = prob.sparse_fact_class(&m, f_callee_a, FactId(14), &f_loc_b2);
        assert!(cls_loc_a.is_some());
        assert!(cls_loc_b.is_some());
        assert_ne!(cls_loc_a, cls_loc_b);
        assert_eq!(cls_loc_b, cls_loc_b2);

        let f_owner_wild = Fact::of(TaintFact {
            base: TaintBase::Heap(HeapKey::weak(expected_owner_wild)),
            fields: FieldChain::new().pushed(FieldKey::Named(s_secret), 5),
        });
        let f_global_wild = Fact::of(TaintFact {
            base: TaintBase::Heap(HeapKey::weak(super::channel::ESCAPED_SITE_WILDCARD_ID)),
            fields: FieldChain::new().pushed(FieldKey::Named(s_secret), 5),
        });
        let cls_ow = prob.sparse_fact_class(&m, f_callee_a, FactId(12), &f_owner_wild);
        let cls_gw = prob.sparse_fact_class(&m, f_callee_a, FactId(13), &f_global_wild);
        assert!(cls_ow.is_some());
        assert!(cls_gw.is_some());
        assert_ne!(cls_ow, cls_gw);
        assert_ne!(cls_loc_a, cls_ow);
    });
}

/// Wave 39/40: Coalesce `PROJ_CASE3_BASE_TAG` and arbitrary-subset `PROJ_ROOT_BATCH_TAG`
/// scopes (`Subcase 3c` & `HARNESS_PUB_TAG`) and deduplicate repeated wildcard
/// projections + `allowed_id` / `batch_id` tables across concrete sites.
#[test]
fn coalesced_case3_and_proj_root_batch_tags_dedup_wildcard_projections() {
    let mut fx = build_wave35_multi_root_fixture();
    let s_host_esc = fx.module.sym.intern("hostEscape");
    let s_g_esc_bridge = fx.module.sym.intern("G_W35_ESC_BRIDGE");
    let c_shape = fx.module.consts.push_object(Vec::new(), Vec::new());
    let pub_func = fx
        .module
        .blocks
        .iter()
        .position(|bb| bb.insts.contains(&fx.pub_late_iid))
        .and_then(|bi| {
            let bid = erek_ir::BlockId::new(bi as u32);
            fx.module
                .functions
                .iter()
                .position(|fd| fd.blocks.contains(&bid))
                .map(|fi| FuncId::new(fi as u32))
        })
        .expect("late pub func");
    let pub_bb = fx.module.functions[pub_func.index()].blocks[0];
    let ret_inst = fx.module.blocks[pub_bb.index()]
        .insts
        .pop()
        .expect("ret inst");
    let (_, fn_esc) = get_global(&mut fx.module, pub_bb, s_host_esc);
    let _ = get_global(&mut fx.module, pub_bb, s_g_esc_bridge);
    let mut extra_sites = Vec::new();
    for _ in 0..6 {
        let (site, v_obj) = alloc_obj(&mut fx.module, pub_bb, c_shape);
        let _ = store_prop(&mut fx.module, pub_bb, v_obj, fx.s_secret, fn_esc);
        let _ = store_glob(&mut fx.module, pub_bb, s_g_esc_bridge, v_obj);
        let _ = push_op(
            &mut fx.module,
            pub_bb,
            Op::Call {
                callee: fn_esc,
                this: None,
                args: vec![v_obj],
                kind: CallKind::Direct,
            },
            false,
        );
        extra_sites.push(site);
    }
    fx.module.blocks[pub_bb.index()].insts.push(ret_inst);
    assert!(erek_ir::verify_module(&fx.module).is_ok());

    let cfg = mk_cfg(
        &["TAINT_W35_EARLY", "TAINT_W35_LATE"],
        &[
            "sink_w35_early_unbal",
            "sink_w35_unk_wild",
            "sink_w35_steady",
            "sink_w35_late_to_early_bad",
        ],
        true,
    );
    let prepared = crate::driver::PreparedModule::borrowed(&fx.module, &cfg);
    let pm = prepared.module();
    let links = prepared.links();
    let hfid = prepared.harness().and_then(|h| h.func);
    let ps = ClassPropStores::build(pm);
    let base_cg = CallGraph::build_with_links(pm, links);
    let pta_cfg = PtaConfig {
        harness_func: hfid,
        ..PtaConfig::default()
    };
    let (cg, tables, stats) =
        analyze_with_links_and_roots(pm, links, &base_cg, &pta_cfg, None).into_parts();
    let oracle = Oracle::rung2(Rung2AliasOracle::new(pm, tables, stats));
    let reg = SummaryRegistry::with_builtins();
    let prob =
        TaintProblem::new_with_indexed(pm, Cow::Borrowed(links), ps, &cg, oracle, &reg, &cfg, hfid);

    let mut first_projs = Vec::new();
    for (i, &site) in extra_sites.iter().enumerate() {
        let concrete = Fact::of(TaintFact {
            base: TaintBase::Heap(HeapKey::weak(site)),
            fields: FieldChain::new().pushed(FieldKey::Named(fx.s_secret), 5),
        });
        let fid = FactId(200 + i as u32);
        let scope = prob
            .classify_global_publication(pm, fx.pub_late_iid, fid, &concrete)
            .expect("late scope");
        let mut projs = Vec::new();
        prob.collect_global_channel_projections(
            pm,
            fx.pub_late_iid,
            scope,
            fid,
            &concrete,
            &mut projs,
        );
        if i == 0 {
            assert_eq!(projs.len(), 2, "expected 1 case3 + 1 batch, got {projs:?}");
            assert!(
                projs
                    .iter()
                    .any(|&(_, sk)| (sk & 0xF000_0000) == super::channel::PROJ_CASE3_BASE_TAG),
                "first site must emit coalesced PROJ_CASE3_BASE_TAG, got {projs:?}"
            );
            assert!(
                projs
                    .iter()
                    .any(|&(_, sk)| (sk & 0xF000_0000) == super::channel::PROJ_ROOT_BATCH_TAG),
                "partial-subset 3c must emit single PROJ_ROOT_BATCH_TAG, got {projs:?}"
            );
            first_projs = projs;
        } else {
            assert!(
                projs.is_empty(),
                "subsequent concrete sites with same wildcard key and pid must dedup to 0 projections, got {projs:?}"
            );
        }
    }
    let h_first_call = {
        let idx_b = prob.channel_observer_index.borrow();
        let idx = idx_b.as_ref().expect("channel index");
        assert_eq!(idx.allowed_slice_by_id.borrow().len(), 1);
        let allowed_len = idx.allowed_slice(0).len();
        assert!(
            allowed_len >= 2 && allowed_len < idx.harness_roots.len(),
            "expected proper multi-root subset: allowed={allowed_len}, total={}",
            idx.harness_roots.len()
        );
        idx.harness_roots[0].1
    };
    let hpub_concrete = Fact::of(TaintFact {
        base: TaintBase::Heap(HeapKey::weak(extra_sites[0])),
        fields: FieldChain::new(),
    });
    let mut hpub_projs = Vec::new();
    prob.collect_global_channel_projections(
        pm,
        h_first_call,
        super::channel::HARNESS_PUB_TAG | h_first_call.raw(),
        FactId(290),
        &hpub_concrete,
        &mut hpub_projs,
    );
    assert_eq!(hpub_projs.len(), 1);
    assert_eq!(
        hpub_projs[0].1 & 0xF000_0000,
        super::channel::PROJ_ROOT_BATCH_TAG
    );

    for (pf, p_scope) in &first_projs {
        let mut readers = Vec::new();
        prob.collect_global_fact_readers(
            pm,
            fx.pub_late_iid,
            *p_scope,
            FactId(300),
            pf,
            &mut readers,
        );
        if (*p_scope & 0xF000_0000) == super::channel::PROJ_ROOT_BATCH_TAG {
            assert!(
                readers.contains(&fx.unk_dyn_load_iid),
                "PROJ_ROOT_BATCH_TAG must reach cross-component unk_dyn_load_iid, got {readers:?}"
            );
        }
    }

    let (dense, _) = run_taint_with_sparse_for_test(&fx.module, &cfg, false);
    let (sparse, _) = run_taint_with_sparse_for_test(&fx.module, &cfg, true);
    assert_eq!(dense.hits.len(), sparse.hits.len());
}
