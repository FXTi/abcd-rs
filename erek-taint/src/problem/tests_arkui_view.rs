//! Unit tests for ArkUI `ViewPU` / `ViewV2` `@Watch` (`this.declareWatch`),
//! declarative render closures (`observeComponentCreation2`,
//! `ifElseBranchUpdateFunction`, `forEachUpdateFunction`), `@Param` sync
//! (`initParam` / `updateParam`), bookkeeping no-op calls (`updateDirtyElements`,
//! wrapper `aboutToBeDeleted`, `SubscriberManager.Get().delete`), and
//! `dyn_key.rs` constructor dominance + sealed site cap (`ordinal:75`).

use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::Rung2AliasOracle;
use erek_analysis::dataflow::heap::{FieldChain, FieldKey};
use erek_analysis::dataflow::ifds::FactId;
use erek_analysis::dataflow::pta::{PtaConfig, analyze_with_links_and_roots};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::module::{ClassData, ClassRole, EsModule, FuncRole, ModuleRecord, ModuleRecordKind};
use erek_ir::op::{DefineClassData, EnvBase};
use erek_ir::ty::Ty;
use erek_ir::{
    BinOp, Block, BlockId, CallKind, ClassId, Const, Edge, EdgeKind, FuncId, FunctionData,
    FunctionKind, Inst, InstId, LexEnvKind, Modifiers, Module, Op, Value, ValueDef, ValueId,
};

use crate::driver::{SinkSpec, SourceSpec, TaintConfig};
use crate::fact::{TaintBase, TaintFact};
use crate::names::ClassPropStores;
use crate::oracle::Oracle;
use crate::summary::SummaryRegistry;

use super::TaintProblem;
use super::lex_env::lex_slot_sym;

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

#[test]
fn viewpu_declare_watch_propagates_this_and_prop_without_escaping_or_misbinding_cb() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lwatch_view;");
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    c0.role = ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: Vec::new(),
            imports: Vec::new(),
            exports: Vec::new(),
        }),
    });
    let d_peer = m.sym.intern("Lwatch_peer;");
    let cid1 = ClassId::new(1);
    let mut c1 = ClassData::new(d_peer, d_peer);
    c1.role = ClassRole::ModuleRecord;
    m.classes.push(c1);
    m.add_module_record(ModuleRecord {
        name: d_peer,
        owner_class: Some(cid1),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: Vec::new(),
            imports: Vec::new(),
            exports: Vec::new(),
        }),
    });

    let s_secret = m.sym.intern("SECRET_SRC");
    let s_prop_src = m.sym.intern("TAINTED_PROP_NAME");
    let s_view_pu = m.sym.intern("ViewPU");
    let s_create = m.sym.intern("create");
    let s_secret_f = m.sym.intern("secret");
    let s_ds_f = m.sym.intern("dataSource");
    let s_decl_watch = m.sym.intern("declareWatch");
    let s_on_changed = m.sym.intern("onPropChanged");
    let s_initial_render = m.sym.intern("initialRender");
    let s_sink_secret = m.sym.intern("sink_watch_secret");
    let s_sink_prop = m.sym.intern("sink_watch_prop0");
    let s_sink_bad_p1 = m.sym.intern("sink_watch_bad_p1");
    let s_sink_bad_ret = m.sym.intern("sink_watch_bad_ret");
    let c_prop_lit = {
        let sp = m.sym.intern("prop");
        m.consts.push(Const::String(sp))
    };

    // Sealed `AlbumDataSource` owned by the `ViewPU` component.
    let (ds_ctor, b_dsc) = add_fn_in(&mut m, cid, "AlbumDataSource", FunctionKind::Constructor, 3);
    let _ = push_op(&mut m, b_dsc, Op::Return { value: None }, false);

    // `onPropChanged(propName, extraUnused)`:
    // - `params[2]` = `this` (`this.secret` -> `sink_watch_secret`)
    // - `params[3]` = `propName` (formal 0 -> `sink_watch_prop0`)
    // - `params[4]` = formal 1 (`watchCb` MUST NOT be mapped here -> `sink_watch_bad_p1`)
    let (f_watch, b_w) = add_fn_in(&mut m, cid, "onPropChanged", FunctionKind::Function, 5);
    let p_w_this = m.functions[f_watch.index()].params[2];
    let p_w_p0 = m.functions[f_watch.index()].params[3];
    let p_w_p1 = m.functions[f_watch.index()].params[4];
    let (_, v_w_sec) = push_op(
        &mut m,
        b_w,
        Op::LoadProp {
            object: p_w_this,
            name: s_secret_f,
        },
        true,
    );
    let (_, v_s1) = push_op(
        &mut m,
        b_w,
        Op::TryGetGlobal {
            name: s_sink_secret,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_w,
        Op::Call {
            callee: v_s1,
            this: None,
            args: vec![v_w_sec],
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, v_s2) = push_op(
        &mut m,
        b_w,
        Op::TryGetGlobal {
            name: s_sink_prop,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_w,
        Op::Call {
            callee: v_s2,
            this: None,
            args: vec![p_w_p0],
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, v_s3) = push_op(
        &mut m,
        b_w,
        Op::TryGetGlobal {
            name: s_sink_bad_p1,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_w,
        Op::Call {
            callee: v_s3,
            this: None,
            args: vec![p_w_p1],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_w,
        Op::Return {
            value: Some(v_w_sec),
        },
        false,
    );

    // Closure `@Watch` callback capturing a tainted value so `DefineFunc` itself is tainted,
    // testing that `args[1]` (`watchCb`) is NOT mapped into formal 1 and return is NOT bled.
    let (f_watch_cls, b_wc) = add_fn_in(&mut m, cid, "watchClosure", FunctionKind::Arrow, 5);
    let p_wc_p1 = m.functions[f_watch_cls.index()].params[4];
    let (_, v_s3b) = push_op(
        &mut m,
        b_wc,
        Op::TryGetGlobal {
            name: s_sink_bad_p1,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_wc,
        Op::Call {
            callee: v_s3b,
            this: None,
            args: vec![p_wc_p1],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_op(&mut m, b_wc, Op::Return { value: None }, false);

    // `WatchPage` constructor: sets `this.secret = SECRET_SRC`, `this.dataSource = new AlbumDataSource()`,
    // calls `this.declareWatch(TAINTED_PROP_NAME, this.onPropChanged)` and `this.declareWatch("prop", taintedClosure)`.
    let (v_ctor, b_vc) = add_fn_in(&mut m, cid, "WatchPage", FunctionKind::Constructor, 3);
    let p_vc_this = m.functions[v_ctor.index()].params[2];
    let (_, v_sec) = push_op(
        &mut m,
        b_vc,
        Op::TryGetGlobal {
            name: s_secret,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_vc,
        Op::StoreProp {
            object: p_vc_this,
            name: s_secret_f,
            value: v_sec,
        },
        false,
    );
    let (_, v_ds_cls_lex) = push_op(
        &mut m,
        b_vc,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let (s_ds_inst, v_ds_inst) = push_op(
        &mut m,
        b_vc,
        Op::Call {
            callee: v_ds_cls_lex,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_vc,
        Op::StoreProp {
            object: p_vc_this,
            name: s_ds_f,
            value: v_ds_inst,
        },
        false,
    );

    let (_, v_prop_tainted) = push_op(
        &mut m,
        b_vc,
        Op::TryGetGlobal {
            name: s_prop_src,
            default: None,
        },
        true,
    );
    let (_, v_on_ch) = push_op(
        &mut m,
        b_vc,
        Op::LoadProp {
            object: p_vc_this,
            name: s_on_changed,
        },
        true,
    );
    let (_, v_dw1) = push_op(
        &mut m,
        b_vc,
        Op::LoadProp {
            object: p_vc_this,
            name: s_decl_watch,
        },
        true,
    );
    let (_, v_dw1_ret) = push_op(
        &mut m,
        b_vc,
        Op::Call {
            callee: v_dw1,
            this: Some(p_vc_this),
            args: vec![v_prop_tainted, v_on_ch],
            kind: CallKind::Dynamic,
        },
        true,
    );

    let (_, v_tainted_cb) = push_op(
        &mut m,
        b_vc,
        Op::DefineFunc {
            body: f_watch_cls,
            env: EnvBase::Current,
            captures: vec![(s_secret_f, v_sec)],
            length: 2,
        },
        true,
    );
    let (_, v_prop_const) = push_op(&mut m, b_vc, Op::LoadConst(c_prop_lit), true);
    let (_, v_dw2) = push_op(
        &mut m,
        b_vc,
        Op::LoadProp {
            object: p_vc_this,
            name: s_decl_watch,
        },
        true,
    );
    let (_, v_dw2_ret) = push_op(
        &mut m,
        b_vc,
        Op::Call {
            callee: v_dw2,
            this: Some(p_vc_this),
            args: vec![v_prop_const, v_tainted_cb],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (_, v_s_ret) = push_op(
        &mut m,
        b_vc,
        Op::TryGetGlobal {
            name: s_sink_bad_ret,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_vc,
        Op::Call {
            callee: v_s_ret,
            this: None,
            args: vec![v_dw1_ret, v_dw2_ret],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_op(&mut m, b_vc, Op::Return { value: None }, false);

    let (v_render, b_vr) = add_fn_in(&mut m, cid, "initialRender", FunctionKind::Function, 3);
    let _ = push_op(&mut m, b_vr, Op::Return { value: None }, false);

    let (_f_main, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let _ = push_op(
        &mut m,
        b_main,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let c0 = m.consts.push(Const::Int32(0));
    let empty_members = m.consts.push_array(vec![c0]);
    let (_, v_ds_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ds_ctor,
            heritage: None,
            members: empty_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: v_ds_cls,
            kind: LexEnvKind::Plain,
        },
        false,
    );

    let (_, v_vpu_g) = push_op(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: s_view_pu,
            default: None,
        },
        true,
    );
    let c_oc_n = m.consts.push(Const::String(s_on_changed));
    let c_oc_r = m.consts.push(Const::method_ref(f_watch));
    let c_ir_n = m.consts.push(Const::String(s_initial_render));
    let c_ir_r = m.consts.push(Const::method_ref(v_render));
    let c_aff = m.consts.push(Const::Int32(2));
    let c_cnt2 = m.consts.push(Const::Int32(2));
    let v_members = m
        .consts
        .push_array(vec![c_oc_n, c_oc_r, c_aff, c_ir_n, c_ir_r, c_aff, c_cnt2]);
    let (_, v_view_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: v_ctor,
            heritage: Some(v_vpu_g),
            members: v_members,
            member_attrs: Vec::new(),
            count: 2,
        })),
        true,
    );
    let (s_view_inst, v_view_inst) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_view_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let (_, v_vpu_cr) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_vpu_g,
            name: s_create,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_vpu_cr,
            this: Some(v_vpu_g),
            args: vec![v_view_inst],
            kind: CallKind::Dynamic,
        },
        false,
    );
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let cfg = TaintConfig {
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "SECRET_SRC".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINTED_PROP_NAME".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_watch_secret".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_watch_prop0".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_watch_bad_p1".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_watch_bad_ret".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };
    let rep = crate::run_taint(&m, &cfg);
    assert!(
        rep.hits.iter().any(|h| h.sink == "sink_watch_secret"),
        "this.declareWatch must propagate this.secret into watchCb this: {:?}",
        rep.hits
    );
    assert!(
        rep.hits.iter().any(|h| h.sink == "sink_watch_prop0"),
        "this.declareWatch must propagate tainted propName (args[0]) into watchCb formal 0: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.sink == "sink_watch_bad_p1"),
        "this.declareWatch must NOT map watchCb (args[1]) into watchCb formal 1: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.sink == "sink_watch_bad_ret"),
        "this.declareWatch void return must suppress native_identity and watchCb return bleed: {:?}",
        rep.hits
    );

    let (aug, harness_fid) = erek_analysis::ohos_lifecycle::synthesize_ohos_harness(&m, None)
        .expect("ViewPU harness must synthesize");
    let links = ModuleLinkTable::build_with_harness(&aug, Some(harness_fid));
    let prop_stores = ClassPropStores::build(&aug);
    let base_cg = CallGraph::build_with_links(&aug, &links);
    let pta_cfg = PtaConfig {
        harness_func: Some(harness_fid),
        ..PtaConfig::default()
    };
    let (cg, tables, stats) =
        analyze_with_links_and_roots(&aug, &links, &base_cg, &pta_cfg, None).into_parts();
    let oracle = Oracle::rung2(Rung2AliasOracle::new(&aug, tables, stats));
    let reg = SummaryRegistry::with_builtins();
    let prob = TaintProblem::new_with_indexed(
        &aug,
        std::borrow::Cow::Owned(links),
        prop_stores,
        &cg,
        oracle,
        &reg,
        &cfg,
        Some(harness_fid),
    );
    assert!(
        !prob.site_may_reach_unknown(s_view_inst),
        "ViewPU instance must not host-escape across this.declareWatch"
    );
    assert!(
        !prob.site_may_reach_unknown(s_ds_inst),
        "AlbumDataSource owned by ViewPU must not host-escape"
    );
}

#[test]
fn viewpu_render_closures_foreach_update_param_sync_and_bookkeeping_stay_sealed() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lrender_view;");
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    c0.role = ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: Vec::new(),
            imports: Vec::new(),
            exports: Vec::new(),
        }),
    });
    let d_peer = m.sym.intern("Lrender_peer;");
    let cid1 = ClassId::new(1);
    let mut c1 = ClassData::new(d_peer, d_peer);
    c1.role = ClassRole::ModuleRecord;
    m.classes.push(c1);
    m.add_module_record(ModuleRecord {
        name: d_peer,
        owner_class: Some(cid1),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: Vec::new(),
            imports: Vec::new(),
            exports: Vec::new(),
        }),
    });

    let s_item_src = m.sym.intern("SECRET_ITEM");
    let s_param_src = m.sym.intern("SECRET_PARAM");
    let s_view_pu = m.sym.intern("ViewPU");
    let s_view_v2 = m.sym.intern("ViewV2");
    let s_col = m.sym.intern("Column");
    let s_sub_mgr = m.sym.intern("SubscriberManager");
    let s_get = m.sym.intern("Get");
    let s_delete = m.sym.intern("delete");
    let s_obs2 = m.sym.intern("observeComponentCreation2");
    let s_ifelse = m.sym.intern("ifElseBranchUpdateFunction");
    let s_foreach = m.sym.intern("forEachUpdateFunction");
    let s_upd_dirty = m.sym.intern("updateDirtyElements");
    let s_id_fn = m.sym.intern("id__");
    let s_state_backing = m.sym.intern("__stateWrap");
    let s_about_del = m.sym.intern("aboutToBeDeleted");
    let s_upd_param = m.sym.intern("updateParam");
    let s_param_p = m.sym.intern("p");
    let s_render = m.sym.intern("initialRender");
    let s_sync = m.sym.intern("syncParams");
    let s_sink_item = m.sym.intern("sink_fe_item");
    let s_sink_key = m.sym.intern("sink_fe_key");
    let s_sink_param = m.sym.intern("sink_v2_param");
    let s_sink_bad_formal = m.sym.intern("sink_bad_render_formal");
    let s_sink_bad_noop = m.sym.intern("sink_bad_bookkeeping_ret");

    let empty_arr = m.consts.push(Const::ArrayLiteral(Vec::new()));
    let c0 = m.consts.push(Const::Int32(0));
    let c_p_str = m.consts.push(Const::String(s_param_p));

    // `itemGen(item, index)`: `sink_fe_item(item)`; `index` used as `LoadPropDyn` key.
    let (f_item_gen, b_ig) = add_fn_in(&mut m, cid, "itemGen", FunctionKind::Arrow, 5);
    let p_ig_item = m.functions[f_item_gen.index()].params[3];
    let p_ig_idx = m.functions[f_item_gen.index()].params[4];
    let (_, v_ig_lex) = push_op(
        &mut m,
        b_ig,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 1,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let (_, _) = push_op(
        &mut m,
        b_ig,
        Op::LoadPropDyn {
            object: v_ig_lex,
            key: p_ig_idx,
        },
        true,
    );
    let (_, v_si) = push_op(
        &mut m,
        b_ig,
        Op::TryGetGlobal {
            name: s_sink_item,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_ig,
        Op::Call {
            callee: v_si,
            this: None,
            args: vec![p_ig_item],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_op(&mut m, b_ig, Op::Return { value: None }, false);

    // `keyGen(item, index)`: `sink_fe_key(item)`.
    let (f_key_gen, b_kg) = add_fn_in(&mut m, cid, "keyGen", FunctionKind::Arrow, 5);
    let p_kg_item = m.functions[f_key_gen.index()].params[3];
    let (_, v_sk) = push_op(
        &mut m,
        b_kg,
        Op::TryGetGlobal {
            name: s_sink_key,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_kg,
        Op::Call {
            callee: v_sk,
            this: None,
            args: vec![p_kg_item],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_op(&mut m, b_kg, Op::Return { value: None }, false);

    // `ifBranchCb(f0, f1)`: reads captured `this` from `NewLexEnv` slot 0 and calls `this.forEachUpdateFunction(...)`;
    // checks that `branchId` / `cb` were NOT mapped into `f0` / `f1`.
    let (f_if_cb, b_if) = add_fn_in(&mut m, cid, "ifBranchCb", FunctionKind::Arrow, 5);
    let p_if_f0 = m.functions[f_if_cb.index()].params[3];
    let p_if_f1 = m.functions[f_if_cb.index()].params[4];
    let (_, v_s_bad1) = push_op(
        &mut m,
        b_if,
        Op::TryGetGlobal {
            name: s_sink_bad_formal,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_if,
        Op::Call {
            callee: v_s_bad1,
            this: None,
            args: vec![p_if_f0, p_if_f1],
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, v_if_this) = push_op(
        &mut m,
        b_if,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let (s_fe_arr, v_fe_arr) = push_op(
        &mut m,
        b_if,
        Op::AllocArray {
            shape: Some(empty_arr),
        },
        true,
    );
    let (_, v_it_sec) = push_op(
        &mut m,
        b_if,
        Op::TryGetGlobal {
            name: s_item_src,
            default: None,
        },
        true,
    );
    let (_, v_if_0) = push_op(&mut m, b_if, Op::LoadConst(c0), true);
    let _ = push_op(
        &mut m,
        b_if,
        Op::StorePropIdx {
            object: v_fe_arr,
            index: v_if_0,
            value: v_it_sec,
        },
        false,
    );
    let (_, v_ig_fn) = push_op(
        &mut m,
        b_if,
        Op::DefineFunc {
            body: f_item_gen,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let (_, v_kg_fn) = push_op(
        &mut m,
        b_if,
        Op::DefineFunc {
            body: f_key_gen,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let (_, v_fe_cal) = push_op(
        &mut m,
        b_if,
        Op::LoadProp {
            object: v_if_this,
            name: s_foreach,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_if,
        Op::Call {
            callee: v_fe_cal,
            this: Some(v_if_this),
            args: vec![v_if_0, v_fe_arr, v_ig_fn, v_kg_fn],
            kind: CallKind::Dynamic,
        },
        false,
    );
    let _ = push_op(&mut m, b_if, Op::Return { value: None }, false);

    // `obsCb(elmtId, isInitialRender)`: checks neither `cb` nor `Column` mapped into formals,
    // and invokes `this.ifElseBranchUpdateFunction(taintedBranchId, ifBranchCb)`.
    let (f_obs_cb, b_obs) = add_fn_in(&mut m, cid, "obsCb", FunctionKind::Arrow, 5);
    let p_obs_elmt = m.functions[f_obs_cb.index()].params[3];
    let p_obs_init = m.functions[f_obs_cb.index()].params[4];
    let (_, v_s_bad2) = push_op(
        &mut m,
        b_obs,
        Op::TryGetGlobal {
            name: s_sink_bad_formal,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_obs,
        Op::Call {
            callee: v_s_bad2,
            this: None,
            args: vec![p_obs_elmt, p_obs_init],
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, v_obs_this) = push_op(
        &mut m,
        b_obs,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let (_, v_tainted_branch) = push_op(
        &mut m,
        b_obs,
        Op::TryGetGlobal {
            name: s_item_src,
            default: None,
        },
        true,
    );
    let (_, v_if_fn) = push_op(
        &mut m,
        b_obs,
        Op::DefineFunc {
            body: f_if_cb,
            env: EnvBase::Current,
            captures: vec![(s_item_src, v_tainted_branch)],
            length: 0,
        },
        true,
    );
    let (_, v_if_cal) = push_op(
        &mut m,
        b_obs,
        Op::LoadProp {
            object: v_obs_this,
            name: s_ifelse,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_obs,
        Op::Call {
            callee: v_if_cal,
            this: Some(v_obs_this),
            args: vec![v_tainted_branch, v_if_fn],
            kind: CallKind::Dynamic,
        },
        false,
    );
    let _ = push_op(&mut m, b_obs, Op::Return { value: None }, false);

    // `RenderView` (`ViewPU`): `ctor` + `initialRender` (`NewLexEnv`, `observeComponentCreation2`,
    // `this.updateDirtyElements()`, `this.__stateWrap.aboutToBeDeleted()`, `SubscriberManager.Get().delete(this.id__())`).
    let (rv_ctor, b_rvc) = add_fn_in(&mut m, cid, "RenderView", FunctionKind::Constructor, 3);
    let _ = push_op(&mut m, b_rvc, Op::Return { value: None }, false);

    let (rv_render, b_rvr) = add_fn_in(&mut m, cid, "initialRender", FunctionKind::Function, 3);
    let p_rv_this = m.functions[rv_render.index()].params[2];
    let (s_rv_env, _) = push_op(
        &mut m,
        b_rvr,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 2,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_rvr,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: p_rv_this,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let (_, v_aux_arr) = push_op(
        &mut m,
        b_rvr,
        Op::AllocArray {
            shape: Some(empty_arr),
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_rvr,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 1,
            value: v_aux_arr,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let (_, v_tainted_cap) = push_op(
        &mut m,
        b_rvr,
        Op::TryGetGlobal {
            name: s_item_src,
            default: None,
        },
        true,
    );
    let (_, v_obs_fn) = push_op(
        &mut m,
        b_rvr,
        Op::DefineFunc {
            body: f_obs_cb,
            env: EnvBase::Current,
            captures: vec![(s_item_src, v_tainted_cap)],
            length: 2,
        },
        true,
    );
    let (_, v_col_g) = push_op(
        &mut m,
        b_rvr,
        Op::TryGetGlobal {
            name: s_col,
            default: None,
        },
        true,
    );
    let (_, v_obs_cal) = push_op(
        &mut m,
        b_rvr,
        Op::LoadProp {
            object: p_rv_this,
            name: s_obs2,
        },
        true,
    );
    let (_, v_obs_ret) = push_op(
        &mut m,
        b_rvr,
        Op::Call {
            callee: v_obs_cal,
            this: Some(p_rv_this),
            args: vec![v_obs_fn, v_col_g],
            kind: CallKind::Dynamic,
        },
        true,
    );

    // Bookkeeping calls with tainted args/receiver to verify zero return bleed & zero escape.
    let (_, v_ud_cal) = push_op(
        &mut m,
        b_rvr,
        Op::LoadProp {
            object: p_rv_this,
            name: s_upd_dirty,
        },
        true,
    );
    let (_, v_ud_ret) = push_op(
        &mut m,
        b_rvr,
        Op::Call {
            callee: v_ud_cal,
            this: Some(p_rv_this),
            args: vec![v_tainted_cap],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (_, v_wrap_ld) = push_op(
        &mut m,
        b_rvr,
        Op::LoadProp {
            object: p_rv_this,
            name: s_state_backing,
        },
        true,
    );
    let (_, v_wdel_cal) = push_op(
        &mut m,
        b_rvr,
        Op::LoadProp {
            object: v_wrap_ld,
            name: s_about_del,
        },
        true,
    );
    let (_, v_wdel_ret) = push_op(
        &mut m,
        b_rvr,
        Op::Call {
            callee: v_wdel_cal,
            this: Some(v_wrap_ld),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (_, v_id_cal) = push_op(
        &mut m,
        b_rvr,
        Op::LoadProp {
            object: p_rv_this,
            name: s_id_fn,
        },
        true,
    );
    let (_, v_id_val) = push_op(
        &mut m,
        b_rvr,
        Op::Call {
            callee: v_id_cal,
            this: Some(p_rv_this),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (_, v_sm_g) = push_op(
        &mut m,
        b_rvr,
        Op::TryGetGlobal {
            name: s_sub_mgr,
            default: None,
        },
        true,
    );
    let (_, v_sm_get) = push_op(
        &mut m,
        b_rvr,
        Op::LoadProp {
            object: v_sm_g,
            name: s_get,
        },
        true,
    );
    let (_, v_sm_inst) = push_op(
        &mut m,
        b_rvr,
        Op::Call {
            callee: v_sm_get,
            this: Some(v_sm_g),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (_, v_sm_del) = push_op(
        &mut m,
        b_rvr,
        Op::LoadProp {
            object: v_sm_inst,
            name: s_delete,
        },
        true,
    );
    let (_, v_sm_del_ret) = push_op(
        &mut m,
        b_rvr,
        Op::Call {
            callee: v_sm_del,
            this: Some(v_sm_inst),
            args: vec![v_tainted_cap, v_id_val],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (_, v_s_noop) = push_op(
        &mut m,
        b_rvr,
        Op::TryGetGlobal {
            name: s_sink_bad_noop,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_rvr,
        Op::Call {
            callee: v_s_noop,
            this: None,
            args: vec![v_obs_ret, v_ud_ret, v_wdel_ret, v_sm_del_ret],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_op(&mut m, b_rvr, Op::Return { value: None }, false);

    // `ParamCompV2` (`ViewV2`): `syncParams` calls `this.updateParam("p", SECRET_PARAM)` and reads `this.p`.
    let (v2_ctor, b_v2c) = add_fn_in(&mut m, cid, "ParamCompV2", FunctionKind::Constructor, 3);
    let _ = push_op(&mut m, b_v2c, Op::Return { value: None }, false);

    let (v2_sync, b_v2s) = add_fn_in(&mut m, cid, "syncParams", FunctionKind::Function, 3);
    let p_v2_this = m.functions[v2_sync.index()].params[2];
    let (_, v_p_key) = push_op(&mut m, b_v2s, Op::LoadConst(c_p_str), true);
    let (_, v_p_sec) = push_op(
        &mut m,
        b_v2s,
        Op::TryGetGlobal {
            name: s_param_src,
            default: None,
        },
        true,
    );
    let (_, v_up_cal) = push_op(
        &mut m,
        b_v2s,
        Op::LoadProp {
            object: p_v2_this,
            name: s_upd_param,
        },
        true,
    );
    let (_, v_up_ret) = push_op(
        &mut m,
        b_v2s,
        Op::Call {
            callee: v_up_cal,
            this: Some(p_v2_this),
            args: vec![v_p_key, v_p_sec],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (_, v_s_noop2) = push_op(
        &mut m,
        b_v2s,
        Op::TryGetGlobal {
            name: s_sink_bad_noop,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_v2s,
        Op::Call {
            callee: v_s_noop2,
            this: None,
            args: vec![v_up_ret],
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, v_p_read) = push_op(
        &mut m,
        b_v2s,
        Op::LoadProp {
            object: p_v2_this,
            name: s_param_p,
        },
        true,
    );
    let (_, v_sp) = push_op(
        &mut m,
        b_v2s,
        Op::TryGetGlobal {
            name: s_sink_param,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_v2s,
        Op::Call {
            callee: v_sp,
            this: None,
            args: vec![v_p_read],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_op(&mut m, b_v2s, Op::Return { value: None }, false);

    // `func_main_0`: instantiates `RenderView` + `ParamCompV2` and invokes `initialRender` + `syncParams`.
    let (_f_main, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_vpu_g) = push_op(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: s_view_pu,
            default: None,
        },
        true,
    );
    let c_cnt1 = m.consts.push(Const::Int32(1));
    let c_rn = m.consts.push(Const::String(s_render));
    let c_rr = m.consts.push(Const::method_ref(rv_render));
    let rv_members = m.consts.push_array(vec![c_rn, c_rr, c_cnt1]);
    let (_, v_rv_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: rv_ctor,
            heritage: Some(v_vpu_g),
            members: rv_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (s_rv_inst, v_rv_inst) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_rv_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let (_, v_rv_ir) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_rv_inst,
            name: s_render,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_rv_ir,
            this: Some(v_rv_inst),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        true,
    );

    let (_, v_v2_g) = push_op(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: s_view_v2,
            default: None,
        },
        true,
    );
    let c_sn = m.consts.push(Const::String(s_sync));
    let c_sr = m.consts.push(Const::method_ref(v2_sync));
    let v2_members = m.consts.push_array(vec![c_sn, c_sr, c_cnt1]);
    let (_, v_v2_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: v2_ctor,
            heritage: Some(v_v2_g),
            members: v2_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (s_v2_inst, v_v2_inst) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_v2_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let (_, v_v2_sc) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_v2_inst,
            name: s_sync,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_v2_sc,
            this: Some(v_v2_inst),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        true,
    );
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let cfg = TaintConfig {
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "SECRET_ITEM".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "SECRET_PARAM".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_fe_item".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_fe_key".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_v2_param".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_render_formal".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_bookkeeping_ret".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };
    let rep = crate::run_taint(&m, &cfg);
    assert!(
        rep.hits.iter().any(|h| h.sink == "sink_fe_item"),
        "forEachUpdateFunction must propagate arr element taint into itemGen formal 0: {:?}",
        rep.hits
    );
    assert!(
        rep.hits.iter().any(|h| h.sink == "sink_fe_key"),
        "forEachUpdateFunction must propagate arr element taint into keyGen formal 0: {:?}",
        rep.hits
    );
    assert!(
        rep.hits.iter().any(|h| h.sink == "sink_v2_param"),
        "ViewV2 this.updateParam('p', val) must taint this.p: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.sink == "sink_bad_render_formal"),
        "observeComponentCreation2 / ifElseBranchUpdateFunction must NOT map args into cb formals: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits
            .iter()
            .any(|h| h.sink == "sink_bad_bookkeeping_ret"),
        "ArkUI render, paramSync, and SubscriberManager/wrapper bookkeeping must suppress native_identity: {:?}",
        rep.hits
    );

    let links = ModuleLinkTable::build(&m);
    let base_cg = CallGraph::build_with_links(&m, &links);
    let (cg, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base_cg, &PtaConfig::default(), None)
            .into_parts();
    let oracle = Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats));
    let reg = SummaryRegistry::with_builtins();
    let prob = TaintProblem::new_with_links(&m, links, &cg, oracle, &reg, &cfg);

    let scope = prob
        .owner_local_env_call_scope(rv_render)
        .expect("observeComponentCreation2 + ifElseBranchUpdateFunction + forEachUpdateFunction must preserve owner_local_env_call_scope");
    assert!(scope.get(f_obs_cb.index()));
    assert!(scope.get(f_if_cb.index()));
    assert!(scope.get(f_item_gen.index()));
    assert!(scope.get(f_key_gen.index()));

    let env_fact = TaintFact {
        base: TaintBase::Heap(crate::fact::HeapKey::strong(s_rv_env)),
        fields: FieldChain::new().pushed(FieldKey::Named(lex_slot_sym(1)), 5),
    };
    assert!(prob.state_leave_owner_blocks(rv_render, FactId(0), &env_fact));
    assert!(!prob.site_may_reach_unknown(s_rv_inst));
    assert!(!prob.site_may_reach_unknown(s_v2_inst));
    assert!(!prob.site_may_reach_unknown(s_fe_arr));
    assert_eq!(
        prob.classify_dyn_prop_key_precise(p_ig_idx),
        FieldKey::AnyIndex,
        "forEachUpdateFunction itemGen formal 1 (index) must classify as FieldKey::AnyIndex"
    );
    assert_eq!(
        prob.classify_dyn_prop_key_precise(p_obs_elmt),
        FieldKey::AnyIndex,
        "observeComponentCreation2 cb formal 0 (elmtId) must classify as FieldKey::AnyIndex"
    );
}

#[test]
fn dyn_key_ctor_dominance_allows_date_now_adapter_and_diamond_across_25_sites_and_rejects_pre_read_or_delete()
 {
    #[derive(Clone, Copy)]
    enum Case {
        ValidDiamondAnd25Sites,
        HelperReadsStartBeforeInit,
        DeleteStartExists,
        OnlyOneBranchInits,
    }

    let run_case = |case: Case| -> FieldKey {
        let mut m = Module::new();
        let d_rec = m.sym.intern("Ldyn_dom;");
        let cid = ClassId::new(0);
        m.classes.push(ClassData::new(d_rec, d_rec));

        let s_start = m.sym.intern("start");
        let s_req_time = m.sym.intern("requestTime");
        let s_adapter = m.sym.intern("adapter");
        let s_ds_ref = m.sym.intern("ds");
        let s_date = m.sym.intern("Date");
        let s_now = m.sym.intern("now");
        let s_dev = m.sym.intern("DeviceInfo");
        let s_is_phone = m.sym.intern("isPhone");
        let s_max_cnt = m.sym.intern("maxCount");
        let c0 = m.consts.push(Const::Int32(0));
        let c10 = m.consts.push(Const::Int32(10));
        let c20 = m.consts.push(Const::Int32(20));
        let c_start_str = m.consts.push(Const::String(s_start));
        let empty_members = m.consts.push_array(vec![c0]);

        // `Adapter(ds)` constructor: stores `this.ds = ds`, and in `HelperReadsStartBeforeInit`
        // also reads `ds.start` while `ds.start` is still `undefined`!
        let (adp_ctor, b_adp) = add_fn_in(
            &mut m,
            cid,
            "AlbumSetDataAdapter",
            FunctionKind::Constructor,
            4,
        );
        let p_adp_this = m.functions[adp_ctor.index()].params[2];
        let p_adp_ds = m.functions[adp_ctor.index()].params[3];
        let _ = push_op(
            &mut m,
            b_adp,
            Op::StoreProp {
                object: p_adp_this,
                name: s_ds_ref,
                value: p_adp_ds,
            },
            false,
        );
        if matches!(case, Case::HelperReadsStartBeforeInit) {
            let _ = push_op(
                &mut m,
                b_adp,
                Op::LoadProp {
                    object: p_adp_ds,
                    name: s_start,
                },
                true,
            );
        }
        let _ = push_op(&mut m, b_adp, Op::Return { value: None }, false);

        // `AlbumSetDataSource` constructor:
        // `b_entry`: `this.requestTime = Date.now(); this.adapter = new AlbumSetDataAdapter(this); if (DeviceInfo.isPhone()) ...`
        // `b_then` / `b_else`: set `this.maxCount = 10 / 20`
        // `b_merge` (dominates `Return`): `this.start = 0; return;`
        let (ds_ctor, b_entry) = add_fn_in(
            &mut m,
            cid,
            "AlbumSetDataSource",
            FunctionKind::Constructor,
            3,
        );
        let b_then = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        m.functions[ds_ctor.index()].blocks.push(b_then);
        let b_else = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        m.functions[ds_ctor.index()].blocks.push(b_else);
        let b_merge = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        m.functions[ds_ctor.index()].blocks.push(b_merge);

        let p_ds_this = m.functions[ds_ctor.index()].params[2];
        let (_, v_date) = push_op(
            &mut m,
            b_entry,
            Op::TryGetGlobal {
                name: s_date,
                default: None,
            },
            true,
        );
        let (_, v_now_fn) = push_op(
            &mut m,
            b_entry,
            Op::LoadProp {
                object: v_date,
                name: s_now,
            },
            true,
        );
        let (_, v_now_val) = push_op(
            &mut m,
            b_entry,
            Op::Call {
                callee: v_now_fn,
                this: Some(v_date),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
            true,
        );
        let _ = push_op(
            &mut m,
            b_entry,
            Op::StoreProp {
                object: p_ds_this,
                name: s_req_time,
                value: v_now_val,
            },
            false,
        );

        let (_, v_adp_cls_lex) = push_op(
            &mut m,
            b_entry,
            Op::GetLexVar {
                env: EnvBase::Current,
                level: 0,
                slot: 0,
                kind: LexEnvKind::Plain,
            },
            true,
        );
        let (_, v_adp_inst) = push_op(
            &mut m,
            b_entry,
            Op::Call {
                callee: v_adp_cls_lex,
                this: None,
                args: vec![p_ds_this],
                kind: CallKind::New,
            },
            true,
        );
        let _ = push_op(
            &mut m,
            b_entry,
            Op::StoreProp {
                object: p_ds_this,
                name: s_adapter,
                value: v_adp_inst,
            },
            false,
        );

        let (_, v_dev) = push_op(
            &mut m,
            b_entry,
            Op::TryGetGlobal {
                name: s_dev,
                default: None,
            },
            true,
        );
        let (_, v_isp) = push_op(
            &mut m,
            b_entry,
            Op::LoadProp {
                object: v_dev,
                name: s_is_phone,
            },
            true,
        );
        let (_, v_cond) = push_op(
            &mut m,
            b_entry,
            Op::Call {
                callee: v_isp,
                this: Some(v_dev),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
            true,
        );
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
        m.blocks[b_then.index()].preds.push(Edge {
            from: b_entry,
            kind: EdgeKind::Normal,
        });
        m.blocks[b_else.index()].preds.push(Edge {
            from: b_entry,
            kind: EdgeKind::Normal,
        });

        let (_, v10) = push_op(&mut m, b_then, Op::LoadConst(c10), true);
        let _ = push_op(
            &mut m,
            b_then,
            Op::StoreProp {
                object: p_ds_this,
                name: s_max_cnt,
                value: v10,
            },
            false,
        );
        if matches!(case, Case::OnlyOneBranchInits) {
            let (_, v0_t) = push_op(&mut m, b_then, Op::LoadConst(c0), true);
            let _ = push_op(
                &mut m,
                b_then,
                Op::StoreProp {
                    object: p_ds_this,
                    name: s_start,
                    value: v0_t,
                },
                false,
            );
        }
        let _ = push_op(&mut m, b_then, Op::Branch { dest: b_merge }, false);

        let (_, v20) = push_op(&mut m, b_else, Op::LoadConst(c20), true);
        let _ = push_op(
            &mut m,
            b_else,
            Op::StoreProp {
                object: p_ds_this,
                name: s_max_cnt,
                value: v20,
            },
            false,
        );
        let _ = push_op(&mut m, b_else, Op::Branch { dest: b_merge }, false);

        m.blocks[b_merge.index()].preds.push(Edge {
            from: b_then,
            kind: EdgeKind::Normal,
        });
        m.blocks[b_merge.index()].preds.push(Edge {
            from: b_else,
            kind: EdgeKind::Normal,
        });
        if !matches!(case, Case::OnlyOneBranchInits) {
            let (_, v0_m) = push_op(&mut m, b_merge, Op::LoadConst(c0), true);
            let _ = push_op(
                &mut m,
                b_merge,
                Op::StoreProp {
                    object: p_ds_this,
                    name: s_start,
                    value: v0_m,
                },
                false,
            );
        }
        let _ = push_op(&mut m, b_merge, Op::Return { value: None }, false);

        // `readItem(ds)` reads `ds.start` and uses `i = ds.start + 1` (`BinOp::Add`) as a dynamic key.
        let c1 = m.consts.push(Const::Int32(1));
        let (f_reader, b_rd) = add_fn_in(&mut m, cid, "readItem", FunctionKind::Function, 4);
        let p_rd_ds = m.functions[f_reader.index()].params[3];
        let (_, v_rd_start) = push_op(
            &mut m,
            b_rd,
            Op::LoadProp {
                object: p_rd_ds,
                name: s_start,
            },
            true,
        );
        let (_, v_one) = push_op(&mut m, b_rd, Op::LoadConst(c1), true);
        let (_, v_rd_key) = push_op(
            &mut m,
            b_rd,
            Op::BinaryOp {
                op: BinOp::Add,
                lhs: v_rd_start,
                rhs: v_one,
            },
            true,
        );
        let _ = push_op(&mut m, b_rd, Op::Return { value: None }, false);

        // `func_main_0`: allocates 25 `new AlbumSetDataSource()` sites (> old 8 cap, <= 128)
        // and passes all of them to `readItem(ds)`.
        let (_f_main, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
        let _ = push_op(
            &mut m,
            b_main,
            Op::NewLexEnv {
                parent: EnvBase::Current,
                num_vars: 1,
                kind: LexEnvKind::Plain,
            },
            true,
        );
        let (_, v_adp_cls) = push_op(
            &mut m,
            b_main,
            Op::DefineClass(Box::new(DefineClassData {
                ctor: adp_ctor,
                heritage: None,
                members: empty_members,
                member_attrs: Vec::new(),
                count: 0,
            })),
            true,
        );
        let _ = push_op(
            &mut m,
            b_main,
            Op::PutLexVar {
                env: EnvBase::Current,
                level: 0,
                slot: 0,
                value: v_adp_cls,
                kind: LexEnvKind::Plain,
            },
            false,
        );
        let (_, v_ds_cls) = push_op(
            &mut m,
            b_main,
            Op::DefineClass(Box::new(DefineClassData {
                ctor: ds_ctor,
                heritage: None,
                members: empty_members,
                member_attrs: Vec::new(),
                count: 0,
            })),
            true,
        );
        let cm_rd = m.consts.push(Const::method_ref(f_reader));
        let (_, v_rd_fn) = push_op(&mut m, b_main, Op::LoadConst(cm_rd), true);

        for _ in 0..25 {
            let (_, v_inst) = push_op(
                &mut m,
                b_main,
                Op::Call {
                    callee: v_ds_cls,
                    this: None,
                    args: Vec::new(),
                    kind: CallKind::New,
                },
                true,
            );
            let _ = push_op(
                &mut m,
                b_main,
                Op::Call {
                    callee: v_rd_fn,
                    this: None,
                    args: vec![v_inst],
                    kind: CallKind::Direct,
                },
                true,
            );
        }

        if matches!(case, Case::DeleteStartExists) {
            let empty_obj = m.consts.push(Const::ObjectLiteral {
                keys: Vec::new(),
                values: Vec::new(),
            });
            let (_, v_other) = push_op(&mut m, b_main, Op::AllocObject { shape: empty_obj }, true);
            let (_, v_del_k) = push_op(&mut m, b_main, Op::LoadConst(c_start_str), true);
            let _ = push_op(
                &mut m,
                b_main,
                Op::DeleteProp {
                    object: v_other,
                    key: v_del_k,
                },
                true,
            );
        }
        let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

        let (h_fid, b_har) = add_fn_in(
            &mut m,
            cid,
            "__erek_ohos_harness__",
            FunctionKind::Function,
            3,
        );
        let _ = push_op(&mut m, b_har, Op::Return { value: None }, false);

        let links = ModuleLinkTable::build_with_harness(&m, Some(h_fid));
        let prop_stores = ClassPropStores::build(&m);
        let base_cg = CallGraph::build_with_links(&m, &links);
        let pta_cfg = PtaConfig {
            harness_func: Some(h_fid),
            ..PtaConfig::default()
        };
        let (cg, tables, stats) =
            analyze_with_links_and_roots(&m, &links, &base_cg, &pta_cfg, None).into_parts();
        let oracle = Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats));
        let reg = SummaryRegistry::with_builtins();
        let cfg = TaintConfig::default();
        let prob = TaintProblem::new_with_indexed(
            &m,
            std::borrow::Cow::Owned(links),
            prop_stores,
            &cg,
            oracle,
            &reg,
            &cfg,
            Some(h_fid),
        );
        prob.classify_dyn_prop_key_precise(v_rd_key)
    };

    assert_eq!(
        run_case(Case::ValidDiamondAnd25Sites),
        FieldKey::AnyIndex,
        "Date.now() + new Adapter(this) + if/else diamond -> this.start = 0 across 25 sites must classify as AnyIndex"
    );
    assert_eq!(
        run_case(Case::HelperReadsStartBeforeInit),
        FieldKey::AnyDynamic,
        "helper called before this.start = 0 that reads ds.start while undefined must reject as AnyDynamic"
    );
    assert_eq!(
        run_case(Case::DeleteStartExists),
        FieldKey::AnyDynamic,
        "delete obj.start anywhere in module must reject as AnyDynamic"
    );
    assert_eq!(
        run_case(Case::OnlyOneBranchInits),
        FieldKey::AnyDynamic,
        "non-dominating single-branch initialization must reject as AnyDynamic"
    );
}

#[test]
fn viewpu_user_overridden_declare_watch_is_not_hijacked_as_sdk_method() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Loverride_view;");
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    c0.role = ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: Vec::new(),
            imports: Vec::new(),
            exports: Vec::new(),
        }),
    });

    let s_secret = m.sym.intern("SECRET_SECOND_ARG");
    let s_view_pu = m.sym.intern("ViewPU");
    let s_decl_watch = m.sym.intern("declareWatch");
    let s_sink = m.sym.intern("sink_custom_declare_watch");
    let c_prop = {
        let sp = m.sym.intern("prop");
        m.consts.push(Const::String(sp))
    };

    // User-defined `declareWatch(a, b)` on `CustomView extends ViewPU` forwards `b` (`args[1]`) to sink.
    let (f_user_dw, b_dw) = add_fn_in(&mut m, cid, "declareWatch", FunctionKind::Function, 5);
    let p_dw_b = m.functions[f_user_dw.index()].params[4];
    let (_, v_sink) = push_op(
        &mut m,
        b_dw,
        Op::TryGetGlobal {
            name: s_sink,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_dw,
        Op::Call {
            callee: v_sink,
            this: None,
            args: vec![p_dw_b],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_op(&mut m, b_dw, Op::Return { value: None }, false);

    let (v_ctor, b_ctor) = add_fn_in(&mut m, cid, "CustomView", FunctionKind::Function, 3);
    let p_ctor_fn = m.functions[v_ctor.index()].params[0];
    let (_, v_this) = push_op(
        &mut m,
        b_ctor,
        Op::Call {
            callee: p_ctor_fn,
            this: None,
            args: Vec::new(),
            kind: CallKind::Super,
        },
        true,
    );
    let (_, v_prop) = push_op(&mut m, b_ctor, Op::LoadConst(c_prop), true);
    let (_, v_sec) = push_op(
        &mut m,
        b_ctor,
        Op::TryGetGlobal {
            name: s_secret,
            default: None,
        },
        true,
    );
    let (_, v_dw_m) = push_op(
        &mut m,
        b_ctor,
        Op::LoadProp {
            object: v_this,
            name: s_decl_watch,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::Call {
            callee: v_dw_m,
            this: Some(v_this),
            args: vec![v_prop, v_sec],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::Return {
            value: Some(v_this),
        },
        false,
    );

    let (_f_main, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_vpu) = push_op(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: s_view_pu,
            default: None,
        },
        true,
    );
    let c_dw_n = m.consts.push(Const::String(s_decl_watch));
    let c_dw_r = m.consts.push(Const::method_ref(f_user_dw));
    let c_cnt1 = m.consts.push(Const::Int32(1));
    let members = m.consts.push_array(vec![c_dw_n, c_dw_r, c_cnt1]);
    let (_, v_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: v_ctor,
            heritage: Some(v_vpu),
            members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let _ = push_op(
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
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "SECRET_SECOND_ARG".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink_custom_declare_watch".to_owned(),
        }],
        ..TaintConfig::default()
    };
    let rep = crate::run_taint(&m, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_custom_declare_watch"),
        "user-overridden declareWatch(a, b) on ViewPU subclass must receive args[1] normally: {:?}",
        rep.hits
    );
}
