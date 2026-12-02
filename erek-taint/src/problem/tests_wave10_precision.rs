//! Unit tests for Wave 10 (`#97`, `#99`) compiler-lowering & escape-precision invariants:
//! 1. Private closure `[[Environment]]` capture (`AllocClosure -> NewLexEnv`) decoupled from
//!    public `escaped_sites` propagation so `CommonAbility` arrow event listeners do not
//!    host-escape `this`, while closures returning heap objects to host callers DO escape
//!    their returned objects and `HarnessHeapEscape` continues tracking `NewLexEnv` across
//!    `OhosHarness` lifecycle phases.
//! 2. `build_const_str_vals` carrier initialization across normal-exit post-dominating blocks
//!    in branching `func_main_0` (plus `Const::Hole` heritage).
//! 3. 1-arg `JSON.stringify(selectParam)` (and `@kit.ArkTS` `JSON.stringify`) propagating taint
//!    to `hilog.info` without marking plain `selectParam` (`AllocObject`) in `escaped_sites`,
//!    while 2-arg dynamic-replacer `JSON.stringify` soundly marks `args[0]` escaped.

use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::Rung2AliasOracle;
use erek_analysis::dataflow::ifds::CallGraphOracle;
use erek_analysis::dataflow::pta::{PtaConfig, analyze_with_links_and_roots};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::module::{
    ClassData, ClassRole, EsModule, ExportDecl, FuncRole, ImportDecl, ModuleRecord,
    ModuleRecordKind, ModuleRequest,
};
use erek_ir::op::{DefineClassData, EnvBase, ModuleVarKind};
use erek_ir::ty::Ty;
use erek_ir::{
    Block, BlockId, CallKind, ClassId, Const, ConstId, Edge, EdgeKind, FuncId, FunctionData,
    FunctionKind, Inst, InstId, LexEnvKind, Modifiers, Module, Op, Sym, Value, ValueDef, ValueId,
};

use crate::driver::{SinkSpec, SourceSpec, TaintConfig};
use crate::names::ClassPropStores;
use crate::ohos_preset;
use crate::oracle::Oracle;
use crate::summary::SummaryRegistry;

use super::TaintProblem;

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

fn load_prop(m: &mut Module, bid: BlockId, object: ValueId, name: Sym) -> ValueId {
    push_op(m, bid, Op::LoadProp { object, name }, true).1
}

fn store_prop(m: &mut Module, bid: BlockId, object: ValueId, name: Sym, value: ValueId) {
    let _ = push_op(
        m,
        bid,
        Op::StoreProp {
            object,
            name,
            value,
        },
        false,
    );
}

fn call_method(
    m: &mut Module,
    bid: BlockId,
    recv: ValueId,
    method: Sym,
    args: Vec<ValueId>,
    with_res: bool,
) -> ValueId {
    let callee = load_prop(m, bid, recv, method);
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
    .1
}

fn call_sink(m: &mut Module, bid: BlockId, sink_sym: Sym, arg: ValueId) {
    let callee = get_global(m, bid, sink_sym);
    let _ = push_op(
        m,
        bid,
        Op::Call {
            callee,
            this: None,
            args: vec![arg],
            kind: CallKind::Direct,
        },
        false,
    );
}

fn ret_none(m: &mut Module, bid: BlockId) {
    let _ = push_op(m, bid, Op::Return { value: None }, false);
}

fn build_rung2_parts<'m>(
    aug: &'m Module,
    harness_fid: Option<FuncId>,
) -> (CallGraph, ModuleLinkTable, ClassPropStores, Oracle<'m>) {
    let links = ModuleLinkTable::build_with_harness(aug, harness_fid);
    let prop_stores = ClassPropStores::build(aug);
    let base_cg = CallGraph::build_with_links(aug, &links);
    let pta_cfg = PtaConfig {
        harness_func: harness_fid,
        ..PtaConfig::default()
    };
    let (cg, tables, stats) =
        analyze_with_links_and_roots(aug, &links, &base_cg, &pta_cfg, None).into_parts();
    assert!(!stats.capped, "PTA must converge without budget cap");
    let oracle = Oracle::rung2(Rung2AliasOracle::new(aug, tables, stats));
    (cg, links, prop_stores, oracle)
}

#[test]
fn uiability_arrow_listener_preserves_sealed_this_while_returning_closure_escapes_and_harness_tracks_lex_env()
 {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lentry/src/main/ets/CommonAbility;");
    let s_ohos_uiab = m.sym.intern("@ohos.app.ability.UIAbility");
    let s_default = m.sym.intern("default");
    let s_uiab = m.sym.intern("UIAbility");
    let s_common_ab = m.sym.intern("CommonAbility");
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    c0.role = ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: vec![ModuleRequest {
                specifier: s_ohos_uiab,
                lazy: false,
            }],
            imports: vec![ImportDecl::Regular {
                local_name: s_uiab,
                import_name: s_default,
                module_request: s_ohos_uiab,
            }],
            exports: vec![ExportDecl::Local {
                local_name: s_common_ab,
                export_name: s_default,
            }],
        }),
    });
    let d_peer = m.sym.intern("Lentry/src/main/ets/PeerModule;");
    let cid_peer = ClassId::new(1);
    let mut c_peer = ClassData::new(d_peer, d_peer);
    c_peer.role = ClassRole::ModuleRecord;
    m.classes.push(c_peer);
    m.add_module_record(ModuleRecord {
        name: d_peer,
        owner_class: Some(cid_peer),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule::default()),
    });

    let s_on_create = m.sym.intern("onCreate");
    let s_on_wsc = m.sym.intern("onWindowStageCreate");
    let s_on_fg = m.sym.intern("onForeground");
    let s_on_wse = m.sym.intern("onWindowStageEvent");
    let s_wse_fn_prop = m.sym.intern("onWindowStageEventFunc");
    let s_read_cap_prop = m.sym.intern("readCapturedSecret");
    let s_on = m.sym.intern("on");
    let s_params = m.sym.intern("parameters");
    let s_is_picker = m.sym.intern("isFromPicker");
    let s_ext_albums = m.sym.intern("extGetAlbums");
    let s_sink_picker_ok = m.sym.intern("sink_ability_picker_ok");
    let s_sink_lex_phase_ok = m.sym.intern("sink_lex_cross_phase_ok");
    let s_sink_bad_album = m.sym.intern("sink_bad_album_picker");

    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let s_ev_name = m.sym.intern("windowStageEvent");
    let c_ev_name = m.consts.push(Const::String(s_ev_name));
    let s_leak_name = m.sym.intern("leakEvent");
    let c_leak_name = m.consts.push(Const::String(s_leak_name));
    let c_zero = m.consts.push(Const::Int32(0));

    let (ab_ctor, b_ctor) = add_fn_in(&mut m, cid, "CommonAbility", FunctionKind::Constructor, 4);
    let p_ctor_fn = m.functions[ab_ctor.index()].params[0];
    let p_ctor_this = m.functions[ab_ctor.index()].params[2];
    let p_ctor_arg0 = m.functions[ab_ctor.index()].params[3];
    let (_, v_super_this) = push_op(
        &mut m,
        b_ctor,
        Op::Call {
            callee: p_ctor_fn,
            this: Some(p_ctor_this),
            args: vec![p_ctor_arg0],
            kind: CallKind::Super,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::Return {
            value: Some(v_super_this),
        },
        false,
    );

    // Helper method `onWindowStageEvent(event)` invoked by the arrow callback.
    let (f_on_wse, b_wse) = add_fn_in(&mut m, cid, "onWindowStageEvent", FunctionKind::Function, 4);
    ret_none(&mut m, b_wse);

    // Closure stored on `this.readCapturedSecret` in `onCreate` and invoked in `onForeground`.
    let (f_read_cap, b_rcap) = add_fn_in(&mut m, cid, "readCapClosure", FunctionKind::Function, 3);
    let (_, v_cap_val) = push_op(
        &mut m,
        b_rcap,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    call_sink(&mut m, b_rcap, s_sink_lex_phase_ok, v_cap_val);
    ret_none(&mut m, b_rcap);

    // `onCreate(want)`: stores `want.parameters.isFromPicker` onto `this.isFromPicker`, AND
    // captures it in `NewLexEnv` slot 0 on `this.readCapturedSecret = () => ...`.
    let (f_on_create, b_oc) = add_fn_in(&mut m, cid, "onCreate", FunctionKind::Function, 5);
    let p_oc_this = m.functions[f_on_create.index()].params[2];
    let p_oc_want = m.functions[f_on_create.index()].params[3];
    let v_w_params = load_prop(&mut m, b_oc, p_oc_want, s_params);
    let v_w_picker = load_prop(&mut m, b_oc, v_w_params, s_is_picker);
    store_prop(&mut m, b_oc, p_oc_this, s_is_picker, v_w_picker);
    let _ = push_op(
        &mut m,
        b_oc,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_oc,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: v_w_picker,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let (_, v_rc_df) = push_op(
        &mut m,
        b_oc,
        Op::DefineFunc {
            body: f_read_cap,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (_, v_rc_cl) = push_op(&mut m, b_oc, Op::AllocClosure { func: v_rc_df }, true);
    store_prop(&mut m, b_oc, p_oc_this, s_read_cap_prop, v_rc_cl);
    ret_none(&mut m, b_oc);

    // Void arrow callback `(e) => { this.onWindowStageEvent(e); }` capturing `this` via `NewLexEnv`.
    let (f_arrow_wse, b_awse) = add_fn_in(&mut m, cid, "wse_arrow", FunctionKind::Function, 4);
    let p_awse_ev = m.functions[f_arrow_wse.index()].params[3];
    let (_, v_lex_this) = push_op(
        &mut m,
        b_awse,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let _ = call_method(&mut m, b_awse, v_lex_this, s_on_wse, vec![p_awse_ev], false);
    ret_none(&mut m, b_awse);

    // Escaped callback `() => localSecretObj` that DOES return a heap object to host!
    let (f_leak_cb, b_lcb) = add_fn_in(&mut m, cid, "leak_cb", FunctionKind::Function, 3);
    let (s_local_secret_obj, v_secret_obj) =
        push_op(&mut m, b_lcb, Op::AllocObject { shape: empty_shape }, true);
    let _ = push_op(
        &mut m,
        b_lcb,
        Op::Return {
            value: Some(v_secret_obj),
        },
        false,
    );

    // `onWindowStageCreate(windowStage)`: creates `NewLexEnv` with `slot 0 = this`,
    // registers `this.onWindowStageEventFunc = (e) => ...` on `windowStage.on(...)`,
    // and also registers `leak_cb` on `windowStage.on(...)`.
    let (f_on_wsc, b_wsc) = add_fn_in(
        &mut m,
        cid,
        "onWindowStageCreate",
        FunctionKind::Function,
        4,
    );
    let p_wsc_this = m.functions[f_on_wsc.index()].params[2];
    let p_wsc_stage = m.functions[f_on_wsc.index()].params[3];
    let _ = push_op(
        &mut m,
        b_wsc,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_wsc,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: p_wsc_this,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let (_, v_awse_df) = push_op(
        &mut m,
        b_wsc,
        Op::DefineFunc {
            body: f_arrow_wse,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_awse_cl) = push_op(&mut m, b_wsc, Op::AllocClosure { func: v_awse_df }, true);
    store_prop(&mut m, b_wsc, p_wsc_this, s_wse_fn_prop, v_awse_cl);
    let v_loaded_cb = load_prop(&mut m, b_wsc, p_wsc_this, s_wse_fn_prop);
    let v_ev_str = load_const(&mut m, b_wsc, c_ev_name);
    let _ = call_method(
        &mut m,
        b_wsc,
        p_wsc_stage,
        s_on,
        vec![v_ev_str, v_loaded_cb],
        false,
    );

    let (_, v_leak_df) = push_op(
        &mut m,
        b_wsc,
        Op::DefineFunc {
            body: f_leak_cb,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (_, v_leak_cl) = push_op(&mut m, b_wsc, Op::AllocClosure { func: v_leak_df }, true);
    let v_leak_str = load_const(&mut m, b_wsc, c_leak_name);
    let _ = call_method(
        &mut m,
        b_wsc,
        p_wsc_stage,
        s_on,
        vec![v_leak_str, v_leak_cl],
        false,
    );
    ret_none(&mut m, b_wsc);

    // `onForeground`: reads `this.isFromPicker`, invokes `this.readCapturedSecret()`,
    // and checks that unrelated `extGetAlbums()[0].isFromPicker` stays clean!
    let (f_on_fg, b_fg) = add_fn_in(&mut m, cid, "onForeground", FunctionKind::Function, 3);
    let p_fg_this = m.functions[f_on_fg.index()].params[2];
    let v_own_picker = load_prop(&mut m, b_fg, p_fg_this, s_is_picker);
    call_sink(&mut m, b_fg, s_sink_picker_ok, v_own_picker);
    let _ = call_method(&mut m, b_fg, p_fg_this, s_read_cap_prop, Vec::new(), false);

    let v_pah = get_global(&mut m, b_fg, s_ext_albums);
    let (_, v_albums) = push_op(
        &mut m,
        b_fg,
        Op::Call {
            callee: v_pah,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let v_idx0 = load_const(&mut m, b_fg, c_zero);
    let (_, v_album0) = push_op(
        &mut m,
        b_fg,
        Op::LoadPropIdx {
            object: v_albums,
            index: v_idx0,
        },
        true,
    );
    let v_album_picker = load_prop(&mut m, b_fg, v_album0, s_is_picker);
    call_sink(&mut m, b_fg, s_sink_bad_album, v_album_picker);
    ret_none(&mut m, b_fg);

    // `func_main_0`: defines `CommonAbility` with `[onCreate, onWindowStageCreate, onWindowStageEvent, onForeground]`.
    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_uiab_imp) = push_op(
        &mut m,
        b_main,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let mut mem_items = Vec::new();
    for (msym, mfid) in [
        (s_on_create, f_on_create),
        (s_on_wsc, f_on_wsc),
        (s_on_wse, f_on_wse),
        (s_on_fg, f_on_fg),
    ] {
        mem_items.push(m.consts.push(Const::String(msym)));
        mem_items.push(m.consts.push(Const::method_ref(mfid)));
    }
    mem_items.push(m.consts.push(Const::Int32(4)));
    let ab_members = m.consts.push_array(mem_items);
    let (_, v_ab_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ab_ctor,
            heritage: Some(v_uiab_imp),
            members: ab_members,
            member_attrs: Vec::new(),
            count: 4,
        })),
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::StoreModuleVar {
            index: 0,
            value: v_ab_cls,
        },
        false,
    );
    ret_none(&mut m, b_main);

    let mut cfg = ohos_preset();
    cfg.sinks.extend([
        SinkSpec::Call {
            name: "sink_ability_picker_ok".to_owned(),
        },
        SinkSpec::Call {
            name: "sink_lex_cross_phase_ok".to_owned(),
        },
        SinkSpec::Call {
            name: "sink_bad_album_picker".to_owned(),
        },
    ]);

    let rep = crate::run_taint(&m, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_ability_picker_ok" && !h.path.is_empty()),
        "expected CommonAbility.isFromPicker hit: {:?}",
        rep.hits
    );
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_lex_cross_phase_ok" && !h.path.is_empty()),
        "HarnessHeapEscape must preserve closure-captured NewLexEnv across phases: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.sink == "sink_bad_album_picker"),
        "arrow listener on windowStage.on must NOT leak CommonAbility.isFromPicker to unknown albums: {:?}",
        rep.hits
    );

    let (aug, harness_fid) = erek_analysis::ohos_lifecycle::synthesize_ohos_harness(&m, None)
        .expect("UIAbility harness must synthesize");
    let reg = SummaryRegistry::with_builtins();
    let (cg, links, prop_stores, oracle) = build_rung2_parts(&aug, Some(harness_fid));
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
    let h_fd = aug.func(harness_fid).expect("harness func");
    let mut found_ab_inst = false;
    for &hb in &h_fd.blocks {
        let Some(hbb) = aug.block(hb) else { continue };
        for &hiid in &hbb.insts {
            if matches!(
                aug.inst(hiid).map(|i| &i.op),
                Some(Op::Call {
                    kind: CallKind::New,
                    ..
                })
            ) && cg.callees_of_call_at(hiid).contains(&ab_ctor)
            {
                found_ab_inst = true;
                assert!(
                    !prob.site_may_reach_unknown(hiid),
                    "CommonAbility instance {hiid:?} must NOT be in escaped_sites"
                );
            }
        }
    }
    assert!(found_ab_inst, "harness must construct CommonAbility");
    assert!(
        prob.site_may_reach_unknown(s_local_secret_obj),
        "heap object returned from externally-invocable leak_cb MUST be in escaped_sites"
    );
}

#[test]
fn constants_class_with_hole_heritage_and_branching_func_main_0_isolates_app_storage() {
    let mut m = Module::new();
    let d_const = m.sym.intern("LConstants;");
    let d_feat = m.sym.intern("LFeature;");
    let cid_const = ClassId::new(0);
    let cid_feat = ClassId::new(1);
    m.classes.push(ClassData::new(d_const, d_const));
    m.classes.push(ClassData::new(d_feat, d_feat));

    let s_const_req = m.sym.intern("./Constants");
    let s_constants = m.sym.intern("Constants");
    let s_num_prop = m.sym.intern("NUM");
    let s_select_prop = m.sym.intern("SELECT_PARAMS");
    let s_clean_prop = m.sym.intern("CLEAN_KEY");
    let s_branch_prop = m.sym.intern("BRANCH_ONLY_KEY");
    let s_select_val = m.sym.intern("selectParams");
    let s_clean_val = m.sym.intern("cleanParams");
    let s_branch_val = m.sym.intern("branchOnlyVal");
    let s_probe_val = m.sym.intern("branchFallbackProbe");

    m.classes[cid_const.index()].role = ClassRole::ModuleRecord;
    m.add_module_record(ModuleRecord {
        name: d_const,
        owner_class: Some(cid_const),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: Vec::new(),
            imports: Vec::new(),
            exports: vec![ExportDecl::Local {
                export_name: s_constants,
                local_name: s_constants,
            }],
        }),
    });
    m.classes[cid_feat.index()].role = ClassRole::ModuleRecord;
    m.add_module_record(ModuleRecord {
        name: d_feat,
        owner_class: Some(cid_feat),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: vec![ModuleRequest {
                specifier: s_const_req,
                lazy: false,
            }],
            imports: vec![ImportDecl::Regular {
                local_name: s_constants,
                import_name: s_constants,
                module_request: s_const_req,
            }],
            exports: Vec::new(),
        }),
    });

    let c_hole = m.consts.push(Const::Hole);
    let c_one = m.consts.push(Const::Int32(1));
    let c_two = m.consts.push(Const::Int32(2));
    let c_select_val = m.consts.push(Const::String(s_select_val));
    let c_clean_val = m.consts.push(Const::String(s_clean_val));
    let c_branch_val = m.consts.push(Const::String(s_branch_val));
    let c_probe_val = m.consts.push(Const::String(s_probe_val));
    let empty_members = m.consts.push(Const::ArrayLiteral(Vec::new()));

    let (f_cctor, b_cctor) =
        add_fn_in(&mut m, cid_const, "Constants", FunctionKind::Constructor, 3);
    let p_cthis = m.functions[f_cctor.index()].params[2];
    let _ = push_op(
        &mut m,
        b_cctor,
        Op::Return {
            value: Some(p_cthis),
        },
        false,
    );

    // `LConstants::func_main_0`: `entry -> (b_then | b_else) -> b_merge -> Return`.
    let (f_cmain, b_entry) = add_fn_in(&mut m, cid_const, "func_main_0", FunctionKind::Function, 3);
    let b_then = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let b_else = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let b_merge = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.functions[f_cmain.index()]
        .blocks
        .extend([b_then, b_else, b_merge]);

    let v_hole = load_const(&mut m, b_entry, c_hole);
    let (_, v_cls) = push_op(
        &mut m,
        b_entry,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_cctor,
            heritage: Some(v_hole),
            members: empty_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );
    let s_is_phone = m.sym.intern("IS_PHONE_COND");
    let v_cond = get_global(&mut m, b_entry, s_is_phone);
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
    m.blocks[b_then.index()].preds = vec![Edge {
        from: b_entry,
        kind: EdgeKind::Normal,
    }];
    m.blocks[b_else.index()].preds = vec![Edge {
        from: b_entry,
        kind: EdgeKind::Normal,
    }];
    m.blocks[b_merge.index()].preds = vec![
        Edge {
            from: b_then,
            kind: EdgeKind::Normal,
        },
        Edge {
            from: b_else,
            kind: EdgeKind::Normal,
        },
    ];

    let v_one = load_const(&mut m, b_then, c_one);
    store_prop(&mut m, b_then, v_cls, s_num_prop, v_one);
    let v_bv = load_const(&mut m, b_then, c_branch_val);
    store_prop(&mut m, b_then, v_cls, s_branch_prop, v_bv);
    let _ = push_op(&mut m, b_then, Op::Branch { dest: b_merge }, false);

    let v_two = load_const(&mut m, b_else, c_two);
    store_prop(&mut m, b_else, v_cls, s_num_prop, v_two);
    let _ = push_op(&mut m, b_else, Op::Branch { dest: b_merge }, false);

    // Post-dominating `b_merge`: initializes `SELECT_PARAMS` and `CLEAN_KEY`, then exports `Constants`.
    let v_sv = load_const(&mut m, b_merge, c_select_val);
    let v_cv = load_const(&mut m, b_merge, c_clean_val);
    store_prop(&mut m, b_merge, v_cls, s_select_prop, v_sv);
    store_prop(&mut m, b_merge, v_cls, s_clean_prop, v_cv);
    let _ = push_op(
        &mut m,
        b_merge,
        Op::StoreModuleVar {
            index: 0,
            value: v_cls,
        },
        false,
    );
    ret_none(&mut m, b_merge);

    let s_as = m.sym.intern("AppStorage");
    let s_soc = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_taint_sel = m.sym.intern("TAINT_SELECT");
    let s_taint_br = m.sym.intern("TAINT_BRANCH_ONLY");
    let s_sink_sel_ok = m.sym.intern("sink_select_ok");
    let s_sink_bad_clean = m.sym.intern("sink_bad_clean");
    let s_sink_br_fallback = m.sym.intern("sink_branch_only_fallback_ok");

    let (f_feat, b_f) = add_fn_in(&mut m, cid_feat, "run_feature", FunctionKind::Function, 3);
    let v_as = get_global(&mut m, b_f, s_as);
    let (_, v_imp) = push_op(
        &mut m,
        b_f,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_f,
        Op::ThrowUndefinedIfHoleWithName {
            name: s_constants,
            value: v_imp,
        },
        false,
    );
    let v_k_sel = load_prop(&mut m, b_f, v_imp, s_select_prop);
    let v_t_sel = get_global(&mut m, b_f, s_taint_sel);
    let _ = call_method(&mut m, b_f, v_as, s_soc, vec![v_k_sel, v_t_sel], false);

    let v_k_sel_r = load_prop(&mut m, b_f, v_imp, s_select_prop);
    let v_got_sel = call_method(&mut m, b_f, v_as, s_get, vec![v_k_sel_r], true);
    call_sink(&mut m, b_f, s_sink_sel_ok, v_got_sel);

    let v_k_clean_r = load_prop(&mut m, b_f, v_imp, s_clean_prop);
    let v_got_clean = call_method(&mut m, b_f, v_as, s_get, vec![v_k_clean_r], true);
    call_sink(&mut m, b_f, s_sink_bad_clean, v_got_clean);

    let v_k_br = load_prop(&mut m, b_f, v_imp, s_branch_prop);
    let v_t_br = get_global(&mut m, b_f, s_taint_br);
    let _ = call_method(&mut m, b_f, v_as, s_soc, vec![v_k_br, v_t_br], false);
    let v_probe = load_const(&mut m, b_f, c_probe_val);
    let v_got_probe = call_method(&mut m, b_f, v_as, s_get, vec![v_probe], true);
    call_sink(&mut m, b_f, s_sink_br_fallback, v_got_probe);
    ret_none(&mut m, b_f);

    let (_, b_fmain) = add_fn_in(&mut m, cid_feat, "func_main_0", FunctionKind::Function, 3);
    let (_, vf) = push_op(
        &mut m,
        b_fmain,
        Op::DefineFunc {
            body: f_feat,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_fmain,
        Op::Call {
            callee: vf,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        false,
    );
    ret_none(&mut m, b_fmain);

    // Sub-run 1: `TAINT_SELECT` -> `sink_select_ok` MUST hit, `sink_bad_clean` MUST NOT hit!
    let cfg_precise = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_SELECT".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_select_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_clean".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };
    let rep1 = crate::run_taint(&m, &cfg_precise);
    assert!(
        rep1.hits
            .iter()
            .any(|h| h.sink == "sink_select_ok" && !h.path.is_empty()),
        "post-dominating Constants.SELECT_PARAMS must resolve: {:?}",
        rep1.hits
    );
    assert!(
        !rep1.hits.iter().any(|h| h.sink == "sink_bad_clean"),
        "post-dominating Constants.SELECT_PARAMS must isolate from CLEAN_KEY: {:?}",
        rep1.hits
    );

    // Sub-run 2: `TAINT_BRANCH_ONLY` (written only in `b_then`, NOT post-dominating) -> degrades to `STORAGE_ANY_SYM`!
    let cfg_branch_sound = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_BRANCH_ONLY".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink_branch_only_fallback_ok".to_owned(),
        }],
        ..TaintConfig::default()
    };
    let rep2 = crate::run_taint(&m, &cfg_branch_sound);
    assert!(
        rep2.hits
            .iter()
            .any(|h| h.sink == "sink_branch_only_fallback_ok" && !h.path.is_empty()),
        "non-post-dominating Constants.BRANCH_ONLY_KEY must degrade to STORAGE_ANY_SYM: {:?}",
        rep2.hits
    );
}

#[test]
fn one_arg_json_stringify_keeps_select_params_unescaped_while_propagating_taint_to_hilog() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lentry/src/main/ets/PickerParse;");
    let s_kit_arkts = m.sym.intern("@kit.ArkTS");
    let s_kit_perf = m.sym.intern("@kit.PerformanceAnalysisKit");
    let s_json = m.sym.intern("JSON");
    let s_hilog = m.sym.intern("hilog");
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    c0.role = ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: vec![
                ModuleRequest {
                    specifier: s_kit_arkts,
                    lazy: false,
                },
                ModuleRequest {
                    specifier: s_kit_perf,
                    lazy: false,
                },
            ],
            imports: vec![
                ImportDecl::Regular {
                    local_name: s_json,
                    import_name: s_json,
                    module_request: s_kit_arkts,
                },
                ImportDecl::Regular {
                    local_name: s_hilog,
                    import_name: s_hilog,
                    module_request: s_kit_perf,
                },
            ],
            exports: Vec::new(),
        }),
    });

    let s_stringify = m.sym.intern("stringify");
    let s_info = m.sym.intern("info");
    let s_bundle = m.sym.intern("bundleName");
    let s_taint_src = m.sym.intern("TAINT_WANT_BUNDLE");
    let s_dyn_rep = m.sym.intern("DYN_REPLACER");
    let s_ext_other = m.sym.intern("extGetOtherParam");
    let s_sink_bad_other = m.sym.intern("sink_bad_other_bundle");

    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let c_dom = m.consts.push(Const::Int32(0));
    let s_tag = m.sym.intern("PickerTag");
    let c_tag = m.consts.push(Const::String(s_tag));

    let (f_parse, b_p) = add_fn_in(&mut m, cid, "parseWant", FunctionKind::Function, 3);
    let (s_select_param, v_sp) = push_op(&mut m, b_p, Op::AllocObject { shape: empty_shape }, true);
    let v_taint = get_global(&mut m, b_p, s_taint_src);
    store_prop(&mut m, b_p, v_sp, s_bundle, v_taint);

    // 1-arg global `JSON.stringify(selectParam)` AND `@kit.ArkTS` `JSON.stringify(selectParam)` -> `hilog.info`.
    let v_glob_json = get_global(&mut m, b_p, s_json);
    let v_str1 = call_method(&mut m, b_p, v_glob_json, s_stringify, vec![v_sp], true);
    let (_, v_kit_json) = push_op(
        &mut m,
        b_p,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let v_str2 = call_method(&mut m, b_p, v_kit_json, s_stringify, vec![v_sp], true);
    let (_, v_hilog) = push_op(
        &mut m,
        b_p,
        Op::LoadModuleVar {
            index: 1,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let v_dom = load_const(&mut m, b_p, c_dom);
    let v_tag = load_const(&mut m, b_p, c_tag);
    let _ = call_method(
        &mut m,
        b_p,
        v_hilog,
        s_info,
        vec![v_dom, v_tag, v_str1, v_str2],
        false,
    );

    // 2-arg `JSON.stringify(replacerTarget, DYN_REPLACER)` MUST mark `replacerTarget` escaped!
    let (s_replacer_obj, v_rep_obj) =
        push_op(&mut m, b_p, Op::AllocObject { shape: empty_shape }, true);
    let v_dyn_rep = get_global(&mut m, b_p, s_dyn_rep);
    let _ = call_method(
        &mut m,
        b_p,
        v_glob_json,
        s_stringify,
        vec![v_rep_obj, v_dyn_rep],
        true,
    );

    // Unrelated external object's `.bundleName` must NOT be tainted by `selectParam`!
    let v_ext = get_global(&mut m, b_p, s_ext_other);
    let (_, v_other_obj) = push_op(
        &mut m,
        b_p,
        Op::Call {
            callee: v_ext,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let v_other_bundle = load_prop(&mut m, b_p, v_other_obj, s_bundle);
    call_sink(&mut m, b_p, s_sink_bad_other, v_other_bundle);
    ret_none(&mut m, b_p);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, vf) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_parse,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        false,
    );
    ret_none(&mut m, b_main);

    let mut cfg = ohos_preset();
    cfg.sources.push(SourceSpec::GlobalLoad {
        name: "TAINT_WANT_BUNDLE".to_owned(),
    });
    cfg.sinks.push(SinkSpec::Call {
        name: "sink_bad_other_bundle".to_owned(),
    });

    let rep = crate::run_taint(&m, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink.contains("hilog.info") && !h.path.is_empty()),
        "expected JSON.stringify(selectParam) -> hilog.info hit: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.sink == "sink_bad_other_bundle"),
        "1-arg JSON.stringify(selectParam) must NOT host-escape selectParam: {:?}",
        rep.hits
    );

    let reg = SummaryRegistry::with_builtins();
    let (cg, links, prop_stores, oracle) = build_rung2_parts(&m, None);
    let prob = TaintProblem::new_with_indexed(
        &m,
        std::borrow::Cow::Owned(links),
        prop_stores,
        &cg,
        oracle,
        &reg,
        &cfg,
        None,
    );
    assert!(
        !prob.site_may_reach_unknown(s_select_param),
        "1-arg JSON.stringify must NOT mark selectParam in escaped_sites"
    );
    assert!(
        prob.site_may_reach_unknown(s_replacer_obj),
        "2-arg JSON.stringify with dynamic replacer MUST mark arg0 in escaped_sites"
    );
}
