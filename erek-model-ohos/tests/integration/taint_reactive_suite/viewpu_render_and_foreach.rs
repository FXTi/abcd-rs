//! `ViewPU` render closures, `forEachUpdateFunction`, `ViewV2` `updateParam`, and SDK bookkeeping.

use super::viewpu_declare_watch::*;
use super::*;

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
    let (_s_rv_env, _) = push_op(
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
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };
    let rep = erek_taint::run_taint(&m, &cfg);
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

    let prob = crate::taint_reactive::TestTaintInspector::build(&m, None);
    assert!(!prob.site_may_reach_unknown(s_rv_inst));
    assert!(!prob.site_may_reach_unknown(s_v2_inst));
    assert!(!prob.site_may_reach_unknown(s_fe_arr));
}
