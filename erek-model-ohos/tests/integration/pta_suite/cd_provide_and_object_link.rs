//! `@Provide`/`@Consume`, `@StorageLink`, and nested `@ObjectLink` `GetRawObject` closed-dispatch tests.

use super::cd_album_page_fixture::*;
use super::*;
use erek_analysis::callgraph::{ClosedDispatchIndex, NoAliasOracle};
use erek_ir::op::{CmpOp, LexEnvKind, MemberAttrs};
use erek_ir::{DefineClassData, FunctionData, FunctionKind};

#[test]
fn arkui_provide_consume_and_storage_link_soundness() {
    let mut m = mk_module();

    let (ds_ctor, ds_cbb, ds_cp) = add_fn(&mut m, "AlbumSrc", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        ds_cbb,
        Op::Return {
            value: Some(ds_cp[2]),
        },
    );
    let (ds_load, ds_lbb, _) = add_fn(&mut m, "loadData", FunctionKind::Function, 0);
    emit_void(&mut m, ds_lbb, Op::Return { value: None });

    let (parent_ctor, p_cbb, p_cp) = add_fn(&mut m, "ParentView", FunctionKind::Constructor, 2);
    let (child_ctor, c_cbb, c_cp) = add_fn(&mut m, "ChildView", FunctionKind::Constructor, 2);
    let (child_show, cs_bb, cs_p) = add_fn(&mut m, "onPageShow", FunctionKind::Function, 0);
    let (_, main_bb, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);

    let ds_cls = define_class(
        &mut m,
        main_bb,
        ds_ctor,
        None,
        &[("loadData", ds_load, FunctionKind::Function, false)],
    );
    let _ = emit(
        &mut m,
        main_bb,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
    );
    emit_void(
        &mut m,
        main_bb,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: ds_cls,
            kind: LexEnvKind::Plain,
        },
    );

    let vpu = try_global(&mut m, main_bb, "ViewPU");
    let _parent_cls = define_class(&mut m, main_bb, parent_ctor, Some(vpu), &[]);
    let child_cls = define_class(
        &mut m,
        main_bb,
        child_ctor,
        Some(vpu),
        &[("onPageShow", child_show, FunctionKind::Function, false)],
    );
    let child_proto = load_prop(&mut m, main_bb, child_cls, "prototype");
    attach_reactive_bridge(
        &mut m,
        main_bb,
        child_proto,
        "consumed",
        "__consumed",
        false,
    );
    attach_reactive_bridge(&mut m, main_bb, child_proto, "missing", "__missing", false);
    attach_reactive_bridge(&mut m, main_bb, child_proto, "storage", "__storage", false);

    // ParentView constructor: `@Provide("albumSrc") src = new AlbumSrc()`
    let (_, p_this) = emit_call(
        &mut m,
        p_cbb,
        p_cp[0],
        Some(p_cp[2]),
        vec![p_cp[3], p_cp[4]],
        CallKind::Super,
    );
    let p_ds_cls = emit(
        &mut m,
        p_cbb,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    let (prov_ds_alloc, p_ds_inst) =
        emit_call(&mut m, p_cbb, p_ds_cls, None, vec![], CallKind::New);
    let obs_ctor = try_global(&mut m, p_cbb, "ObservedPropertyObjectPU");
    let p_name = load_string(&mut m, p_cbb, "src");
    let (_, p_wrapper) = emit_call(
        &mut m,
        p_cbb,
        obs_ctor,
        None,
        vec![p_ds_inst, p_this, p_name],
        CallKind::New,
    );
    store_prop(&mut m, p_cbb, p_this, "__src", p_wrapper);
    let add_prov_fn = load_prop(&mut m, p_cbb, p_this, "addProvidedVar");
    let alias_str = load_string(&mut m, p_cbb, "albumSrc");
    let _ = emit_call(
        &mut m,
        p_cbb,
        add_prov_fn,
        Some(p_this),
        vec![alias_str, p_wrapper],
        CallKind::Dynamic,
    );
    emit_void(
        &mut m,
        p_cbb,
        Op::Return {
            value: Some(p_this),
        },
    );

    // ChildView constructor: initializeConsume("albumSrc"), initializeConsume("missing"),
    // and createLocalStorageLink("shared", new AlbumSrc(), "storage")
    let (_, c_this) = emit_call(
        &mut m,
        c_cbb,
        c_cp[0],
        Some(c_cp[2]),
        vec![c_cp[3], c_cp[4]],
        CallKind::Super,
    );
    let ic_fn1 = load_prop(&mut m, c_cbb, c_this, "initializeConsume");
    let a1 = load_string(&mut m, c_cbb, "albumSrc");
    let pn1 = load_string(&mut m, c_cbb, "consumed");
    let (_, w_cons) = emit_call(
        &mut m,
        c_cbb,
        ic_fn1,
        Some(c_this),
        vec![a1, pn1],
        CallKind::Dynamic,
    );
    store_prop(&mut m, c_cbb, c_this, "__consumed", w_cons);

    let ic_fn2 = load_prop(&mut m, c_cbb, c_this, "initializeConsume");
    let a2 = load_string(&mut m, c_cbb, "missing");
    let pn2 = load_string(&mut m, c_cbb, "missing");
    let (_, w_miss) = emit_call(
        &mut m,
        c_cbb,
        ic_fn2,
        Some(c_this),
        vec![a2, pn2],
        CallKind::Dynamic,
    );
    store_prop(&mut m, c_cbb, c_this, "__missing", w_miss);

    let c_ds_cls = emit(
        &mut m,
        c_cbb,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    let (st_default_alloc, st_default) =
        emit_call(&mut m, c_cbb, c_ds_cls, None, vec![], CallKind::New);
    let st_fn = load_prop(&mut m, c_cbb, c_this, "createLocalStorageLink");
    let skey = load_string(&mut m, c_cbb, "shared");
    let spn = load_string(&mut m, c_cbb, "storage");
    let (st_call_iid, w_stor) = emit_call(
        &mut m,
        c_cbb,
        st_fn,
        Some(c_this),
        vec![skey, st_default, spn],
        CallKind::Dynamic,
    );
    store_prop(&mut m, c_cbb, c_this, "__storage", w_stor);
    emit_void(
        &mut m,
        c_cbb,
        Op::Return {
            value: Some(c_this),
        },
    );

    // ChildView::onPageShow calls loadData() on `this.consumed`, `this.missing`, `this.storage`
    let v_cons = load_prop(&mut m, cs_bb, cs_p[2], "consumed");
    let cal_cons = load_prop(&mut m, cs_bb, v_cons, "loadData");
    let (call_cons, _) = emit_call(
        &mut m,
        cs_bb,
        cal_cons,
        Some(v_cons),
        vec![],
        CallKind::Dynamic,
    );

    let v_miss = load_prop(&mut m, cs_bb, cs_p[2], "missing");
    let cal_miss = load_prop(&mut m, cs_bb, v_miss, "loadData");
    let (call_miss, _) = emit_call(
        &mut m,
        cs_bb,
        cal_miss,
        Some(v_miss),
        vec![],
        CallKind::Dynamic,
    );

    let v_stor = load_prop(&mut m, cs_bb, cs_p[2], "storage");
    let cal_stor = load_prop(&mut m, cs_bb, v_stor, "loadData");
    let (call_stor, r_stor) = emit_call(
        &mut m,
        cs_bb,
        cal_stor,
        Some(v_stor),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(
        &mut m,
        cs_bb,
        Op::Return {
            value: Some(r_stor),
        },
    );
    emit_void(&mut m, main_bb, Op::Return { value: None });

    let entry = EntryModelCompat::build(&m, None);
    let em = entry.active_module(&m);
    let harness = entry.harness_func;
    let links_val = ohos_links_with_harness(em, harness);
    let links = &links_val;

    let arkui_idx = build_ohos_reactive_index(em, links);
    assert_eq!(
        arkui_idx.wrapper_kind(st_call_iid),
        Some(ReactiveWrapperKind::ChannelBacked)
    );

    let base_cg = ohos_cg_with_links(em, links);
    let closed = ohos_closed_dispatch_default(em, links, &base_cg, &NoAliasOracle, harness);
    let ref_cg = CallGraph::refine_with_closed_dispatch(em, links, &base_cg, &closed);

    assert!(ref_cg.edge_at(call_cons).unwrap().resolution_complete);
    assert_eq!(
        ref_cg.edge_at(call_cons).unwrap().targets,
        CallTargets::Resolved(vec![ds_load])
    );
    assert!(!ref_cg.edge_at(call_miss).unwrap().resolution_complete);
    assert!(!ref_cg.edge_at(call_stor).unwrap().resolution_complete);

    let cfg = PtaConfig {
        harness_func: harness,
        ..PtaConfig::default()
    };
    let (pta_cg, tables, stats) =
        analyze_with_links_and_roots(em, links, &base_cg, &cfg, None).into_parts();
    assert!(pta_cg.edge_at(call_cons).unwrap().resolution_complete);
    assert!(!pta_cg.edge_at(call_miss).unwrap().resolution_complete);
    assert!(pta_cg.edge_at(call_stor).unwrap().resolution_complete);

    let oracle = Rung2AliasOracle::new(em, tables, stats);
    let q_cons = oracle.query(v_cons, call_cons);
    assert!(!q_cons.has_unknown);
    assert_eq!(q_cons.sites.iter().collect::<Vec<_>>(), vec![prov_ds_alloc]);
    assert!(oracle.query(v_miss, call_miss).has_unknown);
    let q_stor = oracle.query(v_stor, call_stor);
    assert!(!q_stor.has_unknown);
    assert_eq!(
        q_stor.sites.iter().collect::<Vec<_>>(),
        vec![st_default_alloc]
    );
}

#[test]
fn arkui_nesed_object_link_get_raw_object_and_two_way_link() {
    let mut m = mk_module();

    let (ctor_a, cbb_a, cp_a) = add_fn(&mut m, "ItemA", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        cbb_a,
        Op::Return {
            value: Some(cp_a[2]),
        },
    );
    let (render_a, rbb_a, _) = add_fn(&mut m, "renderItem", FunctionKind::Function, 0);
    emit_void(&mut m, rbb_a, Op::Return { value: None });

    let (ctor_b, cbb_b, cp_b) = add_fn(&mut m, "ItemB", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        cbb_b,
        Op::Return {
            value: Some(cp_b[2]),
        },
    );
    let (render_b, rbb_b, _) = add_fn(&mut m, "renderItem", FunctionKind::Function, 0);
    emit_void(&mut m, rbb_b, Op::Return { value: None });

    let (obj_child_ctor, oc_cbb, oc_cp) =
        add_fn(&mut m, "ObjLinkChild", FunctionKind::Constructor, 2);
    let (obj_child_build, oc_bbb, oc_bp) = add_fn(&mut m, "build", FunctionKind::Function, 0);

    let (link_child_ctor, lc_cbb, lc_cp) =
        add_fn(&mut m, "TwoWayChild", FunctionKind::Constructor, 2);
    let (link_child_build, lc_bbb, lc_bp) = add_fn(&mut m, "build", FunctionKind::Function, 0);

    let (parent_ctor, p_cbb, p_cp) = add_fn(&mut m, "ParentView", FunctionKind::Constructor, 2);
    let (parent_init_render, pir_bb, pir_p) =
        add_fn(&mut m, "initialRender", FunctionKind::Function, 0);
    let (parent_show, ps_bb, ps_p) = add_fn(&mut m, "onPageShow", FunctionKind::Function, 0);

    let (_, main_bb, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);
    let raw_cls_a = define_class(
        &mut m,
        main_bb,
        ctor_a,
        None,
        &[("renderItem", render_a, FunctionKind::Function, false)],
    );
    let obs_dec_fn = try_global(&mut m, main_bb, "Observed");
    let (_, dec_cls_a) = emit_call(
        &mut m,
        main_bb,
        obs_dec_fn,
        None,
        vec![raw_cls_a],
        CallKind::Dynamic,
    );
    let raw_cls_b = define_class(
        &mut m,
        main_bb,
        ctor_b,
        None,
        &[("renderItem", render_b, FunctionKind::Function, false)],
    );

    let _ = emit(
        &mut m,
        main_bb,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 4,
            kind: LexEnvKind::Plain,
        },
    );
    for (slot, val) in [(0, dec_cls_a), (1, raw_cls_b)] {
        emit_void(
            &mut m,
            main_bb,
            Op::PutLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot,
                value: val,
                kind: LexEnvKind::Plain,
            },
        );
    }

    let vpu = try_global(&mut m, main_bb, "ViewPU");
    let oc_cls = define_class(
        &mut m,
        main_bb,
        obj_child_ctor,
        Some(vpu),
        &[("build", obj_child_build, FunctionKind::Function, false)],
    );
    let lc_cls = define_class(
        &mut m,
        main_bb,
        link_child_ctor,
        Some(vpu),
        &[("build", link_child_build, FunctionKind::Function, false)],
    );
    let p_cls = define_class(
        &mut m,
        main_bb,
        parent_ctor,
        Some(vpu),
        &[
            (
                "initialRender",
                parent_init_render,
                FunctionKind::Function,
                false,
            ),
            ("onPageShow", parent_show, FunctionKind::Function, false),
        ],
    );
    for (slot, val) in [(2, oc_cls), (3, lc_cls)] {
        emit_void(
            &mut m,
            main_bb,
            Op::PutLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot,
                value: val,
                kind: LexEnvKind::Plain,
            },
        );
    }

    let oc_proto = load_prop(&mut m, main_bb, oc_cls, "prototype");
    attach_reactive_bridge(&mut m, main_bb, oc_proto, "objItem", "__objItem", true);
    let lc_proto = load_prop(&mut m, main_bb, lc_cls, "prototype");
    attach_reactive_bridge(&mut m, main_bb, lc_proto, "linkItem", "__linkItem", false);
    let p_proto = load_prop(&mut m, main_bb, p_cls, "prototype");
    attach_reactive_bridge(&mut m, main_bb, p_proto, "stateItem", "__stateItem", false);

    // ObjLinkChild constructor (`SynchedPropertyNesedObjectPU` — ets_loader spelling!)
    let (_, oc_this) = emit_call(
        &mut m,
        oc_cbb,
        oc_cp[0],
        Some(oc_cp[2]),
        vec![oc_cp[3], oc_cp[4]],
        CallKind::Super,
    );
    let oc_init = load_prop(&mut m, oc_cbb, oc_cp[4], "objItem");
    let nesed_ctor = try_global(&mut m, oc_cbb, "SynchedPropertyNesedObjectPU");
    let oc_pn = load_string(&mut m, oc_cbb, "objItem");
    let (nesed_call_iid, oc_w) = emit_call(
        &mut m,
        oc_cbb,
        nesed_ctor,
        None,
        vec![oc_init, oc_this, oc_pn],
        CallKind::New,
    );
    store_prop(&mut m, oc_cbb, oc_this, "__objItem", oc_w);
    emit_void(
        &mut m,
        oc_cbb,
        Op::Return {
            value: Some(oc_this),
        },
    );

    let oc_val = load_prop(&mut m, oc_bbb, oc_bp[2], "objItem");
    let oc_cal = load_prop(&mut m, oc_bbb, oc_val, "renderItem");
    let (oc_render_call, oc_res) = emit_call(
        &mut m,
        oc_bbb,
        oc_cal,
        Some(oc_val),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(
        &mut m,
        oc_bbb,
        Op::Return {
            value: Some(oc_res),
        },
    );

    // TwoWayChild constructor (`SynchedPropertyObjectTwoWayPU`) + `this.linkItem = new ItemB()`
    let (_, lc_this) = emit_call(
        &mut m,
        lc_cbb,
        lc_cp[0],
        Some(lc_cp[2]),
        vec![lc_cp[3], lc_cp[4]],
        CallKind::Super,
    );
    let lc_init = load_prop(&mut m, lc_cbb, lc_cp[4], "linkItem");
    let tw_ctor = try_global(&mut m, lc_cbb, "SynchedPropertyObjectTwoWayPU");
    let lc_pn = load_string(&mut m, lc_cbb, "linkItem");
    let (_, lc_w) = emit_call(
        &mut m,
        lc_cbb,
        tw_ctor,
        None,
        vec![lc_init, lc_this, lc_pn],
        CallKind::New,
    );
    store_prop(&mut m, lc_cbb, lc_this, "__linkItem", lc_w);
    emit_void(
        &mut m,
        lc_cbb,
        Op::Return {
            value: Some(lc_this),
        },
    );

    let b_cls_ref = emit(
        &mut m,
        lc_bbb,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 1,
            kind: LexEnvKind::Plain,
        },
    );
    let (_, new_b) = emit_call(&mut m, lc_bbb, b_cls_ref, None, vec![], CallKind::New);
    store_prop(&mut m, lc_bbb, lc_bp[2], "linkItem", new_b);
    emit_void(&mut m, lc_bbb, Op::Return { value: None });

    // ParentView constructor + initialRender + onPageShow
    let (_, p_this) = emit_call(
        &mut m,
        p_cbb,
        p_cp[0],
        Some(p_cp[2]),
        vec![p_cp[3], p_cp[4]],
        CallKind::Super,
    );
    let a_cls_ref = emit(
        &mut m,
        p_cbb,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    let (_, new_a) = emit_call(&mut m, p_cbb, a_cls_ref, None, vec![], CallKind::New);
    let obs_ctor = try_global(&mut m, p_cbb, "ObservedPropertyObjectPU");
    let st_pn = load_string(&mut m, p_cbb, "stateItem");
    let (_, st_w) = emit_call(
        &mut m,
        p_cbb,
        obs_ctor,
        None,
        vec![new_a, p_this, st_pn],
        CallKind::New,
    );
    store_prop(&mut m, p_cbb, p_this, "__stateItem", st_w);
    emit_void(
        &mut m,
        p_cbb,
        Op::Return {
            value: Some(p_this),
        },
    );

    let p_state_val = load_prop(&mut m, pir_bb, pir_p[2], "stateItem");
    let p_oc_params = alloc_object(&mut m, pir_bb);
    store_prop(&mut m, pir_bb, p_oc_params, "objItem", p_state_val);
    let oc_cls_ref = emit(
        &mut m,
        pir_bb,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 2,
            kind: LexEnvKind::Plain,
        },
    );
    let _ = emit_call(
        &mut m,
        pir_bb,
        oc_cls_ref,
        None,
        vec![pir_p[2], p_oc_params],
        CallKind::New,
    );

    let p_state_wrapper = load_prop(&mut m, pir_bb, pir_p[2], "__stateItem");
    let p_lc_params = alloc_object(&mut m, pir_bb);
    store_prop(&mut m, pir_bb, p_lc_params, "linkItem", p_state_wrapper);
    let lc_cls_ref = emit(
        &mut m,
        pir_bb,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 3,
            kind: LexEnvKind::Plain,
        },
    );
    let _ = emit_call(
        &mut m,
        pir_bb,
        lc_cls_ref,
        None,
        vec![pir_p[2], p_lc_params],
        CallKind::New,
    );
    emit_void(&mut m, pir_bb, Op::Return { value: None });

    let ps_val = load_prop(&mut m, ps_bb, ps_p[2], "stateItem");
    let ps_cal = load_prop(&mut m, ps_bb, ps_val, "renderItem");
    let (parent_render_call, ps_res) = emit_call(
        &mut m,
        ps_bb,
        ps_cal,
        Some(ps_val),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(
        &mut m,
        ps_bb,
        Op::Return {
            value: Some(ps_res),
        },
    );
    emit_void(&mut m, main_bb, Op::Return { value: None });

    let entry = EntryModelCompat::build(&m, None);
    let em = entry.active_module(&m);
    let harness = entry.harness_func;
    let links_val = ohos_links_with_harness(em, harness);
    let links = &links_val;

    let arkui_idx = build_ohos_reactive_index(em, links);
    assert_eq!(
        arkui_idx.wrapper_kind(nesed_call_iid),
        Some(ReactiveWrapperKind::SynchedObjectLink)
    );

    let mut expected = vec![render_a, render_b];
    expected.sort();

    let base_cg = ohos_cg_with_links(em, links);
    let closed = ohos_closed_dispatch_default(em, links, &base_cg, &NoAliasOracle, harness);
    let ref_cg = CallGraph::refine_with_closed_dispatch(em, links, &base_cg, &closed);
    for call_iid in [parent_render_call, oc_render_call] {
        let edge = ref_cg.edge_at(call_iid).unwrap();
        assert_eq!(edge.targets, CallTargets::Resolved(expected.clone()));
        assert!(edge.resolution_complete);
    }

    let cfg = PtaConfig {
        harness_func: harness,
        ..PtaConfig::default()
    };
    let (pta_cg, _, _) = analyze_with_links_and_roots(em, links, &base_cg, &cfg, None).into_parts();
    for call_iid in [parent_render_call, oc_render_call] {
        let edge = pta_cg.edge_at(call_iid).unwrap();
        assert_eq!(edge.targets, CallTargets::Resolved(expected.clone()));
        assert!(edge.resolution_complete);
    }
}
