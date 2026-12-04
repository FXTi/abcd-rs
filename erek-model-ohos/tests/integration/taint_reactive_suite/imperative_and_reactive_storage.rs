//! Imperative & reactive `AppStorage` / `LocalStorage` field chains, dynamic keys, and 256-caller cap.

use super::ability_super_and_sealed::*;
use super::*;

#[test]
fn imperative_app_storage_set_or_create_and_get_preserve_field_chains_without_host_escape() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lselect_params_storage;");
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
    let d_peer = m.sym.intern("Lselect_params_peer;");
    let mut c1 = ClassData::new(d_peer, d_peer);
    c1.role = erek_ir::ClassRole::ModuleRecord;
    m.classes.push(c1);
    m.add_module_record(erek_ir::ModuleRecord {
        name: d_peer,
        owner_class: Some(ClassId::new(1)),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule::default()),
    });

    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_has = m.sym.intern("has");
    let s_delete = m.sym.intern("delete");
    let s_keys = m.sym.intern("keys");
    let s_size = m.sym.intern("size");
    let s_bundle = m.sym.intern("bundleName");
    let s_clean = m.sym.intern("cleanFlag");
    let s_taint_src = m.sym.intern("TAINT_BUNDLE");
    let s_taint_key = m.sym.intern("TAINT_KEY");
    let s_ext_albums = m.sym.intern("extGetAlbums");
    let s_sink_ok = m.sym.intern("sink_bundle_ok");
    let s_sink_bad_clean = m.sym.intern("sink_bad_clean_field");
    let s_sink_bad_other = m.sym.intern("sink_bad_other_key");
    let s_sink_bad_tkey = m.sym.intern("sink_bad_tainted_key");
    let s_sink_bad_album = m.sym.intern("sink_bad_album_bundle");
    let s_sink_bad_bk = m.sym.intern("sink_bad_bookkeeping");

    let c_key_sel = {
        let sk = m.sym.intern("selectParams");
        m.consts.push(Const::String(sk))
    };
    let c_key_other = {
        let sk = m.sym.intern("otherKey");
        m.consts.push(Const::String(sk))
    };
    let c_zero = m.consts.push(Const::Int32(0));
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    let (f_writer, b_wr) = add_fn_in(&mut m, cid, "writer", FunctionKind::Function, 3);
    let (s_select_params, v_p) =
        push_op(&mut m, b_wr, Op::AllocObject { shape: empty_shape }, true);
    let v_taint = get_global(&mut m, b_wr, s_taint_src);
    store_prop(&mut m, b_wr, v_p, s_bundle, v_taint);
    let v_c0 = load_const(&mut m, b_wr, c_zero);
    store_prop(&mut m, b_wr, v_p, s_clean, v_c0);
    let v_as_w = get_global(&mut m, b_wr, s_app_storage);
    let v_ksel_w = load_const(&mut m, b_wr, c_key_sel);
    let v_soc_ret = call_method(
        &mut m,
        b_wr,
        v_as_w,
        s_set_or_create,
        vec![v_ksel_w, v_p],
        true,
    );
    call_sink(&mut m, b_wr, s_sink_bad_bk, v_soc_ret);
    ret_none(&mut m, b_wr);

    let (f_reader, b_rd) = add_fn_in(&mut m, cid, "reader", FunctionKind::Function, 3);
    let v_as_r = get_global(&mut m, b_rd, s_app_storage);
    let v_ksel_r = load_const(&mut m, b_rd, c_key_sel);
    let v_got_sel = call_method(&mut m, b_rd, v_as_r, s_get, vec![v_ksel_r], true);
    let v_got_bundle = load_prop(&mut m, b_rd, v_got_sel, s_bundle);
    call_sink(&mut m, b_rd, s_sink_ok, v_got_bundle);

    let v_got_clean = load_prop(&mut m, b_rd, v_got_sel, s_clean);
    call_sink(&mut m, b_rd, s_sink_bad_clean, v_got_clean);

    let v_koth = load_const(&mut m, b_rd, c_key_other);
    let v_got_oth = call_method(&mut m, b_rd, v_as_r, s_get, vec![v_koth], true);
    let v_oth_bundle = load_prop(&mut m, b_rd, v_got_oth, s_bundle);
    call_sink(&mut m, b_rd, s_sink_bad_other, v_oth_bundle);

    let v_tkey = get_global(&mut m, b_rd, s_taint_key);
    let v_got_by_tkey = call_method(&mut m, b_rd, v_as_r, s_get, vec![v_tkey], true);
    let v_tkey_clean = load_prop(&mut m, b_rd, v_got_by_tkey, s_clean);
    call_sink(&mut m, b_rd, s_sink_bad_tkey, v_tkey_clean);

    for bk_sym in [s_has, s_delete, s_keys, s_size] {
        let v_bk_res = call_method(&mut m, b_rd, v_as_r, bk_sym, vec![v_tkey], true);
        call_sink(&mut m, b_rd, s_sink_bad_bk, v_bk_res);
    }

    let v_pah = get_global(&mut m, b_rd, s_ext_albums);
    let (_, v_albums) = push_op(
        &mut m,
        b_rd,
        Op::Call {
            callee: v_pah,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let v_idx0 = load_const(&mut m, b_rd, c_zero);
    let (_, v_alb0) = push_op(
        &mut m,
        b_rd,
        Op::LoadPropIdx {
            object: v_albums,
            index: v_idx0,
        },
        true,
    );
    let v_alb_bundle = load_prop(&mut m, b_rd, v_alb0, s_bundle);
    call_sink(&mut m, b_rd, s_sink_bad_album, v_alb_bundle);
    ret_none(&mut m, b_rd);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    for f in [f_writer, f_reader] {
        let (_, vf) = push_op(
            &mut m,
            b_main,
            Op::DefineFunc {
                body: f,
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
                callee: vf,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
            false,
        );
    }
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "TAINT_BUNDLE".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_KEY".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_bundle_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_clean_field".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_other_key".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_tainted_key".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_album_bundle".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_bookkeeping".to_owned(),
            },
        ],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };

    let rep = erek_taint::run_taint(&m, &cfg);
    let ok_hit = rep
        .hits
        .iter()
        .find(|h| h.sink == "sink_bundle_ok")
        .expect("AppStorage.setOrCreate -> AppStorage.get('selectParams').bundleName must hit");
    assert!(!ok_hit.path.is_empty());
    for bad in [
        "sink_bad_clean_field",
        "sink_bad_other_key",
        "sink_bad_tainted_key",
        "sink_bad_album_bundle",
        "sink_bad_bookkeeping",
    ] {
        assert!(
            !rep.hits.iter().any(|h| h.sink == bad),
            "unexpected false-positive hit on {bad}: {:?}",
            rep.hits
        );
    }

    let prob = crate::taint_reactive::TestTaintInspector::build(&m, None);
    assert!(!prob.site_may_reach_unknown(s_select_params));
}

#[test]
fn imperative_app_storage_dynamic_keys_and_post_read_field_mutation_are_sound() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Ldyn_and_post_mut_storage;");
    let cid = ClassId::new(0);
    m.classes.push(ClassData::new(d_rec, d_rec));

    let s_as = m.sym.intern("AppStorage");
    let s_soc = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_bundle = m.sym.intern("bundleName");
    let s_dyn_k = m.sym.intern("DYN_KEY");
    let s_taint_a = m.sym.intern("TAINT_DYN_WRITE");
    let s_taint_b = m.sym.intern("TAINT_POST_MUT");
    let s_sink_dyn = m.sym.intern("sink_dyn_write_to_const_read");
    let s_sink_mut = m.sym.intern("sink_post_read_mutation");

    let c_k_exact = {
        let sk = m.sym.intern("exactKey");
        m.consts.push(Const::String(sk))
    };
    let c_k_mut = {
        let sk = m.sym.intern("mutKey");
        m.consts.push(Const::String(sk))
    };
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    let (f_init, b_in) = add_fn_in(&mut m, cid, "f_init", FunctionKind::Function, 3);
    let v_as1 = get_global(&mut m, b_in, s_as);
    let v_dk = get_global(&mut m, b_in, s_dyn_k);
    let v_ta = get_global(&mut m, b_in, s_taint_a);
    let _ = call_method(&mut m, b_in, v_as1, s_soc, vec![v_dk, v_ta], false);
    let (_, v_clean_obj) = push_op(&mut m, b_in, Op::AllocObject { shape: empty_shape }, true);
    let v_kmut1 = load_const(&mut m, b_in, c_k_mut);
    let _ = call_method(
        &mut m,
        b_in,
        v_as1,
        s_soc,
        vec![v_kmut1, v_clean_obj],
        false,
    );
    ret_none(&mut m, b_in);

    let (f_mut, b_mu) = add_fn_in(&mut m, cid, "f_mutate", FunctionKind::Function, 3);
    let v_as2 = get_global(&mut m, b_mu, s_as);
    let v_kmut2 = load_const(&mut m, b_mu, c_k_mut);
    let v_got_p = call_method(&mut m, b_mu, v_as2, s_get, vec![v_kmut2], true);
    let v_tb = get_global(&mut m, b_mu, s_taint_b);
    store_prop(&mut m, b_mu, v_got_p, s_bundle, v_tb);
    ret_none(&mut m, b_mu);

    let (f_con, b_co) = add_fn_in(&mut m, cid, "f_consume", FunctionKind::Function, 3);
    let v_as3 = get_global(&mut m, b_co, s_as);
    let v_kex = load_const(&mut m, b_co, c_k_exact);
    let v_got_ex = call_method(&mut m, b_co, v_as3, s_get, vec![v_kex], true);
    call_sink(&mut m, b_co, s_sink_dyn, v_got_ex);
    let v_kmut3 = load_const(&mut m, b_co, c_k_mut);
    let v_got_m = call_method(&mut m, b_co, v_as3, s_get, vec![v_kmut3], true);
    let v_got_mb = load_prop(&mut m, b_co, v_got_m, s_bundle);
    call_sink(&mut m, b_co, s_sink_mut, v_got_mb);
    ret_none(&mut m, b_co);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    for f in [f_init, f_mut, f_con] {
        let (_, vf) = push_op(
            &mut m,
            b_main,
            Op::DefineFunc {
                body: f,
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
                callee: vf,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
            false,
        );
    }
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "TAINT_DYN_WRITE".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_POST_MUT".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_dyn_write_to_const_read".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_post_read_mutation".to_owned(),
            },
        ],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };
    let rep = erek_taint::run_taint(&m, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_dyn_write_to_const_read" && !h.path.is_empty())
    );
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_post_read_mutation" && !h.path.is_empty())
    );
}

#[test]
fn reactive_storage_handles_prop_one_way_vs_link_two_way_and_local_storage() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lhandles_and_local_storage;");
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
    let d_peer = m.sym.intern("Lhandles_peer;");
    let mut c1 = ClassData::new(d_peer, d_peer);
    c1.role = erek_ir::ClassRole::ModuleRecord;
    m.classes.push(c1);
    m.add_module_record(erek_ir::ModuleRecord {
        name: d_peer,
        owner_class: Some(ClassId::new(1)),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule::default()),
    });

    let s_as = m.sym.intern("AppStorage");
    let s_ls = m.sym.intern("LocalStorage");
    let s_vpu = m.sym.intern("ViewPU");
    let s_create = m.sym.intern("create");
    let s_prop = m.sym.intern("prop");
    let s_link = m.sym.intern("link");
    let s_get = m.sym.intern("get");
    let s_set = m.sym.intern("set");
    let s_soc = m.sym.intern("setOrCreate");
    let s_get_shared = m.sym.intern("getShared");
    let s_about_del = m.sym.intern("aboutToBeDeleted");
    let s_dunder_ls = m.sym.intern("__localStorage_");
    let s_token = m.sym.intern("token");
    let s_init_render = m.sym.intern("initialRender");
    let s_rerender = m.sym.intern("rerender");

    let s_taint_one = m.sym.intern("TAINT_ONE_WAY");
    let s_taint_two = m.sym.intern("TAINT_TWO_WAY");
    let s_taint_ls = m.sym.intern("TAINT_LS_INIT");
    let s_taint_vls = m.sym.intern("TAINT_VIEW_LS");

    let s_sink_prop_local = m.sym.intern("sink_prop_local_ok");
    let s_sink_bad_prop_global = m.sym.intern("sink_bad_prop_global_bleed");
    let s_sink_link_global = m.sym.intern("sink_link_global_ok");
    let s_sink_ls_init = m.sym.intern("sink_ls_init_ok");
    let s_sink_bad_ls_other = m.sym.intern("sink_bad_ls_other");
    let s_sink_view_ls = m.sym.intern("sink_view_ls_ok");

    let c_k_one = {
        let s = m.sym.intern("oneWay");
        m.consts.push(Const::String(s))
    };
    let c_k_two = {
        let s = m.sym.intern("twoWay");
        m.consts.push(Const::String(s))
    };
    let c_k_tok = m.consts.push(Const::String(s_token));
    let c_k_unrel = {
        let s = m.sym.intern("unrelated");
        m.consts.push(Const::String(s))
    };
    let c_k_vls = {
        let s = m.sym.intern("viewLsKey");
        m.consts.push(Const::String(s))
    };
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    let (v_ctor, b_vc) = add_fn_in(&mut m, cid, "LsPage", FunctionKind::Constructor, 3);
    let p_vc_fn = m.functions[v_ctor.index()].params[0];
    let p_vc_this = m.functions[v_ctor.index()].params[2];
    let (_, v_vc_sup) = push_op(
        &mut m,
        b_vc,
        Op::Call {
            callee: p_vc_fn,
            this: None,
            args: vec![p_vc_this],
            kind: CallKind::SuperForwardAllArgs,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_vc,
        Op::Return {
            value: Some(v_vc_sup),
        },
        false,
    );

    let (v_render, b_vr) = add_fn_in(&mut m, cid, "initialRender", FunctionKind::Function, 3);
    let p_vr_this = m.functions[v_render.index()].params[2];
    let v_this_ls = load_prop(&mut m, b_vr, p_vr_this, s_dunder_ls);
    let v_kvls_w = load_const(&mut m, b_vr, c_k_vls);
    let v_tvls = get_global(&mut m, b_vr, s_taint_vls);
    let _ = call_method(
        &mut m,
        b_vr,
        v_this_ls,
        s_soc,
        vec![v_kvls_w, v_tvls],
        false,
    );
    ret_none(&mut m, b_vr);

    let (v_rerender, b_rr) = add_fn_in(&mut m, cid, "rerender", FunctionKind::Function, 3);
    let v_ls_cls_rr = get_global(&mut m, b_rr, s_ls);
    let v_shared_ls = call_method(&mut m, b_rr, v_ls_cls_rr, s_get_shared, Vec::new(), true);
    let v_kvls_r = load_const(&mut m, b_rr, c_k_vls);
    let v_got_vls = call_method(&mut m, b_rr, v_shared_ls, s_get, vec![v_kvls_r], true);
    call_sink(&mut m, b_rr, s_sink_view_ls, v_got_vls);
    ret_none(&mut m, b_rr);

    let (_, b_m) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let v_as = get_global(&mut m, b_m, s_as);
    let v_k1 = load_const(&mut m, b_m, c_k_one);
    let v_hprop = call_method(&mut m, b_m, v_as, s_prop, vec![v_k1], true);
    let v_t1 = get_global(&mut m, b_m, s_taint_one);
    let _ = call_method(&mut m, b_m, v_hprop, s_set, vec![v_t1], false);
    let v_hp_val = call_method(&mut m, b_m, v_hprop, s_get, Vec::new(), true);
    call_sink(&mut m, b_m, s_sink_prop_local, v_hp_val);
    let v_as_one = call_method(&mut m, b_m, v_as, s_get, vec![v_k1], true);
    call_sink(&mut m, b_m, s_sink_bad_prop_global, v_as_one);
    let _ = call_method(&mut m, b_m, v_hprop, s_about_del, Vec::new(), false);

    let v_k2 = load_const(&mut m, b_m, c_k_two);
    let v_hlink = call_method(&mut m, b_m, v_as, s_link, vec![v_k2], true);
    let v_t2 = get_global(&mut m, b_m, s_taint_two);
    let _ = call_method(&mut m, b_m, v_hlink, s_set, vec![v_t2], false);
    let v_as_two = call_method(&mut m, b_m, v_as, s_get, vec![v_k2], true);
    call_sink(&mut m, b_m, s_sink_link_global, v_as_two);

    let (s_init_obj, v_init_obj) =
        push_op(&mut m, b_m, Op::AllocObject { shape: empty_shape }, true);
    let v_tls = get_global(&mut m, b_m, s_taint_ls);
    store_prop(&mut m, b_m, v_init_obj, s_token, v_tls);
    let v_ls_cls = get_global(&mut m, b_m, s_ls);
    let (_, v_ls_inst) = push_op(
        &mut m,
        b_m,
        Op::Call {
            callee: v_ls_cls,
            this: None,
            args: vec![v_init_obj],
            kind: CallKind::New,
        },
        true,
    );
    let v_ktok = load_const(&mut m, b_m, c_k_tok);
    let v_got_tok = call_method(&mut m, b_m, v_ls_inst, s_get, vec![v_ktok], true);
    call_sink(&mut m, b_m, s_sink_ls_init, v_got_tok);
    let v_kunrel = load_const(&mut m, b_m, c_k_unrel);
    let v_got_unrel = call_method(&mut m, b_m, v_ls_inst, s_get, vec![v_kunrel], true);
    call_sink(&mut m, b_m, s_sink_bad_ls_other, v_got_unrel);

    let v_vpu = get_global(&mut m, b_m, s_vpu);
    let c_ir_n = m.consts.push(Const::String(s_init_render));
    let c_ir_r = m.consts.push(Const::method_ref(v_render));
    let c_rr_n = m.consts.push(Const::String(s_rerender));
    let c_rr_r = m.consts.push(Const::method_ref(v_rerender));
    let c_cnt2 = m.consts.push(Const::Int32(2));
    let v_members = m
        .consts
        .push_array(vec![c_ir_n, c_ir_r, c_rr_n, c_rr_r, c_cnt2]);
    let (_, v_page_cls) = push_op(
        &mut m,
        b_m,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: v_ctor,
            heritage: Some(v_vpu),
            members: v_members,
            member_attrs: Vec::new(),
            count: 2,
        })),
        true,
    );
    let (_, v_page_inst) = push_op(
        &mut m,
        b_m,
        Op::Call {
            callee: v_page_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let _ = call_method(&mut m, b_m, v_vpu, s_create, vec![v_page_inst], false);
    ret_none(&mut m, b_m);

    let cfg = TaintConfig {
        lifecycle_harness: true,
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "TAINT_ONE_WAY".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_TWO_WAY".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_LS_INIT".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_VIEW_LS".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_prop_local_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_prop_global_bleed".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_link_global_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_ls_init_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_ls_other".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_view_ls_ok".to_owned(),
            },
        ],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };

    let rep = erek_taint::run_taint(&m, &cfg);
    for expected in [
        "sink_prop_local_ok",
        "sink_link_global_ok",
        "sink_ls_init_ok",
        "sink_view_ls_ok",
    ] {
        assert!(
            rep.hits
                .iter()
                .any(|h| h.sink == expected && !h.path.is_empty()),
            "expected hit with non-empty path on {expected}: {:?}",
            rep.hits
        );
    }
    assert!(
        !rep.hits
            .iter()
            .any(|h| h.sink == "sink_bad_prop_global_bleed")
    );
    assert!(!rep.hits.iter().any(|h| h.sink == "sink_bad_ls_other"));

    let (aug, harness_fid) =
        crate::taint_reactive::synth_cloned(&m, None).expect("ViewPU harness must synthesize");
    let prob = crate::taint_reactive::TestTaintInspector::build(&aug, Some(harness_fid));
    assert!(!prob.site_may_reach_unknown(s_init_obj));
}

#[test]
fn closed_caller_walk_cap_256_preserves_numeric_dyn_key_and_closed_param_sites() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lcaller_cap_256;");
    let cid = ClassId::new(0);
    m.classes.push(ClassData::new(d_rec, d_rec));

    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    let (f_helper, b_h) = add_fn_in(&mut m, cid, "helper", FunctionKind::Function, 5);
    let p_obj = m.functions[f_helper.index()].params[3];
    let p_idx = m.functions[f_helper.index()].params[4];
    let (_, v_elem) = push_op(
        &mut m,
        b_h,
        Op::LoadPropDyn {
            object: p_obj,
            key: p_idx,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_h,
        Op::Return {
            value: Some(v_elem),
        },
        false,
    );

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_hfn) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_helper,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    for i in 0..100u32 {
        let (_, v_o) = push_op(&mut m, b_main, Op::AllocObject { shape: empty_shape }, true);
        let ci = m.consts.push(Const::Int32(i));
        let v_i = load_const(&mut m, b_main, ci);
        let _ = push_op(
            &mut m,
            b_main,
            Op::Call {
                callee: v_hfn,
                this: None,
                args: vec![v_o, v_i],
                kind: CallKind::Direct,
            },
            true,
        );
    }
    ret_none(&mut m, b_main);

    let s_taint = m.sym.intern("TAINT");
    let s_secret = m.sym.intern("secret");
    let s_sink = m.sym.intern("sink");
    let ret_h = m.blocks[b_h.index()].insts.pop().unwrap();
    call_sink(&mut m, b_h, s_sink, v_elem);
    m.blocks[b_h.index()].insts.push(ret_h);

    let ret_m = m.blocks[b_main.index()].insts.pop().unwrap();
    let (_, v_probe_o) = push_op(&mut m, b_main, Op::AllocObject { shape: empty_shape }, true);
    let v_taint = get_global(&mut m, b_main, s_taint);
    store_prop(&mut m, b_main, v_probe_o, s_secret, v_taint);
    let ci0 = m.consts.push(Const::Int32(0));
    let v_i0 = load_const(&mut m, b_main, ci0);
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_hfn,
            this: None,
            args: vec![v_probe_o, v_i0],
            kind: CallKind::Direct,
        },
        true,
    );
    m.blocks[b_main.index()].insts.push(ret_m);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink".to_owned(),
        }],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };
    let rep = erek_taint::run_taint(&m, &cfg);
    assert!(
        rep.hits.is_empty(),
        "100 closed numeric callers (<= 256 cap) must classify p_idx as AnyIndex (disjoint from .secret): {:?}",
        rep.hits
    );
}
