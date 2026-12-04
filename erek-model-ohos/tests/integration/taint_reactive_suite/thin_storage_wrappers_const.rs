//! `#static_initializer` keys & constant vs dynamic thin `StorageUtil` wrappers.

use super::thin_storage_wrappers_helpers::*;
use super::*;

#[test]
fn static_initializer_constants_key_app_storage_isolates_storage_link() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lentry/src/main/ets/StaticInitStorage;");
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

    let s_empty = m.sym.intern("");
    let s_key = m.sym.intern("KEY");
    let s_prov_key = m.sym.intern("PROV_KEY");
    let s_other = m.sym.intern("OTHER");
    let s_same_val = m.sym.intern("sameKey");
    let s_prov_val = m.sym.intern("provSameKey");
    let s_other_val = m.sym.intern("otherKey");
    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_view_pu = m.sym.intern("ViewPU");
    let s_create = m.sym.intern("create");
    let s_add_prov = m.sym.intern("addProvidedVar");
    let s_sink_same = m.sym.intern("sink_same_key");
    let s_sink_other = m.sym.intern("sink_other_key");
    let s_sink_cons_same = m.sym.intern("sink_consume_same");
    let s_sink_cons_other = m.sym.intern("sink_consume_other");

    let c_same = m.consts.push(Const::String(s_same_val));
    let c_prov = m.consts.push(Const::String(s_prov_val));
    let c_other = m.consts.push(Const::String(s_other_val));
    let c_cnt0 = m.consts.push(Const::Int32(0));
    let empty_members = m.consts.push_array(vec![c_cnt0]);

    // `Constants` constructor + `#static_initializer` attached via `Op::DefineMethod`.
    let (f_const_ctor, b_cctor) = add_fn_in(&mut m, cid, "Constants", FunctionKind::Constructor, 3);
    let p_cc_this = m.functions[f_const_ctor.index()].params[2];
    let _ = push_op(
        &mut m,
        b_cctor,
        Op::Return {
            value: Some(p_cc_this),
        },
        false,
    );

    let (f_sinit, b_sinit) = add_fn_in(
        &mut m,
        cid,
        "#static_initializer",
        FunctionKind::Function,
        3,
    );
    let p_sinit_this = m.functions[f_sinit.index()].params[2];
    let v_same_init = load_const(&mut m, b_sinit, c_same);
    let v_prov_init = load_const(&mut m, b_sinit, c_prov);
    let v_other_init = load_const(&mut m, b_sinit, c_other);
    store_prop(&mut m, b_sinit, p_sinit_this, s_key, v_same_init);
    store_prop(&mut m, b_sinit, p_sinit_this, s_prov_key, v_prov_init);
    store_prop(&mut m, b_sinit, p_sinit_this, s_other, v_other_init);
    ret_none(&mut m, b_sinit);

    // `@StorageLink("sameKey")` vs `@StorageLink("otherKey")` views.
    let (f_view_same, m_view_same) = build_storage_or_consume_view(
        &mut m,
        cid,
        "ViewSame",
        false,
        |m, b| load_const(m, b, c_same),
        s_sink_same,
    );
    let (f_view_other, m_view_other) = build_storage_or_consume_view(
        &mut m,
        cid,
        "ViewOther",
        false,
        |m, b| load_const(m, b, c_other),
        s_sink_other,
    );

    // Provider view + `@Consume` 2nd-arg (`initializeConsume(undefined, Constants.PROV_KEY)`) views.
    let (f_prov_ctor, b_pctor) =
        add_fn_in(&mut m, cid, "ProvView_ctor", FunctionKind::Constructor, 3);
    let p_prov_this = m.functions[f_prov_ctor.index()].params[2];
    let (_, v_consts_in_prov) = push_op(
        &mut m,
        b_pctor,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: erek_ir::LexEnvKind::Plain,
        },
        true,
    );
    let v_pk_prov = load_prop(&mut m, b_pctor, v_consts_in_prov, s_prov_key);
    let s_taint_prov = m.sym.intern("TAINT_PROV");
    let v_t_prov = get_global(&mut m, b_pctor, s_taint_prov);
    let _ = call_method(
        &mut m,
        b_pctor,
        p_prov_this,
        s_add_prov,
        vec![v_pk_prov, v_t_prov],
        false,
    );
    let _ = push_op(
        &mut m,
        b_pctor,
        Op::Return {
            value: Some(p_prov_this),
        },
        false,
    );

    let (f_cons_same, m_cons_same) = build_storage_or_consume_view(
        &mut m,
        cid,
        "ConsSame",
        true,
        |m, b| {
            let (_, vc) = push_op(
                m,
                b,
                Op::GetLexVar {
                    env: erek_ir::EnvBase::Current,
                    level: 0,
                    slot: 0,
                    kind: erek_ir::LexEnvKind::Plain,
                },
                true,
            );
            load_prop(m, b, vc, s_prov_key)
        },
        s_sink_cons_same,
    );
    let (f_cons_other, m_cons_other) = build_storage_or_consume_view(
        &mut m,
        cid,
        "ConsOther",
        true,
        |m, b| {
            let (_, vc) = push_op(
                m,
                b,
                Op::GetLexVar {
                    env: erek_ir::EnvBase::Current,
                    level: 0,
                    slot: 0,
                    kind: erek_ir::LexEnvKind::Plain,
                },
                true,
            );
            load_prop(m, b, vc, s_other)
        },
        s_sink_cons_other,
    );

    // `func_main_0`: initializes `Constants` via `DefineMethod("#static_initializer")`,
    // writes `AppStorage.setOrCreate(Constants.KEY, TAINT_STORAGE)`, and mounts all views.
    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let _ = push_op(
        &mut m,
        b_main,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 1,
            kind: erek_ir::LexEnvKind::Plain,
        },
        true,
    );
    let (_, v_const_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_const_ctor,
            heritage: None,
            members: empty_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );
    let c_sinit_ref = m.consts.push(Const::method_ref(f_sinit));
    let v_sinit_ref = load_const(&mut m, b_main, c_sinit_ref);
    let (_, v_sinit_fn) = push_op(
        &mut m,
        b_main,
        Op::DefineMethod {
            object: v_const_cls,
            name: s_empty,
            func: v_sinit_ref,
            length: 0,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_sinit_fn,
            this: Some(v_const_cls),
            args: Vec::new(),
            kind: CallKind::Direct,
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
            value: v_const_cls,
            kind: erek_ir::LexEnvKind::Plain,
        },
        false,
    );

    let v_as = get_global(&mut m, b_main, s_app_storage);
    let v_const_key = load_prop(&mut m, b_main, v_const_cls, s_key);
    let s_taint_storage = m.sym.intern("TAINT_STORAGE");
    let v_taint = get_global(&mut m, b_main, s_taint_storage);
    let _ = call_method(
        &mut m,
        b_main,
        v_as,
        s_set_or_create,
        vec![v_const_key, v_taint],
        false,
    );

    let v_vpu = get_global(&mut m, b_main, s_view_pu);
    for (v_ctor, v_members) in [
        (f_view_same, m_view_same),
        (f_view_other, m_view_other),
        (f_prov_ctor, empty_members),
        (f_cons_same, m_cons_same),
        (f_cons_other, m_cons_other),
    ] {
        let (_, v_cls) = push_op(
            &mut m,
            b_main,
            Op::DefineClass(Box::new(DefineClassData {
                ctor: v_ctor,
                heritage: Some(v_vpu),
                members: v_members,
                member_attrs: Vec::new(),
                count: 2,
            })),
            true,
        );
        let (_, v_inst) = push_op(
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
        let _ = call_method(&mut m, b_main, v_vpu, s_create, vec![v_inst], false);
    }
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        lifecycle_harness: true,
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "TAINT_STORAGE".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_PROV".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_same_key".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_other_key".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_consume_same".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_consume_other".to_owned(),
            },
        ],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };

    let rep = erek_taint::run_taint(&m, &cfg);
    for expected in ["sink_same_key", "sink_consume_same"] {
        assert!(
            rep.hits
                .iter()
                .any(|h| h.sink == expected && !h.path.is_empty()),
            "expected hit with witness path on {expected}, got {:?}",
            rep.hits
        );
    }
    for forbidden in ["sink_other_key", "sink_consume_other"] {
        assert!(
            !rep.hits.iter().any(|h| h.sink == forbidden),
            "Constants.KEY must NOT cross-taint {forbidden} via ANY_SYM: {:?}",
            rep.hits
        );
    }
}

#[test]
fn thin_storage_util_wrappers_specialize_constant_keys_without_ctx_cascade() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lentry/src/main/ets/StorageUtilTest;");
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

    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_area = m.sym.intern("area");
    let s_secret_key = m.sym.intern("secretKey");
    let s_ctx_key = m.sym.intern("photosGlobalContext");
    let s_missing_key = m.sym.intern("missingKey");
    let s_el1 = m.sym.intern("EL1");
    let s_el2 = m.sym.intern("EL2");
    let s_sink_secret = m.sym.intern("sink_secret");
    let s_sink_def = m.sym.intern("sink_default_arg");
    let s_sink_ctx_area = m.sym.intern("sink_ctx_area");
    let s_sink_ctx_whole = m.sym.intern("sink_ctx_whole");

    let c_secret_k = m.consts.push(Const::String(s_secret_key));
    let c_ctx_k = m.consts.push(Const::String(s_ctx_key));
    let c_missing_k = m.consts.push(Const::String(s_missing_key));
    let c_el1 = m.consts.push(Const::String(s_el1));
    let c_el2 = m.consts.push(Const::String(s_el2));
    let empty_shape = m.consts.push_object(Vec::new(), Vec::new());

    let (f_util_ctor, _f_soc, util_members) = build_storage_util_methods(&mut m, cid);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_util) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_util_ctor,
            heritage: None,
            members: util_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );

    // 1. `StorageUtil.setOrCreate("secretKey", TAINT_CAMERA_SHOT)`
    let v_sk_w = load_const(&mut m, b_main, c_secret_k);
    let s_taint_shot = m.sym.intern("TAINT_CAMERA_SHOT");
    let v_taint_shot = get_global(&mut m, b_main, s_taint_shot);
    let _ = call_method(
        &mut m,
        b_main,
        v_util,
        s_set_or_create,
        vec![v_sk_w, v_taint_shot],
        false,
    );

    // 2. `StorageUtil.setOrCreate("photosGlobalContext", cleanCtx)`
    let (_, v_clean_ctx) = push_op(&mut m, b_main, Op::AllocObject { shape: empty_shape }, true);
    let v_el2 = load_const(&mut m, b_main, c_el2);
    store_prop(&mut m, b_main, v_clean_ctx, s_area, v_el2);
    let v_ck_w = load_const(&mut m, b_main, c_ctx_k);
    let _ = call_method(
        &mut m,
        b_main,
        v_util,
        s_set_or_create,
        vec![v_ck_w, v_clean_ctx],
        false,
    );

    // 3. True positive: `StorageUtil.get("secretKey") -> sink_secret`
    let v_sk_r = load_const(&mut m, b_main, c_secret_k);
    let v_got_secret = call_method(&mut m, b_main, v_util, s_get, vec![v_sk_r], true);
    call_sink(&mut m, b_main, s_sink_secret, v_got_secret);

    // 4. True positive: `StorageUtil.get("missingKey", TAINT_DEF) -> sink_default_arg`
    let v_mk_r = load_const(&mut m, b_main, c_missing_k);
    let s_taint_def = m.sym.intern("TAINT_DEF");
    let v_taint_def = get_global(&mut m, b_main, s_taint_def);
    let v_got_def = call_method(
        &mut m,
        b_main,
        v_util,
        s_get,
        vec![v_mk_r, v_taint_def],
        true,
    );
    call_sink(&mut m, b_main, s_sink_def, v_got_def);

    // 5. Clean context (`MediaSaveManager` pattern):
    //    `ctx = StorageUtil.get("photosGlobalContext"); old = ctx.area; ctx.area = EL1; ctx.area = old; sink(ctx.area)`
    let v_ck_r = load_const(&mut m, b_main, c_ctx_k);
    let v_ctx = call_method(&mut m, b_main, v_util, s_get, vec![v_ck_r], true);
    let v_old_area = load_prop(&mut m, b_main, v_ctx, s_area);
    let v_el1 = load_const(&mut m, b_main, c_el1);
    store_prop(&mut m, b_main, v_ctx, s_area, v_el1);
    store_prop(&mut m, b_main, v_ctx, s_area, v_old_area);
    let v_final_area = load_prop(&mut m, b_main, v_ctx, s_area);
    call_sink(&mut m, b_main, s_sink_ctx_area, v_final_area);
    call_sink(&mut m, b_main, s_sink_ctx_whole, v_ctx);
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "TAINT_CAMERA_SHOT".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_DEF".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_secret".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_default_arg".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_ctx_area".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_ctx_whole".to_owned(),
            },
        ],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };

    let prepared = erek_taint::PreparedModule::borrowed(&m, &cfg);
    let prob = crate::taint_reactive::TestTaintInspector::build(prepared.module(), None);
    assert!(
        prob.arkui.dynamic_app_storage_reader_funcs().is_empty(),
        "fully-specialized StorageUtil.get must prune APP_STORAGE_ANY_SYM reader"
    );
    assert_eq!(
        prob.arkui.specialized_thin_storage_calls.len(),
        5,
        "all 5 constant-key StorageUtil call sites must be specialized"
    );
    let rep = erek_taint::run_taint_prepared(&prepared, &cfg);
    for expected in ["sink_secret", "sink_default_arg"] {
        assert!(
            rep.hits
                .iter()
                .any(|h| h.sink == expected && !h.path.is_empty()),
            "expected hit with non-empty witness path on {expected}, got {:?}",
            rep.hits
        );
    }
    for forbidden in ["sink_ctx_area", "sink_ctx_whole"] {
        assert!(
            !rep.hits.iter().any(|h| h.sink == forbidden),
            "photosGlobalContext must stay completely clean (zero false positive on {forbidden}): {:?}",
            rep.hits
        );
    }
}

#[test]
fn thin_storage_util_dynamic_key_writer_soundly_taints_constant_reader() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lentry/src/main/ets/StorageUtilDynSoundness;");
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

    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_ctx_key = m.sym.intern("photosGlobalContext");
    let s_dyn_key = m.sym.intern("RUNTIME_DYN_KEY");
    let s_taint = m.sym.intern("TAINT_DYN");
    let s_sink = m.sym.intern("sink_dyn_sound");

    let c_ctx_k = m.consts.push(Const::String(s_ctx_key));
    let (f_util_ctor, _f_soc, util_members) = build_storage_util_methods(&mut m, cid);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_util) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_util_ctor,
            heritage: None,
            members: util_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );

    // Non-constant key write: `StorageUtil.setOrCreate(RUNTIME_DYN_KEY, TAINT_DYN)`
    let v_dyn_k = get_global(&mut m, b_main, s_dyn_key);
    let v_taint = get_global(&mut m, b_main, s_taint);
    let _ = call_method(
        &mut m,
        b_main,
        v_util,
        s_set_or_create,
        vec![v_dyn_k, v_taint],
        false,
    );

    // Constant-key read: `StorageUtil.get("photosGlobalContext")` must still observe `ANY_SYM`!
    let v_ck_r = load_const(&mut m, b_main, c_ctx_k);
    let v_got = call_method(&mut m, b_main, v_util, s_get, vec![v_ck_r], true);
    call_sink(&mut m, b_main, s_sink, v_got);
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_DYN".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink_dyn_sound".to_owned(),
        }],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };

    let rep = erek_taint::run_taint(&m, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_dyn_sound" && !h.path.is_empty()),
        "dynamic-key StorageUtil.setOrCreate must soundly taint StorageUtil.get(\"photosGlobalContext\"): {:?}",
        rep.hits
    );
}
