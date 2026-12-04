//! Impure side-effect rejection & multi-branch `has`/`set` + `hilog` thin wrappers.

use super::thin_storage_wrappers_helpers::*;
use super::*;

#[test]
fn impure_storage_wrapper_with_side_effect_is_not_specialized() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lentry/src/main/ets/ImpureStorageWrapper;");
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

    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_side_leak = m.sym.intern("SIDE_LEAK");
    let s_clean_key = m.sym.intern("cleanKey");
    let s_taint = m.sym.intern("TAINT_SIDE");
    let s_sink = m.sym.intern("sink_side_leak");
    let c_clean_k = m.consts.push(Const::String(s_clean_key));

    let (f_impure, b_imp) = add_fn_in(&mut m, cid, "impure_set", FunctionKind::Function, 5);
    let p_k = m.functions[f_impure.index()].params[3];
    let p_v = m.functions[f_impure.index()].params[4];
    let v_as = get_global(&mut m, b_imp, s_app_storage);
    let _ = call_method(&mut m, b_imp, v_as, s_set_or_create, vec![p_k, p_v], false);
    let _ = push_op(
        &mut m,
        b_imp,
        Op::StoreGlobal {
            name: s_side_leak,
            value: p_v,
        },
        false,
    );
    ret_none(&mut m, b_imp);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, vf) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_impure,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let v_k = load_const(&mut m, b_main, c_clean_k);
    let v_t = get_global(&mut m, b_main, s_taint);
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf,
            this: None,
            args: vec![v_k, v_t],
            kind: CallKind::Direct,
        },
        false,
    );
    let v_leaked = get_global(&mut m, b_main, s_side_leak);
    call_sink(&mut m, b_main, s_sink, v_leaked);
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_SIDE".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink_side_leak".to_owned(),
        }],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };

    let rep = erek_taint::run_taint(&m, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_side_leak" && !h.path.is_empty()),
        "impure wrapper side-effect must not be suppressed: {:?}",
        rep.hits
    );
}

#[test]
fn multi_call_has_set_set_or_create_with_const_hilog_warn_specializes_and_prunes() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lentry/src/main/ets/MultiCallStorageUtil;");
    let s_hilog_mod = m.sym.intern("@ohos.hilog");
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    c0.role = erek_ir::ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(erek_ir::ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            module_requests: vec![ModuleRequest {
                specifier: s_hilog_mod,
                lazy: false,
            }],
            ..EsModule::default()
        }),
    });

    let s_app_storage = m.sym.intern("AppStorage");
    let s_has = m.sym.intern("has");
    let s_set = m.sym.intern("set");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_warn = m.sym.intern("warn");
    let s_put = m.sym.intern("put");
    let s_fetch = m.sym.intern("fetch");
    let s_secret_k = m.sym.intern("secretKey");
    let s_clean_k = m.sym.intern("cleanKey");
    let s_tag = m.sym.intern("StorageUtil");
    let s_missing = m.sym.intern("missing key, creating");
    let s_empty = m.sym.intern("");
    let s_taint = m.sym.intern("TAINT_MULTI_SRC");
    let s_sink_secret = m.sym.intern("sink_multi_secret");
    let s_sink_clean = m.sym.intern("sink_multi_clean");

    let c_zero = m.consts.push(Const::Int32(0));
    let c_tag = m.consts.push(Const::String(s_tag));
    let c_missing = m.consts.push(Const::String(s_missing));
    let c_empty = m.consts.push(Const::String(s_empty));
    let c_clean_val = m.consts.push(Const::Int32(42));
    let c_secret_k = m.consts.push(Const::String(s_secret_k));
    let c_clean_k = m.consts.push(Const::String(s_clean_k));

    let (f_ctor, b_ctor) = add_fn_in(&mut m, cid, "MultiUtil_ctor", FunctionKind::Constructor, 3);
    let p_ctor_this = m.functions[f_ctor.index()].params[2];
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::Return {
            value: Some(p_ctor_this),
        },
        false,
    );

    // `static put(key, val)`:
    // `if (AppStorage.has(key)) { AppStorage.set(key, val); } else { hilog.warn(0, "StorageUtil", "missing key, creating"); AppStorage.setOrCreate(key, val); }`
    let (f_put, b_put_entry) = add_fn_in(&mut m, cid, "MultiUtil_put", FunctionKind::Function, 5);
    let b_put_then = add_block(&mut m, f_put);
    let b_put_else = add_block(&mut m, f_put);
    let b_put_exit = add_block(&mut m, f_put);
    let p_put_k = m.functions[f_put.index()].params[3];
    let p_put_v = m.functions[f_put.index()].params[4];

    let v_as0 = get_global(&mut m, b_put_entry, s_app_storage);
    let v_exists = call_method(&mut m, b_put_entry, v_as0, s_has, vec![p_put_k], true);
    let _ = push_op(
        &mut m,
        b_put_entry,
        Op::CondBranch {
            cond: v_exists,
            true_dest: b_put_then,
            false_dest: b_put_else,
        },
        false,
    );
    link_edge(&mut m, b_put_entry, b_put_then, EdgeKind::Normal);
    link_edge(&mut m, b_put_entry, b_put_else, EdgeKind::Normal);

    let v_as_then = get_global(&mut m, b_put_then, s_app_storage);
    let _ = call_method(
        &mut m,
        b_put_then,
        v_as_then,
        s_set,
        vec![p_put_k, p_put_v],
        false,
    );
    let _ = push_op(&mut m, b_put_then, Op::Branch { dest: b_put_exit }, false);
    link_edge(&mut m, b_put_then, b_put_exit, EdgeKind::Normal);

    let (_, v_hilog_ns) = push_op(
        &mut m,
        b_put_else,
        Op::GetModuleNamespace { index: 0 },
        true,
    );
    let v_dom = load_const(&mut m, b_put_else, c_zero);
    let v_tag = load_const(&mut m, b_put_else, c_tag);
    let v_msg = load_const(&mut m, b_put_else, c_missing);
    let _ = call_method(
        &mut m,
        b_put_else,
        v_hilog_ns,
        s_warn,
        vec![v_dom, v_tag, v_msg],
        false,
    );
    let v_as_else = get_global(&mut m, b_put_else, s_app_storage);
    let _ = call_method(
        &mut m,
        b_put_else,
        v_as_else,
        s_set_or_create,
        vec![p_put_k, p_put_v],
        false,
    );
    let _ = push_op(&mut m, b_put_else, Op::Branch { dest: b_put_exit }, false);
    link_edge(&mut m, b_put_else, b_put_exit, EdgeKind::Normal);
    ret_none(&mut m, b_put_exit);

    // `static fetch(key)`: `if (AppStorage.has(key)) { return AppStorage.get(key); } return "";`
    let (f_fetch, b_f_entry) = add_fn_in(&mut m, cid, "MultiUtil_fetch", FunctionKind::Function, 4);
    let b_f_then = add_block(&mut m, f_fetch);
    let b_f_else = add_block(&mut m, f_fetch);
    let p_f_k = m.functions[f_fetch.index()].params[3];
    let v_fas = get_global(&mut m, b_f_entry, s_app_storage);
    let v_fhas = call_method(&mut m, b_f_entry, v_fas, s_has, vec![p_f_k], true);
    let _ = push_op(
        &mut m,
        b_f_entry,
        Op::CondBranch {
            cond: v_fhas,
            true_dest: b_f_then,
            false_dest: b_f_else,
        },
        false,
    );
    link_edge(&mut m, b_f_entry, b_f_then, EdgeKind::Normal);
    link_edge(&mut m, b_f_entry, b_f_else, EdgeKind::Normal);

    let v_fas2 = get_global(&mut m, b_f_then, s_app_storage);
    let v_fgot = call_method(&mut m, b_f_then, v_fas2, s_get, vec![p_f_k], true);
    let _ = push_op(
        &mut m,
        b_f_then,
        Op::Return {
            value: Some(v_fgot),
        },
        false,
    );

    let v_fempty = load_const(&mut m, b_f_else, c_empty);
    let _ = push_op(
        &mut m,
        b_f_else,
        Op::Return {
            value: Some(v_fempty),
        },
        false,
    );

    let c_put_n = m.consts.push(Const::String(s_put));
    let c_put_m = m.consts.push(Const::method_ref(f_put));
    let c_fetch_n = m.consts.push(Const::String(s_fetch));
    let c_fetch_m = m.consts.push(Const::method_ref(f_fetch));
    let members = m
        .consts
        .push_array(vec![c_put_n, c_put_m, c_fetch_n, c_fetch_m, c_zero]);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_util) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_ctor,
            heritage: None,
            members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );

    let v_sk = load_const(&mut m, b_main, c_secret_k);
    let v_taint = get_global(&mut m, b_main, s_taint);
    let _ = call_method(&mut m, b_main, v_util, s_put, vec![v_sk, v_taint], false);

    let v_ck = load_const(&mut m, b_main, c_clean_k);
    let v_cval = load_const(&mut m, b_main, c_clean_val);
    let _ = call_method(&mut m, b_main, v_util, s_put, vec![v_ck, v_cval], false);

    let v_sk_r = load_const(&mut m, b_main, c_secret_k);
    let v_got_secret = call_method(&mut m, b_main, v_util, s_fetch, vec![v_sk_r], true);
    call_sink(&mut m, b_main, s_sink_secret, v_got_secret);

    let v_ck_r = load_const(&mut m, b_main, c_clean_k);
    let v_got_clean = call_method(&mut m, b_main, v_util, s_fetch, vec![v_ck_r], true);
    call_sink(&mut m, b_main, s_sink_clean, v_got_clean);
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_MULTI_SRC".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "@ohos.hilog.warn".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_multi_secret".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_multi_clean".to_owned(),
            },
        ],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };

    let prepared = erek_taint::PreparedModule::borrowed(&m, &cfg);
    let prob = crate::taint_reactive::TestTaintInspector::build(prepared.module(), None);
    assert!(
        prob.arkui.dynamic_app_storage_reader_funcs().is_empty(),
        "multi-call fetch(has/get) must prune APP_STORAGE_ANY_SYM reader"
    );
    assert_eq!(prob.arkui.specialized_thin_storage_calls.len(), 4);
    let rep = erek_taint::run_taint_prepared(&prepared, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_multi_secret" && !h.path.is_empty()),
        "expected secretKey hit: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.sink == "sink_multi_clean"),
        "cleanKey must not suffer cross-key taint bleed: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.sink == "@ohos.hilog.warn"),
        "constant-only hilog.warn must not produce a sink hit: {:?}",
        rep.hits
    );
}

#[test]
fn storage_wrapper_logging_tainted_val_to_hilog_sink_is_not_bypassed() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lentry/src/main/ets/HilogValLeakWrapper;");
    let s_hilog_mod = m.sym.intern("@ohos.hilog");
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    c0.role = erek_ir::ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(erek_ir::ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            module_requests: vec![ModuleRequest {
                specifier: s_hilog_mod,
                lazy: false,
            }],
            ..EsModule::default()
        }),
    });

    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_info = m.sym.intern("info");
    let s_key = m.sym.intern("loggedKey");
    let s_tag = m.sym.intern("TAG");
    let s_taint = m.sym.intern("TAINT_LOGGED_VAL");
    let c_zero = m.consts.push(Const::Int32(0));
    let c_tag = m.consts.push(Const::String(s_tag));
    let c_key = m.consts.push(Const::String(s_key));

    let (f_wrap, b_wrap) = add_fn_in(&mut m, cid, "put_and_log", FunctionKind::Function, 5);
    let p_k = m.functions[f_wrap.index()].params[3];
    let p_v = m.functions[f_wrap.index()].params[4];
    let (_, v_hilog_ns) = push_op(&mut m, b_wrap, Op::GetModuleNamespace { index: 0 }, true);
    let v_dom = load_const(&mut m, b_wrap, c_zero);
    let v_tag = load_const(&mut m, b_wrap, c_tag);
    let _ = call_method(
        &mut m,
        b_wrap,
        v_hilog_ns,
        s_info,
        vec![v_dom, v_tag, p_v],
        false,
    );
    let v_as = get_global(&mut m, b_wrap, s_app_storage);
    let _ = call_method(&mut m, b_wrap, v_as, s_set_or_create, vec![p_k, p_v], false);
    ret_none(&mut m, b_wrap);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, vf) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_wrap,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let v_k = load_const(&mut m, b_main, c_key);
    let v_taint = get_global(&mut m, b_main, s_taint);
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf,
            this: None,
            args: vec![v_k, v_taint],
            kind: CallKind::Direct,
        },
        false,
    );
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_LOGGED_VAL".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "@ohos.hilog.info".to_owned(),
        }],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };

    let prepared = erek_taint::PreparedModule::borrowed(&m, &cfg);
    let prob =
        crate::taint_reactive::TestTaintInspector::build_with_cfg(prepared.module(), None, &cfg);
    assert!(
        prob.arkui.specialized_thin_storage_calls.is_empty(),
        "wrapper logging dynamic param to hilog.info must not be specialized"
    );
    let rep = erek_taint::run_taint_prepared(&prepared, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "@ohos.hilog.info" && !h.path.is_empty()),
        "hilog.info sink hit inside wrapper must be reported: {:?}",
        rep.hits
    );
}

#[test]
fn externally_invocable_thin_wrapper_prunes_any_sym_when_all_callers_specialized() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lentry/src/main/ets/ExportedStorageUtil;");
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

    let s_register_ext = m.sym.intern("registerGlobalUtil");
    let s_secret_k = m.sym.intern("secretKey");
    let s_clean_k = m.sym.intern("cleanKey");
    let s_taint = m.sym.intern("TAINT_EXP_SRC");
    let s_sink_secret = m.sym.intern("sink_exp_secret");
    let s_sink_clean = m.sym.intern("sink_exp_clean");

    let c_secret_k = m.consts.push(Const::String(s_secret_k));
    let c_clean_k = m.consts.push(Const::String(s_clean_k));
    let c_clean_v = m.consts.push(Const::Int32(7));

    let (f_util_ctor, f_soc, util_members) = build_storage_util_methods(&mut m, cid);
    let f_get = FuncId::new(f_soc.raw() + 1);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let _ = push_op(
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
    let (_, vf_soc) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_soc,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let (_, vf_get) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_get,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );

    // Escape `vf_soc` and `vf_get` to an unknown external function so PTA marks both
    // wrapper functions `externally_invocable == true` while direct call sites remain
    // `resolution_complete == true`.
    let v_reg = get_global(&mut m, b_main, s_register_ext);
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_reg,
            this: None,
            args: vec![vf_soc, vf_get],
            kind: CallKind::Direct,
        },
        false,
    );

    let v_sk = load_const(&mut m, b_main, c_secret_k);
    let v_taint = get_global(&mut m, b_main, s_taint);
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_soc,
            this: None,
            args: vec![v_sk, v_taint],
            kind: CallKind::Direct,
        },
        false,
    );

    let v_ck = load_const(&mut m, b_main, c_clean_k);
    let v_cv = load_const(&mut m, b_main, c_clean_v);
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_soc,
            this: None,
            args: vec![v_ck, v_cv],
            kind: CallKind::Direct,
        },
        false,
    );

    let v_sk_r = load_const(&mut m, b_main, c_secret_k);
    let (_, v_got_s) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_get,
            this: None,
            args: vec![v_sk_r],
            kind: CallKind::Direct,
        },
        true,
    );
    call_sink(&mut m, b_main, s_sink_secret, v_got_s);

    let v_ck_r = load_const(&mut m, b_main, c_clean_k);
    let (_, v_got_c) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_get,
            this: None,
            args: vec![v_ck_r],
            kind: CallKind::Direct,
        },
        true,
    );
    call_sink(&mut m, b_main, s_sink_clean, v_got_c);
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_EXP_SRC".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_exp_secret".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_exp_clean".to_owned(),
            },
        ],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };

    let prepared = erek_taint::PreparedModule::borrowed(&m, &cfg);
    let prob = crate::taint_reactive::TestTaintInspector::build(prepared.module(), None);
    assert!(
        prob.r2.is_func_externally_invocable(f_soc),
        "escaping StorageUtil to registerGlobalUtil must mark setOrCreate externally_invocable in PTA"
    );

    let rep = erek_taint::run_taint_prepared(&prepared, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_exp_secret" && !h.path.is_empty()),
        "expected secretKey hit: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.sink == "sink_exp_clean"),
        "cleanKey must stay clean even when StorageUtil is externally_invocable: {:?}",
        rep.hits
    );
}
