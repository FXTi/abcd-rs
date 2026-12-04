//! `UIAbility`/`ExtensionAbility` `super` lifecycle calls & shallow spread refinement.

use super::reactive_helpers::*;
use super::*;

#[test]
fn ohos_ability_and_extension_super_lifecycle_calls_do_not_host_escape_this() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lohos_abilities;");
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    let req_uiab = m.sym.intern("@ohos.app.ability.UIAbility");
    let req_dse = m.sym.intern("@ohos.application.DataShareExtensionAbility");
    let req_mce = m.sym.intern("@hms.multimedia.MediaControlExtensionAbility");
    let s_uiab = m.sym.intern("UIAbility");
    let s_dse = m.sym.intern("DataShareExtAbility");
    let s_mce = m.sym.intern("MediaControlExtensionAbility");
    let s_default = m.sym.intern("default");
    c0.role = ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: vec![
                ModuleRequest {
                    specifier: req_uiab,
                    lazy: false,
                },
                ModuleRequest {
                    specifier: req_dse,
                    lazy: false,
                },
                ModuleRequest {
                    specifier: req_mce,
                    lazy: false,
                },
            ],
            imports: vec![
                ImportDecl::Regular {
                    local_name: s_uiab,
                    import_name: s_default,
                    module_request: req_uiab,
                },
                ImportDecl::Regular {
                    local_name: s_dse,
                    import_name: s_default,
                    module_request: req_dse,
                },
                ImportDecl::Regular {
                    local_name: s_mce,
                    import_name: s_mce,
                    module_request: req_mce,
                },
            ],
            ..EsModule::default()
        }),
    });

    let s_on_create = m.sym.intern("onCreate");
    let s_on_win = m.sym.intern("onWindowStageCreate");
    let s_on_fg = m.sym.intern("onForeground");
    let s_on_sess = m.sym.intern("onSessionCreate");
    let s_custom_sup = m.sym.intern("notALifecycleHook");
    let s_context = m.sym.intern("context");
    let s_req_perm = m.sym.intern("requestPermissions");
    let s_params = m.sym.intern("parameters");
    let s_priv = m.sym.intern("internalField");
    let s_sink_want = m.sym.intern("sink_want_params");
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let c_cnt1 = m.consts.push(Const::Int32(1));
    let c_cnt3 = m.consts.push(Const::Int32(3));

    // 1) `CommonAbility extends UIAbility`: `super()` in ctor + `super.onCreate(want, lp)` +
    //    `super.onWindowStageCreate(ws)` + `super.onForeground()` + `this.context.requestPermissions()`.
    let (ca_ctor, b_cac) = add_fn_in(&mut m, cid, "CommonAbility", FunctionKind::Constructor, 3);
    let p_ca_fn = m.functions[ca_ctor.index()].params[0];
    let p_ca_this = m.functions[ca_ctor.index()].params[2];
    let (_, v_ca_sup) = push_op(
        &mut m,
        b_cac,
        Op::Call {
            callee: p_ca_fn,
            this: Some(p_ca_this),
            args: Vec::new(),
            kind: CallKind::Super,
        },
        true,
    );
    let (_, v_priv_obj) = push_op(&mut m, b_cac, Op::AllocObject { shape: empty_shape }, true);
    store_prop(&mut m, b_cac, v_ca_sup, s_priv, v_priv_obj);
    let _ = push_op(
        &mut m,
        b_cac,
        Op::Return {
            value: Some(v_ca_sup),
        },
        false,
    );

    let (ca_oc, b_caoc) = add_fn_in(&mut m, cid, "onCreate", FunctionKind::Function, 5);
    let p_oc_this = m.functions[ca_oc.index()].params[2];
    let p_oc_want = m.functions[ca_oc.index()].params[3];
    let p_oc_lp = m.functions[ca_oc.index()].params[4];
    let (_, v_sup_oc) = push_op(
        &mut m,
        b_caoc,
        Op::LoadSuper {
            key: SuperKey::Name(s_on_create),
            this_value: p_oc_this,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_caoc,
        Op::Call {
            callee: v_sup_oc,
            this: Some(p_oc_this),
            args: vec![p_oc_want, p_oc_lp],
            kind: CallKind::Dynamic,
        },
        false,
    );
    // `this.context.requestPermissions()` reads `this.context` without passing `this` itself.
    let v_ctx = load_prop(&mut m, b_caoc, p_oc_this, s_context);
    let _ = call_method(&mut m, b_caoc, v_ctx, s_req_perm, Vec::new(), false);
    let v_wparams = load_prop(&mut m, b_caoc, p_oc_want, s_params);
    call_sink(&mut m, b_caoc, s_sink_want, v_wparams);
    ret_none(&mut m, b_caoc);

    let (ca_ws, b_caws) = add_fn_in(
        &mut m,
        cid,
        "onWindowStageCreate",
        FunctionKind::Function,
        4,
    );
    let p_ws_this = m.functions[ca_ws.index()].params[2];
    let p_ws_arg = m.functions[ca_ws.index()].params[3];
    let (_, v_sup_ws) = push_op(
        &mut m,
        b_caws,
        Op::LoadSuper {
            key: SuperKey::Name(s_on_win),
            this_value: p_ws_this,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_caws,
        Op::Call {
            callee: v_sup_ws,
            this: Some(p_ws_this),
            args: vec![p_ws_arg],
            kind: CallKind::Dynamic,
        },
        false,
    );
    ret_none(&mut m, b_caws);

    let (ca_fg, b_cafg) = add_fn_in(&mut m, cid, "onForeground", FunctionKind::Function, 3);
    let p_fg_this = m.functions[ca_fg.index()].params[2];
    let (_, v_sup_fg) = push_op(
        &mut m,
        b_cafg,
        Op::LoadSuper {
            key: SuperKey::Name(s_on_fg),
            this_value: p_fg_this,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_cafg,
        Op::Call {
            callee: v_sup_fg,
            this: Some(p_fg_this),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        false,
    );
    ret_none(&mut m, b_cafg);

    // 2) `CustomDataShare extends DataShareExtAbility` & `CustomMedia extends MediaControlExtensionAbility`.
    let (ds_ctor, b_dsc) = add_fn_in(&mut m, cid, "CustomDataShare", FunctionKind::Constructor, 3);
    let p_ds_fn = m.functions[ds_ctor.index()].params[0];
    let p_ds_this = m.functions[ds_ctor.index()].params[2];
    let (_, v_ds_sup) = push_op(
        &mut m,
        b_dsc,
        Op::Call {
            callee: p_ds_fn,
            this: None,
            args: vec![p_ds_this],
            kind: CallKind::SuperForwardAllArgs,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_dsc,
        Op::Return {
            value: Some(v_ds_sup),
        },
        false,
    );

    let (mc_ctor, b_mcc) = add_fn_in(&mut m, cid, "CustomMedia", FunctionKind::Constructor, 3);
    let p_mc_fn = m.functions[mc_ctor.index()].params[0];
    let p_mc_this = m.functions[mc_ctor.index()].params[2];
    let (_, v_mc_sup) = push_op(
        &mut m,
        b_mcc,
        Op::Call {
            callee: p_mc_fn,
            this: Some(p_mc_this),
            args: Vec::new(),
            kind: CallKind::Super,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_mcc,
        Op::Return {
            value: Some(v_mc_sup),
        },
        false,
    );
    let (mc_sess, b_mcs) = add_fn_in(&mut m, cid, "onSessionCreate", FunctionKind::Function, 4);
    let p_mcs_this = m.functions[mc_sess.index()].params[2];
    let p_mcs_w = m.functions[mc_sess.index()].params[3];
    let (_, v_sup_mcs) = push_op(
        &mut m,
        b_mcs,
        Op::LoadSuper {
            key: SuperKey::Name(s_on_sess),
            this_value: p_mcs_this,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_mcs,
        Op::Call {
            callee: v_sup_mcs,
            this: Some(p_mcs_this),
            args: vec![p_mcs_w],
            kind: CallKind::Dynamic,
        },
        false,
    );
    ret_none(&mut m, b_mcs);

    // 3) Negative soundness check: `BadAbility` calling `super.notALifecycleHook(cb)` MUST still escape `this`.
    let (bad_cb, b_bcb) = add_fn_in(&mut m, cid, "cb", FunctionKind::Arrow, 3);
    ret_none(&mut m, b_bcb);
    let (bad_ctor, b_bc) = add_fn_in(&mut m, cid, "BadAbility", FunctionKind::Constructor, 3);
    let p_b_fn = m.functions[bad_ctor.index()].params[0];
    let p_b_this = m.functions[bad_ctor.index()].params[2];
    let (_, v_b_sup) = push_op(
        &mut m,
        b_bc,
        Op::Call {
            callee: p_b_fn,
            this: Some(p_b_this),
            args: Vec::new(),
            kind: CallKind::Super,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_bc,
        Op::Return {
            value: Some(v_b_sup),
        },
        false,
    );
    let (bad_oc, b_boc) = add_fn_in(&mut m, cid, "badOnCreate", FunctionKind::Function, 3);
    let p_boc_this = m.functions[bad_oc.index()].params[2];
    let (_, v_sup_bad) = push_op(
        &mut m,
        b_boc,
        Op::LoadSuper {
            key: SuperKey::Name(s_custom_sup),
            this_value: p_boc_this,
        },
        true,
    );
    let (_, v_cb_fn) = push_op(
        &mut m,
        b_boc,
        Op::DefineFunc {
            body: bad_cb,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_boc,
        Op::Call {
            callee: v_sup_bad,
            this: Some(p_boc_this),
            args: vec![v_cb_fn],
            kind: CallKind::Dynamic,
        },
        false,
    );
    ret_none(&mut m, b_boc);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_imp_uiab) = push_op(
        &mut m,
        b_main,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let (_, v_imp_dse) = push_op(
        &mut m,
        b_main,
        Op::LoadModuleVar {
            index: 1,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let (_, v_imp_mce) = push_op(
        &mut m,
        b_main,
        Op::LoadModuleVar {
            index: 2,
            kind: ModuleVarKind::External,
        },
        true,
    );

    let c_oc_n = m.consts.push(Const::String(s_on_create));
    let c_ws_n = m.consts.push(Const::String(s_on_win));
    let c_fg_n = m.consts.push(Const::String(s_on_fg));
    let c_ss_n = m.consts.push(Const::String(s_on_sess));
    let c_caoc_r = m.consts.push(Const::method_ref(ca_oc));
    let c_caws_r = m.consts.push(Const::method_ref(ca_ws));
    let c_cafg_r = m.consts.push(Const::method_ref(ca_fg));
    let c_mcs_r = m.consts.push(Const::method_ref(mc_sess));
    let c_boc_r = m.consts.push(Const::method_ref(bad_oc));
    let ca_members = m.consts.push_array(vec![
        c_oc_n, c_caoc_r, c_ws_n, c_caws_r, c_fg_n, c_cafg_r, c_cnt3,
    ]);
    let ds_members = m.consts.push_array(vec![c_cnt1]);
    let mc_members = m.consts.push_array(vec![c_ss_n, c_mcs_r, c_cnt1]);
    let bad_members = m.consts.push_array(vec![c_oc_n, c_boc_r, c_cnt1]);

    let (_, v_ca_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ca_ctor,
            heritage: Some(v_imp_uiab),
            members: ca_members,
            member_attrs: Vec::new(),
            count: 3,
        })),
        true,
    );
    let (_, v_ds_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ds_ctor,
            heritage: Some(v_imp_dse),
            members: ds_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );
    let (_, v_mc_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: mc_ctor,
            heritage: Some(v_imp_mce),
            members: mc_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (_, v_bad_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: bad_ctor,
            heritage: Some(v_imp_uiab),
            members: bad_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (s_ca_inst, v_ca_inst) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_ca_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let (s_ds_inst, _) = push_op(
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
    let (s_mc_inst, v_mc_inst) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_mc_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let (s_bad_inst, v_bad_inst) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_bad_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let s_want_src = m.sym.intern("TAINT_WANT");
    let v_want = get_global(&mut m, b_main, s_want_src);
    let c_undef = m.consts.push(Const::Undefined);
    let v_undef = load_const(&mut m, b_main, c_undef);
    let _ = call_method(
        &mut m,
        b_main,
        v_ca_inst,
        s_on_create,
        vec![v_want, v_undef],
        false,
    );
    let _ = call_method(&mut m, b_main, v_ca_inst, s_on_win, vec![v_undef], false);
    let _ = call_method(&mut m, b_main, v_ca_inst, s_on_fg, Vec::new(), false);
    let _ = call_method(&mut m, b_main, v_mc_inst, s_on_sess, vec![v_want], false);
    let _ = call_method(&mut m, b_main, v_bad_inst, s_on_create, Vec::new(), false);
    ret_none(&mut m, b_main);

    let mut cfg = erek_model_ohos::ohos_preset();
    cfg.sources.push(SourceSpec::GlobalLoad {
        name: "TAINT_WANT".to_owned(),
    });
    cfg.sinks.push(SinkSpec::Call {
        name: "sink_want_params".to_owned(),
    });

    let prepared = erek_taint::PreparedModule::borrowed(&m, &cfg);
    let harness_fid = prepared.harness().and_then(|h| h.func);
    let prob = crate::taint_reactive::TestTaintInspector::build(prepared.module(), harness_fid);
    assert!(
        !prob.site_may_reach_unknown(s_ca_inst),
        "CommonAbility instance must NOT host-escape through super() / super.onCreate / this.context"
    );
    assert!(
        !prob.site_may_reach_unknown(s_ds_inst),
        "DataShareExtAbility subclass instance must NOT host-escape through super()"
    );
    assert!(
        !prob.site_may_reach_unknown(s_mc_inst),
        "MediaControlExtensionAbility subclass instance must NOT host-escape through super.onSessionCreate"
    );
    assert!(
        prob.site_may_reach_unknown(s_bad_inst),
        "non-lifecycle super.notALifecycleHook(cb) MUST still mark BadAbility escaped"
    );

    let rep = erek_taint::run_taint_prepared(&prepared, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_want_params" && !h.path.is_empty()),
        "want.parameters taint must still flow to sink_want_params: {:?}",
        rep.hits
    );
}

#[test]
fn non_escaping_shallow_spread_refines_unk_named_wild_funcs_soundly() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lspread_refine;");
    let cid = ClassId::new(0);
    m.classes.push(ClassData::new(d_rec, d_rec));

    let s_secret = m.sym.intern("secret");
    let s_excluded = m.sym.intern("excludedKey");
    let s_never_read = m.sym.intern("neverReadInternalProp");
    let s_taint = m.sym.intern("TAINT_SPREAD");
    let s_esc_hook = m.sym.intern("externalEscape");
    let s_dyn_k = m.sym.intern("DYN_PROP");
    let s_sink_secret = m.sym.intern("sink_clone_secret");
    let s_sink_excl_secret = m.sym.intern("sink_rest_secret");
    let s_sink_bad_excluded = m.sym.intern("sink_bad_excluded");
    let s_sink_dyn = m.sym.intern("sink_clone_dyn");
    let c_excluded = m.consts.push(Const::String(s_excluded));
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    // `cloneCopy(x)`: `const d = {}; CopyDataProps(d, x); return d;` (only `.secret` read by caller!)
    let (f_clone_copy, b_cc) = add_fn_in(&mut m, cid, "cloneCopy", FunctionKind::Function, 4);
    let p_cc_x = m.functions[f_clone_copy.index()].params[3];
    let (_, v_cc_dst) = push_op(&mut m, b_cc, Op::AllocObject { shape: empty_shape }, true);
    let _ = push_op(
        &mut m,
        b_cc,
        Op::CopyDataProps {
            dst: v_cc_dst,
            src: p_cc_x,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_cc,
        Op::Return {
            value: Some(v_cc_dst),
        },
        false,
    );

    // `cloneRest(x)`: `const { excludedKey, ...r } = x; return r;`
    let (f_clone_rest, b_cr) = add_fn_in(&mut m, cid, "cloneRest", FunctionKind::Function, 4);
    let p_cr_x = m.functions[f_clone_rest.index()].params[3];
    let v_excl_k = load_const(&mut m, b_cr, c_excluded);
    let (_, v_cr_res) = push_op(
        &mut m,
        b_cr,
        Op::CreateObjectWithExcludedKeys {
            obj: p_cr_x,
            keys: vec![v_excl_k],
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_cr,
        Op::Return {
            value: Some(v_cr_res),
        },
        false,
    );

    // `cloneDyn(x)`: caller reads `cloneDyn(x)[dynKey]` -> must stay in `unk_named_wild_funcs`!
    let (f_clone_dyn, b_cd) = add_fn_in(&mut m, cid, "cloneDyn", FunctionKind::Function, 4);
    let p_cd_x = m.functions[f_clone_dyn.index()].params[3];
    let (_, v_cd_dst) = push_op(&mut m, b_cd, Op::AllocObject { shape: empty_shape }, true);
    let _ = push_op(
        &mut m,
        b_cd,
        Op::CopyDataProps {
            dst: v_cd_dst,
            src: p_cd_x,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_cd,
        Op::Return {
            value: Some(v_cd_dst),
        },
        false,
    );

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_obj) = push_op(&mut m, b_main, Op::AllocObject { shape: empty_shape }, true);
    let v_t = get_global(&mut m, b_main, s_taint);
    store_prop(&mut m, b_main, v_obj, s_secret, v_t);
    store_prop(&mut m, b_main, v_obj, s_excluded, v_t);
    store_prop(&mut m, b_main, v_obj, s_never_read, v_t);
    // Escape `v_obj` to unknown via external call `externalEscape(v_obj)` AND obtain `v_unk` (`has_unknown = true`).
    let v_esc_fn = get_global(&mut m, b_main, s_esc_hook);
    let (_, v_unk) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_esc_fn,
            this: None,
            args: vec![v_obj],
            kind: CallKind::Direct,
        },
        true,
    );

    let (_, vf_cc) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_clone_copy,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_copied) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_cc,
            this: None,
            args: vec![v_unk],
            kind: CallKind::Direct,
        },
        true,
    );
    let v_copied_sec = load_prop(&mut m, b_main, v_copied, s_secret);
    call_sink(&mut m, b_main, s_sink_secret, v_copied_sec);

    let (_, vf_cr) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_clone_rest,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_rest) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_cr,
            this: None,
            args: vec![v_unk],
            kind: CallKind::Direct,
        },
        true,
    );
    let v_rest_sec = load_prop(&mut m, b_main, v_rest, s_secret);
    call_sink(&mut m, b_main, s_sink_excl_secret, v_rest_sec);
    let v_rest_excl = load_prop(&mut m, b_main, v_rest, s_excluded);
    call_sink(&mut m, b_main, s_sink_bad_excluded, v_rest_excl);

    let (_, vf_cd) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_clone_dyn,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_dyn_cl) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_cd,
            this: None,
            args: vec![v_unk],
            kind: CallKind::Direct,
        },
        true,
    );
    let v_dk = get_global(&mut m, b_main, s_dyn_k);
    let (_, v_dyn_val) = push_op(
        &mut m,
        b_main,
        Op::LoadPropDyn {
            object: v_dyn_cl,
            key: v_dk,
        },
        true,
    );
    call_sink(&mut m, b_main, s_sink_dyn, v_dyn_val);
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_SPREAD".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_clone_secret".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_rest_secret".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_excluded".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_clone_dyn".to_owned(),
            },
        ],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };

    let rep = erek_taint::run_taint(&m, &cfg);
    for ok_sink in ["sink_clone_secret", "sink_rest_secret", "sink_clone_dyn"] {
        assert!(
            rep.hits
                .iter()
                .any(|h| h.sink == ok_sink && !h.path.is_empty()),
            "expected spread taint hit on {ok_sink}, got {:?}",
            rep.hits
        );
    }
    assert!(
        !rep.hits.iter().any(|h| h.sink == "sink_bad_excluded"),
        "CreateObjectWithExcludedKeys excluded key must not leak: {:?}",
        rep.hits
    );
}
