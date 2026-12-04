//! `PickerUIExtensionAbility` `LocalStorage` nullish-init, enum IIFE, and `AppStorage` isolation.

use super::reactive_helpers::*;
use super::*;

#[test]
fn picker_ui_extension_local_storage_nullish_init_enum_iife_and_app_storage_isolation() {
    let mut m = Module::new();
    let d_consts = m.sym.intern("LConstants;");
    let d_picker = m.sym.intern("LPickerExt;");
    let s_const_req = m.sym.intern("./Constants");
    let s_enum_export = m.sym.intern("Constants");
    let s_cls_export = m.sym.intern("ZClassConsts");
    let req_uiext = m.sym.intern("@ohos.app.ability.UIExtensionAbility");
    let s_uiext = m.sym.intern("UIExtensionAbility");
    let s_default = m.sym.intern("default");

    let cid_consts = ClassId::new(0);
    let mut c0 = ClassData::new(d_consts, d_consts);
    c0.role = ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(ModuleRecord {
        name: d_consts,
        owner_class: Some(cid_consts),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            exports: vec![
                ExportDecl::Local {
                    local_name: s_enum_export,
                    export_name: s_enum_export,
                },
                ExportDecl::Local {
                    local_name: s_cls_export,
                    export_name: s_cls_export,
                },
            ],
            ..EsModule::default()
        }),
    });

    let s_picker_cls = m.sym.intern("PickerUIExtensionAbility");
    let cid_picker = ClassId::new(1);
    let mut c1 = ClassData::new(d_picker, d_picker);
    c1.role = ClassRole::ModuleRecord;
    m.classes.push(c1);
    m.add_module_record(ModuleRecord {
        name: d_picker,
        owner_class: Some(cid_picker),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: vec![
                ModuleRequest {
                    specifier: s_const_req,
                    lazy: false,
                },
                ModuleRequest {
                    specifier: req_uiext,
                    lazy: false,
                },
            ],
            imports: vec![
                ImportDecl::Regular {
                    local_name: s_enum_export,
                    import_name: s_enum_export,
                    module_request: s_const_req,
                },
                ImportDecl::Regular {
                    local_name: s_cls_export,
                    import_name: s_cls_export,
                    module_request: s_const_req,
                },
                ImportDecl::Regular {
                    local_name: s_uiext,
                    import_name: s_default,
                    module_request: req_uiext,
                },
            ],
            exports: vec![ExportDecl::Local {
                local_name: s_picker_cls,
                export_name: s_default,
            }],
        }),
    });

    let s_picker_prop = m.sym.intern("PHOTO_PICKER_PARAMS_KEY");
    let s_picker_val = m.sym.intern("photo_picker_params_key");
    let s_cls_prop = m.sym.intern("CLS_KEY");
    let s_cls_val = m.sym.intern("cls_storage_key");
    let s_other_key = m.sym.intern("unrelated_key");
    let s_proto = m.sym.intern("prototype");
    let s_static_init = m.sym.intern("#static_initializer");
    let c_picker_val = m.consts.push(Const::String(s_picker_val));
    let c_cls_val = m.consts.push(Const::String(s_cls_val));
    let c_other_key = m.consts.push(Const::String(s_other_key));
    let c_undef = m.consts.push(Const::Undefined);
    let c_hole = m.consts.push(Const::Hole);
    let c_cnt0 = m.consts.push(Const::Int32(0));
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let empty_members = m.consts.push_array(vec![c_cnt0]);

    // Record 0 (`LConstants;`):
    // 1) `export enum Constants { PHOTO_PICKER_PARAMS_KEY = 'photo_picker_params_key' }`
    //    lowered as `StoreModuleVar(0, undefined)` -> `if (!IsTrue(v_cur)) { v_obj = {}; StoreModuleVar(0, v_obj); }`
    //    -> `v_phi = Phi(v_cur, v_obj)` -> `Call(enum_iife, [v_phi])`.
    let (enum_iife, b_iife) = add_fn_in(&mut m, cid_consts, "enum_iife", FunctionKind::Function, 4);
    let p_iife_enum = m.functions[enum_iife.index()].params[3];
    let v_pval = load_const(&mut m, b_iife, c_picker_val);
    store_prop(&mut m, b_iife, p_iife_enum, s_picker_prop, v_pval);
    ret_none(&mut m, b_iife);

    // 2) `export class ClassConsts` lowered with `LoadProp(cls, "prototype")` +
    //    `DefineMethod("#static_initializer")` + `Call(m, this=cls)`.
    let (cc_ctor, b_ccc) = add_fn_in(
        &mut m,
        cid_consts,
        "ClassConsts",
        FunctionKind::Constructor,
        3,
    );
    let p_cc_this = m.functions[cc_ctor.index()].params[2];
    let _ = push_op(
        &mut m,
        b_ccc,
        Op::Return {
            value: Some(p_cc_this),
        },
        false,
    );
    let (cc_sinit, b_ccs) = add_fn_in(
        &mut m,
        cid_consts,
        "static_initializer",
        FunctionKind::Function,
        3,
    );
    let p_ccs_this = m.functions[cc_sinit.index()].params[2];
    let v_cval = load_const(&mut m, b_ccs, c_cls_val);
    let _ = push_op(
        &mut m,
        b_ccs,
        Op::StoreOwnPropName {
            object: p_ccs_this,
            name: s_cls_prop,
            value: v_cval,
            kind: OwnStoreKind::DefineProperty,
        },
        false,
    );
    ret_none(&mut m, b_ccs);

    let (f_cmain, b_cm_entry) =
        add_fn_in(&mut m, cid_consts, "func_main_0", FunctionKind::Function, 3);
    let b_cm_alloc = add_block(&mut m, f_cmain);
    let b_cm_merge = add_block(&mut m, f_cmain);
    let v_u0 = load_const(&mut m, b_cm_entry, c_undef);
    let _ = push_op(
        &mut m,
        b_cm_entry,
        Op::StoreModuleVar {
            index: 0,
            value: v_u0,
        },
        false,
    );
    let (_, v_cur) = push_op(
        &mut m,
        b_cm_entry,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::Local,
        },
        true,
    );
    let (_, v_is_true) = push_op(
        &mut m,
        b_cm_entry,
        Op::UnaryOp {
            op: UnOp::IsTrue,
            operand: v_cur,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_cm_entry,
        Op::CondBranch {
            cond: v_is_true,
            true_dest: b_cm_merge,
            false_dest: b_cm_alloc,
        },
        false,
    );
    link_normal(&mut m, b_cm_entry, b_cm_merge);
    link_normal(&mut m, b_cm_entry, b_cm_alloc);

    let (_, v_enum_obj) = push_op(
        &mut m,
        b_cm_alloc,
        Op::AllocObject { shape: empty_shape },
        true,
    );
    let _ = push_op(
        &mut m,
        b_cm_alloc,
        Op::StoreModuleVar {
            index: 0,
            value: v_enum_obj,
        },
        false,
    );
    let _ = push_op(&mut m, b_cm_alloc, Op::Branch { dest: b_cm_merge }, false);
    link_normal(&mut m, b_cm_alloc, b_cm_merge);

    let (_, v_enum_phi) = push_op(
        &mut m,
        b_cm_merge,
        Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: b_cm_entry,
                        kind: EdgeKind::Normal,
                    },
                    v_cur,
                ),
                (
                    Edge {
                        from: b_cm_alloc,
                        kind: EdgeKind::Normal,
                    },
                    v_enum_obj,
                ),
            ],
        },
        true,
    );
    let (_, v_iife_fn) = push_op(
        &mut m,
        b_cm_merge,
        Op::DefineFunc {
            body: enum_iife,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_cm_merge,
        Op::Call {
            callee: v_iife_fn,
            this: None,
            args: vec![v_enum_phi],
            kind: CallKind::Direct,
        },
        false,
    );

    let v_hole = load_const(&mut m, b_cm_merge, c_hole);
    let (_, v_cc_cls) = push_op(
        &mut m,
        b_cm_merge,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: cc_ctor,
            heritage: Some(v_hole),
            members: empty_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );
    // Mandatory `es2abc` `LoadProp(cls, "prototype")` + `#static_initializer` `DefineMethod` + `Call`!
    let _ = load_prop(&mut m, b_cm_merge, v_cc_cls, s_proto);
    let (_, v_ccs_df) = push_op(
        &mut m,
        b_cm_merge,
        Op::DefineFunc {
            body: cc_sinit,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (_, v_ccs_clos) = push_op(
        &mut m,
        b_cm_merge,
        Op::AllocClosure { func: v_ccs_df },
        true,
    );
    let (_, v_ccs_dm) = push_op(
        &mut m,
        b_cm_merge,
        Op::DefineMethod {
            object: v_cc_cls,
            name: s_static_init,
            func: v_ccs_clos,
            length: 0,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_cm_merge,
        Op::Call {
            callee: v_ccs_dm,
            this: Some(v_cc_cls),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_cm_merge,
        Op::StoreModuleVar {
            index: 1,
            value: v_cc_cls,
        },
        false,
    );
    ret_none(&mut m, b_cm_merge);

    // Record 1 (`LPickerExt;`):
    let s_ls = m.sym.intern("LocalStorage");
    let s_as = m.sym.intern("AppStorage");
    let s_vpu = m.sym.intern("ViewPU");
    let s_storage = m.sym.intern("storage");
    let s_soc = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_create_ls_prop = m.sym.intern("createLocalStorageProp");
    let s_uri = m.sym.intern("uri");
    let s_on_sess = m.sym.intern("onSessionCreate");
    let s_init_render = m.sym.intern("initialRender");
    let s_taint_uri = m.sym.intern("TAINT_PICKER_URI");
    let s_taint_cls = m.sym.intern("TAINT_CLS_VAL");
    let s_dyn_key = m.sym.intern("DYN_KEY");
    let s_sink_ls_enum = m.sym.intern("sink_ls_enum_ok");
    let s_sink_ls_view = m.sym.intern("sink_ls_view_prop_ok");
    let s_sink_cls_key = m.sym.intern("sink_cls_key_ok");
    let s_sink_bad_app_dyn = m.sym.intern("sink_bad_app_storage_dyn");
    let s_sink_bad_other_ls = m.sym.intern("sink_bad_other_ls_key");

    // `PickerUIExtensionAbility`: ctor sets `this.storage = undefined`, `onSessionCreate` sets
    // `this.storage = new LocalStorage()` and calls `this.storage.setOrCreate(Constants.PHOTO_PICKER_PARAMS_KEY, selectParam)`.
    let (pk_ctor, b_pkc) = add_fn_in(
        &mut m,
        cid_picker,
        "PickerUIExtensionAbility",
        FunctionKind::Constructor,
        3,
    );
    let p_pk_fn = m.functions[pk_ctor.index()].params[0];
    let p_pk_this = m.functions[pk_ctor.index()].params[2];
    let (_, v_pk_sup) = push_op(
        &mut m,
        b_pkc,
        Op::Call {
            callee: p_pk_fn,
            this: Some(p_pk_this),
            args: Vec::new(),
            kind: CallKind::Super,
        },
        true,
    );
    let v_pk_undef = load_const(&mut m, b_pkc, c_undef);
    store_prop(&mut m, b_pkc, v_pk_sup, s_storage, v_pk_undef);
    let _ = push_op(
        &mut m,
        b_pkc,
        Op::Return {
            value: Some(v_pk_sup),
        },
        false,
    );

    let (pk_sess, b_pks) = add_fn_in(
        &mut m,
        cid_picker,
        "onSessionCreate",
        FunctionKind::Function,
        4,
    );
    let p_pks_this = m.functions[pk_sess.index()].params[2];
    let _ = push_op(
        &mut m,
        b_pks,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_pks,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: p_pks_this,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let v_ls_cls = get_global(&mut m, b_pks, s_ls);
    let (new_ls_iid, v_new_ls) = push_op(
        &mut m,
        b_pks,
        Op::Call {
            callee: v_ls_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    store_prop(&mut m, b_pks, p_pks_this, s_storage, v_new_ls);

    let (s_select_param, v_select_param) =
        push_op(&mut m, b_pks, Op::AllocObject { shape: empty_shape }, true);
    let v_taint_u = get_global(&mut m, b_pks, s_taint_uri);
    store_prop(&mut m, b_pks, v_select_param, s_uri, v_taint_u);

    let (_, v_lex_this) = push_op(
        &mut m,
        b_pks,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let v_this_st = load_prop(&mut m, b_pks, v_lex_this, s_storage);
    let (_, v_imp_enum) = push_op(
        &mut m,
        b_pks,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let v_k_picker = load_prop(&mut m, b_pks, v_imp_enum, s_picker_prop);
    let (soc_iid, _) = call_method(
        &mut m,
        b_pks,
        v_this_st,
        s_soc,
        vec![v_k_picker, v_select_param],
        false,
    );

    // Also test `ClassConsts.CLS_KEY` on `this.storage`:
    let (_, v_imp_cc) = push_op(
        &mut m,
        b_pks,
        Op::LoadModuleVar {
            index: 1,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let v_k_cc = load_prop(&mut m, b_pks, v_imp_cc, s_cls_prop);
    let v_taint_c = get_global(&mut m, b_pks, s_taint_cls);
    let _ = call_method(
        &mut m,
        b_pks,
        v_this_st,
        s_soc,
        vec![v_k_cc, v_taint_c],
        false,
    );

    // Read back via `this.storage.get(Constants.PHOTO_PICKER_PARAMS_KEY).uri`,
    // `this.storage.get(ClassConsts.CLS_KEY)`, and negative `this.storage.get('unrelated_key')`
    // + `AppStorage.get(DYN_KEY)`!
    let (_, v_imp_enum_r) = push_op(
        &mut m,
        b_pks,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let v_k_picker_r = load_prop(&mut m, b_pks, v_imp_enum_r, s_picker_prop);
    let (_, v_got_sp) = call_method(&mut m, b_pks, v_this_st, s_get, vec![v_k_picker_r], true);
    let v_got_uri = load_prop(&mut m, b_pks, v_got_sp, s_uri);
    call_sink(&mut m, b_pks, s_sink_ls_enum, v_got_uri);

    let s_empty = m.sym.intern("");
    let c_empty = m.consts.push(Const::String(s_empty));
    let v_empty = load_const(&mut m, b_pks, c_empty);

    let v_k_cc_r = load_prop(&mut m, b_pks, v_imp_cc, s_cls_prop);
    let (_, v_got_cc) = call_method(&mut m, b_pks, v_this_st, s_get, vec![v_k_cc_r], true);
    let (_, v_cc_str) = push_op(
        &mut m,
        b_pks,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: v_got_cc,
            rhs: v_empty,
        },
        true,
    );
    call_sink(&mut m, b_pks, s_sink_cls_key, v_cc_str);

    let v_k_unrel = load_const(&mut m, b_pks, c_other_key);
    let (_, v_got_unrel) = call_method(&mut m, b_pks, v_this_st, s_get, vec![v_k_unrel], true);
    let (_, v_unrel_str) = push_op(
        &mut m,
        b_pks,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: v_got_unrel,
            rhs: v_empty,
        },
        true,
    );
    call_sink(&mut m, b_pks, s_sink_bad_other_ls, v_unrel_str);

    let v_as = get_global(&mut m, b_pks, s_as);
    let v_dk = get_global(&mut m, b_pks, s_dyn_key);
    let (_, v_app_dyn) = call_method(&mut m, b_pks, v_as, s_get, vec![v_dk], true);
    call_sink(&mut m, b_pks, s_sink_bad_app_dyn, v_app_dyn);
    ret_none(&mut m, b_pks);

    // `PickerPage extends ViewPU`: `@LocalStorageProp(Constants.PHOTO_PICKER_PARAMS_KEY) params`!
    let s_backing_params = m.sym.intern("__params");
    let (vp_ctor, b_vpc) = add_fn_in(
        &mut m,
        cid_picker,
        "PickerPage",
        FunctionKind::Constructor,
        3,
    );
    let p_vp_fn = m.functions[vp_ctor.index()].params[0];
    let p_vp_this = m.functions[vp_ctor.index()].params[2];
    let (_, v_vp_sup) = push_op(
        &mut m,
        b_vpc,
        Op::Call {
            callee: p_vp_fn,
            this: None,
            args: vec![p_vp_this],
            kind: CallKind::SuperForwardAllArgs,
        },
        true,
    );
    let (_, v_vp_enum) = push_op(
        &mut m,
        b_vpc,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let v_vp_key = load_prop(&mut m, b_vpc, v_vp_enum, s_picker_prop);
    let v_vp_def = load_const(&mut m, b_vpc, c_undef);
    let (_, v_ls_prop_w) = call_method(
        &mut m,
        b_vpc,
        v_vp_sup,
        s_create_ls_prop,
        vec![v_vp_key, v_vp_def],
        true,
    );
    store_prop(&mut m, b_vpc, v_vp_sup, s_backing_params, v_ls_prop_w);
    let _ = push_op(
        &mut m,
        b_vpc,
        Op::Return {
            value: Some(v_vp_sup),
        },
        false,
    );

    let (vp_render, b_vpr) = add_fn_in(
        &mut m,
        cid_picker,
        "initialRender",
        FunctionKind::Function,
        3,
    );
    let p_vpr_this = m.functions[vp_render.index()].params[2];
    let v_w = load_prop(&mut m, b_vpr, p_vpr_this, s_backing_params);
    let (_, v_w_val) = call_method(&mut m, b_vpr, v_w, s_get, Vec::new(), true);
    let v_w_uri = load_prop(&mut m, b_vpr, v_w_val, s_uri);
    call_sink(&mut m, b_vpr, s_sink_ls_view, v_w_uri);
    ret_none(&mut m, b_vpr);

    let (_, b_pmain) = add_fn_in(&mut m, cid_picker, "func_main_0", FunctionKind::Function, 3);
    // Dynamic property write on `globalThis` (`has_dyn_global_store = true`, matching `modules.abc`)!
    let (_, v_gobj) = push_op(&mut m, b_pmain, Op::LoadGlobalObject, true);
    let v_dyn_gkey = get_global(&mut m, b_pmain, s_dyn_key);
    let v_u_gval = load_const(&mut m, b_pmain, c_undef);
    let _ = push_op(
        &mut m,
        b_pmain,
        Op::StorePropDyn {
            object: v_gobj,
            key: v_dyn_gkey,
            value: v_u_gval,
        },
        false,
    );

    let (_, v_imp_uiext) = push_op(
        &mut m,
        b_pmain,
        Op::LoadModuleVar {
            index: 2,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let c_ss_n = m.consts.push(Const::String(s_on_sess));
    let c_pks_r = m.consts.push(Const::method_ref(pk_sess));
    let c_ir_n = m.consts.push(Const::String(s_init_render));
    let c_vpr_r = m.consts.push(Const::method_ref(vp_render));
    let c_cnt1 = m.consts.push(Const::Int32(1));
    let pk_members = m.consts.push_array(vec![c_ss_n, c_pks_r, c_cnt1]);
    let vp_members = m.consts.push_array(vec![c_ir_n, c_vpr_r, c_cnt1]);
    let (_, v_pk_cls) = push_op(
        &mut m,
        b_pmain,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: pk_ctor,
            heritage: Some(v_imp_uiext),
            members: pk_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let v_vpu = get_global(&mut m, b_pmain, s_vpu);
    let (_, v_vp_cls) = push_op(
        &mut m,
        b_pmain,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: vp_ctor,
            heritage: Some(v_vpu),
            members: vp_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (s_pk_inst, v_pk_inst) = push_op(
        &mut m,
        b_pmain,
        Op::Call {
            callee: v_pk_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let (_, v_vp_inst) = push_op(
        &mut m,
        b_pmain,
        Op::Call {
            callee: v_vp_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_pmain,
        Op::StoreModuleVar {
            index: 0,
            value: v_pk_cls,
        },
        false,
    );
    let _ = call_method(&mut m, b_pmain, v_pk_inst, s_on_sess, vec![v_u_gval], false);
    let _ = call_method(&mut m, b_pmain, v_vp_inst, s_init_render, Vec::new(), false);
    ret_none(&mut m, b_pmain);

    let cfg = TaintConfig {
        lifecycle_harness: true,
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "TAINT_PICKER_URI".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_CLS_VAL".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_ls_enum_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_ls_view_prop_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_cls_key_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_app_storage_dyn".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_other_ls_key".to_owned(),
            },
        ],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };

    let prepared = erek_taint::PreparedModule::borrowed(&m, &cfg);
    let harness_fid = prepared.harness().and_then(|h| h.func);
    let prob = crate::taint_reactive::TestTaintInspector::build(prepared.module(), harness_fid);
    assert!(
        prob.has_dyn_global_store,
        "fixture must exercise has_dyn_global_store == true"
    );
    assert!(
        !prob.site_may_reach_unknown(s_pk_inst),
        "PickerUIExtensionAbility instance must NOT host-escape"
    );
    assert!(
        prob.arkui.is_modeled_arkui_call(soc_iid)
            && prob.arkui.is_local_storage_new_call(new_ls_iid),
        "new LocalStorage() and this.storage.setOrCreate must be modeled as LocalStorage calls"
    );
    let prop_idx_tmp =
        erek_model_ohos::build_ohos_reactive_index(prepared.module(), prepared.links());
    assert_eq!(
        prop_idx_tmp.resolve_const_string_sym(prepared.module(), v_k_picker),
        Some(s_picker_val),
        "Constants.PHOTO_PICKER_PARAMS_KEY must resolve to exact string Sym"
    );
    assert_eq!(
        prop_idx_tmp.resolve_const_string_sym(prepared.module(), v_k_cc),
        Some(s_cls_val),
        "ZClassConsts.CLS_KEY must resolve to exact string Sym"
    );
    assert!(
        !prob.site_may_reach_unknown(s_select_param),
        "selectParam stored into this.storage.setOrCreate must NOT host-escape"
    );

    let rep = erek_taint::run_taint_prepared(&prepared, &cfg);
    for expected in ["sink_ls_enum_ok", "sink_ls_view_prop_ok", "sink_cls_key_ok"] {
        assert!(
            rep.hits
                .iter()
                .any(|h| h.sink == expected && !h.path.is_empty()),
            "expected LocalStorage hit on {expected}, got {:?}",
            rep.hits
        );
    }
    for forbidden in ["sink_bad_app_storage_dyn", "sink_bad_other_ls_key"] {
        assert!(
            !rep.hits.iter().any(|h| h.sink == forbidden),
            "unexpected cross-channel / cross-key leak into {forbidden}: {:?}",
            rep.hits
        );
    }
}
