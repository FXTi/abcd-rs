//! `AppStorage` constant-string carriers, primitive dynamic writes, and `Map` root-slicing.

use super::ohos_sdk_lifecycle_super::*;
use super::*;
use erek_ir::op::{DefineClassData, LexEnvKind, MemberAttrs, ModuleVarKind};
use erek_ir::{ClassData, EsModule, ExportDecl, FunctionKind, ImportDecl, ModuleRequest};

#[test]
fn app_storage_constant_string_carriers_resolve_class_static_literal_module_and_lex_keys() {
    let mut m = Module::new();

    // Record 0: `@bundle:app/entry/ets/common/Constants`
    let d_const = m.sym.intern("L@bundle:app/entry/ets/common/Constants;");
    let n_const = m.sym.intern("@bundle:app/entry/ets/common/Constants");
    m.classes.push(ClassData::new(d_const, n_const));
    let cid_const = ClassId::new(0);

    // Record 1: `@bundle:app/entry/ets/pages/SelectPage`
    let d_page = m.sym.intern("L@bundle:app/entry/ets/pages/SelectPage;");
    let n_page = m.sym.intern("@bundle:app/entry/ets/pages/SelectPage");
    m.classes.push(ClassData::new(d_page, n_page));
    let cid_page = ClassId::new(1);

    let s_constants = m.sym.intern("Constants");
    let s_obj_consts = m.sym.intern("ObjConsts");
    let s_direct_key = m.sym.intern("DIRECT_EXPORT_KEY");
    let s_req_const = m.sym.intern("@bundle:app/entry/ets/common/Constants");

    set_class_es_module(
        &mut m,
        cid_const,
        EsModule {
            imports: Vec::new(),
            exports: vec![
                ExportDecl::Local {
                    export_name: s_constants,
                    local_name: s_constants,
                },
                ExportDecl::Local {
                    export_name: s_obj_consts,
                    local_name: s_obj_consts,
                },
                ExportDecl::Local {
                    export_name: s_direct_key,
                    local_name: s_direct_key,
                },
            ],
            module_requests: Vec::new(),
        },
    );

    set_class_es_module(
        &mut m,
        cid_page,
        EsModule {
            imports: vec![
                ImportDecl::Regular {
                    module_request: s_req_const,
                    import_name: s_constants,
                    local_name: s_constants,
                },
                ImportDecl::Regular {
                    module_request: s_req_const,
                    import_name: s_obj_consts,
                    local_name: s_obj_consts,
                },
                ImportDecl::Regular {
                    module_request: s_req_const,
                    import_name: s_direct_key,
                    local_name: s_direct_key,
                },
            ],
            exports: Vec::new(),
            module_requests: vec![ModuleRequest {
                specifier: s_req_const,
                lazy: false,
            }],
        },
    );

    let s_view_pu = m.sym.intern("ViewPU");
    let s_app = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_select_prop = m.sym.intern("SELECT_PARAMS");
    let s_other_prop = m.sym.intern("OTHER");
    let s_theme_prop = m.sym.intern("THEME");
    let s_get_inst = m.sym.intern("getInstance");
    let s_ext_log = m.sym.intern("extHilogInfo");

    let s_select_val = m.sym.intern("selectParams");
    let s_other_val = m.sym.intern("otherKey");
    let s_theme_val = m.sym.intern("themeKey");
    let s_direct_val = m.sym.intern("directExportKey");
    let s_screen_mgr_val = m.sym.intern("ScreenManager");

    let c_undef = m.consts.intern(Const::Undefined);
    let c_select_val = m.consts.intern(Const::String(s_select_val));
    let c_other_val = m.consts.intern(Const::String(s_other_val));
    let c_theme_prop = m.consts.intern(Const::String(s_theme_prop));
    let c_theme_val = m.consts.intern(Const::String(s_theme_val));
    let c_direct_val = m.consts.intern(Const::String(s_direct_val));
    let c_screen_mgr_val = m.consts.intern(Const::String(s_screen_mgr_val));
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let c_obj_consts_shape = m.consts.intern(Const::ObjectLiteral {
        keys: vec![c_theme_prop],
        values: vec![c_theme_val],
    });
    let empty_members = build_class_members_const(&mut m, &[]);

    // Record 0 `func_main_0`: define & export `Constants`, `ObjConsts`, `DIRECT_EXPORT_KEY`.
    let (const_ctor, cc_b, cc_p) =
        add_cls_fn(&mut m, cid_const, "Constants", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        cc_b,
        Op::Return {
            value: Some(cc_p[2]),
        },
    );

    let (_c_main, cm_b, _cm_p) =
        add_cls_fn(&mut m, cid_const, "func_main_0", FunctionKind::Function, 0);
    let _ = emit(
        &mut m,
        cm_b,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 1,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let cls_constants = emit(
        &mut m,
        cm_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: const_ctor,
            heritage: None,
            members: empty_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    emit_void(
        &mut m,
        cm_b,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: cls_constants,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let cls_reload = emit(
        &mut m,
        cm_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let v_select_str = emit(&mut m, cm_b, Op::LoadConst(c_select_val));
    emit_void(
        &mut m,
        cm_b,
        Op::StoreOwnPropName {
            object: cls_reload,
            name: s_select_prop,
            value: v_select_str,
            kind: OwnStoreKind::ClassField,
        },
    );
    let v_other_str = emit(&mut m, cm_b, Op::LoadConst(c_other_val));
    emit_void(
        &mut m,
        cm_b,
        Op::StoreProp {
            object: cls_constants,
            name: s_other_prop,
            value: v_other_str,
        },
    );
    emit_void(
        &mut m,
        cm_b,
        Op::StoreModuleVar {
            index: 0,
            value: cls_constants,
        },
    );

    let obj_consts = emit(
        &mut m,
        cm_b,
        Op::AllocObject {
            shape: c_obj_consts_shape,
        },
    );
    emit_void(
        &mut m,
        cm_b,
        Op::StoreModuleVar {
            index: 1,
            value: obj_consts,
        },
    );

    let v_direct_str = emit(&mut m, cm_b, Op::LoadConst(c_direct_val));
    emit_void(
        &mut m,
        cm_b,
        Op::StoreModuleVar {
            index: 2,
            value: v_direct_str,
        },
    );
    emit_void(&mut m, cm_b, Op::Return { value: None });

    // Record 1: `AnchorView extends ViewPU` + `ScreenManager` with `static getInstance()` using `GetLexVar`.
    let (anchor_ctor, anc_b, anc_p) =
        add_cls_fn(&mut m, cid_page, "SelectPage", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        anc_b,
        Op::Return {
            value: Some(anc_p[2]),
        },
    );

    let (sm_ctor, sm_cb, sm_cp) = add_cls_fn(
        &mut m,
        cid_page,
        "ScreenManager",
        FunctionKind::Constructor,
        0,
    );
    emit_void(
        &mut m,
        sm_cb,
        Op::Return {
            value: Some(sm_cp[2]),
        },
    );

    let (sm_get_inst, gi_b, _gi_p) = add_cls_fn(
        &mut m,
        cid_page,
        "ScreenManager#getInstance",
        FunctionKind::Function,
        0,
    );
    let _ = emit(
        &mut m,
        gi_b,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 1,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let gi_undef = emit(&mut m, gi_b, Op::LoadConst(c_undef));
    let gi_key_lit = emit(&mut m, gi_b, Op::LoadConst(c_screen_mgr_val));
    emit_void(
        &mut m,
        gi_b,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: gi_key_lit,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let gi_key = emit(
        &mut m,
        gi_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let gi_app = emit(
        &mut m,
        gi_b,
        Op::TryGetGlobal {
            name: s_app,
            default: Some(gi_undef),
        },
    );
    let screen_mgr_iid = InstId::new(m.insts.len() as u32);
    let screen_mgr_obj = emit(&mut m, gi_b, Op::AllocObject { shape: c_empty_obj });
    let gi_soc = emit(
        &mut m,
        gi_b,
        Op::LoadProp {
            object: gi_app,
            name: s_set_or_create,
        },
    );
    let _ = emit(
        &mut m,
        gi_b,
        Op::Call {
            callee: gi_soc,
            this: Some(gi_app),
            args: vec![gi_key, screen_mgr_obj],
            kind: CallKind::Dynamic,
        },
    );
    let gi_get = emit(
        &mut m,
        gi_b,
        Op::LoadProp {
            object: gi_app,
            name: s_get,
        },
    );
    let gi_read_iid = InstId::new(m.insts.len() as u32);
    let gi_read_val = emit(
        &mut m,
        gi_b,
        Op::Call {
            callee: gi_get,
            this: Some(gi_app),
            args: vec![gi_key],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        gi_b,
        Op::Return {
            value: Some(gi_read_val),
        },
    );

    // Record 1 `func_main_0`: import `Constants`, `ObjConsts`, `DIRECT_EXPORT_KEY`, store & read!
    let (_p_main, pm_b, _pm_p) =
        add_cls_fn(&mut m, cid_page, "func_main_0", FunctionKind::Function, 0);
    let p_undef = emit(&mut m, pm_b, Op::LoadConst(c_undef));
    let vpu = emit(
        &mut m,
        pm_b,
        Op::TryGetGlobal {
            name: s_view_pu,
            default: Some(p_undef),
        },
    );
    let _ = emit(
        &mut m,
        pm_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: anchor_ctor,
            heritage: Some(vpu),
            members: empty_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );

    // Static method on `ScreenManager` (`count = 0` so pair 0 >= tail_count 0 => static).
    let sm_members = {
        let k = m.consts.intern(Const::String(s_get_inst));
        let f = m.consts.intern(Const::method_ref(sm_get_inst));
        let z = m.consts.intern(Const::number(0.0));
        m.consts.push_array(vec![k, f, z])
    };
    let sm_cls = emit(
        &mut m,
        pm_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: sm_ctor,
            heritage: None,
            members: sm_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let sm_gi_fn = emit(
        &mut m,
        pm_b,
        Op::LoadProp {
            object: sm_cls,
            name: s_get_inst,
        },
    );
    let _ = emit(
        &mut m,
        pm_b,
        Op::Call {
            callee: sm_gi_fn,
            this: Some(sm_cls),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );

    let imp_constants = emit(
        &mut m,
        pm_b,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
    );
    emit_void(
        &mut m,
        pm_b,
        Op::ThrowUndefinedIfHoleWithName {
            name: s_constants,
            value: imp_constants,
        },
    );
    let imp_obj_consts = emit(
        &mut m,
        pm_b,
        Op::LoadModuleVar {
            index: 1,
            kind: ModuleVarKind::External,
        },
    );
    emit_void(
        &mut m,
        pm_b,
        Op::ThrowUndefinedIfHoleWithName {
            name: s_obj_consts,
            value: imp_obj_consts,
        },
    );
    let imp_direct_key = emit(
        &mut m,
        pm_b,
        Op::LoadModuleVar {
            index: 2,
            kind: ModuleVarKind::External,
        },
    );
    emit_void(
        &mut m,
        pm_b,
        Op::ThrowUndefinedIfHoleWithName {
            name: s_direct_key,
            value: imp_direct_key,
        },
    );

    let k_select = emit(
        &mut m,
        pm_b,
        Op::LoadProp {
            object: imp_constants,
            name: s_select_prop,
        },
    );
    let k_other = emit(
        &mut m,
        pm_b,
        Op::LoadProp {
            object: imp_constants,
            name: s_other_prop,
        },
    );
    let k_theme = emit(
        &mut m,
        pm_b,
        Op::LoadProp {
            object: imp_obj_consts,
            name: s_theme_prop,
        },
    );

    let app_st = emit(
        &mut m,
        pm_b,
        Op::TryGetGlobal {
            name: s_app,
            default: Some(p_undef),
        },
    );
    let soc_fn = emit(
        &mut m,
        pm_b,
        Op::LoadProp {
            object: app_st,
            name: s_set_or_create,
        },
    );
    let get_fn = emit(
        &mut m,
        pm_b,
        Op::LoadProp {
            object: app_st,
            name: s_get,
        },
    );

    let select_param_iid = InstId::new(m.insts.len() as u32);
    let select_param = emit(&mut m, pm_b, Op::AllocObject { shape: c_empty_obj });
    let other_iid = InstId::new(m.insts.len() as u32);
    let other_obj = emit(&mut m, pm_b, Op::AllocObject { shape: c_empty_obj });
    let theme_iid = InstId::new(m.insts.len() as u32);
    let theme_obj = emit(&mut m, pm_b, Op::AllocObject { shape: c_empty_obj });
    let direct_iid = InstId::new(m.insts.len() as u32);
    let direct_obj = emit(&mut m, pm_b, Op::AllocObject { shape: c_empty_obj });

    for (k, v) in [
        (k_select, select_param),
        (k_other, other_obj),
        (k_theme, theme_obj),
        (imp_direct_key, direct_obj),
    ] {
        let _ = emit(
            &mut m,
            pm_b,
            Op::Call {
                callee: soc_fn,
                this: Some(app_st),
                args: vec![k, v],
                kind: CallKind::Dynamic,
            },
        );
    }

    // Escape ONLY `AppStorage.get(Constants.OTHER)` to external logger!
    let got_other = emit(
        &mut m,
        pm_b,
        Op::Call {
            callee: get_fn,
            this: Some(app_st),
            args: vec![k_other],
            kind: CallKind::Dynamic,
        },
    );
    let ext_log = emit(
        &mut m,
        pm_b,
        Op::TryGetGlobal {
            name: s_ext_log,
            default: Some(p_undef),
        },
    );
    let _ = emit(
        &mut m,
        pm_b,
        Op::Call {
            callee: ext_log,
            this: None,
            args: vec![got_other],
            kind: CallKind::Dynamic,
        },
    );

    let read_select_iid = InstId::new(m.insts.len() as u32);
    let got_select = emit(
        &mut m,
        pm_b,
        Op::Call {
            callee: get_fn,
            this: Some(app_st),
            args: vec![k_select],
            kind: CallKind::Dynamic,
        },
    );
    let read_theme_iid = InstId::new(m.insts.len() as u32);
    let got_theme = emit(
        &mut m,
        pm_b,
        Op::Call {
            callee: get_fn,
            this: Some(app_st),
            args: vec![k_theme],
            kind: CallKind::Dynamic,
        },
    );
    let read_direct_iid = InstId::new(m.insts.len() as u32);
    let got_direct = emit(
        &mut m,
        pm_b,
        Op::Call {
            callee: get_fn,
            this: Some(app_st),
            args: vec![imp_direct_key],
            kind: CallKind::Dynamic,
        },
    );

    // Soundness check: `Phi("selectParams", undefined)` must NOT fold to `"selectParams"`!
    let edge_pm = erek_ir::function::Edge {
        from: pm_b,
        kind: erek_ir::function::EdgeKind::Normal,
    };
    let nullable_key = emit(
        &mut m,
        pm_b,
        Op::Phi {
            entries: vec![(edge_pm, k_select), (edge_pm, p_undef)],
        },
    );
    let read_nullable_iid = InstId::new(m.insts.len() as u32);
    let got_nullable = emit(
        &mut m,
        pm_b,
        Op::Call {
            callee: get_fn,
            this: Some(app_st),
            args: vec![nullable_key],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, pm_b, Op::Return { value: None });

    let (aug, hfunc) = synth_cloned(&m, None).expect("harness");
    let links = ohos_links_with_harness(&aug, Some(hfunc));
    let base_cg = ohos_cg_with_links(&aug, &links);
    let cfg = PtaConfig {
        harness_func: Some(hfunc),
        ..PtaConfig::default()
    };
    let (_, tables, stats) =
        analyze_with_links_and_roots(&aug, &links, &base_cg, &cfg, None).into_parts();
    let oracle = Rung2AliasOracle::new(&aug, tables, stats);

    // Escaping `Constants.OTHER` marks `other_iid` escaped, while `select_param_iid`,
    // `theme_iid`, `direct_iid`, and `screen_mgr_iid` remain 100% isolated and unescaped!
    assert_eq!(oracle.site_may_escape_to_host(other_iid), Some(true));
    assert_eq!(
        oracle.site_may_escape_to_host(select_param_iid),
        Some(false)
    );
    assert_eq!(oracle.site_may_escape_to_host(theme_iid), Some(false));
    assert_eq!(oracle.site_may_escape_to_host(direct_iid), Some(false));
    assert_eq!(oracle.site_may_escape_to_host(screen_mgr_iid), Some(false));

    let q_sel = oracle.query(got_select, read_select_iid);
    assert!(!q_sel.has_unknown);
    assert_eq!(
        q_sel.sites.iter().collect::<Vec<_>>(),
        vec![select_param_iid]
    );

    let q_thm = oracle.query(got_theme, read_theme_iid);
    assert!(!q_thm.has_unknown);
    assert_eq!(q_thm.sites.iter().collect::<Vec<_>>(), vec![theme_iid]);

    let q_dir = oracle.query(got_direct, read_direct_iid);
    assert!(!q_dir.has_unknown);
    assert_eq!(q_dir.sites.iter().collect::<Vec<_>>(), vec![direct_iid]);

    let q_sm = oracle.query(gi_read_val, gi_read_iid);
    assert!(!q_sm.has_unknown);
    assert_eq!(q_sm.sites.iter().collect::<Vec<_>>(), vec![screen_mgr_iid]);

    // `"selectParams" | undefined` does NOT fold to `"selectParams"`, so it reads
    // `ArkUiStorageAll(App)` (`!has_unknown`, including `theme_iid` as well as `select_param_iid`).
    let q_null = oracle.query(got_nullable, read_nullable_iid);
    assert!(!q_null.has_unknown);
    assert!(q_null.sites.contains(select_param_iid));
    assert!(q_null.sites.contains(theme_iid));
}
