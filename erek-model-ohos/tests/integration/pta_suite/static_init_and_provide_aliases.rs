//! `#static_initializer` cyclic ESM constant-string carriers and `@Provide` aliases.

use super::mega_channel_canaries::*;
use super::*;
use erek_ir::op::{DefineClassData, LexEnvKind, MemberAttrs, ModuleVarKind};
use erek_ir::{ClassData, EsModule, FunctionKind};

#[test]
fn define_method_static_initializer_in_cyclic_esm_resolves_const_strings_and_provide_aliases() {
    use erek_ir::module::{ExportDecl, ImportDecl, ModuleRequest};
    use erek_ir::op::{MemberAttrs, ModuleVarKind};

    let mut m = Module::new();
    let c_undef = m.consts.intern(Const::Undefined);
    let c_empty = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let c_empty_arr = m.consts.intern(Const::ArrayLiteral(Vec::new()));

    let s_constants = m.sym.intern("Constants");
    let s_mgr = m.sym.intern("Mgr");
    let s_req_mgr = m.sym.intern("./Mgr");
    let s_req_constants = m.sym.intern("./Constants");
    let s_empty_name = m.sym.intern("");
    let s_get_instance = m.sym.intern("getInstance");
    let s_mgr_field = m.sym.intern("MGR");
    let s_storage_key_field = m.sym.intern("STORAGE_KEY");
    let s_provide_key_field = m.sym.intern("PROVIDE_KEY");
    let s_exact_key_val = m.sym.intern("my_exact_storage_key");
    let s_other_key_val = m.sym.intern("other_storage_key");
    let s_provide_alias_val = m.sym.intern("my_exact_provide_alias");
    let s_other_provide_val = m.sym.intern("other_provide_alias");
    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_view_pu = m.sym.intern("ViewPU");
    let s_obs_obj_pu = m.sym.intern("ObservedPropertyObjectPU");
    let s_add_provided_var = m.sym.intern("addProvidedVar");
    let s_init_consume = m.sym.intern("initializeConsume");
    let s_prop_p = m.sym.intern("provProp");
    let s_prop_c = m.sym.intern("consProp");

    let c_exact_key = m.consts.intern(Const::String(s_exact_key_val));
    let c_other_key = m.consts.intern(Const::String(s_other_key_val));
    let c_provide_alias = m.consts.intern(Const::String(s_provide_alias_val));
    let c_other_provide = m.consts.intern(Const::String(s_other_provide_val));
    let c_prop_p = m.consts.intern(Const::String(s_prop_p));
    let c_prop_c = m.consts.intern(Const::String(s_prop_c));

    // Record 0: `Constants` <-> Record 1: `Mgr` (cyclic ESM import graph!)
    let cid_const = ClassId::new(0);
    let d0 = m
        .sym
        .intern("L@bundle:com.demo.app/entry/ets/common/Constants;");
    let n0 = m
        .sym
        .intern("@bundle:com.demo.app/entry/ets/common/Constants");
    m.classes.push(ClassData::new(d0, n0));
    set_class_es_module(
        &mut m,
        cid_const,
        EsModule {
            imports: vec![ImportDecl::Regular {
                local_name: s_mgr,
                import_name: s_mgr,
                module_request: s_req_mgr,
            }],
            exports: vec![ExportDecl::Local {
                export_name: s_constants,
                local_name: s_constants,
            }],
            module_requests: vec![ModuleRequest {
                specifier: s_req_mgr,
                lazy: false,
            }],
        },
    );

    let cid_mgr = ClassId::new(1);
    let d1 = m.sym.intern("L@bundle:com.demo.app/entry/ets/common/Mgr;");
    let n1 = m.sym.intern("@bundle:com.demo.app/entry/ets/common/Mgr");
    m.classes.push(ClassData::new(d1, n1));
    set_class_es_module(
        &mut m,
        cid_mgr,
        EsModule {
            imports: vec![ImportDecl::Regular {
                local_name: s_constants,
                import_name: s_constants,
                module_request: s_req_constants,
            }],
            exports: vec![ExportDecl::Local {
                export_name: s_mgr,
                local_name: s_mgr,
            }],
            module_requests: vec![ModuleRequest {
                specifier: s_req_constants,
                lazy: false,
            }],
        },
    );

    // Record 0: `class Constants` + `#static_initializer` attached via `DefineMethod("")`
    let (const_ctor, b_cc, _) =
        add_cls_fn(&mut m, cid_const, "Constants", FunctionKind::Constructor, 0);
    emit_void(&mut m, b_cc, Op::Return { value: None });

    let (static_init_fn, b_si, si_params) = add_cls_fn(
        &mut m,
        cid_const,
        "#static_initializer",
        FunctionKind::Function,
        0,
    );
    let si_this = si_params[2];
    // Call `Mgr.getInstance()` BEFORE storing static string constants onto `this`!
    let imp_mgr = emit(
        &mut m,
        b_si,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
    );
    let get_inst_m = emit(
        &mut m,
        b_si,
        Op::LoadProp {
            object: imp_mgr,
            name: s_get_instance,
        },
    );
    let mgr_inst = emit(
        &mut m,
        b_si,
        Op::Call {
            callee: get_inst_m,
            this: Some(imp_mgr),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        b_si,
        Op::StoreOwnPropName {
            object: si_this,
            name: s_mgr_field,
            value: mgr_inst,
            kind: erek_ir::op::OwnStoreKind::OwnProp,
        },
    );
    let v_exact_key = emit(&mut m, b_si, Op::LoadConst(c_exact_key));
    emit_void(
        &mut m,
        b_si,
        Op::StoreOwnPropName {
            object: si_this,
            name: s_storage_key_field,
            value: v_exact_key,
            kind: erek_ir::op::OwnStoreKind::OwnProp,
        },
    );
    let v_provide_alias = emit(&mut m, b_si, Op::LoadConst(c_provide_alias));
    emit_void(
        &mut m,
        b_si,
        Op::StoreOwnPropName {
            object: si_this,
            name: s_provide_key_field,
            value: v_provide_alias,
            kind: erek_ir::op::OwnStoreKind::OwnProp,
        },
    );
    emit_void(&mut m, b_si, Op::Return { value: None });

    let (_, b_m0, _) = add_cls_fn(&mut m, cid_const, "func_main_0", FunctionKind::Function, 0);
    let r_cls = emit(
        &mut m,
        b_m0,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: const_ctor,
            heritage: None,
            members: c_empty_arr,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let r_fn = emit(
        &mut m,
        b_m0,
        Op::DefineFunc {
            env: erek_ir::EnvBase::Current,
            body: static_init_fn,
            captures: Vec::new(),
            length: 0,
        },
    );
    let r_clos = emit(&mut m, b_m0, Op::AllocClosure { func: r_fn });
    let r_meth = emit(
        &mut m,
        b_m0,
        Op::DefineMethod {
            object: r_cls,
            name: s_empty_name,
            func: r_clos,
            length: 0,
        },
    );
    let _ = emit(
        &mut m,
        b_m0,
        Op::Call {
            callee: r_meth,
            this: Some(r_cls),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        b_m0,
        Op::StoreModuleVar {
            index: 0,
            value: r_cls,
        },
    );
    emit_void(&mut m, b_m0, Op::Return { value: None });

    // Record 1: `class Mgr { static getInstance() { return {}; } }` + `MyPage extends ViewPU`
    let (mgr_ctor, b_mc, _) = add_cls_fn(&mut m, cid_mgr, "Mgr", FunctionKind::Constructor, 0);
    emit_void(&mut m, b_mc, Op::Return { value: None });
    let (mgr_gi_fn, b_mgi, _) =
        add_cls_fn(&mut m, cid_mgr, "getInstance", FunctionKind::Function, 0);
    let gi_obj = emit(&mut m, b_mgi, Op::AllocObject { shape: c_empty });
    emit_void(
        &mut m,
        b_mgi,
        Op::Return {
            value: Some(gi_obj),
        },
    );

    let (page_ctor, b_pc, pc_params) =
        add_cls_fn(&mut m, cid_mgr, "MyPage", FunctionKind::Constructor, 0);
    let pc_this = pc_params[2];
    let pc_undef = emit(&mut m, b_pc, Op::LoadConst(c_undef));
    let obs_ctor = emit(
        &mut m,
        b_pc,
        Op::TryGetGlobal {
            name: s_obs_obj_pu,
            default: Some(pc_undef),
        },
    );
    let provided_obj_iid = InstId::new(m.insts.len() as u32);
    let provided_obj = emit(&mut m, b_pc, Op::AllocObject { shape: c_empty });
    let prop_p_v = emit(&mut m, b_pc, Op::LoadConst(c_prop_p));
    let prov_wrap = emit(
        &mut m,
        b_pc,
        Op::Call {
            callee: obs_ctor,
            this: None,
            args: vec![provided_obj, pc_this, prop_p_v],
            kind: CallKind::New,
        },
    );
    let imp_const_pc = emit(
        &mut m,
        b_pc,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
    );
    let prov_key_pc = emit(
        &mut m,
        b_pc,
        Op::LoadProp {
            object: imp_const_pc,
            name: s_provide_key_field,
        },
    );
    let add_prov_m = emit(
        &mut m,
        b_pc,
        Op::LoadProp {
            object: pc_this,
            name: s_add_provided_var,
        },
    );
    let _ = emit(
        &mut m,
        b_pc,
        Op::Call {
            callee: add_prov_m,
            this: Some(pc_this),
            args: vec![prov_key_pc, prov_wrap],
            kind: CallKind::Dynamic,
        },
    );
    let init_cons_m = emit(
        &mut m,
        b_pc,
        Op::LoadProp {
            object: pc_this,
            name: s_init_consume,
        },
    );
    let prop_c_v = emit(&mut m, b_pc, Op::LoadConst(c_prop_c));
    let cons_wrap = emit(
        &mut m,
        b_pc,
        Op::Call {
            callee: init_cons_m,
            this: Some(pc_this),
            args: vec![prov_key_pc, prop_c_v],
            kind: CallKind::Dynamic,
        },
    );
    let cons_get_m = emit(
        &mut m,
        b_pc,
        Op::LoadProp {
            object: cons_wrap,
            name: s_get,
        },
    );
    let cons_val_iid = InstId::new(m.insts.len() as u32);
    let cons_val = emit(
        &mut m,
        b_pc,
        Op::Call {
            callee: cons_get_m,
            this: Some(cons_wrap),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    let other_prov_v = emit(&mut m, b_pc, Op::LoadConst(c_other_provide));
    let unrel_wrap = emit(
        &mut m,
        b_pc,
        Op::Call {
            callee: init_cons_m,
            this: Some(pc_this),
            args: vec![other_prov_v, prop_c_v],
            kind: CallKind::Dynamic,
        },
    );
    let unrel_get_m = emit(
        &mut m,
        b_pc,
        Op::LoadProp {
            object: unrel_wrap,
            name: s_get,
        },
    );
    let unrel_val_iid = InstId::new(m.insts.len() as u32);
    let unrel_val = emit(
        &mut m,
        b_pc,
        Op::Call {
            callee: unrel_get_m,
            this: Some(unrel_wrap),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, b_pc, Op::Return { value: None });

    let (_, b_m1, _) = add_cls_fn(&mut m, cid_mgr, "func_main_0", FunctionKind::Function, 0);
    let c_s_gi = m.consts.intern(Const::String(s_get_instance));
    let c_m_gi = m.consts.intern(Const::method_ref(mgr_gi_fn));
    let mgr_members = m.consts.intern(Const::ArrayLiteral(vec![c_s_gi, c_m_gi]));
    let mgr_cls = emit(
        &mut m,
        b_m1,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: mgr_ctor,
            heritage: None,
            members: mgr_members,
            member_attrs: vec![MemberAttrs {
                is_static: true,
                kind: FunctionKind::Function,
            }],
            count: 0,
        })),
    );
    emit_void(
        &mut m,
        b_m1,
        Op::StoreModuleVar {
            index: 0,
            value: mgr_cls,
        },
    );

    let m1_undef = emit(&mut m, b_m1, Op::LoadConst(c_undef));
    let vpu_base = emit(
        &mut m,
        b_m1,
        Op::TryGetGlobal {
            name: s_view_pu,
            default: Some(m1_undef),
        },
    );
    let page_cls = emit(
        &mut m,
        b_m1,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: page_ctor,
            heritage: Some(vpu_base),
            members: c_empty_arr,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let _ = emit(
        &mut m,
        b_m1,
        Op::Call {
            callee: page_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );

    let imp_const_m1 = emit(
        &mut m,
        b_m1,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
    );
    let storage_k = emit(
        &mut m,
        b_m1,
        Op::LoadProp {
            object: imp_const_m1,
            name: s_storage_key_field,
        },
    );
    let exact_obj_iid = InstId::new(m.insts.len() as u32);
    let exact_obj = emit(&mut m, b_m1, Op::AllocObject { shape: c_empty });
    let app_st = emit(
        &mut m,
        b_m1,
        Op::TryGetGlobal {
            name: s_app_storage,
            default: Some(m1_undef),
        },
    );
    let set_m = emit(
        &mut m,
        b_m1,
        Op::LoadProp {
            object: app_st,
            name: s_set_or_create,
        },
    );
    let _ = emit(
        &mut m,
        b_m1,
        Op::Call {
            callee: set_m,
            this: Some(app_st),
            args: vec![storage_k, exact_obj],
            kind: CallKind::Dynamic,
        },
    );
    let get_m = emit(
        &mut m,
        b_m1,
        Op::LoadProp {
            object: app_st,
            name: s_get,
        },
    );
    let read_exact_iid = InstId::new(m.insts.len() as u32);
    let read_exact = emit(
        &mut m,
        b_m1,
        Op::Call {
            callee: get_m,
            this: Some(app_st),
            args: vec![storage_k],
            kind: CallKind::Dynamic,
        },
    );
    let other_k = emit(&mut m, b_m1, Op::LoadConst(c_other_key));
    let read_other_iid = InstId::new(m.insts.len() as u32);
    let read_other = emit(
        &mut m,
        b_m1,
        Op::Call {
            callee: get_m,
            this: Some(app_st),
            args: vec![other_k],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, b_m1, Op::Return { value: None });

    let links = ohos_links(&m);
    let arkui = build_ohos_reactive_index(&m, &links);
    assert!(!arkui.has_dynamic_provide_alias());
    assert_eq!(
        arkui.dyn_channel_write_site_count(ChannelDomain::DOMAIN_0),
        0
    );

    let (_, tables, stats) = run(&m).into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    let q_exact = oracle.query(read_exact, read_exact_iid);
    assert!(!q_exact.has_unknown);
    assert_eq!(
        q_exact.sites.iter().collect::<Vec<_>>(),
        vec![exact_obj_iid]
    );

    let q_other = oracle.query(read_other, read_other_iid);
    assert!(!q_other.sites.contains(exact_obj_iid));

    let q_cons = oracle.query(cons_val, cons_val_iid);
    assert!(!q_cons.has_unknown);
    assert_eq!(
        q_cons.sites.iter().collect::<Vec<_>>(),
        vec![provided_obj_iid]
    );

    let q_unrel = oracle.query(unrel_val, unrel_val_iid);
    assert!(!q_unrel.sites.contains(provided_obj_iid));
}
