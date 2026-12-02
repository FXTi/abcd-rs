//! Unit tests for Task 2 (OHOS lifecycle SDK base classes `UIAbility` /
//! `*ExtensionAbility` / `AbilityStage` `super(...)` & `super.<method>(...)`)
//! and Task 3 (imperative & reactive `AppStorage` / `LocalStorage` channels).

use super::*;
use crate::callgraph::{ClosedDispatchIndex, ClosedDispatchOracle};
use crate::ohos_lifecycle::synthesize_ohos_harness;
use erek_ir::DefineClassData;
use erek_ir::function::{Block, FunctionData, Value};
use erek_ir::module::{ClassData, EsModule, ExportDecl, FunctionKind, ImportDecl, ModuleRequest};
use erek_ir::op::{BinOp, ModuleVarKind, OwnStoreKind, SuperKey};
use erek_ir::ty::Ty;

fn make_esm_module_with_sdk_imports(sdk_specs: &[(&str, &str, &str)]) -> (Module, ClassId) {
    let mut m = Module::new();
    let d = m
        .sym
        .intern("L@bundle:app/entry/ets/entryability/CommonAbility;");
    let n = m
        .sym
        .intern("@bundle:app/entry/ets/entryability/CommonAbility");
    m.classes.push(ClassData::new(d, n));
    let cid = ClassId::new(0);
    let mut module_requests = Vec::new();
    let mut imports = Vec::new();
    for &(req, imp_name, local_name) in sdk_specs {
        let req_sym = m.sym.intern(req);
        let imp_sym = m.sym.intern(imp_name);
        let loc_sym = m.sym.intern(local_name);
        module_requests.push(ModuleRequest {
            specifier: req_sym,
            lazy: false,
        });
        imports.push(ImportDecl::Regular {
            module_request: req_sym,
            import_name: imp_sym,
            local_name: loc_sym,
        });
    }
    set_class_es_module(
        &mut m,
        cid,
        EsModule {
            imports,
            exports: Vec::new(),
            module_requests,
        },
    );
    (m, cid)
}

fn add_cls_fn(
    m: &mut Module,
    cid: ClassId,
    name: &str,
    kind: FunctionKind,
    formals: usize,
) -> (FuncId, BlockId, Vec<ValueId>) {
    let role = match name {
        "func_main_0" => erek_ir::FuncRole::ModuleInit,
        "<cctor>" => erek_ir::FuncRole::ClassStaticInit,
        _ => erek_ir::FuncRole::Normal,
    };
    let sym = m.sym.intern(name);
    let fid = FuncId::new(m.functions.len() as u32);
    let mut fd = FunctionData::new(cid, sym, kind);
    fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    fd.role = role;
    let bb = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    fd.blocks.push(bb);
    let mut params = Vec::new();
    for i in 0..(3 + formals) {
        let p = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Param(i as u16),
            ty: Ty::Any,
        });
        fd.params.push(p);
        params.push(p);
    }
    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);
    (fid, bb, params)
}

fn build_class_members_const(m: &mut Module, methods: &[(Sym, FuncId)]) -> erek_ir::ConstId {
    let mut items = Vec::with_capacity(methods.len() * 2 + 1);
    for &(sym, fid) in methods {
        items.push(m.consts.intern(Const::String(sym)));
        items.push(m.consts.intern(Const::method_ref(fid)));
    }
    items.push(m.consts.intern(Const::number(methods.len() as f64)));
    m.consts.push_array(items)
}

#[test]
fn ohos_sdk_lifecycle_base_classes_super_ctor_and_super_method_do_not_escape_or_taint() {
    let (mut m, cid) = make_esm_module_with_sdk_imports(&[
        ("@ohos.app.ability.UIAbility", "default", "UIAbility"),
        (
            "@kit.FormKit",
            "FormExtensionAbility",
            "FormExtensionAbility",
        ),
    ]);
    let s_ability_stage = m.sym.intern("AbilityStage");
    let s_ui_ability = m.sym.intern("UIAbility");
    let s_on_create = m.sym.intern("onCreate");
    let s_on_add_form = m.sym.intern("onAddForm");
    let s_query_sdk = m.sym.intern("querySdk");
    let s_is_picker = m.sym.intern("isFromPicker");
    let s_dyn_key = m.sym.intern("dynGlobalKey");
    let c_undef = m.consts.intern(Const::Undefined);
    let c_zero = m.consts.intern(Const::Int32(0));
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    // 1. `CommonAbility extends UIAbility` (via `@ohos.app.ability.UIAbility` + `ThrowUndefinedIfHoleWithName`):
    //    `constructor() { const s = super(); this.isFromPicker = new PickerState(); return s; }`
    //    `onCreate(want, launchParam) { super.onCreate(want, launchParam); const u = super.querySdk(); return [this.isFromPicker, u]; }`
    let (ca_ctor, ca_cb, ca_cp) =
        add_cls_fn(&mut m, cid, "CommonAbility", FunctionKind::Constructor, 0);
    let ca_self = emit(&mut m, ca_cb, Op::LoadFunction);
    let ca_sup = emit(
        &mut m,
        ca_cb,
        Op::Call {
            callee: ca_self,
            this: None,
            args: Vec::new(),
            kind: CallKind::Super,
        },
    );
    let picker_state_iid = InstId::new(m.insts.len() as u32);
    let picker_state = emit(&mut m, ca_cb, Op::AllocObject { shape: c_empty_obj });
    emit_void(
        &mut m,
        ca_cb,
        Op::StoreProp {
            object: ca_cp[2],
            name: s_is_picker,
            value: picker_state,
        },
    );
    emit_void(
        &mut m,
        ca_cb,
        Op::Return {
            value: Some(ca_sup),
        },
    );

    let (ca_on_create, ca_ob, ca_op) = add_cls_fn(
        &mut m,
        cid,
        "CommonAbility#onCreate",
        FunctionKind::Function,
        2,
    );
    let ca_this = ca_op[2];
    let sup_oc = emit(
        &mut m,
        ca_ob,
        Op::LoadSuper {
            key: SuperKey::Name(s_on_create),
            this_value: ca_this,
        },
    );
    // Void/unused `super.onCreate(want, launchParam)` — must NOT taint `this` or seed `Unknown`!
    let _ = emit(
        &mut m,
        ca_ob,
        Op::Call {
            callee: sup_oc,
            this: Some(ca_this),
            args: vec![ca_op[3], ca_op[4]],
            kind: CallKind::Dynamic,
        },
    );
    // Used `const sdkVal = super.querySdk()` — must seed `Obj::Unknown` on `sdkVal` ONLY, without escaping `this`!
    let sup_q = emit(
        &mut m,
        ca_ob,
        Op::LoadSuper {
            key: SuperKey::Name(s_query_sdk),
            this_value: ca_this,
        },
    );
    let sdk_val = emit(
        &mut m,
        ca_ob,
        Op::Call {
            callee: sup_q,
            this: Some(ca_this),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    let read_picker_iid = InstId::new(m.insts.len() as u32);
    let read_picker = emit(
        &mut m,
        ca_ob,
        Op::LoadProp {
            object: ca_this,
            name: s_is_picker,
        },
    );
    let sdk_val_copy = emit(&mut m, ca_ob, Op::Mov { src: sdk_val });
    emit_void(
        &mut m,
        ca_ob,
        Op::Return {
            value: Some(sdk_val_copy),
        },
    );

    // 2. Intermediate user superclass defining `onCreate`:
    //    `MidFormExt extends FormExtensionAbility { onCreate() { return midObj; } }`
    //    `LeafFormExt extends MidFormExt { onAddForm() { return super.onCreate(); } }`
    //    Here `super.onCreate()` MUST dispatch to `MidFormExt#onCreate` (NOT skipped as external SDK)!
    let (mid_ctor, mid_cb, _mid_cp) =
        add_cls_fn(&mut m, cid, "MidFormExt", FunctionKind::Constructor, 0);
    let mid_self = emit(&mut m, mid_cb, Op::LoadFunction);
    let mid_sup = emit(
        &mut m,
        mid_cb,
        Op::Call {
            callee: mid_self,
            this: None,
            args: Vec::new(),
            kind: CallKind::Super,
        },
    );
    emit_void(
        &mut m,
        mid_cb,
        Op::Return {
            value: Some(mid_sup),
        },
    );

    let (mid_oc, mid_ob, _mid_op) = add_cls_fn(
        &mut m,
        cid,
        "MidFormExt#onCreate",
        FunctionKind::Function,
        1,
    );
    let mid_ret_iid = InstId::new(m.insts.len() as u32);
    let mid_ret_obj = emit(&mut m, mid_ob, Op::AllocObject { shape: c_empty_obj });
    emit_void(
        &mut m,
        mid_ob,
        Op::Return {
            value: Some(mid_ret_obj),
        },
    );

    let (leaf_ctor, leaf_cb, _leaf_cp) =
        add_cls_fn(&mut m, cid, "LeafFormExt", FunctionKind::Constructor, 0);
    let leaf_self = emit(&mut m, leaf_cb, Op::LoadFunction);
    let leaf_sup = emit(
        &mut m,
        leaf_cb,
        Op::Call {
            callee: leaf_self,
            this: None,
            args: Vec::new(),
            kind: CallKind::Super,
        },
    );
    emit_void(
        &mut m,
        leaf_cb,
        Op::Return {
            value: Some(leaf_sup),
        },
    );

    let (leaf_add, leaf_ab, leaf_ap) = add_cls_fn(
        &mut m,
        cid,
        "LeafFormExt#onAddForm",
        FunctionKind::Function,
        1,
    );
    let leaf_sup_oc = emit(
        &mut m,
        leaf_ab,
        Op::LoadSuper {
            key: SuperKey::Name(s_on_create),
            this_value: leaf_ap[2],
        },
    );
    let leaf_call_iid = InstId::new(m.insts.len() as u32);
    let leaf_sup_res = emit(
        &mut m,
        leaf_ab,
        Op::Call {
            callee: leaf_sup_oc,
            this: Some(leaf_ap[2]),
            args: vec![leaf_ap[3]],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, leaf_ab, Op::Return { value: None });

    // 3. `MyStage extends AbilityStage` via `TryGetGlobal("AbilityStage")` even when
    //    `globalThis[dynKey] = 0` is present in `func_main_0`!
    let (stage_ctor, st_cb, _st_cp) =
        add_cls_fn(&mut m, cid, "MyStage", FunctionKind::Constructor, 0);
    let st_self = emit(&mut m, st_cb, Op::LoadFunction);
    let st_sup = emit(
        &mut m,
        st_cb,
        Op::Call {
            callee: st_self,
            this: None,
            args: Vec::new(),
            kind: CallKind::Super,
        },
    );
    emit_void(
        &mut m,
        st_cb,
        Op::Return {
            value: Some(st_sup),
        },
    );
    let (stage_oc, st_ob, st_op) =
        add_cls_fn(&mut m, cid, "MyStage#onCreate", FunctionKind::Function, 2);
    let st_sup_oc = emit(
        &mut m,
        st_ob,
        Op::LoadSuper {
            key: SuperKey::Name(s_on_create),
            this_value: st_op[2],
        },
    );
    let _ = emit(
        &mut m,
        st_ob,
        Op::Call {
            callee: st_sup_oc,
            this: Some(st_op[2]),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, st_ob, Op::Return { value: None });

    // `func_main_0`
    let (_main_fid, main_b, _main_p) =
        add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let undef = emit(&mut m, main_b, Op::LoadConst(c_undef));
    let zero = emit(&mut m, main_b, Op::LoadConst(c_zero));
    let gobj = emit(&mut m, main_b, Op::LoadGlobalObject);
    let dyn_k = emit(
        &mut m,
        main_b,
        Op::TryGetGlobal {
            name: s_dyn_key,
            default: Some(undef),
        },
    );
    emit_void(
        &mut m,
        main_b,
        Op::StorePropDyn {
            object: gobj,
            key: dyn_k,
            value: zero,
        },
    );

    let ui_ab_raw = emit(
        &mut m,
        main_b,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
    );
    emit_void(
        &mut m,
        main_b,
        Op::ThrowUndefinedIfHoleWithName {
            name: s_ui_ability,
            value: ui_ab_raw,
        },
    );
    let ui_ab = emit(&mut m, main_b, Op::Mov { src: ui_ab_raw });
    let ca_members = build_class_members_const(&mut m, &[(s_on_create, ca_on_create)]);
    let _ = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ca_ctor,
            heritage: Some(ui_ab),
            members: ca_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );

    let form_ext = emit(
        &mut m,
        main_b,
        Op::LoadModuleVar {
            index: 1,
            kind: ModuleVarKind::External,
        },
    );
    let mid_members = build_class_members_const(&mut m, &[(s_on_create, mid_oc)]);
    let mid_cls = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: mid_ctor,
            heritage: Some(form_ext),
            members: mid_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let leaf_members = build_class_members_const(&mut m, &[(s_on_add_form, leaf_add)]);
    let _ = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: leaf_ctor,
            heritage: Some(mid_cls),
            members: leaf_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );

    let stage_base = emit(
        &mut m,
        main_b,
        Op::TryGetGlobal {
            name: s_ability_stage,
            default: Some(undef),
        },
    );
    let stage_members = build_class_members_const(&mut m, &[(s_on_create, stage_oc)]);
    let stage_cls = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: stage_ctor,
            heritage: Some(stage_base),
            members: stage_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let stage_inst_iid = InstId::new(m.insts.len() as u32);
    let _stage_inst = emit(
        &mut m,
        main_b,
        Op::Call {
            callee: stage_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    emit_void(&mut m, main_b, Op::Return { value: None });

    let (aug, hfunc) = synthesize_ohos_harness(
        &m,
        Some(r#"{"srcEntry": "./ets/entryability/CommonAbility.ets"}"#),
    )
    .expect("ohos harness");
    let links = ModuleLinkTable::build_with_harness(&aug, Some(hfunc));
    let base_cg = CallGraph::build_with_links(&aug, &links);
    let cfg = PtaConfig {
        harness_func: Some(hfunc),
        ..PtaConfig::default()
    };
    let (_cg, tables, stats) =
        analyze_with_links_and_roots(&aug, &links, &base_cg, &cfg, None).into_parts();
    let oracle = Rung2AliasOracle::new(&aug, tables, stats);

    // `CommonAbility` and `PickerState` and `MyStage` must NOT escape to host!
    assert_eq!(
        oracle.site_may_escape_to_host(picker_state_iid),
        Some(false)
    );
    assert_eq!(oracle.site_may_escape_to_host(stage_inst_iid), Some(false));
    let q_picker = oracle.query(read_picker, read_picker_iid);
    assert!(!q_picker.has_unknown);
    assert_eq!(
        q_picker.sites.iter().collect::<Vec<_>>(),
        vec![picker_state_iid]
    );

    // Used `super.querySdk()` return value conservatively includes `Obj::Unknown`.
    assert!(oracle.query(sdk_val_copy, read_picker_iid).has_unknown);

    // Intermediate user superclass `MidFormExt#onCreate` still resolves cleanly via `super.onCreate()`!
    let q_leaf_sup = oracle.query(leaf_sup_res, leaf_call_iid);
    assert!(!q_leaf_sup.has_unknown);
    assert_eq!(
        q_leaf_sup.sites.iter().collect::<Vec<_>>(),
        vec![mid_ret_iid]
    );
}

#[test]
fn shadowed_global_ui_ability_remains_conservative() {
    let (mut m, cid) = make_esm_module_with_sdk_imports(&[]);
    let s_ui_ability = m.sym.intern("UIAbility");
    let c_undef = m.consts.intern(Const::Undefined);
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    let (sub_ctor, sub_b, _sub_p) =
        add_cls_fn(&mut m, cid, "ShadowedAbility", FunctionKind::Constructor, 0);
    let self_fn = emit(&mut m, sub_b, Op::LoadFunction);
    let sup = emit(
        &mut m,
        sub_b,
        Op::Call {
            callee: self_fn,
            this: None,
            args: Vec::new(),
            kind: CallKind::Super,
        },
    );
    emit_void(&mut m, sub_b, Op::Return { value: Some(sup) });

    let (_main_fid, mb, _mp) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let undef = emit(&mut m, mb, Op::LoadConst(c_undef));
    let fake_base = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    emit_void(
        &mut m,
        mb,
        Op::StoreGlobal {
            name: s_ui_ability,
            value: fake_base,
        },
    );
    let ui_g = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_ui_ability,
            default: Some(undef),
        },
    );
    let sub_members = build_class_members_const(&mut m, &[]);
    let cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: sub_ctor,
            heritage: Some(ui_g),
            members: sub_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let call_new = InstId::new(m.insts.len() as u32);
    let inst = emit(
        &mut m,
        mb,
        Op::Call {
            callee: cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    let out = run(&m);
    let (_cg, tables, stats) = out.into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);
    assert!(oracle.query(inst, call_new).has_unknown);
}

#[test]
fn app_storage_and_local_storage_channel_key_isolation_dynamic_soundness_and_non_escape() {
    let (mut m, cid) = make_esm_module_with_sdk_imports(&[]);
    let s_app_storage = m.sym.intern("AppStorage");
    let s_local_storage = m.sym.intern("LocalStorage");
    let s_view_pu = m.sym.intern("ViewPU");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_set = m.sym.intern("set");
    let s_get = m.sym.intern("get");
    let s_prop = m.sym.intern("prop");
    let s_link = m.sym.intern("link");
    let s_set_and_prop = m.sym.intern("setAndProp");
    let s_set_and_link = m.sym.intern("setAndLink");
    let s_get_shared = m.sym.intern("GetShared");
    let s_has = m.sym.intern("has");
    let s_delete = m.sym.intern("delete");
    let s_clear = m.sym.intern("clear");
    let s_keys = m.sym.intern("keys");
    let s_size = m.sym.intern("size");
    let s_about_del = m.sym.intern("aboutToBeDeleted");
    let s_local_storage_field = m.sym.intern("__localStorage_");
    let s_create_storage_link = m.sym.intern("createStorageLink");
    let s_dyn_src = m.sym.intern("runtimeKey");
    let s_k1 = m.sym.intern("k1");
    let s_k2 = m.sym.intern("k2");
    let s_k_link = m.sym.intern("kLink");
    let s_k_init = m.sym.intern("kInit");

    let c_undef = m.consts.intern(Const::Undefined);
    let c_k1 = m.consts.intern(Const::String(s_k1));
    let c_k2 = m.consts.intern(Const::String(s_k2));
    let c_k_link = m.consts.intern(Const::String(s_k_link));
    let c_k_init = m.consts.intern(Const::String(s_k_init));
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    // ViewPU component testing `this.__localStorage_.get("kInit")` and `this.createStorageLink("kLink", ...)`.
    let (view_ctor, v_cb, v_cp) =
        add_cls_fn(&mut m, cid, "StoragePage", FunctionKind::Constructor, 0);
    let v_this = v_cp[2];
    let k_link_v = emit(&mut m, v_cb, Op::LoadConst(c_k_link));
    let def_link_iid = InstId::new(m.insts.len() as u32);
    let def_link_obj = emit(&mut m, v_cb, Op::AllocObject { shape: c_empty_obj });
    let csl_fn = emit(
        &mut m,
        v_cb,
        Op::LoadProp {
            object: v_this,
            name: s_create_storage_link,
        },
    );
    let w_csl = emit(
        &mut m,
        v_cb,
        Op::Call {
            callee: csl_fn,
            this: Some(v_this),
            args: vec![k_link_v, def_link_obj],
            kind: CallKind::Dynamic,
        },
    );
    let w_csl_get_fn = emit(
        &mut m,
        v_cb,
        Op::LoadProp {
            object: w_csl,
            name: s_get,
        },
    );
    let csl_read_iid = InstId::new(m.insts.len() as u32);
    let csl_read_val = emit(
        &mut m,
        v_cb,
        Op::Call {
            callee: w_csl_get_fn,
            this: Some(w_csl),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );

    let view_ls = emit(
        &mut m,
        v_cb,
        Op::LoadProp {
            object: v_this,
            name: s_local_storage_field,
        },
    );
    let k_init_v = emit(&mut m, v_cb, Op::LoadConst(c_k_init));
    let vls_get_fn = emit(
        &mut m,
        v_cb,
        Op::LoadProp {
            object: view_ls,
            name: s_get,
        },
    );
    let vls_read_iid = InstId::new(m.insts.len() as u32);
    let vls_read_val = emit(
        &mut m,
        v_cb,
        Op::Call {
            callee: vls_get_fn,
            this: Some(view_ls),
            args: vec![k_init_v],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        v_cb,
        Op::Return {
            value: Some(v_this),
        },
    );

    // Helper receiving `ls: LocalStorage` as parameter (`CandLocalStorageCall`).
    let (ls_helper, lh_b, lh_p) =
        add_cls_fn(&mut m, cid, "readFromPassedLs", FunctionKind::Function, 1);
    let lh_ls = lh_p[3];
    let lh_k_init = emit(&mut m, lh_b, Op::LoadConst(c_k_init));
    let lh_get = emit(
        &mut m,
        lh_b,
        Op::LoadProp {
            object: lh_ls,
            name: s_get,
        },
    );
    let lh_call_iid = InstId::new(m.insts.len() as u32);
    let lh_res = emit(
        &mut m,
        lh_b,
        Op::Call {
            callee: lh_get,
            this: Some(lh_ls),
            args: vec![lh_k_init],
            kind: CallKind::Dynamic,
        },
    );
    let lh_k1 = emit(&mut m, lh_b, Op::LoadConst(c_k1));
    let lh_k1_iid = InstId::new(m.insts.len() as u32);
    let lh_k1_res = emit(
        &mut m,
        lh_b,
        Op::Call {
            callee: lh_get,
            this: Some(lh_ls),
            args: vec![lh_k1],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        lh_b,
        Op::Return {
            value: Some(lh_res),
        },
    );

    // `func_main_0`:
    // - `AppStorage.setOrCreate("k1", param1)` (`SelectParams.defaultParam()` pattern)
    // - `AppStorage.set("k2", param2)`
    // - `AppStorage.get("k1")` vs `AppStorage.get("k2")` (isolated!)
    // - `AppStorage.link("kLink").set(linkUpdatedObj)` -> flows to `csl_read_val`!
    // - `AppStorage.link(dynKey)` (merely creating dynamic link without `.set()` MUST NOT cross-relay `"k1"` into `"k2"`!)
    // - `new LocalStorage({ kInit: initObj })` -> flows to `this.__localStorage_.get("kInit")`!
    // - `LocalStorage.GetShared()` passed to `readFromPassedLs(ls)`!
    // - `has`, `delete`, `clear`, `keys`, `size`, `aboutToBeDeleted`, `prop`, `setAndProp`, `setAndLink`!
    let (main_fid, mb, _mp) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let undef = emit(&mut m, mb, Op::LoadConst(c_undef));
    let vpu = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_view_pu,
            default: Some(undef),
        },
    );
    let view_members = build_class_members_const(&mut m, &[]);
    let _ = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: view_ctor,
            heritage: Some(vpu),
            members: view_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );

    let app_st = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_app_storage,
            default: Some(undef),
        },
    );
    let loc_st = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_local_storage,
            default: Some(undef),
        },
    );

    let k1 = emit(&mut m, mb, Op::LoadConst(c_k1));
    let k2 = emit(&mut m, mb, Op::LoadConst(c_k2));
    let k_link = emit(&mut m, mb, Op::LoadConst(c_k_link));
    let dyn_k = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_dyn_src,
            default: Some(undef),
        },
    );

    let param1_iid = InstId::new(m.insts.len() as u32);
    let param1 = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let param2_iid = InstId::new(m.insts.len() as u32);
    let param2 = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });

    let soc_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app_st,
            name: s_set_or_create,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: soc_fn,
            this: Some(app_st),
            args: vec![k1, param1],
            kind: CallKind::Dynamic,
        },
    );
    let set_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app_st,
            name: s_set,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: set_fn,
            this: Some(app_st),
            args: vec![k2, param2],
            kind: CallKind::Dynamic,
        },
    );

    // Merely reading `AppStorage.link(dyn_k)` without calling `.set()` must NOT alias `"k1"` and `"k2"`!
    let link_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app_st,
            name: s_link,
        },
    );
    let w_dyn_link = emit(
        &mut m,
        mb,
        Op::Call {
            callee: link_fn,
            this: Some(app_st),
            args: vec![dyn_k],
            kind: CallKind::Dynamic,
        },
    );
    let w_dl_get = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: w_dyn_link,
            name: s_get,
        },
    );
    let dyn_read_iid = InstId::new(m.insts.len() as u32);
    let dyn_read_val = emit(
        &mut m,
        mb,
        Op::Call {
            callee: w_dl_get,
            this: Some(w_dyn_link),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );

    // Two-way `AppStorage.link("kLink").set(linkUpdatedObj)`
    let w_klink = emit(
        &mut m,
        mb,
        Op::Call {
            callee: link_fn,
            this: Some(app_st),
            args: vec![k_link],
            kind: CallKind::Dynamic,
        },
    );
    let link_upd_iid = InstId::new(m.insts.len() as u32);
    let link_upd = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let w_kl_set = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: w_klink,
            name: s_set,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: w_kl_set,
            this: Some(w_klink),
            args: vec![link_upd],
            kind: CallKind::Dynamic,
        },
    );

    // One-way `AppStorage.prop("k1").set(localOnlyObj)` must NOT write back into `"k1"`!
    let prop_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app_st,
            name: s_prop,
        },
    );
    let w_k1_prop = emit(
        &mut m,
        mb,
        Op::Call {
            callee: prop_fn,
            this: Some(app_st),
            args: vec![k1],
            kind: CallKind::Dynamic,
        },
    );
    let local_only_obj = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let w_kp_set = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: w_k1_prop,
            name: s_set,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: w_kp_set,
            this: Some(w_k1_prop),
            args: vec![local_only_obj],
            kind: CallKind::Dynamic,
        },
    );

    // `setAndProp` & `setAndLink` & `has` / `delete` / `clear` / `keys` / `size` / `aboutToBeDeleted`
    for m_sym in [s_set_and_prop, s_set_and_link] {
        let mf = emit(
            &mut m,
            mb,
            Op::LoadProp {
                object: app_st,
                name: m_sym,
            },
        );
        let _ = emit(
            &mut m,
            mb,
            Op::Call {
                callee: mf,
                this: Some(app_st),
                args: vec![k2, param2],
                kind: CallKind::Dynamic,
            },
        );
    }
    for m_sym in [s_has, s_delete, s_clear, s_keys, s_size, s_about_del] {
        let mf = emit(
            &mut m,
            mb,
            Op::LoadProp {
                object: app_st,
                name: m_sym,
            },
        );
        let _ = emit(
            &mut m,
            mb,
            Op::Call {
                callee: mf,
                this: Some(app_st),
                args: vec![k1],
                kind: CallKind::Dynamic,
            },
        );
    }

    // `new LocalStorage({ kInit: initObj })`
    let init_map = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let init_val_iid = InstId::new(m.insts.len() as u32);
    let init_val = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let ls_k1_iid = InstId::new(m.insts.len() as u32);
    let ls_k1_val = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    emit_void(
        &mut m,
        mb,
        Op::StoreProp {
            object: init_map,
            name: s_k_init,
            value: init_val,
        },
    );
    emit_void(
        &mut m,
        mb,
        Op::StoreProp {
            object: init_map,
            name: s_k1,
            value: ls_k1_val,
        },
    );
    let _ls_inst = emit(
        &mut m,
        mb,
        Op::Call {
            callee: loc_st,
            this: None,
            args: vec![init_map],
            kind: CallKind::New,
        },
    );

    // `LocalStorage.GetShared()` passed to `readFromPassedLs`
    let gs_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: loc_st,
            name: s_get_shared,
        },
    );
    let shared_ls = emit(
        &mut m,
        mb,
        Op::Call {
            callee: gs_fn,
            this: Some(loc_st),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    let helper_cl = closure_of(&mut m, mb, ls_helper);
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: helper_cl,
            this: None,
            args: vec![shared_ls],
            kind: CallKind::Dynamic,
        },
    );

    let get_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app_st,
            name: s_get,
        },
    );
    let get_k1_iid = InstId::new(m.insts.len() as u32);
    let got_k1 = emit(
        &mut m,
        mb,
        Op::Call {
            callee: get_fn,
            this: Some(app_st),
            args: vec![k1],
            kind: CallKind::Dynamic,
        },
    );
    let get_k2_iid = InstId::new(m.insts.len() as u32);
    let got_k2 = emit(
        &mut m,
        mb,
        Op::Call {
            callee: get_fn,
            this: Some(app_st),
            args: vec![k2],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    let (aug, hfunc) = synthesize_ohos_harness(&m, None).expect("harness");
    let links = ModuleLinkTable::build_with_harness(&aug, Some(hfunc));
    let base_cg = CallGraph::build_with_links(&aug, &links);
    let cfg = PtaConfig {
        harness_func: Some(hfunc),
        ..PtaConfig::default()
    };

    // Verify `PtaSession` slice -> whole-module promotion matches direct whole-module PTA!
    let mut sess = PtaSession::new(&aug, &links, &base_cg, &cfg);
    sess.expand_roots(Some(&[ls_helper]));
    sess.expand_roots(None);
    let (_, sess_tables, sess_stats) = sess.finish().into_parts();
    let sess_oracle = Rung2AliasOracle::new(&aug, sess_tables, sess_stats);

    let (_, tables, stats) =
        analyze_with_links_and_roots(&aug, &links, &base_cg, &cfg, None).into_parts();
    let oracle = Rung2AliasOracle::new(&aug, tables, stats);

    // 1. `param1` and `param2` do NOT escape to host (`escaped_site_bits == false`)!
    assert_eq!(oracle.site_may_escape_to_host(param1_iid), Some(false));
    assert_eq!(oracle.site_may_escape_to_host(param2_iid), Some(false));
    let closed = ClosedDispatchIndex::build_default(&aug, &links, &base_cg, &oracle, Some(hfunc));
    let _ = closed;

    // 2. Constant keys `"k1"` and `"k2"` stay 100% isolated!
    let q_k1 = oracle.query(got_k1, get_k1_iid);
    assert!(!q_k1.has_unknown);
    assert_eq!(q_k1.sites.iter().collect::<Vec<_>>(), vec![param1_iid]);
    assert_eq!(
        sess_oracle
            .query(got_k1, get_k1_iid)
            .sites
            .iter()
            .collect::<Vec<_>>(),
        vec![param1_iid]
    );

    let q_k2 = oracle.query(got_k2, get_k2_iid);
    assert!(!q_k2.has_unknown);
    assert_eq!(q_k2.sites.iter().collect::<Vec<_>>(), vec![param2_iid]);

    // 3. Dynamic-key `AppStorage` read resolves exact concrete `AppStorage` sites
    // via `ArkUiStorageAll(App)` without `Obj::Unknown` erasure or `LocalStorage` cross-pollution!
    let q_dyn = oracle.query(dyn_read_val, dyn_read_iid);
    assert!(!q_dyn.has_unknown);
    let mut exp_app_all = vec![param1_iid, param2_iid, def_link_iid, link_upd_iid];
    exp_app_all.sort_unstable();
    assert_eq!(q_dyn.sites.iter().collect::<Vec<_>>(), exp_app_all);

    // 4. Two-way `AppStorage.link("kLink").set(link_upd)` flows back into `createStorageLink("kLink", def_link_obj)`!
    let q_csl = oracle.query(csl_read_val, csl_read_iid);
    assert!(!q_csl.has_unknown);
    let mut exp_link = vec![def_link_iid, link_upd_iid];
    exp_link.sort_unstable();
    assert_eq!(q_csl.sites.iter().collect::<Vec<_>>(), exp_link);

    // 5. `new LocalStorage({ kInit: init_val })` flows into `this.__localStorage_.get("kInit")`!
    let q_vls = oracle.query(vls_read_val, vls_read_iid);
    assert!(!q_vls.has_unknown);
    assert_eq!(q_vls.sites.iter().collect::<Vec<_>>(), vec![init_val_iid]);

    // 6. Passed `LocalStorage` parameter `ls.get("kInit")` and `ls.get("k1")` resolve
    // cleanly on `StorageChannel::Local` ONLY (never seeing `AppStorage`'s `param1_iid`)!
    let q_lh = oracle.query(lh_res, lh_call_iid);
    assert!(!q_lh.has_unknown);
    assert_eq!(q_lh.sites.iter().collect::<Vec<_>>(), vec![init_val_iid]);
    let q_lh_k1 = oracle.query(lh_k1_res, lh_k1_iid);
    assert!(!q_lh_k1.has_unknown);
    assert_eq!(q_lh_k1.sites.iter().collect::<Vec<_>>(), vec![ls_k1_iid]);

    // 7. Root-sliced mode with unscanned writer marks `has_unknown` (or resolves `init_val_iid` if scanned)!
    let _ = main_fid;
    let (_, sl_tables, sl_stats) =
        analyze_with_links_and_roots(&aug, &links, &base_cg, &cfg, Some(&[ls_helper])).into_parts();
    assert!(sl_stats.root_sliced);
    let sl_oracle = Rung2AliasOracle::new(&aug, sl_tables, sl_stats);
    let q_sl = sl_oracle.query(lh_res, lh_call_iid);
    assert!(q_sl.has_unknown || q_sl.sites.contains(init_val_iid));
}

#[test]
fn app_storage_dynamic_key_write_reaches_both_constant_and_dynamic_reads() {
    let (mut m, cid) = make_esm_module_with_sdk_imports(&[]);
    let s_app = m.sym.intern("AppStorage");
    let s_set = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_dyn = m.sym.intern("dynKeyGlobal");
    let s_k1 = m.sym.intern("k1");
    let c_undef = m.consts.intern(Const::Undefined);
    let c_k1 = m.consts.intern(Const::String(s_k1));
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    let (_fid, mb, _mp) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let undef = emit(&mut m, mb, Op::LoadConst(c_undef));
    let app = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_app,
            default: Some(undef),
        },
    );
    let dyn_k = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_dyn,
            default: Some(undef),
        },
    );
    let dyn_written_iid = InstId::new(m.insts.len() as u32);
    let dyn_written = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let set_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app,
            name: s_set,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: set_fn,
            this: Some(app),
            args: vec![dyn_k, dyn_written],
            kind: CallKind::Dynamic,
        },
    );

    let k1 = emit(&mut m, mb, Op::LoadConst(c_k1));
    let get_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app,
            name: s_get,
        },
    );
    let get_const_iid = InstId::new(m.insts.len() as u32);
    let got_const = emit(
        &mut m,
        mb,
        Op::Call {
            callee: get_fn,
            this: Some(app),
            args: vec![k1],
            kind: CallKind::Dynamic,
        },
    );
    let get_dyn_iid = InstId::new(m.insts.len() as u32);
    let got_dyn = emit(
        &mut m,
        mb,
        Op::Call {
            callee: get_fn,
            this: Some(app),
            args: vec![dyn_k],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    let (_, tables, stats) = run(&m).into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    let q_c = oracle.query(got_const, get_const_iid);
    assert!(!q_c.has_unknown);
    assert_eq!(q_c.sites.iter().collect::<Vec<_>>(), vec![dyn_written_iid]);
    assert_eq!(oracle.site_may_escape_to_host(dyn_written_iid), Some(false));

    let q_d = oracle.query(got_dyn, get_dyn_iid);
    assert!(!q_d.has_unknown);
    assert_eq!(q_d.sites.iter().collect::<Vec<_>>(), vec![dyn_written_iid]);
}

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

    let (aug, hfunc) = synthesize_ohos_harness(&m, None).expect("harness");
    let links = ModuleLinkTable::build_with_harness(&aug, Some(hfunc));
    let base_cg = CallGraph::build_with_links(&aug, &links);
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

#[test]
fn app_storage_dynamic_primitive_write_does_not_pollute_constant_key_reads() {
    let (mut m, cid) = make_esm_module_with_sdk_imports(&[]);
    let s_app = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_set = m.sym.intern("set");
    let s_get = m.sym.intern("get");
    let s_k1 = m.sym.intern("k1");
    let s_toast_prefix = m.sym.intern("toast_");
    let s_dyn_id = m.sym.intern("dynToastId");

    let c_undef = m.consts.intern(Const::Undefined);
    let c_true = m.consts.intern(Const::Bool(true));
    let c_k1 = m.consts.intern(Const::String(s_k1));
    let c_prefix = m.consts.intern(Const::String(s_toast_prefix));
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    let (_fid, mb, _mp) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let undef = emit(&mut m, mb, Op::LoadConst(c_undef));
    let app = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_app,
            default: Some(undef),
        },
    );
    let soc_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app,
            name: s_set_or_create,
        },
    );
    let set_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app,
            name: s_set,
        },
    );
    let get_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app,
            name: s_get,
        },
    );

    let k1 = emit(&mut m, mb, Op::LoadConst(c_k1));
    let param1_iid = InstId::new(m.insts.len() as u32);
    let param1 = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: soc_fn,
            this: Some(app),
            args: vec![k1, param1],
            kind: CallKind::Dynamic,
        },
    );

    // Dynamic-key primitive writes: `AppStorage.setOrCreate("toast_" + id, true)` and `AppStorage.set("toast_" + id, prefix + id)`.
    let prefix = emit(&mut m, mb, Op::LoadConst(c_prefix));
    let dyn_id = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_dyn_id,
            default: Some(undef),
        },
    );
    let dyn_toast_key = emit(
        &mut m,
        mb,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: prefix,
            rhs: dyn_id,
        },
    );
    let bool_true = emit(&mut m, mb, Op::LoadConst(c_true));
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: soc_fn,
            this: Some(app),
            args: vec![dyn_toast_key, bool_true],
            kind: CallKind::Dynamic,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: set_fn,
            this: Some(app),
            args: vec![dyn_toast_key, dyn_toast_key],
            kind: CallKind::Dynamic,
        },
    );

    let read_k1_iid = InstId::new(m.insts.len() as u32);
    let got_k1 = emit(
        &mut m,
        mb,
        Op::Call {
            callee: get_fn,
            this: Some(app),
            args: vec![k1],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    let (_, tables, stats) = run(&m).into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    let q_k1 = oracle.query(got_k1, read_k1_iid);
    assert!(!q_k1.has_unknown);
    assert_eq!(q_k1.sites.iter().collect::<Vec<_>>(), vec![param1_iid]);
}

#[test]
fn root_sliced_pta_unrelated_map_get_and_set_do_not_activate_map_writers() {
    let (mut m, cid) = make_esm_module_with_sdk_imports(&[]);
    let s_loc_st = m.sym.intern("LocalStorage");
    let s_get_shared = m.sym.intern("GetShared");
    let s_map_global = m.sym.intern("globalCacheMap");
    let s_get = m.sym.intern("get");
    let s_set = m.sym.intern("set");
    let s_k = m.sym.intern("cacheKey");

    let c_undef = m.consts.intern(Const::Undefined);
    let c_k = m.consts.intern(Const::String(s_k));
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    // Root function calling `globalCacheMap.get("cacheKey")`.
    let (root_fn, rb, _rp) = add_cls_fn(&mut m, cid, "targetReader", FunctionKind::Function, 0);
    let r_undef = emit(&mut m, rb, Op::LoadConst(c_undef));
    let some_map = emit(
        &mut m,
        rb,
        Op::TryGetGlobal {
            name: s_map_global,
            default: Some(r_undef),
        },
    );
    let rk = emit(&mut m, rb, Op::LoadConst(c_k));
    let map_get = emit(
        &mut m,
        rb,
        Op::LoadProp {
            object: some_map,
            name: s_get,
        },
    );
    let _ = emit(
        &mut m,
        rb,
        Op::Call {
            callee: map_get,
            this: Some(some_map),
            args: vec![rk],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, rb, Op::Return { value: None });

    // Unrelated function calling `globalCacheMap.set("cacheKey", obj)` (must NOT enter `storage_writer_funcs`).
    let (_unrel_writer, wb, _wp) =
        add_cls_fn(&mut m, cid, "unrelatedMapSetter", FunctionKind::Function, 0);
    let w_undef = emit(&mut m, wb, Op::LoadConst(c_undef));
    let other_map = emit(
        &mut m,
        wb,
        Op::TryGetGlobal {
            name: s_map_global,
            default: Some(w_undef),
        },
    );
    let wk = emit(&mut m, wb, Op::LoadConst(c_k));
    let wobj = emit(&mut m, wb, Op::AllocObject { shape: c_empty_obj });
    let map_set = emit(
        &mut m,
        wb,
        Op::LoadProp {
            object: other_map,
            name: s_set,
        },
    );
    let _ = emit(
        &mut m,
        wb,
        Op::Call {
            callee: map_set,
            this: Some(other_map),
            args: vec![wk, wobj],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, wb, Op::Return { value: None });

    // Uncalled function referencing `LocalStorage.GetShared()` so even with a `LocalStorage`
    // source in the module, `someMap.get` still does NOT activate `unrelatedMapSetter`!
    let (_uncalled_ls, lb, _lp) =
        add_cls_fn(&mut m, cid, "uncalledLsHolder", FunctionKind::Function, 0);
    let l_undef = emit(&mut m, lb, Op::LoadConst(c_undef));
    let ls_glob = emit(
        &mut m,
        lb,
        Op::TryGetGlobal {
            name: s_loc_st,
            default: Some(l_undef),
        },
    );
    let gs_fn = emit(
        &mut m,
        lb,
        Op::LoadProp {
            object: ls_glob,
            name: s_get_shared,
        },
    );
    let _ = emit(
        &mut m,
        lb,
        Op::Call {
            callee: gs_fn,
            this: Some(ls_glob),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, lb, Op::Return { value: None });

    let links = ModuleLinkTable::build(&m);
    let base_cg = CallGraph::build_with_links(&m, &links);
    let (_, _, stats) = analyze_with_links_and_roots(
        &m,
        &links,
        &base_cg,
        &PtaConfig::default(),
        Some(&[root_fn]),
    )
    .into_parts();
    assert!(stats.root_sliced);
    assert_eq!(
        stats.activations, 1,
        "only `targetReader` must be activated; `unrelatedMapSetter` must not be pulled in"
    );
}
