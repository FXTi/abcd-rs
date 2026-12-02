//! Unit tests for Task 2 (OHOS lifecycle SDK base classes `UIAbility` /
//! `*ExtensionAbility` / `AbilityStage` `super(...)` & `super.<method>(...)`)
//! and Task 3 (imperative & reactive `AppStorage` / `LocalStorage` channels).

use super::*;
use erek_analysis::callgraph::{ClosedDispatchIndex, ClosedDispatchOracle};
use erek_ir::DefineClassData;
use erek_ir::function::{Block, FunctionData, Value};
use erek_ir::module::{ClassData, EsModule, ExportDecl, FunctionKind, ImportDecl, ModuleRequest};
use erek_ir::op::{BinOp, ModuleVarKind, OwnStoreKind, SuperKey};
use erek_ir::ty::Ty;

pub(crate) fn make_esm_module_with_sdk_imports(
    sdk_specs: &[(&str, &str, &str)],
) -> (Module, ClassId) {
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

pub(crate) fn add_cls_fn(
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

pub(crate) fn build_class_members_const(
    m: &mut Module,
    methods: &[(Sym, FuncId)],
) -> erek_ir::ConstId {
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

    let (aug, hfunc) = synth_cloned(
        &m,
        Some(r#"{"srcEntry": "./ets/entryability/CommonAbility.ets"}"#),
    )
    .expect("ohos harness");
    let links = ohos_links_with_harness(&aug, Some(hfunc));
    let base_cg = ohos_cg_with_links(&aug, &links);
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
