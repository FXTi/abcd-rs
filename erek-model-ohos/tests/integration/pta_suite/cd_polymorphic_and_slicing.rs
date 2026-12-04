//! Polymorphic `UIAbility` template methods, root-sliced harness filtering, and `ViewPU` `super(...)`.

use super::*;
use erek_analysis::callgraph::{ClosedDispatchIndex, NoAliasOracle};
use erek_ir::op::{DefineClassData, EnvBase, LexEnvKind, MemberAttrs, ModuleVarKind};
use erek_ir::{
    ClassData, EsModule, ExportDecl, FunctionData, FunctionKind, ImportDecl, ModuleRequest,
};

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

fn emit_derived_ctor(m: &mut Module, cid: ClassId, name: &str) -> FuncId {
    let (ctor, bb, _p) = add_cls_fn(m, cid, name, FunctionKind::Constructor, 0);
    let self_fn = emit(m, bb, Op::LoadFunction);
    let sup_res = emit(
        m,
        bb,
        Op::Call {
            callee: self_fn,
            this: None,
            args: Vec::new(),
            kind: CallKind::Super,
        },
    );
    emit_void(
        m,
        bb,
        Op::Return {
            value: Some(sup_res),
        },
    );
    ctor
}

#[test]
fn closed_dispatch_closes_abstract_template_method_on_ui_ability_while_keeping_sdk_and_unknown_bases_open()
 {
    use erek_analysis::callgraph::{ClosedDispatchIndex, NoAliasOracle};
    use erek_ir::module::{ImportDecl, ModuleRequest};
    use erek_ir::op::ModuleVarKind;

    let mut m = Module::new();
    let d = m
        .sym
        .intern("L@bundle:app/entry/ets/entryability/MainAbility;");
    let n = m
        .sym
        .intern("@bundle:app/entry/ets/entryability/MainAbility");
    m.classes.push(ClassData::new(d, n));
    let cid = ClassId::new(0);

    let s_req_uiab = m.sym.intern("@ohos.app.ability.UIAbility");
    let s_req_unk = m.sym.intern("@pkg/thirdparty/UnknownBase");
    let s_uiab = m.sym.intern("UIAbility");
    let s_unk = m.sym.intern("UnknownBase");
    let s_init_data = m.sym.intern("initData");
    let s_get_mgr = m.sym.intern("getTimelineDataSourceManagerInstance");
    let s_on_create = m.sym.intern("onCreate");
    let c_empty = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    set_class_es_module(
        &mut m,
        cid,
        EsModule {
            module_requests: vec![
                ModuleRequest {
                    specifier: s_req_uiab,
                    lazy: false,
                },
                ModuleRequest {
                    specifier: s_req_unk,
                    lazy: false,
                },
            ],
            imports: vec![
                ImportDecl::Regular {
                    module_request: s_req_uiab,
                    import_name: s_uiab,
                    local_name: s_uiab,
                },
                ImportDecl::Regular {
                    module_request: s_req_unk,
                    import_name: s_unk,
                    local_name: s_unk,
                },
            ],
            exports: Vec::new(),
        },
    );

    // 1. `abstract class CommonAbility extends UIAbility` calling `this.getTimelineDataSourceManagerInstance()`
    //    and `this.onCreate()` (an OHOS SDK lifecycle method name).
    let common_ctor = emit_derived_ctor(&mut m, cid, "CommonAbility");
    let (init_data_fn, id_b, id_p) = add_cls_fn(&mut m, cid, "initData", FunctionKind::Function, 0);
    let mgr_cal = emit(
        &mut m,
        id_b,
        Op::LoadProp {
            object: id_p[2],
            name: s_get_mgr,
        },
    );
    let get_mgr_call = InstId::new(m.insts.len() as u32);
    let mgr_res = emit(
        &mut m,
        id_b,
        Op::Call {
            callee: mgr_cal,
            this: Some(id_p[2]),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    let oc_cal = emit(
        &mut m,
        id_b,
        Op::LoadProp {
            object: id_p[2],
            name: s_on_create,
        },
    );
    let sdk_oc_call = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        id_b,
        Op::Call {
            callee: oc_cal,
            this: Some(id_p[2]),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        id_b,
        Op::Return {
            value: Some(mgr_res),
        },
    );

    // `class MainAbility extends CommonAbility` implementing `getTimelineDataSourceManagerInstance`
    // and `onCreate`.
    let main_ab_ctor = emit_derived_ctor(&mut m, cid, "MainAbility");
    let (main_get_mgr, mg_b, _) = add_cls_fn(
        &mut m,
        cid,
        "getTimelineDataSourceManagerInstance",
        FunctionKind::Function,
        0,
    );
    let mgr_obj = emit(&mut m, mg_b, Op::AllocObject { shape: c_empty });
    emit_void(
        &mut m,
        mg_b,
        Op::Return {
            value: Some(mgr_obj),
        },
    );

    let (main_on_create, moc_b, _) = add_cls_fn(&mut m, cid, "onCreate", FunctionKind::Function, 0);
    emit_void(&mut m, moc_b, Op::Return { value: None });

    // 2. `class ThirdPartyMid extends UnknownBase` calling `this.getTimelineDataSourceManagerInstance()`
    //    must remain OPEN because `UnknownBase` is an arbitrary unknown external package!
    let unk_mid_ctor = emit_derived_ctor(&mut m, cid, "ThirdPartyMid");
    let (unk_init_fn, ui_b, ui_p) = add_cls_fn(&mut m, cid, "unkInit", FunctionKind::Function, 0);
    let unk_cal = emit(
        &mut m,
        ui_b,
        Op::LoadProp {
            object: ui_p[2],
            name: s_get_mgr,
        },
    );
    let unk_mgr_call = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        ui_b,
        Op::Call {
            callee: unk_cal,
            this: Some(ui_p[2]),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, ui_b, Op::Return { value: None });

    let unk_sub_ctor = emit_derived_ctor(&mut m, cid, "ThirdPartyLeaf");
    let (unk_sub_mgr, us_b, _) =
        add_cls_fn(&mut m, cid, "unkLeafGetMgr", FunctionKind::Function, 0);
    emit_void(&mut m, us_b, Op::Return { value: None });

    let (_, mb, _) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let uiab_v = emit(
        &mut m,
        mb,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
    );
    let common_members = build_class_members_const(&mut m, &[(s_init_data, init_data_fn)]);
    let common_cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: common_ctor,
            heritage: Some(uiab_v),
            members: common_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    let main_members = build_class_members_const(
        &mut m,
        &[(s_get_mgr, main_get_mgr), (s_on_create, main_on_create)],
    );
    let main_cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: main_ab_ctor,
            heritage: Some(common_cls),
            members: main_members,
            member_attrs: Vec::new(),
            count: 2,
        })),
    );
    let main_inst = emit(
        &mut m,
        mb,
        Op::Call {
            callee: main_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    let id_cal = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: main_inst,
            name: s_init_data,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: id_cal,
            this: Some(main_inst),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );

    let unk_v = emit(
        &mut m,
        mb,
        Op::LoadModuleVar {
            index: 1,
            kind: ModuleVarKind::External,
        },
    );
    let unk_mid_members = build_class_members_const(&mut m, &[(s_init_data, unk_init_fn)]);
    let unk_mid_cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: unk_mid_ctor,
            heritage: Some(unk_v),
            members: unk_mid_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    let unk_sub_members = build_class_members_const(&mut m, &[(s_get_mgr, unk_sub_mgr)]);
    let unk_sub_cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: unk_sub_ctor,
            heritage: Some(unk_mid_cls),
            members: unk_sub_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: unk_sub_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    let (aug, hfunc) = synth_cloned(&m, None).expect("harness");
    let links = ohos_links_with_harness(&aug, Some(hfunc));
    let base_cg = ohos_cg_with_links(&aug, &links);
    let closed = ohos_closed_dispatch_default(&aug, &links, &base_cg, &NoAliasOracle, Some(hfunc));
    let refined = CallGraph::refine_with_closed_dispatch(&aug, &links, &base_cg, &closed);

    // 1. `CommonAbility#initData` calling `this.getTimelineDataSourceManagerInstance()` is CLOSED to `[main_get_mgr]`!
    assert!(closed.is_call_closed(get_mgr_call));
    assert_eq!(
        closed.resolved_callees(get_mgr_call),
        Some([main_get_mgr].as_slice())
    );
    assert!(refined.edge_at(get_mgr_call).unwrap().resolution_complete);
    assert_eq!(refined.callees_of_call_at(get_mgr_call), &[main_get_mgr]);

    // 2. Calling `this.onCreate()` (a known `UIAbility` SDK lifecycle method) when `CommonAbility`
    //    doesn't define `onCreate` stays conservatively OPEN!
    assert!(!closed.is_call_closed(sdk_oc_call));

    // 3. Unknown third-party `extends UnknownBase` stays conservatively OPEN!
    assert!(!closed.is_call_closed(unk_mgr_call));
}

#[test]
fn root_sliced_pta_filters_ohos_harness_unrelated_inits_and_views() {
    use erek_ir::module::ClassData;

    let mut m = Module::new();

    // Record 0: `EntryAbility extends UIAbility` + `RootedPage extends ViewPU`.
    let d0 = m
        .sym
        .intern("L@bundle:app/entry/ets/entryability/EntryAbility;");
    let n0 = m
        .sym
        .intern("@bundle:app/entry/ets/entryability/EntryAbility");
    m.classes.push(ClassData::new(d0, n0));
    let cid_ability = ClassId::new(0);

    let helper_sym = intern(&mut m, "helper");
    let state_sym = intern(&mut m, "stateObj");
    let on_create_sym = intern(&mut m, "onCreate");
    let initial_render_sym = intern(&mut m, "initialRender");
    let rerender_sym = intern(&mut m, "rerender");
    let ui_ability_sym = intern(&mut m, "UIAbility");
    let view_pu_sym = intern(&mut m, "ViewPU");

    let (ab_ctor, ab_ctor_b, ab_ctor_p) = add_record_fn(&mut m, cid_ability, "EntryAbility", 0);
    let ab_helper_alloc = alloc_object(&mut m, ab_ctor_b);
    emit_void(
        &mut m,
        ab_ctor_b,
        Op::StoreProp {
            object: ab_ctor_p[2],
            name: helper_sym,
            value: ab_helper_alloc,
        },
    );
    emit_void(&mut m, ab_ctor_b, Op::Return { value: None });

    let (ab_on_create, ab_oc_b, ab_oc_p) = add_record_fn(&mut m, cid_ability, "onCreate", 2);
    let ab_loaded_helper = emit(
        &mut m,
        ab_oc_b,
        Op::LoadProp {
            object: ab_oc_p[2],
            name: helper_sym,
        },
    );
    emit_void(&mut m, ab_oc_b, Op::Return { value: None });

    let (rv_ctor, rv_ctor_b, rv_ctor_p) = add_record_fn(&mut m, cid_ability, "RootedPage", 0);
    let rv_state_alloc = alloc_object(&mut m, rv_ctor_b);
    emit_void(
        &mut m,
        rv_ctor_b,
        Op::StoreProp {
            object: rv_ctor_p[2],
            name: state_sym,
            value: rv_state_alloc,
        },
    );
    emit_void(&mut m, rv_ctor_b, Op::Return { value: None });

    let (rv_render, rv_ren_b, rv_ren_p) = add_record_fn(&mut m, cid_ability, "initialRender", 0);
    let rv_loaded_state = emit(
        &mut m,
        rv_ren_b,
        Op::LoadProp {
            object: rv_ren_p[2],
            name: state_sym,
        },
    );
    emit_void(&mut m, rv_ren_b, Op::Return { value: None });

    let (rv_rerender, rv_rer_b, _) = add_record_fn(&mut m, cid_ability, "rerender", 0);
    emit_void(&mut m, rv_rer_b, Op::Return { value: None });

    let (_entry_init, ei_b, _) = add_record_fn(&mut m, cid_ability, "func_main_0", 0);
    let ui_base = emit(
        &mut m,
        ei_b,
        Op::TryGetGlobal {
            name: ui_ability_sym,
            default: None,
        },
    );
    let c_oc = m.consts.intern(Const::String(on_create_sym));
    let c_ab_oc = m.consts.intern(Const::method_ref(ab_on_create));
    let c_one = m.consts.intern(Const::number(1.0));
    let ab_members = m.consts.push_array(vec![c_oc, c_ab_oc, c_one]);
    let _ = emit(
        &mut m,
        ei_b,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor: ab_ctor,
            heritage: Some(ui_base),
            members: ab_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let vp_base = emit(
        &mut m,
        ei_b,
        Op::TryGetGlobal {
            name: view_pu_sym,
            default: None,
        },
    );
    let c_ir = m.consts.intern(Const::String(initial_render_sym));
    let c_rv_ren = m.consts.intern(Const::method_ref(rv_render));
    let c_rr = m.consts.intern(Const::String(rerender_sym));
    let c_rv_rer = m.consts.intern(Const::method_ref(rv_rerender));
    let c_two = m.consts.intern(Const::number(2.0));
    let rv_members = m
        .consts
        .push_array(vec![c_ir, c_rv_ren, c_rr, c_rv_rer, c_two]);
    let _ = emit(
        &mut m,
        ei_b,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor: rv_ctor,
            heritage: Some(vp_base),
            members: rv_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    emit_void(&mut m, ei_b, Op::Return { value: None });

    // 20 unrelated module records with `func_main_0` + `ViewPU` components (none in `roots`).
    for idx in 0..20 {
        let d = m
            .sym
            .intern(&format!("L@bundle:app/entry/ets/pages/Unrelated{idx};"));
        let n = m
            .sym
            .intern(&format!("@bundle:app/entry/ets/pages/Unrelated{idx}"));
        let cid = ClassId::new(m.classes.len() as u32);
        m.classes.push(ClassData::new(d, n));
        let (u_ctor, u_cb, _) = add_record_fn(&mut m, cid, "UnrelatedPage", 0);
        emit_void(&mut m, u_cb, Op::Return { value: None });
        let (u_ren, u_rb, _) = add_record_fn(&mut m, cid, "initialRender", 0);
        emit_void(&mut m, u_rb, Op::Return { value: None });
        let (u_rer, u_reb, _) = add_record_fn(&mut m, cid, "rerender", 0);
        emit_void(&mut m, u_reb, Op::Return { value: None });
        let (_, u_mb, _) = add_record_fn(&mut m, cid, "func_main_0", 0);
        let base_g = emit(
            &mut m,
            u_mb,
            Op::TryGetGlobal {
                name: view_pu_sym,
                default: None,
            },
        );
        let c_u_ren = m.consts.intern(Const::method_ref(u_ren));
        let c_u_rer = m.consts.intern(Const::method_ref(u_rer));
        let mem = m
            .consts
            .push_array(vec![c_ir, c_u_ren, c_rr, c_u_rer, c_two]);
        let _ = emit(
            &mut m,
            u_mb,
            Op::DefineClass(Box::new(erek_ir::DefineClassData {
                ctor: u_ctor,
                heritage: Some(base_g),
                members: mem,
                member_attrs: Vec::new(),
                count: 0,
            })),
        );
        emit_void(&mut m, u_mb, Op::Return { value: None });
    }

    let (aug, harness_fid) = synth_cloned(&m, None).expect("harness synthesized");
    let links = ohos_links_with_harness(&aug, Some(harness_fid));
    let base = ohos_cg_with_links(&aug, &links);
    let out = analyze_with_links_and_roots(
        &aug,
        &links,
        &base,
        &PtaConfig {
            harness_func: Some(harness_fid),
            ..PtaConfig::default()
        },
        Some(&[harness_fid, rv_render]),
    );

    // None of the 20 unrelated `func_main_0`s or 20 unrelated `ViewPU`s (80 functions)
    // are activated; only harness + EntryAbility(ctor, onCreate) + RootedPage(ctor, initialRender).
    assert!(
        out.stats().activations <= 8,
        "unexpected activations: {}",
        out.stats().activations
    );

    let (_, tables, stats) = out.into_parts();
    let oracle = Rung2AliasOracle::new(&aug, tables, stats);

    let ab_ans = oracle.query(ab_loaded_helper, InstId::new(0));
    assert!(!ab_ans.has_unknown, "{ab_ans:?}");
    assert_eq!(
        ab_ans.sites,
        oracle.query(ab_helper_alloc, InstId::new(0)).sites
    );

    let rv_ans = oracle.query(rv_loaded_state, InstId::new(0));
    assert!(!rv_ans.has_unknown, "{rv_ans:?}");
    assert_eq!(
        rv_ans.sites,
        oracle.query(rv_state_alloc, InstId::new(0)).sites
    );
}

#[test]
fn external_viewpu_super_call_and_ohos_harness_new_preserve_this_fields() {
    use erek_ir::module::ClassData;

    let mut m = Module::new();
    let d0 = m.sym.intern("L@bundle:app/entry/ets/pages/AlbumView;");
    let n0 = m.sym.intern("@bundle:app/entry/ets/pages/AlbumView");
    m.classes.push(ClassData::new(d0, n0));
    let cid = ClassId::new(0);

    let viewpu_sym = intern(&mut m, "ViewPU");
    let more_albums_sym = intern(&mut m, "__moreAlbums");
    let init_render_sym = intern(&mut m, "initialRender");
    let rerender_sym = intern(&mut m, "rerender");

    // `AlbumView` constructor:
    // `this_after_super = super(parent, params); this_after_super.__moreAlbums = obs_prop; return this_after_super;`
    let (ctor, ctor_b, ctor_p) = add_record_fn(&mut m, cid, "AlbumView", 2);
    m.func_mut(ctor).unwrap().kind = erek_ir::FunctionKind::Constructor;
    let fn_self = emit(&mut m, ctor_b, Op::LoadFunction);
    let this_after_super = emit(
        &mut m,
        ctor_b,
        Op::Call {
            callee: fn_self,
            this: None,
            args: vec![ctor_p[3], ctor_p[4]],
            kind: CallKind::Super,
        },
    );
    let obs_prop = alloc_object(&mut m, ctor_b);
    emit_void(
        &mut m,
        ctor_b,
        Op::StoreProp {
            object: this_after_super,
            name: more_albums_sym,
            value: obs_prop,
        },
    );
    emit_void(
        &mut m,
        ctor_b,
        Op::Return {
            value: Some(this_after_super),
        },
    );

    // `initialRender`: reads `this.__moreAlbums`.
    let (render, ren_b, ren_p) = add_record_fn(&mut m, cid, "initialRender", 0);
    let loaded_prop = emit(
        &mut m,
        ren_b,
        Op::LoadProp {
            object: ren_p[2],
            name: more_albums_sym,
        },
    );
    let ren_ret = emit_void(&mut m, ren_b, Op::Return { value: None });

    let (rerender, rer_b, _) = add_record_fn(&mut m, cid, "rerender", 0);
    emit_void(&mut m, rer_b, Op::Return { value: None });

    let (_, main_b, _) = add_record_fn(&mut m, cid, "func_main_0", 0);
    let vp_heritage = emit(
        &mut m,
        main_b,
        Op::TryGetGlobal {
            name: viewpu_sym,
            default: None,
        },
    );
    let c_ir = m.consts.intern(Const::String(init_render_sym));
    let c_ren = m.consts.intern(Const::method_ref(render));
    let c_rr = m.consts.intern(Const::String(rerender_sym));
    let c_rer = m.consts.intern(Const::method_ref(rerender));
    let c_two = m.consts.intern(Const::number(2.0));
    let members = m.consts.push_array(vec![c_ir, c_ren, c_rr, c_rer, c_two]);
    let _ = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor,
            heritage: Some(vp_heritage),
            members,
            member_attrs: Vec::new(),
            count: 2,
        })),
    );
    emit_void(&mut m, main_b, Op::Return { value: None });

    let (aug, harness_fid) = synth_cloned(&m, None).expect("harness");
    let links = ohos_links_with_harness(&aug, Some(harness_fid));
    let base = ohos_cg_with_links(&aug, &links);
    let out = analyze_with_links_and_roots(
        &aug,
        &links,
        &base,
        &PtaConfig {
            harness_func: Some(harness_fid),
            ..PtaConfig::default()
        },
        None,
    );
    let (_, tables, stats) = out.into_parts();
    let oracle = Rung2AliasOracle::new(&aug, tables, stats);

    // Both `this_after_super` in `AlbumView` constructor AND `this.__moreAlbums`
    // in `initialRender` resolve single-precisely without `has_unknown`!
    let super_info = oracle.site_info_at(this_after_super, ren_ret);
    assert!(super_info.is_single_precise(), "{super_info:?}");
    let prop_ans = oracle.query(loaded_prop, ren_ret);
    assert!(!prop_ans.has_unknown, "{prop_ans:?}");
    assert_eq!(prop_ans.sites, oracle.query(obs_prop, ren_ret).sites);
}
