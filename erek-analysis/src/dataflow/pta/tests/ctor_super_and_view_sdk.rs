//! Unit tests for `0-CFA` constructor `return this` / `return super(...)` isolation
//! (`Ptr::CtorCustomRet` / `Ptr::SuperCustomRet`), multi-level `SuperSpread`
//! implicit `params[0]` binding, and ArkUI `ViewPU` / `ViewV2` SDK `super(...)`,
//! `this.declareWatch`, render closures, `@Param` sync, bookkeeping methods, and
//! `SubscriberManager.Get()` (`ordinal:50`).

use super::*;
use crate::callgraph::ClosedDispatchIndex;
use crate::ohos_lifecycle::synthesize_ohos_harness;
use erek_ir::DefineClassData;
use erek_ir::function::{Block, FunctionData, Value};
use erek_ir::module::{ClassData, EsModule, FunctionKind};
use erek_ir::ty::Ty;

fn make_esm_module() -> (Module, ClassId) {
    let mut m = Module::new();
    let d = m.sym.intern("L@bundle:app/entry/ets/pages/Index;");
    let n = m.sym.intern("@bundle:app/entry/ets/pages/Index");
    m.classes.push(ClassData::new(d, n));
    let cid = ClassId::new(0);
    set_class_es_module(
        &mut m,
        cid,
        EsModule {
            imports: Vec::new(),
            exports: Vec::new(),
            module_requests: Vec::new(),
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
fn collapsed_0cfa_ctor_and_derived_super_do_not_cross_contaminate_sites_while_preserving_custom_and_unclean_returns()
 {
    let (mut m, cid) = make_esm_module();
    let s_tag = m.sym.intern("tag");
    let s_view_pu = m.sym.intern("ViewPU");
    let s_dyn_base = m.sym.intern("DynamicProxyBase");
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let empty_members = build_class_members_const(&mut m, &[]);

    // Minimal ViewPU anchor so `synthesize_ohos_harness` activates whole-app `OhosHarness` mode.
    let (anchor_ctor, anchor_b, anchor_p) =
        add_cls_fn(&mut m, cid, "AnchorPage", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        anchor_b,
        Op::Return {
            value: Some(anchor_p[2]),
        },
    );

    // 1. `class Base { constructor(x) { this.tag = x; return this; } }`
    let (base_ctor, base_b, base_p) = add_cls_fn(&mut m, cid, "Base", FunctionKind::Constructor, 1);
    emit_void(
        &mut m,
        base_b,
        Op::StoreProp {
            object: base_p[2],
            name: s_tag,
            value: base_p[3],
        },
    );
    let base_this_mov = emit(&mut m, base_b, Op::Mov { src: base_p[2] });
    emit_void(
        &mut m,
        base_b,
        Op::Return {
            value: Some(base_this_mov),
        },
    );

    // 2. `class Derived extends Base { constructor(x) { const s = super(x); return s; } }`
    let (der_ctor, der_b, der_p) = add_cls_fn(&mut m, cid, "Derived", FunctionKind::Constructor, 1);
    let der_self_fn = emit(&mut m, der_b, Op::LoadFunction);
    let sup_res = emit(
        &mut m,
        der_b,
        Op::Call {
            callee: der_self_fn,
            this: None,
            args: vec![der_p[3]],
            kind: CallKind::Super,
        },
    );
    emit_void(
        &mut m,
        der_b,
        Op::Return {
            value: Some(sup_res),
        },
    );

    // 3. `class CustomBase { constructor() { return customSingleton; } }`
    //    `class CustomDerived extends CustomBase { constructor() { return super(); } }`
    let (cbase_ctor, cbase_b, _cbase_p) =
        add_cls_fn(&mut m, cid, "CustomBase", FunctionKind::Constructor, 0);
    let custom_obj_iid = InstId::new(m.insts.len() as u32);
    let custom_obj = emit(&mut m, cbase_b, Op::AllocObject { shape: c_empty_obj });
    emit_void(
        &mut m,
        cbase_b,
        Op::Return {
            value: Some(custom_obj),
        },
    );

    let (cder_ctor, cder_b, _cder_p) =
        add_cls_fn(&mut m, cid, "CustomDerived", FunctionKind::Constructor, 0);
    let cder_self_fn = emit(&mut m, cder_b, Op::LoadFunction);
    let csup_res = emit(
        &mut m,
        cder_b,
        Op::Call {
            callee: cder_self_fn,
            this: None,
            args: Vec::new(),
            kind: CallKind::Super,
        },
    );
    emit_void(
        &mut m,
        cder_b,
        Op::Return {
            value: Some(csup_res),
        },
    );

    // 4. Unclean external `super()`: `globalThis.DynamicProxyBase` is overwritten, so
    //    `ProxySub extends DynamicProxyBase` and `ProxyLeaf extends ProxySub` must
    //    conservatively propagate `Obj::Unknown` up `return super()`.
    let (psub_ctor, psub_b, _psub_p) =
        add_cls_fn(&mut m, cid, "ProxySub", FunctionKind::Constructor, 0);
    let psub_self_fn = emit(&mut m, psub_b, Op::LoadFunction);
    let psub_sup = emit(
        &mut m,
        psub_b,
        Op::Call {
            callee: psub_self_fn,
            this: None,
            args: Vec::new(),
            kind: CallKind::Super,
        },
    );
    emit_void(
        &mut m,
        psub_b,
        Op::Return {
            value: Some(psub_sup),
        },
    );

    let (pleaf_ctor, pleaf_b, _pleaf_p) =
        add_cls_fn(&mut m, cid, "ProxyLeaf", FunctionKind::Constructor, 0);
    let pleaf_self_fn = emit(&mut m, pleaf_b, Op::LoadFunction);
    let pleaf_sup = emit(
        &mut m,
        pleaf_b,
        Op::Call {
            callee: pleaf_self_fn,
            this: None,
            args: Vec::new(),
            kind: CallKind::Super,
        },
    );
    emit_void(
        &mut m,
        pleaf_b,
        Op::Return {
            value: Some(pleaf_sup),
        },
    );

    // `func_main_0`: instantiate 18 `new Derived(...)` sites (exceeding `k = 16` so both
    // `Derived` and `Base` collapse to `PackedCtx::COLLAPSED`), plus direct `Base.call(obj)`,
    // `new CustomDerived()`, and `new ProxyLeaf()`.
    let (_main_fid, main_b, _main_p) =
        add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let vpu_g = emit(
        &mut m,
        main_b,
        Op::TryGetGlobal {
            name: s_view_pu,
            default: None,
        },
    );
    let _ = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: anchor_ctor,
            members: empty_members,
            heritage: Some(vpu_g),
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let base_cls = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: base_ctor,
            members: empty_members,
            heritage: None,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let der_cls = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: der_ctor,
            members: empty_members,
            heritage: Some(base_cls),
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let mut derived_sites: Vec<(InstId, ValueId)> = Vec::new();
    for _ in 0..18 {
        let arg_obj = emit(&mut m, main_b, Op::AllocObject { shape: c_empty_obj });
        let new_iid = InstId::new(m.insts.len() as u32);
        let inst_v = emit(
            &mut m,
            main_b,
            Op::Call {
                callee: der_cls,
                this: None,
                args: vec![arg_obj],
                kind: CallKind::New,
            },
        );
        derived_sites.push((new_iid, inst_v));
    }

    // Calling `Base` without `new` (`CallKind::Direct`) must still forward `returns_of_func(Base)`.
    let explicit_recv_iid = InstId::new(m.insts.len() as u32);
    let explicit_recv = emit(&mut m, main_b, Op::AllocObject { shape: c_empty_obj });
    let direct_call_iid = InstId::new(m.insts.len() as u32);
    let direct_ret = emit(
        &mut m,
        main_b,
        Op::Call {
            callee: base_cls,
            this: Some(explicit_recv),
            args: vec![explicit_recv],
            kind: CallKind::Direct,
        },
    );

    // Custom-return constructor hierarchy (collapse via 18 sites).
    let cbase_cls = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: cbase_ctor,
            members: empty_members,
            heritage: None,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let cder_cls = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: cder_ctor,
            members: empty_members,
            heritage: Some(cbase_cls),
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let mut custom_last = None;
    for _ in 0..18 {
        let new_iid = InstId::new(m.insts.len() as u32);
        let cv = emit(
            &mut m,
            main_b,
            Op::Call {
                callee: cder_cls,
                this: None,
                args: Vec::new(),
                kind: CallKind::New,
            },
        );
        custom_last = Some((new_iid, cv));
    }

    // Overwrite `globalThis.DynamicProxyBase` so it is NOT a clean external heritage.
    let dyn_val = emit(
        &mut m,
        main_b,
        Op::TryGetGlobal {
            name: s_dyn_base,
            default: None,
        },
    );
    emit_void(
        &mut m,
        main_b,
        Op::StoreGlobal {
            name: s_dyn_base,
            value: dyn_val,
        },
    );
    let psub_cls = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: psub_ctor,
            members: empty_members,
            heritage: Some(dyn_val),
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let pleaf_cls = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: pleaf_ctor,
            members: empty_members,
            heritage: Some(psub_cls),
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let pleaf_new_iid = InstId::new(m.insts.len() as u32);
    let pleaf_res = emit(
        &mut m,
        main_b,
        Op::Call {
            callee: pleaf_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    emit_void(&mut m, main_b, Op::Return { value: None });

    let (aug, harness_fid) = synthesize_ohos_harness(&m, None).expect("harness");
    let links = ModuleLinkTable::build_with_harness(&aug, Some(harness_fid));
    let base = CallGraph::build_with_links(&aug, &links);
    let cfg = PtaConfig {
        harness_func: Some(harness_fid),
        ..PtaConfig::default()
    };
    let (_pta_cg, tables, stats) =
        analyze_with_links_and_roots(&aug, &links, &base, &cfg, None).into_parts();
    assert!(
        stats.collapsed_0cfa_funcs >= 2,
        "expected Base and Derived constructors to collapse to 0-CFA, got {stats:?}"
    );
    let oracle = Rung2AliasOracle::new(&aug, tables, stats);

    for (idx, &(site_iid, val)) in derived_sites.iter().enumerate() {
        let ans = oracle.query(val, site_iid);
        assert!(
            !ans.has_unknown,
            "site #{idx} unexpectedly tainted with Unknown: {ans:?}"
        );
        assert_eq!(
            ans.sites.as_slice(),
            &[site_iid],
            "site #{idx} cross-contaminated across 0-CFA constructor return: {ans:?}"
        );
    }

    let direct_ans = oracle.query(direct_ret, direct_call_iid);
    assert!(
        direct_ans.sites.contains(explicit_recv_iid),
        "direct non-new call to Base must still receive `return this`: {direct_ans:?}"
    );

    let (custom_new_iid, custom_v) = custom_last.expect("custom_last");
    let custom_ans = oracle.query(custom_v, custom_new_iid);
    assert!(
        !custom_ans.has_unknown
            && custom_ans.sites.contains(custom_new_iid)
            && custom_ans.sites.contains(custom_obj_iid),
        "custom object return must propagate through SuperCustomRet -> CtorCustomRet: {custom_ans:?}"
    );

    let pleaf_ans = oracle.query(pleaf_res, pleaf_new_iid);
    assert!(
        pleaf_ans.has_unknown,
        "unclean external super() must conservatively propagate Obj::Unknown up derived return chain: {pleaf_ans:?}"
    );
}

#[test]
fn multilevel_derived_default_ctor_super_spread_on_implicit_func_param0_stays_clean() {
    let (mut m, cid) = make_esm_module();
    let s_view_pu = m.sym.intern("ViewPU");
    let s_ext_base = m.sym.intern("ExternalDataBase");
    let s_payload = m.sym.intern("payload");
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let empty_members = build_class_members_const(&mut m, &[]);

    let (anchor_ctor, anchor_b, anchor_p) =
        add_cls_fn(&mut m, cid, "AnchorPage", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        anchor_b,
        Op::Return {
            value: Some(anchor_p[2]),
        },
    );

    // Middle class (`BrowserDataImpl extends ExternalDataBase`):
    // `es2abc` default constructor `CopyRestArgs(0)` + `SuperSpread { callee: params[0], args: [rest] }`.
    let (mid_ctor, mid_b, mid_p) =
        add_cls_fn(&mut m, cid, "BrowserDataImpl", FunctionKind::Constructor, 0);
    let rest_arr = emit(&mut m, mid_b, Op::CopyRestArgs { start_index: 0 });
    let mid_sup = emit(
        &mut m,
        mid_b,
        Op::Call {
            callee: mid_p[0],
            this: None,
            args: vec![rest_arr],
            kind: CallKind::SuperSpread,
        },
    );
    emit_void(
        &mut m,
        mid_b,
        Op::Return {
            value: Some(mid_sup),
        },
    );

    // Leaf class (`PortraitHomePageDataImpl extends BrowserDataImpl`):
    let (leaf_ctor, leaf_b, leaf_p) = add_cls_fn(
        &mut m,
        cid,
        "PortraitHomePageDataImpl",
        FunctionKind::Constructor,
        1,
    );
    let leaf_self = emit(&mut m, leaf_b, Op::LoadFunction);
    let leaf_sup = emit(
        &mut m,
        leaf_b,
        Op::Call {
            callee: leaf_self,
            this: None,
            args: vec![leaf_p[3]],
            kind: CallKind::Super,
        },
    );
    emit_void(
        &mut m,
        leaf_b,
        Op::StoreProp {
            object: leaf_sup,
            name: s_payload,
            value: leaf_p[3],
        },
    );
    emit_void(
        &mut m,
        leaf_b,
        Op::Return {
            value: Some(leaf_sup),
        },
    );

    let (_main_fid, main_b, _main_p) =
        add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let vpu_g = emit(
        &mut m,
        main_b,
        Op::TryGetGlobal {
            name: s_view_pu,
            default: None,
        },
    );
    let _ = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: anchor_ctor,
            members: empty_members,
            heritage: Some(vpu_g),
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let ext_base = emit(
        &mut m,
        main_b,
        Op::TryGetGlobal {
            name: s_ext_base,
            default: None,
        },
    );
    let mid_cls = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: mid_ctor,
            members: empty_members,
            heritage: Some(ext_base),
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let leaf_cls = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: leaf_ctor,
            members: empty_members,
            heritage: Some(mid_cls),
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let item_iid = InstId::new(m.insts.len() as u32);
    let item_obj = emit(&mut m, main_b, Op::AllocObject { shape: c_empty_obj });
    let new_leaf_iid = InstId::new(m.insts.len() as u32);
    let leaf_inst = emit(
        &mut m,
        main_b,
        Op::Call {
            callee: leaf_cls,
            this: None,
            args: vec![item_obj],
            kind: CallKind::New,
        },
    );
    let read_payload_iid = InstId::new(m.insts.len() as u32);
    let read_payload = emit(
        &mut m,
        main_b,
        Op::LoadProp {
            object: leaf_inst,
            name: s_payload,
        },
    );
    emit_void(&mut m, main_b, Op::Return { value: None });

    let (aug, harness_fid) = synthesize_ohos_harness(&m, None).expect("harness");
    let links = ModuleLinkTable::build_with_harness(&aug, Some(harness_fid));
    let base = CallGraph::build_with_links(&aug, &links);
    let cfg = PtaConfig {
        harness_func: Some(harness_fid),
        ..PtaConfig::default()
    };
    let (_pta_cg, tables, stats) =
        analyze_with_links_and_roots(&aug, &links, &base, &cfg, None).into_parts();
    assert_eq!(stats.call_sites_partial, 0);
    let oracle = Rung2AliasOracle::new(&aug, tables, stats);

    let inst_ans = oracle.query(leaf_inst, new_leaf_iid);
    assert!(
        !inst_ans.has_unknown && inst_ans.sites.as_slice() == [new_leaf_iid],
        "multi-level SuperSpread on implicit params[0] must resolve cleanly: {inst_ans:?}"
    );
    let payload_ans = oracle.query(read_payload, read_payload_iid);
    assert!(
        !payload_ans.has_unknown && payload_ans.sites.as_slice() == [item_iid],
        "payload field on PortraitHomePageDataImpl must remain untainted: {payload_ans:?}"
    );
}

#[test]
fn viewpu_super_under_dyn_global_declare_watch_render_closures_bookkeeping_param_sync_and_subscriber_manager()
 {
    let (mut m, cid) = make_esm_module();
    let s_view_pu = m.sym.intern("ViewPU");
    let s_view_v2 = m.sym.intern("ViewV2");
    let s_create = m.sym.intern("create");
    let s_sub_mgr = m.sym.intern("SubscriberManager");
    let s_get = m.sym.intern("Get");
    let s_delete = m.sym.intern("delete");
    let s_id_dunder = m.sym.intern("id__");
    let s_declare_watch = m.sym.intern("declareWatch");
    let s_obs_comp2 = m.sym.intern("observeComponentCreation2");
    let s_if_else = m.sym.intern("ifElseBranchUpdateFunction");
    let s_foreach = m.sym.intern("forEachUpdateFunction");
    let s_finalize = m.sym.intern("finalizeConstruction");
    let s_update_dirty = m.sym.intern("updateDirtyElements");
    let s_purge_dep = m.sym.intern("purgeDependencyOnElmtId");
    let s_about_del_int = m.sym.intern("aboutToBeDeletedInternal");
    let s_init_param = m.sym.intern("initParam");
    let s_update_param = m.sym.intern("updateParam");
    let s_card_item = m.sym.intern("cardItem");
    let s_data_source = m.sym.intern("dataSource");
    let s_albums = m.sym.intern("albums");
    let s_count = m.sym.intern("count");
    let s_on_albums_changed = m.sym.intern("onAlbumsChanged");
    let s_on_count_changed = m.sym.intern("onCountChanged");
    let s_initial_render = m.sym.intern("initialRender");
    let s_about_to_be_deleted = m.sym.intern("aboutToBeDeleted");
    let s_get_first = m.sym.intern("getFirst");
    let s_mutate_secret = m.sym.intern("mutateSecret");
    let s_render_card = m.sym.intern("renderCard");

    let c_zero = m.consts.intern(Const::Int32(0));
    let c_undef = m.consts.intern(Const::Undefined);
    let c_albums_str = m.consts.intern(Const::String(s_albums));
    let c_count_str = m.consts.intern(Const::String(s_count));
    let c_on_count_str = m.consts.intern(Const::String(s_on_count_changed));
    let c_card_item_str = m.consts.intern(Const::String(s_card_item));
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    // 1. `AlbumInfo` & `AlbumSetDataSource`
    let (album_ctor, alb_b, alb_p) =
        add_cls_fn(&mut m, cid, "AlbumInfo", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        alb_b,
        Op::Return {
            value: Some(alb_p[2]),
        },
    );

    let (ds_ctor, dsc_b, dsc_p) = add_cls_fn(
        &mut m,
        cid,
        "AlbumSetDataSource",
        FunctionKind::Constructor,
        1,
    );
    emit_void(
        &mut m,
        dsc_b,
        Op::StoreProp {
            object: dsc_p[2],
            name: s_albums,
            value: dsc_p[3],
        },
    );
    emit_void(
        &mut m,
        dsc_b,
        Op::Return {
            value: Some(dsc_p[2]),
        },
    );

    let (ds_get_first, dsg_b, dsg_p) =
        add_cls_fn(&mut m, cid, "getFirst", FunctionKind::Function, 0);
    let ds_loaded_album = emit(
        &mut m,
        dsg_b,
        Op::LoadProp {
            object: dsg_p[2],
            name: s_albums,
        },
    );
    emit_void(
        &mut m,
        dsg_b,
        Op::Return {
            value: Some(ds_loaded_album),
        },
    );

    let (ds_mutate_secret, dsm_b, _dsm_p) =
        add_cls_fn(&mut m, cid, "mutateSecret", FunctionKind::Function, 0);
    let u_dsm = emit(&mut m, dsm_b, Op::LoadConst(c_undef));
    emit_void(&mut m, dsm_b, Op::Return { value: Some(u_dsm) });

    // 2. `ChildCardView extends ViewV2` (`initParam` / `updateParam`)
    let (child_ctor, cc_b, cc_p) =
        add_cls_fn(&mut m, cid, "ChildCardView", FunctionKind::Constructor, 3);
    let child_self = emit(&mut m, cc_b, Op::LoadFunction);
    let child_sup = emit(
        &mut m,
        cc_b,
        Op::Call {
            callee: child_self,
            this: None,
            args: vec![cc_p[3], cc_p[4], cc_p[5]],
            kind: CallKind::Super,
        },
    );
    let card_key_v = emit(&mut m, cc_b, Op::LoadConst(c_card_item_str));
    let init_item_iid = InstId::new(m.insts.len() as u32);
    let init_item = emit(&mut m, cc_b, Op::AllocObject { shape: c_empty_obj });
    let init_p_fn = emit(
        &mut m,
        cc_b,
        Op::LoadProp {
            object: child_sup,
            name: s_init_param,
        },
    );
    emit(
        &mut m,
        cc_b,
        Op::Call {
            callee: init_p_fn,
            this: Some(child_sup),
            args: vec![card_key_v, init_item],
            kind: CallKind::Dynamic,
        },
    );
    let upd_item_iid = InstId::new(m.insts.len() as u32);
    let upd_item = emit(&mut m, cc_b, Op::AllocObject { shape: c_empty_obj });
    let upd_p_fn = emit(
        &mut m,
        cc_b,
        Op::LoadProp {
            object: child_sup,
            name: s_update_param,
        },
    );
    emit(
        &mut m,
        cc_b,
        Op::Call {
            callee: upd_p_fn,
            this: Some(child_sup),
            args: vec![card_key_v, upd_item],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        cc_b,
        Op::Return {
            value: Some(child_sup),
        },
    );

    let (child_render, cr_b, cr_p) =
        add_cls_fn(&mut m, cid, "renderCard", FunctionKind::Function, 0);
    let child_card_read_iid = InstId::new(m.insts.len() as u32);
    let child_card_read = emit(
        &mut m,
        cr_b,
        Op::LoadProp {
            object: cr_p[2],
            name: s_card_item,
        },
    );
    emit_void(
        &mut m,
        cr_b,
        Op::Return {
            value: Some(child_card_read),
        },
    );

    // 3. `paramsLambda` passed to `super(..., paramsLambda)` and `new ChildCardView(..., childLambda, ...)`
    let (super_pl_fn, spl_b, _spl_p) =
        add_cls_fn(&mut m, cid, "superParamsLambda", FunctionKind::Arrow, 0);
    let super_pl_marker_iid = InstId::new(m.insts.len() as u32);
    let super_pl_marker = emit(&mut m, spl_b, Op::AllocObject { shape: c_empty_obj });
    emit_void(
        &mut m,
        spl_b,
        Op::StoreModuleVar {
            index: 0,
            value: super_pl_marker,
        },
    );
    emit_void(
        &mut m,
        spl_b,
        Op::Return {
            value: Some(super_pl_marker),
        },
    );

    let (child_pl_fn, cpl_b, _cpl_p) =
        add_cls_fn(&mut m, cid, "childParamsLambda", FunctionKind::Arrow, 0);
    let child_pl_marker_iid = InstId::new(m.insts.len() as u32);
    let child_pl_marker = emit(&mut m, cpl_b, Op::AllocObject { shape: c_empty_obj });
    emit_void(
        &mut m,
        cpl_b,
        Op::StoreModuleVar {
            index: 1,
            value: child_pl_marker,
        },
    );
    emit_void(
        &mut m,
        cpl_b,
        Op::Return {
            value: Some(child_pl_marker),
        },
    );

    // 4. `AlbumSetPage extends ViewPU`
    let (watch_albums_fn, wa_b, wa_p) =
        add_cls_fn(&mut m, cid, "onAlbumsChanged", FunctionKind::Function, 1);
    let wa_ds_iid = InstId::new(m.insts.len() as u32);
    let wa_ds = emit(
        &mut m,
        wa_b,
        Op::LoadProp {
            object: wa_p[2],
            name: s_data_source,
        },
    );
    let wa_get_fn = emit(
        &mut m,
        wa_b,
        Op::LoadProp {
            object: wa_ds,
            name: s_get_first,
        },
    );
    let wa_call_iid = InstId::new(m.insts.len() as u32);
    let wa_album = emit(
        &mut m,
        wa_b,
        Op::Call {
            callee: wa_get_fn,
            this: Some(wa_ds),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        wa_b,
        Op::Return {
            value: Some(wa_album),
        },
    );

    let (watch_count_fn, wc_b, wc_p) =
        add_cls_fn(&mut m, cid, "onCountChanged", FunctionKind::Function, 1);
    let wc_ds_iid = InstId::new(m.insts.len() as u32);
    let wc_ds = emit(
        &mut m,
        wc_b,
        Op::LoadProp {
            object: wc_p[2],
            name: s_data_source,
        },
    );
    emit_void(&mut m, wc_b, Op::Return { value: Some(wc_ds) });

    let (obs_cb_fn, ocb_b, _ocb_p) = add_cls_fn(&mut m, cid, "obsCompCb", FunctionKind::Arrow, 2);
    let page_this_in_obs = emit(
        &mut m,
        ocb_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let child_cls_in_obs = emit(
        &mut m,
        ocb_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 1,
            slot: 1,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let ocb_empty = emit(&mut m, ocb_b, Op::AllocObject { shape: c_empty_obj });
    let ocb_undef = emit(&mut m, ocb_b, Op::LoadConst(c_undef));
    let ocb_zero = emit(&mut m, ocb_b, Op::LoadConst(c_zero));
    let child_pl_closure = closure_of(&mut m, ocb_b, child_pl_fn);
    let child_new_iid = InstId::new(m.insts.len() as u32);
    let child_inst = emit(
        &mut m,
        ocb_b,
        Op::Call {
            callee: child_cls_in_obs,
            this: None,
            args: vec![
                page_this_in_obs,
                ocb_empty,
                ocb_undef,
                ocb_zero,
                child_pl_closure,
                ocb_empty,
            ],
            kind: CallKind::New,
        },
    );
    let render_card_fn = emit(
        &mut m,
        ocb_b,
        Op::LoadProp {
            object: child_inst,
            name: s_render_card,
        },
    );
    emit(
        &mut m,
        ocb_b,
        Op::Call {
            callee: render_card_fn,
            this: Some(child_inst),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        ocb_b,
        Op::Return {
            value: Some(ocb_undef),
        },
    );

    let (ifelse_cb_fn, if_b, _if_p) = add_cls_fn(&mut m, cid, "ifBranchCb", FunctionKind::Arrow, 0);
    let if_marker_iid = InstId::new(m.insts.len() as u32);
    let if_marker = emit(&mut m, if_b, Op::AllocObject { shape: c_empty_obj });
    emit_void(
        &mut m,
        if_b,
        Op::StoreModuleVar {
            index: 2,
            value: if_marker,
        },
    );
    emit_void(
        &mut m,
        if_b,
        Op::Return {
            value: Some(if_marker),
        },
    );

    let (foreach_gen_fn, fe_b, fe_p) =
        add_cls_fn(&mut m, cid, "forEachItemGen", FunctionKind::Arrow, 1);
    let fe_item = fe_p[3];
    emit_void(
        &mut m,
        fe_b,
        Op::Return {
            value: Some(fe_item),
        },
    );

    // `initialRender()` on `AlbumSetPage`:
    let (init_render_fn, ir_b, ir_p) =
        add_cls_fn(&mut m, cid, "initialRender", FunctionKind::Function, 0);
    let _ir_env = new_lex_env(&mut m, ir_b);
    emit_void(
        &mut m,
        ir_b,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: ir_p[2],
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let child_cls_for_obs = emit(
        &mut m,
        ir_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 1,
            slot: 1,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let obs_cb_val = closure_of(&mut m, ir_b, obs_cb_fn);
    let obs_fn = emit(
        &mut m,
        ir_b,
        Op::LoadProp {
            object: ir_p[2],
            name: s_obs_comp2,
        },
    );
    emit(
        &mut m,
        ir_b,
        Op::Call {
            callee: obs_fn,
            this: Some(ir_p[2]),
            args: vec![obs_cb_val, child_cls_for_obs],
            kind: CallKind::Dynamic,
        },
    );

    let ifelse_cb_val = closure_of(&mut m, ir_b, ifelse_cb_fn);
    let ir_zero = emit(&mut m, ir_b, Op::LoadConst(c_zero));
    let ifelse_fn = emit(
        &mut m,
        ir_b,
        Op::LoadProp {
            object: ir_p[2],
            name: s_if_else,
        },
    );
    emit(
        &mut m,
        ir_b,
        Op::Call {
            callee: ifelse_fn,
            this: Some(ir_p[2]),
            args: vec![ir_zero, ifelse_cb_val],
            kind: CallKind::Dynamic,
        },
    );

    let fe_arr = emit(&mut m, ir_b, Op::AllocArray { shape: None });
    let ir_ds = emit(
        &mut m,
        ir_b,
        Op::LoadProp {
            object: ir_p[2],
            name: s_data_source,
        },
    );
    let ir_ds_first_fn = emit(
        &mut m,
        ir_b,
        Op::LoadProp {
            object: ir_ds,
            name: s_get_first,
        },
    );
    let ir_first_item = emit(
        &mut m,
        ir_b,
        Op::Call {
            callee: ir_ds_first_fn,
            this: Some(ir_ds),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        ir_b,
        Op::StorePropIdx {
            object: fe_arr,
            index: ir_zero,
            value: ir_first_item,
        },
    );
    let fe_gen_val = closure_of(&mut m, ir_b, foreach_gen_fn);
    let fe_fn = emit(
        &mut m,
        ir_b,
        Op::LoadProp {
            object: ir_p[2],
            name: s_foreach,
        },
    );
    let fe_call_iid = InstId::new(m.insts.len() as u32);
    emit(
        &mut m,
        ir_b,
        Op::Call {
            callee: fe_fn,
            this: Some(ir_p[2]),
            args: vec![ir_zero, fe_arr, fe_gen_val],
            kind: CallKind::Dynamic,
        },
    );

    for bk_sym in [s_update_dirty, s_purge_dep] {
        let bk_fn = emit(
            &mut m,
            ir_b,
            Op::LoadProp {
                object: ir_p[2],
                name: bk_sym,
            },
        );
        emit(
            &mut m,
            ir_b,
            Op::Call {
                callee: bk_fn,
                this: Some(ir_p[2]),
                args: if bk_sym == s_purge_dep {
                    vec![ir_zero]
                } else {
                    Vec::new()
                },
                kind: CallKind::Dynamic,
            },
        );
    }
    let ir_undef = emit(&mut m, ir_b, Op::LoadConst(c_undef));
    emit_void(
        &mut m,
        ir_b,
        Op::Return {
            value: Some(ir_undef),
        },
    );

    // `aboutToBeDeleted()` on `AlbumSetPage`: `SubscriberManager.Get().delete(this.id__())`
    let (about_del_fn, ad_b, ad_p) =
        add_cls_fn(&mut m, cid, "aboutToBeDeleted", FunctionKind::Function, 0);
    let id_fn = emit(
        &mut m,
        ad_b,
        Op::LoadProp {
            object: ad_p[2],
            name: s_id_dunder,
        },
    );
    let elmt_id = emit(
        &mut m,
        ad_b,
        Op::Call {
            callee: id_fn,
            this: Some(ad_p[2]),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    let sm_global = emit(
        &mut m,
        ad_b,
        Op::TryGetGlobal {
            name: s_sub_mgr,
            default: None,
        },
    );
    let sm_get_fn = emit(
        &mut m,
        ad_b,
        Op::LoadProp {
            object: sm_global,
            name: s_get,
        },
    );
    let sm_inst = emit(
        &mut m,
        ad_b,
        Op::Call {
            callee: sm_get_fn,
            this: Some(sm_global),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    let sm_del_fn = emit(
        &mut m,
        ad_b,
        Op::LoadProp {
            object: sm_inst,
            name: s_delete,
        },
    );
    emit(
        &mut m,
        ad_b,
        Op::Call {
            callee: sm_del_fn,
            this: Some(sm_inst),
            args: vec![elmt_id],
            kind: CallKind::Dynamic,
        },
    );
    let ad_int_fn = emit(
        &mut m,
        ad_b,
        Op::LoadProp {
            object: ad_p[2],
            name: s_about_del_int,
        },
    );
    emit(
        &mut m,
        ad_b,
        Op::Call {
            callee: ad_int_fn,
            this: Some(ad_p[2]),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    let ad_ds = emit(
        &mut m,
        ad_b,
        Op::LoadProp {
            object: ad_p[2],
            name: s_data_source,
        },
    );
    let ad_mut_fn = emit(
        &mut m,
        ad_b,
        Op::LoadProp {
            object: ad_ds,
            name: s_mutate_secret,
        },
    );
    emit(
        &mut m,
        ad_b,
        Op::Call {
            callee: ad_mut_fn,
            this: Some(ad_ds),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    let ad_undef = emit(&mut m, ad_b, Op::LoadConst(c_undef));
    emit_void(
        &mut m,
        ad_b,
        Op::Return {
            value: Some(ad_undef),
        },
    );

    // `AlbumSetPage` constructor:
    let (page_ctor, pc_b, pc_p) =
        add_cls_fn(&mut m, cid, "AlbumSetPage", FunctionKind::Constructor, 3);
    let page_self = emit(&mut m, pc_b, Op::LoadFunction);
    let pc_extra = emit(&mut m, pc_b, Op::AllocObject { shape: c_empty_obj });
    let super_pl_val = closure_of(&mut m, pc_b, super_pl_fn);
    let page_sup = emit(
        &mut m,
        pc_b,
        Op::Call {
            callee: page_self,
            this: None,
            args: vec![pc_p[3], pc_p[4], pc_p[5], pc_extra, super_pl_val],
            kind: CallKind::Super,
        },
    );
    let ds_cls_in_ctor = emit(
        &mut m,
        pc_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let album_cls_in_ctor = emit(
        &mut m,
        pc_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 2,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let album_new_iid = InstId::new(m.insts.len() as u32);
    let album_inst = emit(
        &mut m,
        pc_b,
        Op::Call {
            callee: album_cls_in_ctor,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    let ds_new_iid = InstId::new(m.insts.len() as u32);
    let ds_inst = emit(
        &mut m,
        pc_b,
        Op::Call {
            callee: ds_cls_in_ctor,
            this: None,
            args: vec![album_inst],
            kind: CallKind::New,
        },
    );
    emit_void(
        &mut m,
        pc_b,
        Op::StoreProp {
            object: page_sup,
            name: s_data_source,
            value: ds_inst,
        },
    );

    // `this.declareWatch("albums", this.onAlbumsChanged)` AND `this.declareWatch("count", "onCountChanged")`
    let dw_fn1 = emit(
        &mut m,
        pc_b,
        Op::LoadProp {
            object: page_sup,
            name: s_declare_watch,
        },
    );
    let prop_albums_v = emit(&mut m, pc_b, Op::LoadConst(c_albums_str));
    let on_albums_cb = emit(
        &mut m,
        pc_b,
        Op::LoadProp {
            object: page_sup,
            name: s_on_albums_changed,
        },
    );
    emit(
        &mut m,
        pc_b,
        Op::Call {
            callee: dw_fn1,
            this: Some(page_sup),
            args: vec![prop_albums_v, on_albums_cb],
            kind: CallKind::Dynamic,
        },
    );

    let dw_fn2 = emit(
        &mut m,
        pc_b,
        Op::LoadProp {
            object: page_sup,
            name: s_declare_watch,
        },
    );
    let prop_count_v = emit(&mut m, pc_b, Op::LoadConst(c_count_str));
    let on_count_name_v = emit(&mut m, pc_b, Op::LoadConst(c_on_count_str));
    emit(
        &mut m,
        pc_b,
        Op::Call {
            callee: dw_fn2,
            this: Some(page_sup),
            args: vec![prop_count_v, on_count_name_v],
            kind: CallKind::Dynamic,
        },
    );

    let fin_fn = emit(
        &mut m,
        pc_b,
        Op::LoadProp {
            object: page_sup,
            name: s_finalize,
        },
    );
    emit(
        &mut m,
        pc_b,
        Op::Call {
            callee: fin_fn,
            this: Some(page_sup),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        pc_b,
        Op::Return {
            value: Some(page_sup),
        },
    );

    // `func_main_0`: sets `globalThis[dynKey] = 0` (`global_dyn_written = true`!), defines classes,
    // and registers `ViewPU.create(new AlbumSetPage(undefined, {}))`.
    let (_main_fid, main_b, main_p) =
        add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 1);
    let _top_env = emit(
        &mut m,
        main_b,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 3,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let g_obj = emit(&mut m, main_b, Op::LoadGlobalObject);
    let m_zero = emit(&mut m, main_b, Op::LoadConst(c_zero));
    emit_void(
        &mut m,
        main_b,
        Op::StorePropDyn {
            object: g_obj,
            key: main_p[3],
            value: m_zero,
        },
    );

    let album_members = build_class_members_const(&mut m, &[]);
    let album_cls = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: album_ctor,
            members: album_members,
            heritage: None,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    emit_void(
        &mut m,
        main_b,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 2,
            value: album_cls,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );

    let ds_members = build_class_members_const(
        &mut m,
        &[
            (s_get_first, ds_get_first),
            (s_mutate_secret, ds_mutate_secret),
        ],
    );
    let ds_cls = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ds_ctor,
            members: ds_members,
            heritage: None,
            member_attrs: Vec::new(),
            count: 2,
        })),
    );
    emit_void(
        &mut m,
        main_b,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: ds_cls,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );

    let view_v2_base = emit(
        &mut m,
        main_b,
        Op::TryGetGlobal {
            name: s_view_v2,
            default: None,
        },
    );
    let child_members = build_class_members_const(&mut m, &[(s_render_card, child_render)]);
    let child_cls_iid = InstId::new(m.insts.len() as u32);
    let child_cls = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: child_ctor,
            members: child_members,
            heritage: Some(view_v2_base),
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    emit_void(
        &mut m,
        main_b,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 1,
            value: child_cls,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );

    let view_pu_base = emit(
        &mut m,
        main_b,
        Op::TryGetGlobal {
            name: s_view_pu,
            default: None,
        },
    );
    let page_members = build_class_members_const(
        &mut m,
        &[
            (s_on_albums_changed, watch_albums_fn),
            (s_on_count_changed, watch_count_fn),
            (s_initial_render, init_render_fn),
            (s_about_to_be_deleted, about_del_fn),
        ],
    );
    let page_cls = emit(
        &mut m,
        main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: page_ctor,
            members: page_members,
            heritage: Some(view_pu_base),
            member_attrs: Vec::new(),
            count: 4,
        })),
    );

    let m_undef = emit(&mut m, main_b, Op::LoadConst(c_undef));
    let m_params = emit(&mut m, main_b, Op::AllocObject { shape: c_empty_obj });
    let page_new_iid = InstId::new(m.insts.len() as u32);
    let page_inst = emit(
        &mut m,
        main_b,
        Op::Call {
            callee: page_cls,
            this: None,
            args: vec![m_undef, m_params, m_undef],
            kind: CallKind::New,
        },
    );
    let create_fn = emit(
        &mut m,
        main_b,
        Op::LoadProp {
            object: view_pu_base,
            name: s_create,
        },
    );
    emit(
        &mut m,
        main_b,
        Op::Call {
            callee: create_fn,
            this: Some(view_pu_base),
            args: vec![page_inst],
            kind: CallKind::Dynamic,
        },
    );

    let read_super_pl_iid = InstId::new(m.insts.len() as u32);
    let read_super_pl = emit(
        &mut m,
        main_b,
        Op::LoadModuleVar {
            index: 0,
            kind: erek_ir::ModuleVarKind::Local,
        },
    );
    let read_child_pl_iid = InstId::new(m.insts.len() as u32);
    let read_child_pl = emit(
        &mut m,
        main_b,
        Op::LoadModuleVar {
            index: 1,
            kind: erek_ir::ModuleVarKind::Local,
        },
    );
    let read_if_cb_iid = InstId::new(m.insts.len() as u32);
    let read_if_cb = emit(
        &mut m,
        main_b,
        Op::LoadModuleVar {
            index: 2,
            kind: erek_ir::ModuleVarKind::Local,
        },
    );
    emit_void(
        &mut m,
        main_b,
        Op::Return {
            value: Some(m_undef),
        },
    );

    // Multi-record ESM sentinel so `LoadModuleVar(Local)` stays internal.
    let d2 = m.sym.intern("L@bundle:app/entry/ets/pages/Helper;");
    let n2 = m.sym.intern("@bundle:app/entry/ets/pages/Helper");
    m.classes.push(ClassData::new(d2, n2));
    set_class_es_module(
        &mut m,
        ClassId::new(1),
        EsModule {
            imports: Vec::new(),
            exports: Vec::new(),
            module_requests: Vec::new(),
        },
    );

    let (aug, harness_fid) = synthesize_ohos_harness(&m, None).expect("harness");
    let links = ModuleLinkTable::build_with_harness(&aug, Some(harness_fid));
    let arkui = crate::callgraph::ArkUiPropertyIndex::build(&aug, &links);
    assert!(
        !arkui.is_view_class_escaped(child_cls_iid),
        "ChildCardView passed as args[1] of observeComponentCreation2 must NOT be marked escaped"
    );

    let base = CallGraph::build_with_links(&aug, &links);
    let cfg = PtaConfig {
        harness_func: Some(harness_fid),
        ..PtaConfig::default()
    };
    let (pta_cg, tables, stats) =
        analyze_with_links_and_roots(&aug, &links, &base, &cfg, None).into_parts();
    assert!(!stats.capped);
    let oracle = Rung2AliasOracle::new(&aug, tables, stats);

    // 1. `AlbumSetPage`, `AlbumSetDataSource`, `AlbumInfo`, and `ChildCardView` stay sealed!
    for (label, site) in [
        ("AlbumSetPage", page_new_iid),
        ("AlbumSetDataSource", ds_new_iid),
        ("AlbumInfo", album_new_iid),
        ("ChildCardView", child_new_iid),
    ] {
        assert_eq!(
            oracle.rung2_site_may_escape_to_host(site),
            Some(false),
            "{label} ({site:?}) should not escape to host despite global_dyn_written = true"
        );
    }
    assert!(
        !oracle.is_func_externally_invocable(ds_get_first)
            && !oracle.is_func_externally_invocable(ds_mutate_secret),
        "internal AlbumSetDataSource methods must NOT be externally invocable"
    );

    // 2. `@Watch` (`this.onAlbumsChanged` AND `"onCountChanged"`) ran with `this = AlbumSetPage`:
    let wa_ds_ans = oracle.query(wa_ds, wa_ds_iid);
    assert!(
        !wa_ds_ans.has_unknown && wa_ds_ans.sites.as_slice() == [ds_new_iid],
        "this.dataSource in onAlbumsChanged must resolve cleanly to AlbumSetDataSource: {wa_ds_ans:?}"
    );
    let wa_album_ans = oracle.query(wa_album, wa_call_iid);
    assert!(
        !wa_album_ans.has_unknown && wa_album_ans.sites.as_slice() == [album_new_iid],
        "this.dataSource.getFirst() in onAlbumsChanged must resolve cleanly to AlbumInfo: {wa_album_ans:?}"
    );
    let wc_ds_ans = oracle.query(wc_ds, wc_ds_iid);
    assert!(
        !wc_ds_ans.has_unknown && wc_ds_ans.sites.as_slice() == [ds_new_iid],
        "string @Watch callback onCountChanged must also bind `this` cleanly: {wc_ds_ans:?}"
    );

    // 3. `forEachUpdateFunction` item generator receives `AlbumInfo` cleanly:
    let fe_ans = oracle.query(fe_item, fe_call_iid);
    assert!(
        !fe_ans.has_unknown && fe_ans.sites.as_slice() == [album_new_iid],
        "forEachUpdateFunction itemGen formal 0 must resolve cleanly to AlbumInfo: {fe_ans:?}"
    );

    // 4. `ViewV2` `initParam` + `updateParam` store into `Slot::Named("cardItem")`:
    let card_ans = oracle.query(child_card_read, child_card_read_iid);
    assert!(
        !card_ans.has_unknown
            && card_ans.sites.contains(init_item_iid)
            && card_ans.sites.contains(upd_item_iid)
            && card_ans.sites.len() == 2,
        "ViewV2 cardItem must hold exactly initParam + updateParam items: {card_ans:?}"
    );

    // 5. `superParamsLambda`, `childParamsLambda`, and `ifBranchCb` were all invoked 0-arg,
    //    without polluting `new ChildCardView` callees!
    assert_eq!(
        oracle
            .query(read_super_pl, read_super_pl_iid)
            .sites
            .as_slice(),
        &[super_pl_marker_iid]
    );
    assert_eq!(
        oracle
            .query(read_child_pl, read_child_pl_iid)
            .sites
            .as_slice(),
        &[child_pl_marker_iid]
    );
    assert_eq!(
        oracle.query(read_if_cb, read_if_cb_iid).sites.as_slice(),
        &[if_marker_iid]
    );
    assert_eq!(
        pta_cg.callees_of_call_at(child_new_iid),
        &[child_ctor],
        "childParamsLambda must NOT be added to CallKind::New callees"
    );

    // 6. `ClosedDispatchIndex` certifies `this.dataSource.getFirst()` inside `onAlbumsChanged`
    //    AND `new ChildCardView(...)` inside `obsCompCb`!
    let lex_env = crate::dataflow::lex_env::StaticLexEnvIndex::build(&aug, &links);
    let coro = crate::control::CoroutineIndex::build(&aug);
    let closed = ClosedDispatchIndex::build_with_arkui(
        &aug,
        &links,
        &lex_env,
        &coro,
        &arkui,
        &pta_cg,
        &oracle,
        Some(harness_fid),
        true,
    );
    assert_eq!(
        closed.resolved_callees(wa_call_iid),
        Some([ds_get_first].as_slice()),
        "this.dataSource.getFirst() inside @Watch callback must be certified closed"
    );
    assert_eq!(
        closed.resolved_callees(child_new_iid),
        Some([child_ctor].as_slice()),
        "new ChildCardView(...) inside observeComponentCreation2 must be certified closed"
    );
}
