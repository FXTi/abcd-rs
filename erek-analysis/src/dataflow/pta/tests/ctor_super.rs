//! Unit tests for `0-CFA` constructor `return this` / `return super(...)` isolation
//! (`Ptr::CtorCustomRet` / `Ptr::SuperCustomRet`) and multi-level `SuperSpread`
//! implicit `params[0]` binding.

use super::*;
use crate::lifecycle::{
    EntryPlan, LifecycleArgSpec, LifecycleComponentSpec, LifecycleHarnessConfig,
};
use erek_ir::DefineClassData;
use erek_ir::function::{Block, FunctionData, Value};
use erek_ir::module::{ClassData, EsModule, FunctionKind};
use erek_ir::ty::Ty;

fn make_esm_module() -> (Module, ClassId) {
    let mut m = Module::new();
    let d = m.sym.intern("Lapp/entry/ets/pages/Index;");
    let n = m.sym.intern("app/entry/ets/pages/Index");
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

fn append_anchor_harness(
    mut m: Module,
    cid: ClassId,
    main_fid: FuncId,
    anchor_ctor: FuncId,
) -> (Module, FuncId) {
    let harness = EntryPlan {
        config: LifecycleHarnessConfig::default(),
        init_funcs: vec![main_fid],
        shared_preamble: Vec::new(),
        pre_intern_syms: Vec::new(),
        components: vec![LifecycleComponentSpec {
            class_id: cid,
            ctor: anchor_ctor,
            ctor_args: vec![
                LifecycleArgSpec::Undefined,
                LifecycleArgSpec::FreshEmptyObject,
            ],
            context_prop: None,
            creation_calls: Vec::new(),
            steady_calls: Vec::new(),
            teardown_calls: Vec::new(),
        }],
        has_classes: true,
    }
    .append(&mut m);
    let fid = harness.func.expect("harness");
    (m, fid)
}

#[test]
fn collapsed_0cfa_ctor_and_derived_super_do_not_cross_contaminate_sites_while_preserving_custom_and_unclean_returns()
 {
    let (mut m, cid) = make_esm_module();
    let s_tag = m.sym.intern("tag");
    let s_base_view = m.sym.intern("BaseView");
    let s_dyn_base = m.sym.intern("DynamicProxyBase");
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
    let (main_fid, main_b, _main_p) =
        add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let vpu_g = emit(
        &mut m,
        main_b,
        Op::TryGetGlobal {
            name: s_base_view,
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

    let (aug, harness_fid) = append_anchor_harness(m, cid, main_fid, anchor_ctor);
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
    let s_base_view = m.sym.intern("BaseView");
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

    let (main_fid, main_b, _main_p) =
        add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let vpu_g = emit(
        &mut m,
        main_b,
        Op::TryGetGlobal {
            name: s_base_view,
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

    let (aug, harness_fid) = append_anchor_harness(m, cid, main_fid, anchor_ctor);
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
