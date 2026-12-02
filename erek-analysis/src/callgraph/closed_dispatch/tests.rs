//! L1 synthetic unit tests for [`ArkUiPropertyIndex`], [`ClosedDispatchIndex`],
//! [`CallGraph::refine_with_closed_dispatch`], and Rung-2 PTA reactive `ViewPU`
//! state resolution (`#97`).

use erek_ir::op::{CmpOp, LexEnvKind, MemberAttrs};
use erek_ir::{
    BlockId, CallKind, ClassId, Const, DefineClassData, FuncId, FunctionData, FunctionKind, InstId,
    Modifiers, Module, Op, ValueDef, ValueId,
};

use crate::callgraph::{
    ArkUiPropertyIndex, ArkUiWrapperKind, CallGraph, CallTargets, ClosedDispatchIndex,
    NoAliasOracle,
};
use crate::dataflow::ifds::CallGraphOracle;
use crate::dataflow::pta::{PtaConfig, PtaSession, Rung2AliasOracle, analyze_with_links_and_roots};
use crate::module_link::ModuleLinkTable;
use crate::ohos_lifecycle::EntryModel;
use crate::testutil::*;

/// Create a Panda-convention function (`Modifiers::PUBLIC | STATIC`, `0xF` default
/// `[func, newTarget, this, formals...]`).
fn add_fn(
    m: &mut Module,
    name: &str,
    kind: FunctionKind,
    formals: u16,
) -> (FuncId, BlockId, Vec<ValueId>) {
    let cid = ClassId::new(0);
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
    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);
    let b = add_block(m, fid);
    let mut params = Vec::with_capacity((3 + formals) as usize);
    for i in 0..(3 + formals) {
        params.push(add_param(m, fid, i));
    }
    (fid, b, params)
}

fn emit_call(
    m: &mut Module,
    b: BlockId,
    callee: ValueId,
    this: Option<ValueId>,
    args: Vec<ValueId>,
    kind: CallKind,
) -> (InstId, ValueId) {
    let v = emit(
        m,
        b,
        Op::Call {
            callee,
            this,
            args,
            kind,
        },
    );
    let ValueDef::Inst(iid) = m.value(v).unwrap().def else {
        unreachable!();
    };
    (iid, v)
}

fn load_undef(m: &mut Module, b: BlockId) -> ValueId {
    let cid = m.consts.intern(Const::Undefined);
    emit(m, b, Op::LoadConst(cid))
}

fn try_global(m: &mut Module, b: BlockId, name: &str) -> ValueId {
    let sym = intern(m, name);
    emit(
        m,
        b,
        Op::TryGetGlobal {
            name: sym,
            default: None,
        },
    )
}

fn load_prop(m: &mut Module, b: BlockId, object: ValueId, prop: &str) -> ValueId {
    let name = intern(m, prop);
    emit(m, b, Op::LoadProp { object, name })
}

fn store_prop(m: &mut Module, b: BlockId, object: ValueId, prop: &str, value: ValueId) {
    let name = intern(m, prop);
    emit_void(
        m,
        b,
        Op::StoreProp {
            object,
            name,
            value,
        },
    );
}

fn make_closure(m: &mut Module, b: BlockId, body: FuncId, length: u16) -> ValueId {
    let def = emit(
        m,
        b,
        Op::DefineFunc {
            env: erek_ir::EnvBase::Current,
            body,
            captures: vec![],
            length,
        },
    );
    emit(m, b, Op::AllocClosure { func: def })
}

fn define_class(
    m: &mut Module,
    b: BlockId,
    ctor: FuncId,
    heritage: Option<ValueId>,
    methods: &[(&str, FuncId, FunctionKind, bool)],
) -> ValueId {
    let mut items = Vec::new();
    let mut attrs = Vec::new();
    let mut non_static = 0usize;
    for &(mname, mfid, fkind, is_static) in methods {
        if !is_static {
            non_static += 1;
        }
        let msym = intern(m, mname);
        items.push(m.consts.intern(Const::String(msym)));
        items.push(m.consts.intern(Const::method_ref(mfid)));
        attrs.push(MemberAttrs {
            is_static,
            kind: fkind,
        });
    }
    items.push(m.consts.intern(Const::number(non_static as f64)));
    let members = m.consts.push_array(items);
    emit(
        m,
        b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor,
            heritage,
            members,
            member_attrs: attrs,
            count: 0,
        })),
    )
}

/// Attach `es2abc`-style reactive prototype getter & setter bridges via
/// `DefineGetterSetterByValue(proto_val, prop, getter, setter)`.
fn attach_reactive_bridge(
    m: &mut Module,
    main_bb: BlockId,
    proto_val: ValueId,
    prop: &str,
    backing_prop: &str,
    unwrap_raw_object: bool,
) {
    let (gfid, gbb, gp) = add_fn(m, &format!("get_{prop}"), FunctionKind::Getter, 0);
    let w_val = load_prop(m, gbb, gp[2], backing_prop);
    let get_fn = load_prop(m, gbb, w_val, "get");
    let (_, got_val) = emit_call(m, gbb, get_fn, Some(w_val), vec![], CallKind::Dynamic);
    let ret_val = if unwrap_raw_object {
        let obs_obj = try_global(m, gbb, "ObservedObject");
        let raw_fn = load_prop(m, gbb, obs_obj, "GetRawObject");
        emit_call(
            m,
            gbb,
            raw_fn,
            Some(obs_obj),
            vec![got_val],
            CallKind::Dynamic,
        )
        .1
    } else {
        got_val
    };
    emit_void(
        m,
        gbb,
        Op::Return {
            value: Some(ret_val),
        },
    );

    let (sfid, sbb, sp) = add_fn(m, &format!("set_{prop}"), FunctionKind::Setter, 1);
    let sw_val = load_prop(m, sbb, sp[2], backing_prop);
    let set_fn = load_prop(m, sbb, sw_val, "set");
    let _ = emit_call(m, sbb, set_fn, Some(sw_val), vec![sp[3]], CallKind::Dynamic);
    emit_void(m, sbb, Op::Return { value: None });

    let key = load_string(m, main_bb, prop);
    let g_clos = make_closure(m, main_bb, gfid, 0);
    let s_clos = make_closure(m, main_bb, sfid, 1);
    let set_name = load_undef(m, main_bb);
    let _ = emit(
        m,
        main_bb,
        Op::DefineGetterSetterByValue {
            obj: proto_val,
            key,
            getter: g_clos,
            setter: s_clos,
            set_name,
        },
    );
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PageRegistration {
    LoadDocument,
    NamedRoute,
    EscapeToGlobal,
}

struct AlbumPageFixture {
    module: Module,
    ds_load_data: FuncId,
    other_load_data: FuncId,
    on_show_fn: FuncId,
    on_page_show_call: InstId,
    on_active_call: InstId,
    on_page_show_more_albums_val: ValueId,
    ds_alloc_call: InstId,
}

fn build_album_set_page_fixture(reg: PageRegistration) -> AlbumPageFixture {
    let mut m = mk_module();

    // `class MoreAlbumsDataSource { loadData() {} }`
    let (ds_ctor, ds_ctor_bb, ds_cp) =
        add_fn(&mut m, "MoreAlbumsDataSource", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        ds_ctor_bb,
        Op::Return {
            value: Some(ds_cp[2]),
        },
    );
    let (ds_load_data, ds_ld_bb, _) = add_fn(&mut m, "loadData", FunctionKind::Function, 0);
    emit_void(&mut m, ds_ld_bb, Op::Return { value: None });

    // Uninstantiated sibling `class OtherDataSource { loadData() {} }`
    let (other_ctor, other_cbb, other_cp) =
        add_fn(&mut m, "OtherDataSource", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        other_cbb,
        Op::Return {
            value: Some(other_cp[2]),
        },
    );
    let (other_load_data, other_ld_bb, _) = add_fn(&mut m, "loadData", FunctionKind::Function, 0);
    emit_void(&mut m, other_ld_bb, Op::Return { value: None });

    // `AlbumSetPage` methods: `constructor(parent, params)`, `setInitiallyProvidedValue(params)`,
    // `onPageShow()`, and custom non-lifecycle `onActive()`.
    let (page_ctor, ctor_bb, ctor_p) = add_fn(&mut m, "AlbumSetPage", FunctionKind::Constructor, 2);
    let (set_init_fn, set_init_bb, set_init_p) = add_fn(
        &mut m,
        "setInitiallyProvidedValue",
        FunctionKind::Function,
        1,
    );
    let (on_show_fn, show_bb, show_p) = add_fn(&mut m, "onPageShow", FunctionKind::Function, 0);
    let (on_active_fn, active_bb, active_p) = add_fn(&mut m, "onActive", FunctionKind::Function, 0);

    let (_, main_bb, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);

    let ds_cls_val = define_class(
        &mut m,
        main_bb,
        ds_ctor,
        None,
        &[("loadData", ds_load_data, FunctionKind::Function, false)],
    );
    let _other_cls_val = define_class(
        &mut m,
        main_bb,
        other_ctor,
        None,
        &[("loadData", other_load_data, FunctionKind::Function, false)],
    );

    let _ = emit(
        &mut m,
        main_bb,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 2,
            kind: LexEnvKind::Plain,
        },
    );
    emit_void(
        &mut m,
        main_bb,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: ds_cls_val,
            kind: LexEnvKind::Plain,
        },
    );

    let view_pu_val = try_global(&mut m, main_bb, "ViewPU");
    let page_cls_val = define_class(
        &mut m,
        main_bb,
        page_ctor,
        Some(view_pu_val),
        &[
            (
                "setInitiallyProvidedValue",
                set_init_fn,
                FunctionKind::Function,
                false,
            ),
            ("onPageShow", on_show_fn, FunctionKind::Function, false),
            ("onActive", on_active_fn, FunctionKind::Function, false),
        ],
    );
    emit_void(
        &mut m,
        main_bb,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 1,
            value: page_cls_val,
            kind: LexEnvKind::Plain,
        },
    );
    let page_proto = load_prop(&mut m, main_bb, page_cls_val, "prototype");
    attach_reactive_bridge(
        &mut m,
        main_bb,
        page_proto,
        "moreAlbums",
        "__moreAlbums",
        false,
    );

    // `AlbumSetPage::constructor(parent, params)`
    let (_, super_this) = emit_call(
        &mut m,
        ctor_bb,
        ctor_p[0],
        Some(ctor_p[2]),
        vec![ctor_p[3], ctor_p[4]],
        CallKind::Super,
    );
    let ds_ctor_ref = emit(
        &mut m,
        ctor_bb,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    let (ds_alloc_call, ds_inst) =
        emit_call(&mut m, ctor_bb, ds_ctor_ref, None, vec![], CallKind::New);
    let obs_ctor = try_global(&mut m, ctor_bb, "ObservedPropertyObjectPU");
    let prop_str = load_string(&mut m, ctor_bb, "moreAlbums");
    let (_, wrapper_inst) = emit_call(
        &mut m,
        ctor_bb,
        obs_ctor,
        None,
        vec![ds_inst, super_this, prop_str],
        CallKind::New,
    );
    store_prop(&mut m, ctor_bb, super_this, "__moreAlbums", wrapper_inst);
    let set_init_callee = load_prop(&mut m, ctor_bb, super_this, "setInitiallyProvidedValue");
    let _ = emit_call(
        &mut m,
        ctor_bb,
        set_init_callee,
        Some(super_this),
        vec![ctor_p[4]],
        CallKind::Dynamic,
    );
    emit_void(
        &mut m,
        ctor_bb,
        Op::Return {
            value: Some(super_this),
        },
    );

    // `setInitiallyProvidedValue(params)`:
    // `if (params.moreAlbums !== undefined) { this.moreAlbums = params.moreAlbums; }`
    let p_more = load_prop(&mut m, set_init_bb, set_init_p[3], "moreAlbums");
    let si_undef = load_undef(&mut m, set_init_bb);
    let cond = emit(
        &mut m,
        set_init_bb,
        Op::Compare {
            op: CmpOp::StrictNotEq,
            lhs: p_more,
            rhs: si_undef,
        },
    );
    let then_bb = add_block(&mut m, set_init_fn);
    let exit_bb = add_block(&mut m, set_init_fn);
    link(&mut m, set_init_bb, then_bb);
    link(&mut m, set_init_bb, exit_bb);
    emit_void(
        &mut m,
        set_init_bb,
        Op::CondBranch {
            cond,
            true_dest: then_bb,
            false_dest: exit_bb,
        },
    );
    store_prop(&mut m, then_bb, set_init_p[2], "moreAlbums", p_more);
    link(&mut m, then_bb, exit_bb);
    emit_void(&mut m, then_bb, Op::Branch { dest: exit_bb });
    emit_void(&mut m, exit_bb, Op::Return { value: None });

    // `onPageShow() { this.moreAlbums.loadData(); }`
    let on_page_show_more_albums_val = load_prop(&mut m, show_bb, show_p[2], "moreAlbums");
    let show_callee = load_prop(&mut m, show_bb, on_page_show_more_albums_val, "loadData");
    let (on_page_show_call, show_res) = emit_call(
        &mut m,
        show_bb,
        show_callee,
        Some(on_page_show_more_albums_val),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(
        &mut m,
        show_bb,
        Op::Return {
            value: Some(show_res),
        },
    );

    // `onActive() { this.moreAlbums.loadData(); }` (custom non-lifecycle method)
    let active_more = load_prop(&mut m, active_bb, active_p[2], "moreAlbums");
    let active_callee = load_prop(&mut m, active_bb, active_more, "loadData");
    let (on_active_call, active_res) = emit_call(
        &mut m,
        active_bb,
        active_callee,
        Some(active_more),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(
        &mut m,
        active_bb,
        Op::Return {
            value: Some(active_res),
        },
    );

    match reg {
        PageRegistration::LoadDocument => {
            let m_undef = load_undef(&mut m, main_bb);
            let m_empty = alloc_object(&mut m, main_bb);
            let (_, root_page) = emit_call(
                &mut m,
                main_bb,
                page_cls_val,
                None,
                vec![m_undef, m_empty],
                CallKind::New,
            );
            let ld_fn = try_global(&mut m, main_bb, "loadDocument");
            let _ = emit_call(
                &mut m,
                main_bb,
                ld_fn,
                None,
                vec![root_page],
                CallKind::Dynamic,
            );
        }
        PageRegistration::NamedRoute => {
            let (route_fn, route_bb, _) =
                add_fn(&mut m, "route_factory", FunctionKind::Function, 0);
            let r_cls = emit(
                &mut m,
                route_bb,
                Op::GetLexVar {
                    env: erek_ir::EnvBase::Current,
                    level: 0,
                    slot: 1,
                    kind: LexEnvKind::Plain,
                },
            );
            let r_undef = load_undef(&mut m, route_bb);
            let r_empty = alloc_object(&mut m, route_bb);
            let (_, r_page) = emit_call(
                &mut m,
                route_bb,
                r_cls,
                None,
                vec![r_undef, r_empty],
                CallKind::New,
            );
            emit_void(
                &mut m,
                route_bb,
                Op::Return {
                    value: Some(r_page),
                },
            );

            let rf_clos = make_closure(&mut m, main_bb, route_fn, 0);
            let rnr_fn = try_global(&mut m, main_bb, "registerNamedRoute");
            let _ = emit_call(
                &mut m,
                main_bb,
                rnr_fn,
                None,
                vec![rf_clos],
                CallKind::Dynamic,
            );
        }
        PageRegistration::EscapeToGlobal => {
            let exp_sym = intern(&mut m, "ExportedPage");
            emit_void(
                &mut m,
                main_bb,
                Op::StoreGlobal {
                    name: exp_sym,
                    value: page_cls_val,
                },
            );
        }
    }
    emit_void(&mut m, main_bb, Op::Return { value: None });

    AlbumPageFixture {
        module: m,
        ds_load_data,
        other_load_data,
        on_show_fn,
        on_page_show_call,
        on_active_call,
        on_page_show_more_albums_val,
        ds_alloc_call,
    }
}

#[test]
fn album_set_page_view_pu_state_resolves_in_pta_and_closed_dispatch() {
    for reg in [PageRegistration::LoadDocument, PageRegistration::NamedRoute] {
        let fix = build_album_set_page_fixture(reg);
        let entry = EntryModel::build(&fix.module, None);
        let m = entry.active_module(&fix.module);
        let harness = entry.harness_func;
        let links_val = ModuleLinkTable::build_with_harness(m, harness);
        let links = &links_val;

        // 1. Base CallGraph + CHA + ArkUiPropertyIndex discovers candidate `loadData`.
        let base_cg = CallGraph::build_with_links(m, links);
        for call_iid in [fix.on_page_show_call, fix.on_active_call] {
            let edge = base_cg.edge_at(call_iid).expect("call edge exists");
            let CallTargets::Resolved(ts) = &edge.targets else {
                panic!("expected CHA + ArkUiPropertyIndex to find MoreAlbumsDataSource::loadData");
            };
            assert!(ts.contains(&fix.ds_load_data));
            assert!(!ts.contains(&fix.other_load_data));
        }

        // 2. ClosedDispatchIndex + CallGraph::refine_with_closed_dispatch certifies BOTH
        //    `onPageShow()` and custom `onActive()` with `resolution_complete == true`.
        let closed =
            ClosedDispatchIndex::build_default(m, links, &base_cg, &NoAliasOracle, harness);
        let refined_cg = CallGraph::refine_with_closed_dispatch(m, links, &base_cg, &closed);
        for call_iid in [fix.on_page_show_call, fix.on_active_call] {
            assert!(closed.is_call_closed(call_iid));
            let edge = refined_cg.edge_at(call_iid).unwrap();
            assert_eq!(edge.targets, CallTargets::Resolved(vec![fix.ds_load_data]));
            assert!(edge.resolution_complete);
        }

        // 3. Whole-module Rung-2 PTA resolves BOTH `onPageShow()` and `onActive()` with
        //    `resolution_complete == true`, and `Rung2AliasOracle` resolves `this.moreAlbums`
        //    with `has_unknown == false`.
        let cfg = PtaConfig {
            harness_func: harness,
            ..PtaConfig::default()
        };
        let (pta_cg, tables, stats) =
            analyze_with_links_and_roots(m, links, &base_cg, &cfg, None).into_parts();
        assert!(!stats.capped);
        for call_iid in [fix.on_page_show_call, fix.on_active_call] {
            let edge = pta_cg.edge_at(call_iid).unwrap();
            assert_eq!(edge.targets, CallTargets::Resolved(vec![fix.ds_load_data]));
            assert!(edge.resolution_complete);
        }
        let oracle = Rung2AliasOracle::new(m, tables, stats);
        let q = oracle.query(fix.on_page_show_more_albums_val, fix.on_page_show_call);
        assert!(!q.has_unknown);
        assert_eq!(q.sites.iter().collect::<Vec<_>>(), vec![fix.ds_alloc_call]);

        // 4. Root-sliced `PtaSession` from `entry.entry_funcs + onPageShow` resolves `onPageShow()`.
        let mut roots: Vec<FuncId> = entry.entry_funcs.clone();
        roots.push(fix.on_show_fn);
        let mut session = PtaSession::new(m, links, &base_cg, &cfg);
        session.expand_roots(Some(&roots));
        let sliced_out = session.finish();
        let show_edge = sliced_out.graph().edge_at(fix.on_page_show_call).unwrap();
        assert_eq!(
            show_edge.targets,
            CallTargets::Resolved(vec![fix.ds_load_data])
        );
        assert!(show_edge.resolution_complete);
    }

    // 5. Escaped `ViewPU` (`globalThis.ExportedPage = AlbumSetPage`) opens `params` in
    //    `setInitiallyProvidedValue(params)`, so `this.moreAlbums` stays open.
    let esc_fix = build_album_set_page_fixture(PageRegistration::EscapeToGlobal);
    let esc_entry = EntryModel::build(&esc_fix.module, None);
    let em = esc_entry.active_module(&esc_fix.module);
    let eharness = esc_entry.harness_func;
    let elinks_val = ModuleLinkTable::build_with_harness(em, eharness);
    let elinks = &elinks_val;
    let ebase = CallGraph::build_with_links(em, elinks);
    let eclosed = ClosedDispatchIndex::build_default(em, elinks, &ebase, &NoAliasOracle, eharness);
    assert!(!eclosed.is_call_closed(esc_fix.on_page_show_call));
    assert!(!eclosed.is_call_closed(esc_fix.on_active_call));

    let ecfg = PtaConfig {
        harness_func: eharness,
        ..PtaConfig::default()
    };
    let (ep_cg, etables, estats) =
        analyze_with_links_and_roots(em, elinks, &ebase, &ecfg, None).into_parts();
    assert!(
        !ep_cg
            .edge_at(esc_fix.on_page_show_call)
            .unwrap()
            .resolution_complete
    );
    assert!(
        !ep_cg
            .edge_at(esc_fix.on_active_call)
            .unwrap()
            .resolution_complete
    );
    let eoracle = Rung2AliasOracle::new(em, etables, estats);
    assert!(
        eoracle
            .query(
                esc_fix.on_page_show_more_albums_val,
                esc_fix.on_page_show_call
            )
            .has_unknown
    );
}

#[test]
fn arkui_provide_consume_and_storage_link_soundness() {
    let mut m = mk_module();

    let (ds_ctor, ds_cbb, ds_cp) = add_fn(&mut m, "AlbumSrc", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        ds_cbb,
        Op::Return {
            value: Some(ds_cp[2]),
        },
    );
    let (ds_load, ds_lbb, _) = add_fn(&mut m, "loadData", FunctionKind::Function, 0);
    emit_void(&mut m, ds_lbb, Op::Return { value: None });

    let (parent_ctor, p_cbb, p_cp) = add_fn(&mut m, "ParentView", FunctionKind::Constructor, 2);
    let (child_ctor, c_cbb, c_cp) = add_fn(&mut m, "ChildView", FunctionKind::Constructor, 2);
    let (child_show, cs_bb, cs_p) = add_fn(&mut m, "onPageShow", FunctionKind::Function, 0);
    let (_, main_bb, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);

    let ds_cls = define_class(
        &mut m,
        main_bb,
        ds_ctor,
        None,
        &[("loadData", ds_load, FunctionKind::Function, false)],
    );
    let _ = emit(
        &mut m,
        main_bb,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
    );
    emit_void(
        &mut m,
        main_bb,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: ds_cls,
            kind: LexEnvKind::Plain,
        },
    );

    let vpu = try_global(&mut m, main_bb, "ViewPU");
    let _parent_cls = define_class(&mut m, main_bb, parent_ctor, Some(vpu), &[]);
    let child_cls = define_class(
        &mut m,
        main_bb,
        child_ctor,
        Some(vpu),
        &[("onPageShow", child_show, FunctionKind::Function, false)],
    );
    let child_proto = load_prop(&mut m, main_bb, child_cls, "prototype");
    attach_reactive_bridge(
        &mut m,
        main_bb,
        child_proto,
        "consumed",
        "__consumed",
        false,
    );
    attach_reactive_bridge(&mut m, main_bb, child_proto, "missing", "__missing", false);
    attach_reactive_bridge(&mut m, main_bb, child_proto, "storage", "__storage", false);

    // ParentView constructor: `@Provide("albumSrc") src = new AlbumSrc()`
    let (_, p_this) = emit_call(
        &mut m,
        p_cbb,
        p_cp[0],
        Some(p_cp[2]),
        vec![p_cp[3], p_cp[4]],
        CallKind::Super,
    );
    let p_ds_cls = emit(
        &mut m,
        p_cbb,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    let (prov_ds_alloc, p_ds_inst) =
        emit_call(&mut m, p_cbb, p_ds_cls, None, vec![], CallKind::New);
    let obs_ctor = try_global(&mut m, p_cbb, "ObservedPropertyObjectPU");
    let p_name = load_string(&mut m, p_cbb, "src");
    let (_, p_wrapper) = emit_call(
        &mut m,
        p_cbb,
        obs_ctor,
        None,
        vec![p_ds_inst, p_this, p_name],
        CallKind::New,
    );
    store_prop(&mut m, p_cbb, p_this, "__src", p_wrapper);
    let add_prov_fn = load_prop(&mut m, p_cbb, p_this, "addProvidedVar");
    let alias_str = load_string(&mut m, p_cbb, "albumSrc");
    let _ = emit_call(
        &mut m,
        p_cbb,
        add_prov_fn,
        Some(p_this),
        vec![alias_str, p_wrapper],
        CallKind::Dynamic,
    );
    emit_void(
        &mut m,
        p_cbb,
        Op::Return {
            value: Some(p_this),
        },
    );

    // ChildView constructor: initializeConsume("albumSrc"), initializeConsume("missing"),
    // and createLocalStorageLink("shared", new AlbumSrc(), "storage")
    let (_, c_this) = emit_call(
        &mut m,
        c_cbb,
        c_cp[0],
        Some(c_cp[2]),
        vec![c_cp[3], c_cp[4]],
        CallKind::Super,
    );
    let ic_fn1 = load_prop(&mut m, c_cbb, c_this, "initializeConsume");
    let a1 = load_string(&mut m, c_cbb, "albumSrc");
    let pn1 = load_string(&mut m, c_cbb, "consumed");
    let (_, w_cons) = emit_call(
        &mut m,
        c_cbb,
        ic_fn1,
        Some(c_this),
        vec![a1, pn1],
        CallKind::Dynamic,
    );
    store_prop(&mut m, c_cbb, c_this, "__consumed", w_cons);

    let ic_fn2 = load_prop(&mut m, c_cbb, c_this, "initializeConsume");
    let a2 = load_string(&mut m, c_cbb, "missing");
    let pn2 = load_string(&mut m, c_cbb, "missing");
    let (_, w_miss) = emit_call(
        &mut m,
        c_cbb,
        ic_fn2,
        Some(c_this),
        vec![a2, pn2],
        CallKind::Dynamic,
    );
    store_prop(&mut m, c_cbb, c_this, "__missing", w_miss);

    let c_ds_cls = emit(
        &mut m,
        c_cbb,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    let (st_default_alloc, st_default) =
        emit_call(&mut m, c_cbb, c_ds_cls, None, vec![], CallKind::New);
    let st_fn = load_prop(&mut m, c_cbb, c_this, "createLocalStorageLink");
    let skey = load_string(&mut m, c_cbb, "shared");
    let spn = load_string(&mut m, c_cbb, "storage");
    let (st_call_iid, w_stor) = emit_call(
        &mut m,
        c_cbb,
        st_fn,
        Some(c_this),
        vec![skey, st_default, spn],
        CallKind::Dynamic,
    );
    store_prop(&mut m, c_cbb, c_this, "__storage", w_stor);
    emit_void(
        &mut m,
        c_cbb,
        Op::Return {
            value: Some(c_this),
        },
    );

    // ChildView::onPageShow calls loadData() on `this.consumed`, `this.missing`, `this.storage`
    let v_cons = load_prop(&mut m, cs_bb, cs_p[2], "consumed");
    let cal_cons = load_prop(&mut m, cs_bb, v_cons, "loadData");
    let (call_cons, _) = emit_call(
        &mut m,
        cs_bb,
        cal_cons,
        Some(v_cons),
        vec![],
        CallKind::Dynamic,
    );

    let v_miss = load_prop(&mut m, cs_bb, cs_p[2], "missing");
    let cal_miss = load_prop(&mut m, cs_bb, v_miss, "loadData");
    let (call_miss, _) = emit_call(
        &mut m,
        cs_bb,
        cal_miss,
        Some(v_miss),
        vec![],
        CallKind::Dynamic,
    );

    let v_stor = load_prop(&mut m, cs_bb, cs_p[2], "storage");
    let cal_stor = load_prop(&mut m, cs_bb, v_stor, "loadData");
    let (call_stor, r_stor) = emit_call(
        &mut m,
        cs_bb,
        cal_stor,
        Some(v_stor),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(
        &mut m,
        cs_bb,
        Op::Return {
            value: Some(r_stor),
        },
    );
    emit_void(&mut m, main_bb, Op::Return { value: None });

    let entry = EntryModel::build(&m, None);
    let em = entry.active_module(&m);
    let harness = entry.harness_func;
    let links_val = ModuleLinkTable::build_with_harness(em, harness);
    let links = &links_val;

    let arkui_idx = ArkUiPropertyIndex::build(em, links);
    assert_eq!(
        arkui_idx.wrapper_kind(st_call_iid),
        Some(ArkUiWrapperKind::StorageBacked)
    );

    let base_cg = CallGraph::build_with_links(em, links);
    let closed = ClosedDispatchIndex::build_default(em, links, &base_cg, &NoAliasOracle, harness);
    let ref_cg = CallGraph::refine_with_closed_dispatch(em, links, &base_cg, &closed);

    assert!(ref_cg.edge_at(call_cons).unwrap().resolution_complete);
    assert_eq!(
        ref_cg.edge_at(call_cons).unwrap().targets,
        CallTargets::Resolved(vec![ds_load])
    );
    assert!(!ref_cg.edge_at(call_miss).unwrap().resolution_complete);
    assert!(!ref_cg.edge_at(call_stor).unwrap().resolution_complete);

    let cfg = PtaConfig {
        harness_func: harness,
        ..PtaConfig::default()
    };
    let (pta_cg, tables, stats) =
        analyze_with_links_and_roots(em, links, &base_cg, &cfg, None).into_parts();
    assert!(pta_cg.edge_at(call_cons).unwrap().resolution_complete);
    assert!(!pta_cg.edge_at(call_miss).unwrap().resolution_complete);
    assert!(pta_cg.edge_at(call_stor).unwrap().resolution_complete);

    let oracle = Rung2AliasOracle::new(em, tables, stats);
    let q_cons = oracle.query(v_cons, call_cons);
    assert!(!q_cons.has_unknown);
    assert_eq!(q_cons.sites.iter().collect::<Vec<_>>(), vec![prov_ds_alloc]);
    assert!(oracle.query(v_miss, call_miss).has_unknown);
    let q_stor = oracle.query(v_stor, call_stor);
    assert!(!q_stor.has_unknown);
    assert_eq!(
        q_stor.sites.iter().collect::<Vec<_>>(),
        vec![st_default_alloc]
    );
}

#[test]
fn arkui_nesed_object_link_get_raw_object_and_two_way_link() {
    let mut m = mk_module();

    let (ctor_a, cbb_a, cp_a) = add_fn(&mut m, "ItemA", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        cbb_a,
        Op::Return {
            value: Some(cp_a[2]),
        },
    );
    let (render_a, rbb_a, _) = add_fn(&mut m, "renderItem", FunctionKind::Function, 0);
    emit_void(&mut m, rbb_a, Op::Return { value: None });

    let (ctor_b, cbb_b, cp_b) = add_fn(&mut m, "ItemB", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        cbb_b,
        Op::Return {
            value: Some(cp_b[2]),
        },
    );
    let (render_b, rbb_b, _) = add_fn(&mut m, "renderItem", FunctionKind::Function, 0);
    emit_void(&mut m, rbb_b, Op::Return { value: None });

    let (obj_child_ctor, oc_cbb, oc_cp) =
        add_fn(&mut m, "ObjLinkChild", FunctionKind::Constructor, 2);
    let (obj_child_build, oc_bbb, oc_bp) = add_fn(&mut m, "build", FunctionKind::Function, 0);

    let (link_child_ctor, lc_cbb, lc_cp) =
        add_fn(&mut m, "TwoWayChild", FunctionKind::Constructor, 2);
    let (link_child_build, lc_bbb, lc_bp) = add_fn(&mut m, "build", FunctionKind::Function, 0);

    let (parent_ctor, p_cbb, p_cp) = add_fn(&mut m, "ParentView", FunctionKind::Constructor, 2);
    let (parent_init_render, pir_bb, pir_p) =
        add_fn(&mut m, "initialRender", FunctionKind::Function, 0);
    let (parent_show, ps_bb, ps_p) = add_fn(&mut m, "onPageShow", FunctionKind::Function, 0);

    let (_, main_bb, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);
    let raw_cls_a = define_class(
        &mut m,
        main_bb,
        ctor_a,
        None,
        &[("renderItem", render_a, FunctionKind::Function, false)],
    );
    let obs_dec_fn = try_global(&mut m, main_bb, "Observed");
    let (_, dec_cls_a) = emit_call(
        &mut m,
        main_bb,
        obs_dec_fn,
        None,
        vec![raw_cls_a],
        CallKind::Dynamic,
    );
    let raw_cls_b = define_class(
        &mut m,
        main_bb,
        ctor_b,
        None,
        &[("renderItem", render_b, FunctionKind::Function, false)],
    );

    let _ = emit(
        &mut m,
        main_bb,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 4,
            kind: LexEnvKind::Plain,
        },
    );
    for (slot, val) in [(0, dec_cls_a), (1, raw_cls_b)] {
        emit_void(
            &mut m,
            main_bb,
            Op::PutLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot,
                value: val,
                kind: LexEnvKind::Plain,
            },
        );
    }

    let vpu = try_global(&mut m, main_bb, "ViewPU");
    let oc_cls = define_class(
        &mut m,
        main_bb,
        obj_child_ctor,
        Some(vpu),
        &[("build", obj_child_build, FunctionKind::Function, false)],
    );
    let lc_cls = define_class(
        &mut m,
        main_bb,
        link_child_ctor,
        Some(vpu),
        &[("build", link_child_build, FunctionKind::Function, false)],
    );
    let p_cls = define_class(
        &mut m,
        main_bb,
        parent_ctor,
        Some(vpu),
        &[
            (
                "initialRender",
                parent_init_render,
                FunctionKind::Function,
                false,
            ),
            ("onPageShow", parent_show, FunctionKind::Function, false),
        ],
    );
    for (slot, val) in [(2, oc_cls), (3, lc_cls)] {
        emit_void(
            &mut m,
            main_bb,
            Op::PutLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot,
                value: val,
                kind: LexEnvKind::Plain,
            },
        );
    }

    let oc_proto = load_prop(&mut m, main_bb, oc_cls, "prototype");
    attach_reactive_bridge(&mut m, main_bb, oc_proto, "objItem", "__objItem", true);
    let lc_proto = load_prop(&mut m, main_bb, lc_cls, "prototype");
    attach_reactive_bridge(&mut m, main_bb, lc_proto, "linkItem", "__linkItem", false);
    let p_proto = load_prop(&mut m, main_bb, p_cls, "prototype");
    attach_reactive_bridge(&mut m, main_bb, p_proto, "stateItem", "__stateItem", false);

    // ObjLinkChild constructor (`SynchedPropertyNesedObjectPU` — ets_loader spelling!)
    let (_, oc_this) = emit_call(
        &mut m,
        oc_cbb,
        oc_cp[0],
        Some(oc_cp[2]),
        vec![oc_cp[3], oc_cp[4]],
        CallKind::Super,
    );
    let oc_init = load_prop(&mut m, oc_cbb, oc_cp[4], "objItem");
    let nesed_ctor = try_global(&mut m, oc_cbb, "SynchedPropertyNesedObjectPU");
    let oc_pn = load_string(&mut m, oc_cbb, "objItem");
    let (nesed_call_iid, oc_w) = emit_call(
        &mut m,
        oc_cbb,
        nesed_ctor,
        None,
        vec![oc_init, oc_this, oc_pn],
        CallKind::New,
    );
    store_prop(&mut m, oc_cbb, oc_this, "__objItem", oc_w);
    emit_void(
        &mut m,
        oc_cbb,
        Op::Return {
            value: Some(oc_this),
        },
    );

    let oc_val = load_prop(&mut m, oc_bbb, oc_bp[2], "objItem");
    let oc_cal = load_prop(&mut m, oc_bbb, oc_val, "renderItem");
    let (oc_render_call, oc_res) = emit_call(
        &mut m,
        oc_bbb,
        oc_cal,
        Some(oc_val),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(
        &mut m,
        oc_bbb,
        Op::Return {
            value: Some(oc_res),
        },
    );

    // TwoWayChild constructor (`SynchedPropertyObjectTwoWayPU`) + `this.linkItem = new ItemB()`
    let (_, lc_this) = emit_call(
        &mut m,
        lc_cbb,
        lc_cp[0],
        Some(lc_cp[2]),
        vec![lc_cp[3], lc_cp[4]],
        CallKind::Super,
    );
    let lc_init = load_prop(&mut m, lc_cbb, lc_cp[4], "linkItem");
    let tw_ctor = try_global(&mut m, lc_cbb, "SynchedPropertyObjectTwoWayPU");
    let lc_pn = load_string(&mut m, lc_cbb, "linkItem");
    let (_, lc_w) = emit_call(
        &mut m,
        lc_cbb,
        tw_ctor,
        None,
        vec![lc_init, lc_this, lc_pn],
        CallKind::New,
    );
    store_prop(&mut m, lc_cbb, lc_this, "__linkItem", lc_w);
    emit_void(
        &mut m,
        lc_cbb,
        Op::Return {
            value: Some(lc_this),
        },
    );

    let b_cls_ref = emit(
        &mut m,
        lc_bbb,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 1,
            kind: LexEnvKind::Plain,
        },
    );
    let (_, new_b) = emit_call(&mut m, lc_bbb, b_cls_ref, None, vec![], CallKind::New);
    store_prop(&mut m, lc_bbb, lc_bp[2], "linkItem", new_b);
    emit_void(&mut m, lc_bbb, Op::Return { value: None });

    // ParentView constructor + initialRender + onPageShow
    let (_, p_this) = emit_call(
        &mut m,
        p_cbb,
        p_cp[0],
        Some(p_cp[2]),
        vec![p_cp[3], p_cp[4]],
        CallKind::Super,
    );
    let a_cls_ref = emit(
        &mut m,
        p_cbb,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    let (_, new_a) = emit_call(&mut m, p_cbb, a_cls_ref, None, vec![], CallKind::New);
    let obs_ctor = try_global(&mut m, p_cbb, "ObservedPropertyObjectPU");
    let st_pn = load_string(&mut m, p_cbb, "stateItem");
    let (_, st_w) = emit_call(
        &mut m,
        p_cbb,
        obs_ctor,
        None,
        vec![new_a, p_this, st_pn],
        CallKind::New,
    );
    store_prop(&mut m, p_cbb, p_this, "__stateItem", st_w);
    emit_void(
        &mut m,
        p_cbb,
        Op::Return {
            value: Some(p_this),
        },
    );

    let p_state_val = load_prop(&mut m, pir_bb, pir_p[2], "stateItem");
    let p_oc_params = alloc_object(&mut m, pir_bb);
    store_prop(&mut m, pir_bb, p_oc_params, "objItem", p_state_val);
    let oc_cls_ref = emit(
        &mut m,
        pir_bb,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 2,
            kind: LexEnvKind::Plain,
        },
    );
    let _ = emit_call(
        &mut m,
        pir_bb,
        oc_cls_ref,
        None,
        vec![pir_p[2], p_oc_params],
        CallKind::New,
    );

    let p_state_wrapper = load_prop(&mut m, pir_bb, pir_p[2], "__stateItem");
    let p_lc_params = alloc_object(&mut m, pir_bb);
    store_prop(&mut m, pir_bb, p_lc_params, "linkItem", p_state_wrapper);
    let lc_cls_ref = emit(
        &mut m,
        pir_bb,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 3,
            kind: LexEnvKind::Plain,
        },
    );
    let _ = emit_call(
        &mut m,
        pir_bb,
        lc_cls_ref,
        None,
        vec![pir_p[2], p_lc_params],
        CallKind::New,
    );
    emit_void(&mut m, pir_bb, Op::Return { value: None });

    let ps_val = load_prop(&mut m, ps_bb, ps_p[2], "stateItem");
    let ps_cal = load_prop(&mut m, ps_bb, ps_val, "renderItem");
    let (parent_render_call, ps_res) = emit_call(
        &mut m,
        ps_bb,
        ps_cal,
        Some(ps_val),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(
        &mut m,
        ps_bb,
        Op::Return {
            value: Some(ps_res),
        },
    );
    emit_void(&mut m, main_bb, Op::Return { value: None });

    let entry = EntryModel::build(&m, None);
    let em = entry.active_module(&m);
    let harness = entry.harness_func;
    let links_val = ModuleLinkTable::build_with_harness(em, harness);
    let links = &links_val;

    let arkui_idx = ArkUiPropertyIndex::build(em, links);
    assert_eq!(
        arkui_idx.wrapper_kind(nesed_call_iid),
        Some(ArkUiWrapperKind::SynchedObjectLink)
    );

    let mut expected = vec![render_a, render_b];
    expected.sort();

    let base_cg = CallGraph::build_with_links(em, links);
    let closed = ClosedDispatchIndex::build_default(em, links, &base_cg, &NoAliasOracle, harness);
    let ref_cg = CallGraph::refine_with_closed_dispatch(em, links, &base_cg, &closed);
    for call_iid in [parent_render_call, oc_render_call] {
        let edge = ref_cg.edge_at(call_iid).unwrap();
        assert_eq!(edge.targets, CallTargets::Resolved(expected.clone()));
        assert!(edge.resolution_complete);
    }

    let cfg = PtaConfig {
        harness_func: harness,
        ..PtaConfig::default()
    };
    let (pta_cg, _, _) = analyze_with_links_and_roots(em, links, &base_cg, &cfg, None).into_parts();
    for call_iid in [parent_render_call, oc_render_call] {
        let edge = pta_cg.edge_at(call_iid).unwrap();
        assert_eq!(edge.targets, CallTargets::Resolved(expected.clone()));
        assert!(edge.resolution_complete);
    }
}

#[test]
fn setter_multi_target_prototype_mutation_and_apply_soundness() {
    // Part A: Setter writing `{ DataSourceA, DataSourceB }` vs prototype mutation.
    for mutate_proto in [false, true] {
        let mut m = mk_module();
        let (ctor_a, cb_a, cp_a) = add_fn(&mut m, "DataSourceA", FunctionKind::Constructor, 0);
        emit_void(
            &mut m,
            cb_a,
            Op::Return {
                value: Some(cp_a[2]),
            },
        );
        let (load_a, lb_a, _) = add_fn(&mut m, "loadData", FunctionKind::Function, 0);
        emit_void(&mut m, lb_a, Op::Return { value: None });

        let (ctor_b, cb_b, cp_b) = add_fn(&mut m, "DataSourceB", FunctionKind::Constructor, 0);
        emit_void(
            &mut m,
            cb_b,
            Op::Return {
                value: Some(cp_b[2]),
            },
        );
        let (load_b, lb_b, _) = add_fn(&mut m, "loadData", FunctionKind::Function, 0);
        emit_void(&mut m, lb_b, Op::Return { value: None });

        let (page_ctor, p_cb, p_cp) = add_fn(&mut m, "Page", FunctionKind::Constructor, 2);
        let (page_swap, sw_bb, sw_p) = add_fn(&mut m, "aboutToAppear", FunctionKind::Function, 0);
        let (page_show, sh_bb, sh_p) = add_fn(&mut m, "onPageShow", FunctionKind::Function, 0);
        let (_, main_bb, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);

        let cls_a = define_class(
            &mut m,
            main_bb,
            ctor_a,
            None,
            &[("loadData", load_a, FunctionKind::Function, false)],
        );
        let cls_b = define_class(
            &mut m,
            main_bb,
            ctor_b,
            None,
            &[("loadData", load_b, FunctionKind::Function, false)],
        );
        let _ = emit(
            &mut m,
            main_bb,
            Op::NewLexEnv {
                parent: erek_ir::EnvBase::Current,
                num_vars: 2,
                kind: LexEnvKind::Plain,
            },
        );
        for (slot, val) in [(0, cls_a), (1, cls_b)] {
            emit_void(
                &mut m,
                main_bb,
                Op::PutLexVar {
                    env: erek_ir::EnvBase::Current,
                    level: 0,
                    slot,
                    value: val,
                    kind: LexEnvKind::Plain,
                },
            );
        }

        let vpu = try_global(&mut m, main_bb, "ViewPU");
        let page_cls = define_class(
            &mut m,
            main_bb,
            page_ctor,
            Some(vpu),
            &[
                ("aboutToAppear", page_swap, FunctionKind::Function, false),
                ("onPageShow", page_show, FunctionKind::Function, false),
            ],
        );
        let page_proto = load_prop(&mut m, main_bb, page_cls, "prototype");
        attach_reactive_bridge(
            &mut m,
            main_bb,
            page_proto,
            "moreAlbums",
            "__moreAlbums",
            false,
        );

        if mutate_proto {
            let obj_glob = try_global(&mut m, main_bb, "Object");
            let def_fn = load_prop(&mut m, main_bb, obj_glob, "defineProperty");
            let key_s = load_string(&mut m, main_bb, "moreAlbums");
            let desc = alloc_object(&mut m, main_bb);
            let _ = emit_call(
                &mut m,
                main_bb,
                def_fn,
                Some(obj_glob),
                vec![page_proto, key_s, desc],
                CallKind::Dynamic,
            );
        }

        let (_, p_this) = emit_call(
            &mut m,
            p_cb,
            p_cp[0],
            Some(p_cp[2]),
            vec![p_cp[3], p_cp[4]],
            CallKind::Super,
        );
        let a_ref = emit(
            &mut m,
            p_cb,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                kind: LexEnvKind::Plain,
            },
        );
        let (_, inst_a) = emit_call(&mut m, p_cb, a_ref, None, vec![], CallKind::New);
        let obs_ctor = try_global(&mut m, p_cb, "ObservedPropertyObjectPU");
        let pn = load_string(&mut m, p_cb, "moreAlbums");
        let (_, w_inst) = emit_call(
            &mut m,
            p_cb,
            obs_ctor,
            None,
            vec![inst_a, p_this, pn],
            CallKind::New,
        );
        store_prop(&mut m, p_cb, p_this, "__moreAlbums", w_inst);
        emit_void(
            &mut m,
            p_cb,
            Op::Return {
                value: Some(p_this),
            },
        );

        let b_ref = emit(
            &mut m,
            sw_bb,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 1,
                kind: LexEnvKind::Plain,
            },
        );
        let (_, inst_b) = emit_call(&mut m, sw_bb, b_ref, None, vec![], CallKind::New);
        store_prop(&mut m, sw_bb, sw_p[2], "moreAlbums", inst_b);
        emit_void(&mut m, sw_bb, Op::Return { value: None });

        let sh_more = load_prop(&mut m, sh_bb, sh_p[2], "moreAlbums");
        let sh_cal = load_prop(&mut m, sh_bb, sh_more, "loadData");
        let (show_call, sh_res) = emit_call(
            &mut m,
            sh_bb,
            sh_cal,
            Some(sh_more),
            vec![],
            CallKind::Dynamic,
        );
        emit_void(
            &mut m,
            sh_bb,
            Op::Return {
                value: Some(sh_res),
            },
        );
        emit_void(&mut m, main_bb, Op::Return { value: None });

        let entry = EntryModel::build(&m, None);
        let em = entry.active_module(&m);
        let harness = entry.harness_func;
        let links_val = ModuleLinkTable::build_with_harness(em, harness);
        let links = &links_val;
        let base_cg = CallGraph::build_with_links(em, links);
        let closed =
            ClosedDispatchIndex::build_default(em, links, &base_cg, &NoAliasOracle, harness);
        let ref_cg = CallGraph::refine_with_closed_dispatch(em, links, &base_cg, &closed);

        let mut expected = vec![load_a, load_b];
        expected.sort();

        if !mutate_proto {
            let edge = ref_cg.edge_at(show_call).unwrap();
            assert_eq!(edge.targets, CallTargets::Resolved(expected.clone()));
            assert!(edge.resolution_complete);

            let cfg = PtaConfig {
                harness_func: harness,
                ..PtaConfig::default()
            };
            let (pta_cg, _, _) =
                analyze_with_links_and_roots(em, links, &base_cg, &cfg, None).into_parts();
            let p_edge = pta_cg.edge_at(show_call).unwrap();
            assert_eq!(p_edge.targets, CallTargets::Resolved(expected));
            assert!(p_edge.resolution_complete);
        } else {
            assert!(!closed.is_call_closed(show_call));
            assert!(!ref_cg.edge_at(show_call).unwrap().resolution_complete);
        }
    }

    // Part B: Closed vs rebound `CallKind::Apply` (`#97(b)`):
    // - Matching receiver (`m.apply(boxInst, args)`) certifies `Apply` closed AND keeps `this` inside `m` closed.
    // - Rebound receiver (`m.apply(wrongObj, args)`) refuses to certify `Apply` AND marks `method_this_open`
    //   so `this.svc.ping()` inside `m` is NOT unsoundly certified closed!
    for rebound_this in [false, true] {
        let mut m = mk_module();
        let (svc_ctor, sc_bb, sc_p) = add_fn(&mut m, "Svc", FunctionKind::Constructor, 0);
        emit_void(
            &mut m,
            sc_bb,
            Op::Return {
                value: Some(sc_p[2]),
            },
        );
        let (svc_ping, sp_bb, _) = add_fn(&mut m, "ping", FunctionKind::Function, 0);
        emit_void(&mut m, sp_bb, Op::Return { value: None });

        let (box_ctor, bc_bb, bc_p) = add_fn(&mut m, "Box", FunctionKind::Constructor, 1);
        store_prop(&mut m, bc_bb, bc_p[2], "svc", bc_p[3]);
        emit_void(
            &mut m,
            bc_bb,
            Op::Return {
                value: Some(bc_p[2]),
            },
        );

        let (box_run, br_bb, br_p) = add_fn(&mut m, "run", FunctionKind::Function, 0);
        let run_svc = load_prop(&mut m, br_bb, br_p[2], "svc");
        let run_cal = load_prop(&mut m, br_bb, run_svc, "ping");
        let (inner_ping_call, run_res) = emit_call(
            &mut m,
            br_bb,
            run_cal,
            Some(run_svc),
            vec![],
            CallKind::Dynamic,
        );
        emit_void(
            &mut m,
            br_bb,
            Op::Return {
                value: Some(run_res),
            },
        );

        let (_, main_bb, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);
        let svc_cls = define_class(
            &mut m,
            main_bb,
            svc_ctor,
            None,
            &[("ping", svc_ping, FunctionKind::Function, false)],
        );
        let box_cls = define_class(
            &mut m,
            main_bb,
            box_ctor,
            None,
            &[("run", box_run, FunctionKind::Function, false)],
        );
        let (_, svc_inst) = emit_call(&mut m, main_bb, svc_cls, None, vec![], CallKind::New);
        let (_, box_inst) = emit_call(
            &mut m,
            main_bb,
            box_cls,
            None,
            vec![svc_inst],
            CallKind::New,
        );
        let fn_val = load_prop(&mut m, main_bb, box_inst, "run");
        let apply_this = if rebound_this {
            alloc_object(&mut m, main_bb)
        } else {
            box_inst
        };
        let args_arr = alloc_array(&mut m, main_bb);
        let (apply_call, _) = emit_call(
            &mut m,
            main_bb,
            fn_val,
            Some(apply_this),
            vec![args_arr],
            CallKind::Apply,
        );
        emit_void(&mut m, main_bb, Op::Return { value: None });

        let links = ModuleLinkTable::build(&m);
        let base_cg = CallGraph::build_with_links(&m, &links);
        let closed = ClosedDispatchIndex::build_default(&m, &links, &base_cg, &NoAliasOracle, None);
        let ref_cg = CallGraph::refine_with_closed_dispatch(&m, &links, &base_cg, &closed);

        if !rebound_this {
            assert!(closed.is_call_closed(apply_call));
            assert!(closed.is_call_closed(inner_ping_call));
            assert!(ref_cg.edge_at(apply_call).unwrap().resolution_complete);
            assert!(ref_cg.edge_at(inner_ping_call).unwrap().resolution_complete);
        } else {
            assert!(!closed.is_call_closed(apply_call));
            assert!(!closed.is_call_closed(inner_ping_call));
            assert!(!ref_cg.edge_at(inner_ping_call).unwrap().resolution_complete);
        }
    }
}

#[test]
fn instance_escape_via_unresolved_call_field_store_or_lex_put_unseals_class_inst() {
    // Regression test for `S2`: when the module has an instance mutator, escaping `new Victim()`
    // through (0) an unresolved callback `cb(v)`, (1) a field store `holder.v = v`, or
    // (2) a lexical store `PutLexVar(v)` MUST unseal `Victim` instances, whereas (3) passing
    // `v` only to clean `console.log(v)` keeps `v.ping()` certified closed!
    for mode in 0..4u8 {
        let mut m = mk_module();
        let (mut_fn, mut_bb, mut_p) = add_fn(&mut m, "mutator", FunctionKind::Function, 3);
        emit_void(
            &mut m,
            mut_bb,
            Op::StorePropDyn {
                object: mut_p[3],
                key: mut_p[4],
                value: mut_p[5],
            },
        );
        emit_void(&mut m, mut_bb, Op::Return { value: None });

        let (v_ctor, vc_bb, vc_p) = add_fn(&mut m, "Victim", FunctionKind::Constructor, 0);
        emit_void(
            &mut m,
            vc_bb,
            Op::Return {
                value: Some(vc_p[2]),
            },
        );
        let (v_ping, vp_bb, _) = add_fn(&mut m, "ping", FunctionKind::Function, 0);
        emit_void(&mut m, vp_bb, Op::Return { value: None });

        let (_, main_bb, main_p) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 2);
        let _ = load_method_ref(&mut m, main_bb, mut_fn);
        let _ = emit(
            &mut m,
            main_bb,
            Op::NewLexEnv {
                parent: erek_ir::EnvBase::Current,
                num_vars: 2,
                kind: LexEnvKind::Plain,
            },
        );
        let v_cls = define_class(
            &mut m,
            main_bb,
            v_ctor,
            None,
            &[("ping", v_ping, FunctionKind::Function, false)],
        );
        let (_, v_inst) = emit_call(&mut m, main_bb, v_cls, None, vec![], CallKind::New);

        match mode {
            0 => {
                // Unresolved callback `main_p[3](v_inst)`.
                let _ = emit_call(
                    &mut m,
                    main_bb,
                    main_p[3],
                    None,
                    vec![v_inst],
                    CallKind::Dynamic,
                );
            }
            1 => {
                // Store onto non-fresh parameter object `main_p[4].item = v_inst`.
                store_prop(&mut m, main_bb, main_p[4], "item", v_inst);
            }
            2 => {
                // Store into lexical variable `PutLexVar`.
                emit_void(
                    &mut m,
                    main_bb,
                    Op::PutLexVar {
                        env: erek_ir::EnvBase::Current,
                        level: 0,
                        slot: 0,
                        value: v_inst,
                        kind: LexEnvKind::Plain,
                    },
                );
            }
            _ => {
                // Clean non-mutating builtin `console.log(v_inst)`.
                let console_sym = m.sym.intern("console");
                let console_obj = emit(
                    &mut m,
                    main_bb,
                    Op::TryGetGlobal {
                        name: console_sym,
                        default: None,
                    },
                );
                let log_fn = load_prop(&mut m, main_bb, console_obj, "log");
                let _ = emit_call(
                    &mut m,
                    main_bb,
                    log_fn,
                    Some(console_obj),
                    vec![v_inst],
                    CallKind::Dynamic,
                );
            }
        }

        let ping_cal = load_prop(&mut m, main_bb, v_inst, "ping");
        let (ping_call, _) = emit_call(
            &mut m,
            main_bb,
            ping_cal,
            Some(v_inst),
            vec![],
            CallKind::Dynamic,
        );
        emit_void(&mut m, main_bb, Op::Return { value: None });

        let links = ModuleLinkTable::build(&m);
        let base_cg = CallGraph::build_with_links(&m, &links);
        let closed = ClosedDispatchIndex::build_default(&m, &links, &base_cg, &NoAliasOracle, None);
        if mode < 3 {
            assert!(
                !closed.is_call_closed(ping_call),
                "escape mode {mode} must unseal Victim instance"
            );
        } else {
            assert!(
                closed.is_call_closed(ping_call),
                "console.log(v_inst) must keep Victim instance sealed"
            );
        }
    }
}

#[test]
fn external_base_partial_override_and_ability_want_param_stay_open() {
    // Part 1 (`S8`): `BaseView extends ViewPU` (no `hook()`), `SubView extends BaseView` (`hook()`).
    // Inside `BaseView.initialRender`, `this.hook()` (`ClassInstSubtree(BaseView)`) MUST stay open!
    let mut m = mk_module();
    let viewpu_sym = m.sym.intern("ViewPU");
    let (base_ctor, bc_bb, bc_p) = add_fn(&mut m, "BaseView", FunctionKind::Constructor, 2);
    let b_self = emit(&mut m, bc_bb, Op::LoadFunction);
    let (_, b_this) = emit_call(
        &mut m,
        bc_bb,
        b_self,
        None,
        vec![bc_p[3], bc_p[4]],
        CallKind::Super,
    );
    emit_void(
        &mut m,
        bc_bb,
        Op::Return {
            value: Some(b_this),
        },
    );

    let (base_ir, bir_bb, bir_p) = add_fn(&mut m, "initialRender", FunctionKind::Function, 0);
    let hook_cal = load_prop(&mut m, bir_bb, bir_p[2], "hook");
    let (hook_call, _) = emit_call(
        &mut m,
        bir_bb,
        hook_cal,
        Some(bir_p[2]),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(&mut m, bir_bb, Op::Return { value: None });

    let (sub_ctor, sc_bb, sc_p) = add_fn(&mut m, "SubView", FunctionKind::Constructor, 2);
    let s_self = emit(&mut m, sc_bb, Op::LoadFunction);
    let (_, s_this) = emit_call(
        &mut m,
        sc_bb,
        s_self,
        None,
        vec![sc_p[3], sc_p[4]],
        CallKind::Super,
    );
    emit_void(
        &mut m,
        sc_bb,
        Op::Return {
            value: Some(s_this),
        },
    );
    let (sub_hook, sh_bb, _) = add_fn(&mut m, "hook", FunctionKind::Function, 0);
    emit_void(&mut m, sh_bb, Op::Return { value: None });

    // Part 2 (`S7`): `EntryAbility extends UIAbility` with `onCreate(want)`:
    // `want` from `OhosHarness` is an external host `Want`, NOT an empty sealed literal!
    let uiab_sym = m.sym.intern("UIAbility");
    let (ab_ctor, ac_bb, ac_p) = add_fn(&mut m, "EntryAbility", FunctionKind::Constructor, 0);
    let a_self = emit(&mut m, ac_bb, Op::LoadFunction);
    let (_, a_this) = emit_call(&mut m, ac_bb, a_self, None, vec![], CallKind::Super);
    let _ = ac_p;
    emit_void(
        &mut m,
        ac_bb,
        Op::Return {
            value: Some(a_this),
        },
    );

    let (on_create, oc_bb, oc_p) = add_fn(&mut m, "onCreate", FunctionKind::Function, 2);
    let want_cb = load_prop(&mut m, oc_bb, oc_p[3], "cb");
    let (want_call, _) = emit_call(
        &mut m,
        oc_bb,
        want_cb,
        Some(oc_p[3]),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(&mut m, oc_bb, Op::Return { value: None });

    let (_, main_bb, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);
    let vp_global = emit(
        &mut m,
        main_bb,
        Op::TryGetGlobal {
            name: viewpu_sym,
            default: None,
        },
    );
    let base_cls = define_class(
        &mut m,
        main_bb,
        base_ctor,
        Some(vp_global),
        &[("initialRender", base_ir, FunctionKind::Function, false)],
    );
    let sub_cls = define_class(
        &mut m,
        main_bb,
        sub_ctor,
        Some(base_cls),
        &[("hook", sub_hook, FunctionKind::Function, false)],
    );
    let _ = emit_call(&mut m, main_bb, sub_cls, None, vec![], CallKind::New);

    let ua_global = emit(
        &mut m,
        main_bb,
        Op::TryGetGlobal {
            name: uiab_sym,
            default: None,
        },
    );
    let _ = define_class(
        &mut m,
        main_bb,
        ab_ctor,
        Some(ua_global),
        &[("onCreate", on_create, FunctionKind::Function, false)],
    );
    emit_void(&mut m, main_bb, Op::Return { value: None });

    let entry = EntryModel::build(&m, None);
    let em = entry.active_module(&m);
    let links = ModuleLinkTable::build_with_harness(em, entry.harness_func);
    let base_cg = CallGraph::build_with_links(em, &links);
    let closed = ClosedDispatchIndex::build_default(
        em,
        &links,
        &base_cg,
        &NoAliasOracle,
        entry.harness_func,
    );

    assert!(
        !closed.is_call_closed(hook_call),
        "`this.hook()` on BaseView extending external ViewPU must remain open when BaseView lacks `hook`"
    );
    assert!(
        !closed.is_call_closed(want_call),
        "`want.cb()` in UIAbility.onCreate must not treat harness `want` placeholder as a sealed empty literal"
    );
}

#[test]
fn arkui_non_view_method_gating_subclass_custom_getter_and_consume_write_sync() {
    // Covers `S10` (non-View `initializeConsume` / `setAndLink` NOT hijacked),
    // `S10.5` (`@Consume` write propagates back to `@Provide` reader), and
    // `S11` (subclass custom getter overrides superclass `@State` reactive bridge).
    let mut m = mk_module();
    let viewpu_sym = m.sym.intern("ViewPU");
    let obs_sym = m.sym.intern("ObservedPropertyObjectPU");

    let (fn_init, fi_bb, _) = add_fn(&mut m, "fnInit", FunctionKind::Function, 0);
    emit_void(&mut m, fi_bb, Op::Return { value: None });
    let (fn_cons_write, fc_bb, _) = add_fn(&mut m, "fnConsWrite", FunctionKind::Function, 0);
    emit_void(&mut m, fc_bb, Op::Return { value: None });
    let (fn_sub_custom, fs_bb, _) = add_fn(&mut m, "fnSubCustom", FunctionKind::Function, 0);
    emit_void(&mut m, fs_bb, Op::Return { value: None });

    // 1. Non-View user class with methods named `initializeConsume` and `setAndLink` (`S10`).
    let (plain_ctor, pc_bb, pc_p) = add_fn(&mut m, "PlainStore", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        pc_bb,
        Op::Return {
            value: Some(pc_p[2]),
        },
    );
    let (plain_ic, pic_bb, _) = add_fn(&mut m, "initializeConsume", FunctionKind::Function, 1);
    emit_void(&mut m, pic_bb, Op::Return { value: None });
    let (plain_sal, psal_bb, _) = add_fn(&mut m, "setAndLink", FunctionKind::Function, 2);
    emit_void(&mut m, psal_bb, Op::Return { value: None });

    // 2. `ParentView extends ViewPU`: `@State action` (`__action` bridge) + `@Provide("shared")`.
    let (p_ctor, pvc_bb, pvc_p) = add_fn(&mut m, "ParentView", FunctionKind::Constructor, 2);
    let pv_self = emit(&mut m, pvc_bb, Op::LoadFunction);
    let (_, pv_this) = emit_call(
        &mut m,
        pvc_bb,
        pv_self,
        None,
        vec![pvc_p[3], pvc_p[4]],
        CallKind::Super,
    );
    let obs_ctor = emit(
        &mut m,
        pvc_bb,
        Op::TryGetGlobal {
            name: obs_sym,
            default: None,
        },
    );
    let fn_init_ref = load_method_ref(&mut m, pvc_bb, fn_init);
    let act_str = load_string(&mut m, pvc_bb, "action");
    let (_, w_act) = emit_call(
        &mut m,
        pvc_bb,
        obs_ctor,
        None,
        vec![fn_init_ref, pv_this, act_str],
        CallKind::New,
    );
    store_prop(&mut m, pvc_bb, pv_this, "__action", w_act);
    let sh_str = load_string(&mut m, pvc_bb, "shared");
    let (_, w_sh) = emit_call(
        &mut m,
        pvc_bb,
        obs_ctor,
        None,
        vec![fn_init_ref, pv_this, sh_str],
        CallKind::New,
    );
    store_prop(&mut m, pvc_bb, pv_this, "__shared", w_sh);
    let add_prov_cal = load_prop(&mut m, pvc_bb, pv_this, "addProvidedVar");
    let _ = emit_call(
        &mut m,
        pvc_bb,
        add_prov_cal,
        Some(pv_this),
        vec![sh_str, w_sh],
        CallKind::Dynamic,
    );
    emit_void(
        &mut m,
        pvc_bb,
        Op::Return {
            value: Some(pv_this),
        },
    );

    // `ParentView` reactive bridges `get action()` & `get shared()`, `set shared(v)`.
    let (p_get_act, pga_bb, pga_p) = add_fn(&mut m, "get_action", FunctionKind::Getter, 0);
    let b_act = load_prop(&mut m, pga_bb, pga_p[2], "__action");
    let b_act_get = load_prop(&mut m, pga_bb, b_act, "get");
    let (_, b_act_val) = emit_call(
        &mut m,
        pga_bb,
        b_act_get,
        Some(b_act),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(
        &mut m,
        pga_bb,
        Op::Return {
            value: Some(b_act_val),
        },
    );

    let (p_get_sh, pgs_bb, pgs_p) = add_fn(&mut m, "get_shared", FunctionKind::Getter, 0);
    let b_sh = load_prop(&mut m, pgs_bb, pgs_p[2], "__shared");
    let b_sh_get = load_prop(&mut m, pgs_bb, b_sh, "get");
    let (_, b_sh_val) = emit_call(
        &mut m,
        pgs_bb,
        b_sh_get,
        Some(b_sh),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(
        &mut m,
        pgs_bb,
        Op::Return {
            value: Some(b_sh_val),
        },
    );

    let (p_ir, pir_bb, pir_p) = add_fn(&mut m, "initialRender", FunctionKind::Function, 0);
    let sh_read = load_prop(&mut m, pir_bb, pir_p[2], "shared");
    let (parent_shared_call, _) =
        emit_call(&mut m, pir_bb, sh_read, None, vec![], CallKind::Dynamic);
    emit_void(&mut m, pir_bb, Op::Return { value: None });

    // 3. `SubView extends ParentView`: overrides `get action()` with a custom non-bridge getter (`S11`),
    //    and `@Consume("shared")` writes `fn_cons_write` via `.set(fn_cons_write)` (`S10.5`).
    let (s_ctor, svc_bb, svc_p) = add_fn(&mut m, "SubView", FunctionKind::Constructor, 2);
    let sv_self = emit(&mut m, svc_bb, Op::LoadFunction);
    let (_, sv_this) = emit_call(
        &mut m,
        svc_bb,
        sv_self,
        None,
        vec![svc_p[3], svc_p[4]],
        CallKind::Super,
    );
    let ic_cal = load_prop(&mut m, svc_bb, sv_this, "initializeConsume");
    let sh_str_s = load_string(&mut m, svc_bb, "shared");
    let (_, cw_sh) = emit_call(
        &mut m,
        svc_bb,
        ic_cal,
        Some(sv_this),
        vec![sh_str_s, sh_str_s],
        CallKind::Dynamic,
    );
    store_prop(&mut m, svc_bb, sv_this, "__cons_sh", cw_sh);
    emit_void(
        &mut m,
        svc_bb,
        Op::Return {
            value: Some(sv_this),
        },
    );

    let (s_get_act, sga_bb, _) = add_fn(&mut m, "sub_get_action", FunctionKind::Getter, 0);
    let custom_ref = load_method_ref(&mut m, sga_bb, fn_sub_custom);
    emit_void(
        &mut m,
        sga_bb,
        Op::Return {
            value: Some(custom_ref),
        },
    );

    let (s_ir, sir_bb, sir_p) = add_fn(&mut m, "subRender", FunctionKind::Function, 0);
    let cw_loaded = load_prop(&mut m, sir_bb, sir_p[2], "__cons_sh");
    let cw_set = load_prop(&mut m, sir_bb, cw_loaded, "set");
    let write_ref = load_method_ref(&mut m, sir_bb, fn_cons_write);
    let _ = emit_call(
        &mut m,
        sir_bb,
        cw_set,
        Some(cw_loaded),
        vec![write_ref],
        CallKind::Dynamic,
    );
    let sub_act_val = load_prop(&mut m, sir_bb, sir_p[2], "action");
    let (sub_act_call, _) = emit_call(&mut m, sir_bb, sub_act_val, None, vec![], CallKind::Dynamic);
    emit_void(&mut m, sir_bb, Op::Return { value: None });

    let (_, main_bb, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);
    let plain_cls = define_class(
        &mut m,
        main_bb,
        plain_ctor,
        None,
        &[
            ("initializeConsume", plain_ic, FunctionKind::Function, false),
            ("setAndLink", plain_sal, FunctionKind::Function, false),
        ],
    );
    let (_, plain_inst) = emit_call(&mut m, main_bb, plain_cls, None, vec![], CallKind::New);
    let k_s = load_string(&mut m, main_bb, "k");
    let pic_cal = load_prop(&mut m, main_bb, plain_inst, "initializeConsume");
    let (plain_ic_call, _) = emit_call(
        &mut m,
        main_bb,
        pic_cal,
        Some(plain_inst),
        vec![k_s],
        CallKind::Dynamic,
    );
    let psal_cal = load_prop(&mut m, main_bb, plain_inst, "setAndLink");
    let (plain_sal_call, _) = emit_call(
        &mut m,
        main_bb,
        psal_cal,
        Some(plain_inst),
        vec![k_s, k_s],
        CallKind::Dynamic,
    );

    let vp_global = emit(
        &mut m,
        main_bb,
        Op::TryGetGlobal {
            name: viewpu_sym,
            default: None,
        },
    );
    let parent_cls = define_class(
        &mut m,
        main_bb,
        p_ctor,
        Some(vp_global),
        &[
            ("action", p_get_act, FunctionKind::Getter, false),
            ("shared", p_get_sh, FunctionKind::Getter, false),
            ("initialRender", p_ir, FunctionKind::Function, false),
        ],
    );
    let sub_cls = define_class(
        &mut m,
        main_bb,
        s_ctor,
        Some(parent_cls),
        &[
            ("action", s_get_act, FunctionKind::Getter, false),
            ("initialRender", s_ir, FunctionKind::Function, false),
        ],
    );
    let undef_cid = m.consts.intern(Const::Undefined);
    let undef_v = emit(&mut m, main_bb, Op::LoadConst(undef_cid));
    let empty_o = alloc_object(&mut m, main_bb);
    let (_, p_inst) = emit_call(
        &mut m,
        main_bb,
        parent_cls,
        None,
        vec![undef_v, empty_o],
        CallKind::New,
    );
    let pir_cal = load_prop(&mut m, main_bb, p_inst, "initialRender");
    let _ = emit_call(
        &mut m,
        main_bb,
        pir_cal,
        Some(p_inst),
        vec![],
        CallKind::Dynamic,
    );
    let empty_o2 = alloc_object(&mut m, main_bb);
    let (_, s_inst) = emit_call(
        &mut m,
        main_bb,
        sub_cls,
        None,
        vec![p_inst, empty_o2],
        CallKind::New,
    );
    let sir_cal = load_prop(&mut m, main_bb, s_inst, "initialRender");
    let _ = emit_call(
        &mut m,
        main_bb,
        sir_cal,
        Some(s_inst),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(&mut m, main_bb, Op::Return { value: None });

    let links = ModuleLinkTable::build(&m);
    let base_cg = CallGraph::build_with_links(&m, &links);
    let (pta_cg, _, _) =
        analyze_with_links_and_roots(&m, &links, &base_cg, &PtaConfig::default(), None)
            .into_parts();
    let closed = ClosedDispatchIndex::build_default(&m, &links, &base_cg, &NoAliasOracle, None);

    // `S10`: Non-View `PlainStore` methods resolve normally in both PTA and ClosedDispatch!
    assert_eq!(pta_cg.callees_of_call_at(plain_ic_call), &[plain_ic]);
    assert_eq!(pta_cg.callees_of_call_at(plain_sal_call), &[plain_sal]);
    assert_eq!(
        closed.resolved_callees(plain_ic_call),
        Some([plain_ic].as_slice())
    );
    assert_eq!(
        closed.resolved_callees(plain_sal_call),
        Some([plain_sal].as_slice())
    );

    // `S11`: `SubView` custom getter `get action()` shadows `ParentView`'s `@State` bridge!
    assert_eq!(pta_cg.callees_of_call_at(sub_act_call), &[fn_sub_custom]);
    assert_eq!(
        closed.resolved_callees(sub_act_call),
        Some([fn_sub_custom].as_slice())
    );

    // `S10.5`: `@Consume("shared")` write `fn_cons_write` flows back to `ParentView`'s `@Provide("shared")`!
    let mut expected_shared = vec![fn_init, fn_cons_write];
    expected_shared.sort();
    assert_eq!(
        pta_cg.callees_of_call_at(parent_shared_call),
        expected_shared.as_slice()
    );
    assert_eq!(
        closed.resolved_callees(parent_shared_call),
        Some(expected_shared.as_slice())
    );
}

#[test]
fn viewpu_create_member_registration_keeps_page_sealed_under_mutator_presence() {
    let mut m = mk_module();

    let (my_ctor, my_cbb, my_cp) = add_fn(&mut m, "MyPage", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        my_cbb,
        Op::Return {
            value: Some(my_cp[2]),
        },
    );
    let (my_helper, my_hbb, _) = add_fn(&mut m, "cleanHelper", FunctionKind::Function, 0);
    emit_void(&mut m, my_hbb, Op::Return { value: None });

    // Uninstantiated `OtherPage` with same method name so `base_cg` has >1 candidate.
    let (other_ctor, other_cbb, other_cp) =
        add_fn(&mut m, "OtherPage", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        other_cbb,
        Op::Return {
            value: Some(other_cp[2]),
        },
    );
    let (other_helper, other_hbb, _) = add_fn(&mut m, "cleanHelper", FunctionKind::Function, 0);
    emit_void(&mut m, other_hbb, Op::Return { value: None });

    let (_, main_bb, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);
    let viewpu_base = try_global(&mut m, main_bb, "ViewPU");
    let my_page_cls = define_class(
        &mut m,
        main_bb,
        my_ctor,
        Some(viewpu_base),
        &[("cleanHelper", my_helper, FunctionKind::Function, false)],
    );
    let _other_cls = define_class(
        &mut m,
        main_bb,
        other_ctor,
        None,
        &[("cleanHelper", other_helper, FunctionKind::Function, false)],
    );

    let undef_v = load_undef(&mut m, main_bb);
    let params_obj = alloc_object(&mut m, main_bb);
    let (_, page) = emit_call(
        &mut m,
        main_bb,
        my_page_cls,
        None,
        vec![undef_v, params_obj],
        CallKind::New,
    );

    // Ensure `inst_mutator_funcs` is active AND `arr[dynIdx] = page` is present in `func_main_0`.
    let ext_obj = try_global(&mut m, main_bb, "extMutTarget");
    let dyn_idx = try_global(&mut m, main_bb, "dynIdx");
    let clos_fn = make_closure(&mut m, main_bb, other_helper, 0);
    emit_void(
        &mut m,
        main_bb,
        Op::StorePropDyn {
            object: ext_obj,
            key: dyn_idx,
            value: clos_fn,
        },
    );
    let empty_arr_cid = m.consts.push_array(vec![]);
    let local_arr = emit(
        &mut m,
        main_bb,
        Op::AllocArray {
            shape: Some(empty_arr_cid),
        },
    );
    emit_void(
        &mut m,
        main_bb,
        Op::StorePropDyn {
            object: local_arr,
            key: dyn_idx,
            value: page,
        },
    );

    // `ViewPU.create(page)` must be recognized as a root registration call!
    let create_fn = load_prop(&mut m, main_bb, viewpu_base, "create");
    let (create_call, _) = emit_call(
        &mut m,
        main_bb,
        create_fn,
        Some(viewpu_base),
        vec![page],
        CallKind::Dynamic,
    );

    let helper_cal = load_prop(&mut m, main_bb, page, "cleanHelper");
    let (helper_call, _) = emit_call(
        &mut m,
        main_bb,
        helper_cal,
        Some(page),
        vec![],
        CallKind::Dynamic,
    );
    emit_void(&mut m, main_bb, Op::Return { value: None });

    let links = ModuleLinkTable::build(&m);
    let arkui = ArkUiPropertyIndex::build(&m, &links);
    assert!(arkui.is_root_registration_call(create_call));

    let base_cg = CallGraph::build_with_links(&m, &links);
    assert!(!base_cg.edge_at(helper_call).unwrap().resolution_complete);

    let closed = ClosedDispatchIndex::build_default(&m, &links, &base_cg, &NoAliasOracle, None);
    assert!(closed.is_call_closed(helper_call));
    assert_eq!(
        closed.resolved_callees(helper_call),
        Some([my_helper].as_slice())
    );
    let ref_cg = CallGraph::refine_with_closed_dispatch(&m, &links, &base_cg, &closed);
    assert!(ref_cg.edge_at(helper_call).unwrap().resolution_complete);
    assert_eq!(ref_cg.callees_of_call_at(helper_call), &[my_helper]);
}
