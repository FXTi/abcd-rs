//! Shared `AlbumSetPage` `ViewPU` fixture & `album_set_page_view_pu_state` closed-dispatch test.

use super::*;
use erek_analysis::callgraph::{ClosedDispatchIndex, NoAliasOracle};
use erek_ir::op::{CmpOp, LexEnvKind, MemberAttrs};
use erek_ir::{DefineClassData, FunctionData, FunctionKind};

pub(crate) fn add_fn(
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

pub(crate) fn emit_call(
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

pub(crate) fn load_undef(m: &mut Module, b: BlockId) -> ValueId {
    let cid = m.consts.intern(Const::Undefined);
    emit(m, b, Op::LoadConst(cid))
}

pub(crate) fn try_global(m: &mut Module, b: BlockId, name: &str) -> ValueId {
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

pub(crate) fn load_prop(m: &mut Module, b: BlockId, object: ValueId, prop: &str) -> ValueId {
    let name = intern(m, prop);
    emit(m, b, Op::LoadProp { object, name })
}

pub(crate) fn store_prop(m: &mut Module, b: BlockId, object: ValueId, prop: &str, value: ValueId) {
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

pub(crate) fn make_closure(m: &mut Module, b: BlockId, body: FuncId, length: u16) -> ValueId {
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

pub(crate) fn define_class(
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

pub(crate) fn attach_reactive_bridge(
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
pub(crate) enum PageRegistration {
    LoadDocument,
    NamedRoute,
    EscapeToGlobal,
}

pub(crate) struct AlbumPageFixture {
    pub(crate) module: Module,
    pub(crate) ds_load_data: FuncId,
    pub(crate) other_load_data: FuncId,
    pub(crate) on_show_fn: FuncId,
    pub(crate) on_page_show_call: InstId,
    pub(crate) on_active_call: InstId,
    pub(crate) on_page_show_more_albums_val: ValueId,
    pub(crate) ds_alloc_call: InstId,
}

pub(crate) fn build_album_set_page_fixture(reg: PageRegistration) -> AlbumPageFixture {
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
        let entry = EntryModelCompat::build(&fix.module, None);
        let m = entry.active_module(&fix.module);
        let harness = entry.harness_func;
        let links_val = ohos_links_with_harness(m, harness);
        let links = &links_val;

        // 1. Base CallGraph + CHA + erek_analysis::callgraph::reactive::ReactiveModelIndex discovers candidate `loadData`.
        let base_cg = ohos_cg_with_links(m, links);
        for call_iid in [fix.on_page_show_call, fix.on_active_call] {
            let edge = base_cg.edge_at(call_iid).expect("call edge exists");
            let CallTargets::Resolved(ts) = &edge.targets else {
                panic!(
                    "expected CHA + erek_analysis::callgraph::reactive::ReactiveModelIndex to find MoreAlbumsDataSource::loadData"
                );
            };
            assert!(ts.contains(&fix.ds_load_data));
            assert!(!ts.contains(&fix.other_load_data));
        }

        // 2. ClosedDispatchIndex + CallGraph::refine_with_closed_dispatch certifies BOTH
        //    `onPageShow()` and custom `onActive()` with `resolution_complete == true`.
        let closed = ohos_closed_dispatch_default(m, links, &base_cg, &NoAliasOracle, harness);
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
        let mut session = ohos_pta_session(m, links, &base_cg, &cfg);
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
    let esc_entry = EntryModelCompat::build(&esc_fix.module, None);
    let em = esc_entry.active_module(&esc_fix.module);
    let eharness = esc_entry.harness_func;
    let elinks_val = ohos_links_with_harness(em, eharness);
    let elinks = &elinks_val;
    let ebase = ohos_cg_with_links(em, elinks);
    let eclosed = ohos_closed_dispatch_default(em, elinks, &ebase, &NoAliasOracle, eharness);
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
