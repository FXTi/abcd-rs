//! L1 synthetic unit tests for [`ReactiveModelIndex`], [`ClosedDispatchIndex`],
//! [`CallGraph::refine_with_closed_dispatch`], and Rung-2 PTA reactive state
//! resolution (`#97`, `ADR-26` §3).

use std::collections::BTreeMap;
use std::sync::Arc;

use erek_ir::op::{CmpOp, LexEnvKind, MemberAttrs};
use erek_ir::{
    BlockId, CallKind, ClassId, Const, DefineClassData, FuncId, FunctionData, FunctionKind, InstId,
    Modifiers, Module, Op, ValueDef, ValueId,
};

use crate::callgraph::reactive::{recognize_reactive_getter_body, recognize_reactive_setter_body};
use crate::callgraph::{
    CallGraph, CallTargets, ChannelDomain, ClosedDispatchIndex, ContextProvideSite, NoAliasOracle,
    ReactiveAccessorBridge, ReactiveModelIndex, ReactiveWrapperKind, WrapperCallSite,
    WrapperMethodOp, WrapperMethodSite,
};
use crate::dataflow::ifds::CallGraphOracle;
use crate::dataflow::lex_env::StaticLexEnvIndex;
use crate::dataflow::pta::{PtaConfig, PtaSession, Rung2AliasOracle, analyze_with_links_and_roots};
use crate::lifecycle::{
    EntryPlan, LifecycleArgSpec, LifecycleComponentSpec, LifecycleHarness, LifecycleHarnessConfig,
    LifecycleHookCall, SharedPreambleInit,
};
use crate::module_link::ModuleLinkTable;
use crate::testutil::*;

fn def_inst(m: &Module, v: ValueId) -> InstId {
    let ValueDef::Inst(iid) = m.value(v).unwrap().def else {
        panic!("expected ValueDef::Inst");
    };
    iid
}

/// Auto-detect reactive prototype/class getter & setter bridges over `reactive.class_accessors`.
fn populate_reactive_bridges(
    m: &Module,
    reactive: &mut ReactiveModelIndex,
    get_raw_object_calls: &BTreeMap<InstId, ValueId>,
) {
    let mut grouped: BTreeMap<(InstId, erek_ir::Sym), (Option<FuncId>, Option<FuncId>)> =
        BTreeMap::new();
    for acc in &reactive.class_accessors {
        if acc.is_static {
            continue;
        }
        let entry = grouped.entry((acc.class_site, acc.prop)).or_default();
        if let Some(g) = acc.getter {
            entry.0 = Some(g);
        }
        if let Some(s) = acc.setter {
            entry.1 = Some(s);
        }
    }
    for ((cls_site, prop_sym), (getter, setter)) in grouped {
        let Some(gf) = getter else {
            continue;
        };
        let Some((gbp, unwraps_observed)) =
            recognize_reactive_getter_body(m, gf, get_raw_object_calls)
        else {
            continue;
        };
        if let Some(sf) = setter
            && !recognize_reactive_setter_body(m, sf, gbp)
        {
            continue;
        }
        let bridge = ReactiveAccessorBridge {
            class_site: cls_site,
            prop: prop_sym,
            backing_prop: gbp,
            getter: gf,
            setter,
            unwraps_observed,
        };
        reactive
            .bridges_by_class_prop
            .insert((cls_site, prop_sym), bridge);
        reactive
            .bridges_by_class
            .entry(cls_site)
            .or_default()
            .push(bridge);
        for afid in [Some(gf), setter].into_iter().flatten() {
            if let Some(fd) = m.func(afid) {
                for &b in &fd.blocks {
                    if let Some(bb) = m.block(b) {
                        for &iid in &bb.insts {
                            if let Some(Op::Call { callee, args, .. }) = m.inst(iid).map(|i| &i.op)
                                && let Some(ValueDef::Inst(load_iid)) =
                                    m.value(*callee).map(|v| v.def)
                                && let Some(Op::LoadProp { object, name }) =
                                    m.inst(load_iid).map(|i| &i.op)
                            {
                                let op = match m.sym.resolve(*name) {
                                    Some("get" | "getUnmonitored") if args.is_empty() => {
                                        Some(WrapperMethodOp::Get)
                                    }
                                    Some("set" | "reset") if args.len() == 1 => {
                                        Some(WrapperMethodOp::Set(args[0]))
                                    }
                                    _ => None,
                                };
                                if let Some(op) = op {
                                    reactive.wrapper_method_calls.insert(
                                        iid,
                                        WrapperMethodSite {
                                            func: afid,
                                            load_inst: load_iid,
                                            recv: *object,
                                            op,
                                        },
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

fn new_reactive_for(
    m: &Module,
    links: &ModuleLinkTable,
    get_raw_object_calls: &BTreeMap<InstId, ValueId>,
) -> ReactiveModelIndex {
    let lex = StaticLexEnvIndex::build(m, links);
    let mut reactive = ReactiveModelIndex::from_es_accessors_with_links_and_lex_env(m, links, &lex);
    populate_reactive_bridges(m, &mut reactive, get_raw_object_calls);
    reactive.get_raw_object_calls = get_raw_object_calls.clone();
    reactive
}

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
    (def_inst(m, v), v)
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
) -> Option<(InstId, ValueId)> {
    let (gfid, gbb, gp) = add_fn(m, &format!("get_{prop}"), FunctionKind::Getter, 0);
    let w_val = load_prop(m, gbb, gp[2], backing_prop);
    let get_fn = load_prop(m, gbb, w_val, "get");
    let (_, got_val) = emit_call(m, gbb, get_fn, Some(w_val), vec![], CallKind::Dynamic);
    let mut raw_call_entry = None;
    let ret_val = if unwrap_raw_object {
        let obs_obj = try_global(m, gbb, "RawUnwrapper");
        let raw_fn = load_prop(m, gbb, obs_obj, "GetRawObject");
        let (raw_iid, unwrapped) = emit_call(
            m,
            gbb,
            raw_fn,
            Some(obs_obj),
            vec![got_val],
            CallKind::Dynamic,
        );
        raw_call_entry = Some((raw_iid, got_val));
        unwrapped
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
    raw_call_entry
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PageRegistration {
    LoadDocument,
    NamedRoute,
    EscapeToGlobal,
}

struct AlbumPageFixture {
    module: Module,
    main_fn: FuncId,
    page_ctor: FuncId,
    page_cls_site: InstId,
    super_call_iid: InstId,
    wrapper_call_iid: InstId,
    ds_inst: ValueId,
    reg_call_iid: Option<InstId>,
    route_fn: Option<FuncId>,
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

    let (page_ctor, ctor_bb, ctor_p) = add_fn(&mut m, "AlbumSetPage", FunctionKind::Constructor, 2);
    let (set_init_fn, set_init_bb, set_init_p) = add_fn(
        &mut m,
        "setInitiallyProvidedValue",
        FunctionKind::Function,
        1,
    );
    let (on_show_fn, show_bb, show_p) = add_fn(&mut m, "onPageShow", FunctionKind::Function, 0);
    let (on_active_fn, active_bb, active_p) = add_fn(&mut m, "onActive", FunctionKind::Function, 0);

    let (main_fn, main_bb, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);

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

    let base_view_val = try_global(&mut m, main_bb, "BaseView");
    let page_cls_val = define_class(
        &mut m,
        main_bb,
        page_ctor,
        Some(base_view_val),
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
    let page_cls_site = def_inst(&m, page_cls_val);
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
    let _ = attach_reactive_bridge(
        &mut m,
        main_bb,
        page_proto,
        "moreAlbums",
        "__moreAlbums",
        false,
    );

    let (super_call_iid, super_this) = emit_call(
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
    let obs_ctor = try_global(&mut m, ctor_bb, "CellBox");
    let prop_str = load_string(&mut m, ctor_bb, "moreAlbums");
    let (wrapper_call_iid, wrapper_inst) = emit_call(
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

    let mut reg_call_iid = None;
    let mut route_fn_out = None;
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
            let (riid, _) = emit_call(
                &mut m,
                main_bb,
                ld_fn,
                None,
                vec![root_page],
                CallKind::Dynamic,
            );
            reg_call_iid = Some(riid);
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
            let (riid, _) = emit_call(
                &mut m,
                main_bb,
                rnr_fn,
                None,
                vec![rf_clos],
                CallKind::Dynamic,
            );
            reg_call_iid = Some(riid);
            route_fn_out = Some(route_fn);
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
        main_fn,
        page_ctor,
        page_cls_site,
        super_call_iid,
        wrapper_call_iid,
        ds_inst,
        reg_call_iid,
        route_fn: route_fn_out,
        ds_load_data,
        other_load_data,
        on_show_fn,
        on_page_show_call,
        on_active_call,
        on_page_show_more_albums_val,
        ds_alloc_call,
    }
}

fn prepare_album_fixture(
    mut fix: AlbumPageFixture,
) -> (
    AlbumPageFixture,
    LifecycleHarness,
    ModuleLinkTable,
    Arc<ReactiveModelIndex>,
) {
    let entry = EntryPlan {
        config: LifecycleHarnessConfig::default(),
        init_funcs: vec![fix.main_fn],
        shared_preamble: Vec::new(),
        pre_intern_syms: Vec::new(),
        components: vec![LifecycleComponentSpec {
            class_id: ClassId::new(0),
            ctor: fix.page_ctor,
            ctor_args: vec![
                LifecycleArgSpec::Undefined,
                LifecycleArgSpec::FreshEmptyObject,
            ],
            context_prop: None,
            creation_calls: Vec::new(),
            steady_calls: vec![LifecycleHookCall {
                func: fix.on_show_fn,
                args: Vec::new(),
            }],
            teardown_calls: Vec::new(),
        }],
        has_classes: true,
    }
    .append(&mut fix.module);
    let links = ModuleLinkTable::build_with_harness(&fix.module, entry.func);
    let mut reactive = new_reactive_for(&fix.module, &links, &BTreeMap::new());
    reactive.reactive_view_classes.insert(fix.page_cls_site);
    let _ = fix.super_call_iid;
    reactive.wrapper_calls.insert(
        fix.wrapper_call_iid,
        WrapperCallSite {
            func: fix.page_ctor,
            kind: ReactiveWrapperKind::ObservedLocal,
            init_arg: Some(fix.ds_inst),
            channel_domain: None,
            channel_key_val: None,
            channel_key: None,
            channel_two_way: false,
        },
    );
    if let Some(riid) = fix.reg_call_iid {
        reactive.root_registration_calls.insert(riid);
        if let Some(rf) = fix.route_fn {
            reactive.route_factory_funcs.insert(rf);
        }
    }
    reactive.rebuild_derived_tables();
    (fix, entry, links, Arc::new(reactive))
}

#[test]
fn album_set_page_reactive_state_resolves_in_pta_and_closed_dispatch() {
    for reg in [PageRegistration::LoadDocument, PageRegistration::NamedRoute] {
        let (fix, entry, links_val, reactive) =
            prepare_album_fixture(build_album_set_page_fixture(reg));
        let m = &fix.module;
        let harness = entry.func;
        let links = &links_val;

        let base_cg = CallGraph::build_with_reactive(m, links, &reactive);
        for call_iid in [fix.on_page_show_call, fix.on_active_call] {
            let edge = base_cg.edge_at(call_iid).expect("call edge exists");
            let CallTargets::Resolved(ts) = &edge.targets else {
                panic!("expected CHA + ReactiveModelIndex to find MoreAlbumsDataSource::loadData");
            };
            assert!(ts.contains(&fix.ds_load_data));
            assert!(!ts.contains(&fix.other_load_data));
        }

        let closed = ClosedDispatchIndex::build_default_with_reactive(
            m,
            links,
            &reactive,
            &base_cg,
            &NoAliasOracle,
            harness,
        );
        let refined_cg = CallGraph::refine_with_closed_dispatch(m, links, &base_cg, &closed);
        for call_iid in [fix.on_page_show_call, fix.on_active_call] {
            assert!(closed.is_call_closed(call_iid));
            let edge = refined_cg.edge_at(call_iid).unwrap();
            assert_eq!(edge.targets, CallTargets::Resolved(vec![fix.ds_load_data]));
            assert!(edge.resolution_complete);
        }

        let cfg = PtaConfig {
            harness_func: harness,
            reactive_model: Some(Arc::clone(&reactive)),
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

    let (esc_fix, esc_entry, elinks_val, ereactive) = prepare_album_fixture(
        build_album_set_page_fixture(PageRegistration::EscapeToGlobal),
    );
    let em = &esc_fix.module;
    let eharness = esc_entry.func;
    let elinks = &elinks_val;
    let ebase = CallGraph::build_with_reactive(em, elinks, &ereactive);
    let eclosed = ClosedDispatchIndex::build_default_with_reactive(
        em,
        elinks,
        &ereactive,
        &ebase,
        &NoAliasOracle,
        eharness,
    );
    assert!(!eclosed.is_call_closed(esc_fix.on_page_show_call));
    assert!(!eclosed.is_call_closed(esc_fix.on_active_call));

    let ecfg = PtaConfig {
        harness_func: eharness,
        reactive_model: Some(ereactive),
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
fn reactive_provide_consume_and_channel_link_soundness() {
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
    let (main_fn, main_bb, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);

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

    let vpu = try_global(&mut m, main_bb, "BaseView");
    let parent_cls = define_class(&mut m, main_bb, parent_ctor, Some(vpu), &[]);
    let parent_cls_site = def_inst(&m, parent_cls);
    let child_cls = define_class(
        &mut m,
        main_bb,
        child_ctor,
        Some(vpu),
        &[("onPageShow", child_show, FunctionKind::Function, false)],
    );
    let child_cls_site = def_inst(&m, child_cls);
    let child_proto = load_prop(&mut m, main_bb, child_cls, "prototype");
    let _ = attach_reactive_bridge(
        &mut m,
        main_bb,
        child_proto,
        "consumed",
        "__consumed",
        false,
    );
    let _ = attach_reactive_bridge(&mut m, main_bb, child_proto, "missing", "__missing", false);
    let _ = attach_reactive_bridge(&mut m, main_bb, child_proto, "storage", "__storage", false);

    let (p_super_iid, p_this) = emit_call(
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
    let obs_ctor = try_global(&mut m, p_cbb, "CellBox");
    let p_name = load_string(&mut m, p_cbb, "src");
    let (p_wrap_iid, p_wrapper) = emit_call(
        &mut m,
        p_cbb,
        obs_ctor,
        None,
        vec![p_ds_inst, p_this, p_name],
        CallKind::New,
    );
    store_prop(&mut m, p_cbb, p_this, "__src", p_wrapper);
    let add_prov_fn = load_prop(&mut m, p_cbb, p_this, "addProvidedVar");
    let alias_sym = intern(&mut m, "albumSrc");
    let alias_str = load_string(&mut m, p_cbb, "albumSrc");
    let (prov_iid, _) = emit_call(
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

    let (c_super_iid, c_this) = emit_call(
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
    let (cons1_iid, w_cons) = emit_call(
        &mut m,
        c_cbb,
        ic_fn1,
        Some(c_this),
        vec![a1, pn1],
        CallKind::Dynamic,
    );
    store_prop(&mut m, c_cbb, c_this, "__consumed", w_cons);

    let ic_fn2 = load_prop(&mut m, c_cbb, c_this, "initializeConsume");
    let missing_sym = intern(&mut m, "missing");
    let a2 = load_string(&mut m, c_cbb, "missing");
    let pn2 = load_string(&mut m, c_cbb, "missing");
    let (cons2_iid, w_miss) = emit_call(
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
    let st_fn = load_prop(&mut m, c_cbb, c_this, "createChannelLink");
    let shared_sym = intern(&mut m, "shared");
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

    let harness = EntryPlan {
        config: LifecycleHarnessConfig::default(),
        init_funcs: vec![main_fn],
        shared_preamble: Vec::new(),
        pre_intern_syms: Vec::new(),
        components: vec![
            LifecycleComponentSpec {
                class_id: ClassId::new(0),
                ctor: parent_ctor,
                ctor_args: vec![
                    LifecycleArgSpec::Undefined,
                    LifecycleArgSpec::FreshEmptyObject,
                ],
                context_prop: None,
                creation_calls: Vec::new(),
                steady_calls: Vec::new(),
                teardown_calls: Vec::new(),
            },
            LifecycleComponentSpec {
                class_id: ClassId::new(0),
                ctor: child_ctor,
                ctor_args: vec![
                    LifecycleArgSpec::Undefined,
                    LifecycleArgSpec::FreshEmptyObject,
                ],
                context_prop: None,
                creation_calls: Vec::new(),
                steady_calls: vec![LifecycleHookCall {
                    func: child_show,
                    args: Vec::new(),
                }],
                teardown_calls: Vec::new(),
            },
        ],
        has_classes: true,
    }
    .append(&mut m)
    .func;
    let em = &m;
    let links_val = ModuleLinkTable::build_with_harness(em, harness);
    let links = &links_val;

    let mut reactive = new_reactive_for(em, links, &BTreeMap::new());
    reactive
        .reactive_view_classes
        .extend([parent_cls_site, child_cls_site]);
    let _ = (p_super_iid, c_super_iid);
    reactive.wrapper_calls.insert(
        p_wrap_iid,
        WrapperCallSite {
            func: parent_ctor,
            kind: ReactiveWrapperKind::ObservedLocal,
            init_arg: Some(p_ds_inst),
            channel_domain: None,
            channel_key_val: None,
            channel_key: None,
            channel_two_way: false,
        },
    );
    reactive.provide_calls_by_inst.insert(
        prov_iid,
        ContextProvideSite {
            call_inst: prov_iid,
            func: parent_ctor,
            alias: alias_sym,
            value: p_wrapper,
        },
    );
    reactive.wrapper_calls.insert(
        cons1_iid,
        WrapperCallSite {
            func: child_ctor,
            kind: ReactiveWrapperKind::ContextConsume { alias: alias_sym },
            init_arg: None,
            channel_domain: None,
            channel_key_val: None,
            channel_key: None,
            channel_two_way: false,
        },
    );
    reactive.wrapper_calls.insert(
        cons2_iid,
        WrapperCallSite {
            func: child_ctor,
            kind: ReactiveWrapperKind::ContextConsume { alias: missing_sym },
            init_arg: None,
            channel_domain: None,
            channel_key_val: None,
            channel_key: None,
            channel_two_way: false,
        },
    );
    reactive.wrapper_calls.insert(
        st_call_iid,
        WrapperCallSite {
            func: child_ctor,
            kind: ReactiveWrapperKind::ChannelBacked,
            init_arg: Some(st_default),
            channel_domain: Some(ChannelDomain::DOMAIN_1),
            channel_key_val: Some(skey),
            channel_key: Some(shared_sym),
            channel_two_way: true,
        },
    );
    reactive.rebuild_derived_tables();
    assert_eq!(
        reactive.wrapper_kind(st_call_iid),
        Some(ReactiveWrapperKind::ChannelBacked)
    );

    let base_cg = CallGraph::build_with_reactive(em, links, &reactive);
    let closed = ClosedDispatchIndex::build_default_with_reactive(
        em,
        links,
        &reactive,
        &base_cg,
        &NoAliasOracle,
        harness,
    );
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
        reactive_model: Some(Arc::new(reactive)),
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
fn reactive_nested_object_link_get_raw_object_and_two_way_link() {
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

    let (main_fn, main_bb, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);
    let raw_cls_a = define_class(
        &mut m,
        main_bb,
        ctor_a,
        None,
        &[("renderItem", render_a, FunctionKind::Function, false)],
    );
    let raw_cls_a_site = def_inst(&m, raw_cls_a);
    let obs_dec_fn = try_global(&mut m, main_bb, "Observed");
    let (obs_dec_iid, dec_cls_a) = emit_call(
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

    let vpu = try_global(&mut m, main_bb, "BaseView");
    let oc_cls = define_class(
        &mut m,
        main_bb,
        obj_child_ctor,
        Some(vpu),
        &[("build", obj_child_build, FunctionKind::Function, false)],
    );
    let oc_cls_site = def_inst(&m, oc_cls);
    let lc_cls = define_class(
        &mut m,
        main_bb,
        link_child_ctor,
        Some(vpu),
        &[("build", link_child_build, FunctionKind::Function, false)],
    );
    let lc_cls_site = def_inst(&m, lc_cls);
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
    let p_cls_site = def_inst(&m, p_cls);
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

    let mut raw_calls = BTreeMap::new();
    let oc_proto = load_prop(&mut m, main_bb, oc_cls, "prototype");
    if let Some((riid, rarg)) =
        attach_reactive_bridge(&mut m, main_bb, oc_proto, "objItem", "__objItem", true)
    {
        raw_calls.insert(riid, rarg);
    }
    let lc_proto = load_prop(&mut m, main_bb, lc_cls, "prototype");
    let _ = attach_reactive_bridge(&mut m, main_bb, lc_proto, "linkItem", "__linkItem", false);
    let p_proto = load_prop(&mut m, main_bb, p_cls, "prototype");
    let _ = attach_reactive_bridge(&mut m, main_bb, p_proto, "stateItem", "__stateItem", false);

    let (oc_sup_iid, oc_this) = emit_call(
        &mut m,
        oc_cbb,
        oc_cp[0],
        Some(oc_cp[2]),
        vec![oc_cp[3], oc_cp[4]],
        CallKind::Super,
    );
    let oc_init = load_prop(&mut m, oc_cbb, oc_cp[4], "objItem");
    let nesed_ctor = try_global(&mut m, oc_cbb, "NestedObjBox");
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

    let (lc_sup_iid, lc_this) = emit_call(
        &mut m,
        lc_cbb,
        lc_cp[0],
        Some(lc_cp[2]),
        vec![lc_cp[3], lc_cp[4]],
        CallKind::Super,
    );
    let lc_init = load_prop(&mut m, lc_cbb, lc_cp[4], "linkItem");
    let tw_ctor = try_global(&mut m, lc_cbb, "SyncTwoWayBox");
    let lc_pn = load_string(&mut m, lc_cbb, "linkItem");
    let (tw_call_iid, lc_w) = emit_call(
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

    let (p_sup_iid, p_this) = emit_call(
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
    let obs_ctor = try_global(&mut m, p_cbb, "CellBox");
    let st_pn = load_string(&mut m, p_cbb, "stateItem");
    let (st_call_iid, st_w) = emit_call(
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

    let build_sym = intern(&mut m, "build");
    let init_render_sym = intern(&mut m, "initialRender");
    let show_sym = intern(&mut m, "onPageShow");
    let harness = EntryPlan {
        config: LifecycleHarnessConfig::default(),
        init_funcs: vec![main_fn],
        shared_preamble: Vec::new(),
        pre_intern_syms: Vec::new(),
        components: vec![
            LifecycleComponentSpec {
                class_id: ClassId::new(0),
                ctor: obj_child_ctor,
                ctor_args: vec![
                    LifecycleArgSpec::Undefined,
                    LifecycleArgSpec::FreshEmptyObject,
                ],
                context_prop: None,
                creation_calls: Vec::new(),
                steady_calls: vec![LifecycleHookCall {
                    func: obj_child_build,
                    args: Vec::new(),
                }],
                teardown_calls: Vec::new(),
            },
            LifecycleComponentSpec {
                class_id: ClassId::new(0),
                ctor: link_child_ctor,
                ctor_args: vec![
                    LifecycleArgSpec::Undefined,
                    LifecycleArgSpec::FreshEmptyObject,
                ],
                context_prop: None,
                creation_calls: Vec::new(),
                steady_calls: vec![LifecycleHookCall {
                    func: link_child_build,
                    args: Vec::new(),
                }],
                teardown_calls: Vec::new(),
            },
            LifecycleComponentSpec {
                class_id: ClassId::new(0),
                ctor: parent_ctor,
                ctor_args: vec![
                    LifecycleArgSpec::Undefined,
                    LifecycleArgSpec::FreshEmptyObject,
                ],
                context_prop: None,
                creation_calls: vec![LifecycleHookCall {
                    func: parent_init_render,
                    args: Vec::new(),
                }],
                steady_calls: vec![LifecycleHookCall {
                    func: parent_show,
                    args: Vec::new(),
                }],
                teardown_calls: Vec::new(),
            },
        ],
        has_classes: true,
    }
    .append(&mut m)
    .func;
    let em = &m;
    let links_val = ModuleLinkTable::build_with_harness(em, harness);
    let links = &links_val;

    let mut reactive = new_reactive_for(em, links, &raw_calls);
    reactive.observed_classes.insert(raw_cls_a_site);
    reactive.observed_decorator_calls.insert(obs_dec_iid);
    reactive
        .reactive_view_classes
        .extend([oc_cls_site, lc_cls_site, p_cls_site]);
    reactive
        .view_lifecycle_methods
        .insert(oc_cls_site, vec![(build_sym, obj_child_build, false)]);
    reactive
        .view_lifecycle_methods
        .insert(lc_cls_site, vec![(build_sym, link_child_build, false)]);
    reactive.view_lifecycle_methods.insert(
        p_cls_site,
        vec![
            (init_render_sym, parent_init_render, false),
            (show_sym, parent_show, false),
        ],
    );
    let _ = (oc_sup_iid, lc_sup_iid, p_sup_iid);
    reactive.wrapper_calls.insert(
        nesed_call_iid,
        WrapperCallSite {
            func: obj_child_ctor,
            kind: ReactiveWrapperKind::SynchedObjectLink,
            init_arg: Some(oc_init),
            channel_domain: None,
            channel_key_val: None,
            channel_key: None,
            channel_two_way: false,
        },
    );
    reactive.wrapper_calls.insert(
        tw_call_iid,
        WrapperCallSite {
            func: link_child_ctor,
            kind: ReactiveWrapperKind::SynchedTwoWay,
            init_arg: Some(lc_init),
            channel_domain: None,
            channel_key_val: None,
            channel_key: None,
            channel_two_way: false,
        },
    );
    reactive.wrapper_calls.insert(
        st_call_iid,
        WrapperCallSite {
            func: parent_ctor,
            kind: ReactiveWrapperKind::ObservedLocal,
            init_arg: Some(new_a),
            channel_domain: None,
            channel_key_val: None,
            channel_key: None,
            channel_two_way: false,
        },
    );
    reactive.rebuild_derived_tables();
    assert_eq!(
        reactive.wrapper_kind(nesed_call_iid),
        Some(ReactiveWrapperKind::SynchedObjectLink)
    );

    let mut expected = vec![render_a, render_b];
    expected.sort();

    let base_cg = CallGraph::build_with_reactive(em, links, &reactive);
    let closed = ClosedDispatchIndex::build_default_with_reactive(
        em,
        links,
        &reactive,
        &base_cg,
        &NoAliasOracle,
        harness,
    );
    let ref_cg = CallGraph::refine_with_closed_dispatch(em, links, &base_cg, &closed);
    for call_iid in [parent_render_call, oc_render_call] {
        let edge = ref_cg.edge_at(call_iid).unwrap();
        assert_eq!(edge.targets, CallTargets::Resolved(expected.clone()));
        assert!(edge.resolution_complete);
    }

    let cfg = PtaConfig {
        harness_func: harness,
        reactive_model: Some(Arc::new(reactive)),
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
        let (main_fn, main_bb, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);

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

        let vpu = try_global(&mut m, main_bb, "BaseView");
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
        let page_cls_site = def_inst(&m, page_cls);
        let page_proto = load_prop(&mut m, main_bb, page_cls, "prototype");
        let _ = attach_reactive_bridge(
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

        let (p_sup_iid, p_this) = emit_call(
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
        let obs_ctor = try_global(&mut m, p_cb, "CellBox");
        let pn = load_string(&mut m, p_cb, "moreAlbums");
        let (w_iid, w_inst) = emit_call(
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

        let harness = EntryPlan {
            config: LifecycleHarnessConfig::default(),
            init_funcs: vec![main_fn],
            shared_preamble: Vec::new(),
            pre_intern_syms: Vec::new(),
            components: vec![LifecycleComponentSpec {
                class_id: ClassId::new(0),
                ctor: page_ctor,
                ctor_args: vec![
                    LifecycleArgSpec::Undefined,
                    LifecycleArgSpec::FreshEmptyObject,
                ],
                context_prop: None,
                creation_calls: vec![LifecycleHookCall {
                    func: page_swap,
                    args: Vec::new(),
                }],
                steady_calls: vec![LifecycleHookCall {
                    func: page_show,
                    args: Vec::new(),
                }],
                teardown_calls: Vec::new(),
            }],
            has_classes: true,
        }
        .append(&mut m)
        .func;
        let em = &m;
        let links_val = ModuleLinkTable::build_with_harness(em, harness);
        let links = &links_val;
        let mut reactive = new_reactive_for(em, links, &BTreeMap::new());
        reactive.reactive_view_classes.insert(page_cls_site);
        let _ = p_sup_iid;
        reactive.wrapper_calls.insert(
            w_iid,
            WrapperCallSite {
                func: page_ctor,
                kind: ReactiveWrapperKind::ObservedLocal,
                init_arg: Some(inst_a),
                channel_domain: None,
                channel_key_val: None,
                channel_key: None,
                channel_two_way: false,
            },
        );
        reactive.rebuild_derived_tables();

        let base_cg = CallGraph::build_with_reactive(em, links, &reactive);
        let closed = ClosedDispatchIndex::build_default_with_reactive(
            em,
            links,
            &reactive,
            &base_cg,
            &NoAliasOracle,
            harness,
        );
        let ref_cg = CallGraph::refine_with_closed_dispatch(em, links, &base_cg, &closed);

        let mut expected = vec![load_a, load_b];
        expected.sort();

        if !mutate_proto {
            let edge = ref_cg.edge_at(show_call).unwrap();
            assert_eq!(edge.targets, CallTargets::Resolved(expected.clone()));
            assert!(edge.resolution_complete);

            let cfg = PtaConfig {
                harness_func: harness,
                reactive_model: Some(Arc::new(reactive)),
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
                store_prop(&mut m, main_bb, main_p[4], "item", v_inst);
            }
            2 => {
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
fn external_base_partial_override_and_harness_input_param_stay_open() {
    let mut m = mk_module();
    let base_view_sym = m.sym.intern("BaseView");
    let (base_ctor, bc_bb, bc_p) = add_fn(&mut m, "MidView", FunctionKind::Constructor, 2);
    let b_self = emit(&mut m, bc_bb, Op::LoadFunction);
    let (b_sup_iid, b_this) = emit_call(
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
    let (s_sup_iid, s_this) = emit_call(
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

    let stage_sym = m.sym.intern("BaseStage");
    let (ab_ctor, ac_bb, _ac_p) = add_fn(&mut m, "EntryStage", FunctionKind::Constructor, 0);
    let a_self = emit(&mut m, ac_bb, Op::LoadFunction);
    let (a_sup_iid, a_this) = emit_call(&mut m, ac_bb, a_self, None, vec![], CallKind::Super);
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

    let (main_fn, main_bb, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);
    let vp_global = emit(
        &mut m,
        main_bb,
        Op::TryGetGlobal {
            name: base_view_sym,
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
    let base_cls_site = def_inst(&m, base_cls);
    let sub_cls = define_class(
        &mut m,
        main_bb,
        sub_ctor,
        Some(base_cls),
        &[("hook", sub_hook, FunctionKind::Function, false)],
    );
    let sub_cls_site = def_inst(&m, sub_cls);
    let _ = emit_call(&mut m, main_bb, sub_cls, None, vec![], CallKind::New);

    let ua_global = emit(
        &mut m,
        main_bb,
        Op::TryGetGlobal {
            name: stage_sym,
            default: None,
        },
    );
    let ab_cls = define_class(
        &mut m,
        main_bb,
        ab_ctor,
        Some(ua_global),
        &[("onCreate", on_create, FunctionKind::Function, false)],
    );
    let ab_cls_site = def_inst(&m, ab_cls);
    emit_void(&mut m, main_bb, Op::Return { value: None });

    let harness = EntryPlan {
        config: LifecycleHarnessConfig::default(),
        init_funcs: vec![main_fn],
        shared_preamble: vec![
            SharedPreambleInit::GlobalLoad("__test_input__"),
            SharedPreambleInit::EmptyObject,
        ],
        pre_intern_syms: Vec::new(),
        components: vec![
            LifecycleComponentSpec {
                class_id: ClassId::new(0),
                ctor: base_ctor,
                ctor_args: vec![
                    LifecycleArgSpec::Undefined,
                    LifecycleArgSpec::FreshEmptyObject,
                ],
                context_prop: None,
                creation_calls: vec![LifecycleHookCall {
                    func: base_ir,
                    args: Vec::new(),
                }],
                steady_calls: Vec::new(),
                teardown_calls: Vec::new(),
            },
            LifecycleComponentSpec {
                class_id: ClassId::new(0),
                ctor: sub_ctor,
                ctor_args: vec![
                    LifecycleArgSpec::Undefined,
                    LifecycleArgSpec::FreshEmptyObject,
                ],
                context_prop: None,
                creation_calls: Vec::new(),
                steady_calls: Vec::new(),
                teardown_calls: Vec::new(),
            },
            LifecycleComponentSpec {
                class_id: ClassId::new(0),
                ctor: ab_ctor,
                ctor_args: Vec::new(),
                context_prop: None,
                creation_calls: vec![LifecycleHookCall {
                    func: on_create,
                    args: vec![
                        LifecycleArgSpec::SharedPreamble(0),
                        LifecycleArgSpec::SharedPreamble(1),
                    ],
                }],
                steady_calls: Vec::new(),
                teardown_calls: Vec::new(),
            },
        ],
        has_classes: true,
    }
    .append(&mut m)
    .func;
    let links = ModuleLinkTable::build_with_harness(&m, harness);
    let mut reactive = new_reactive_for(&m, &links, &BTreeMap::new());
    reactive
        .reactive_view_classes
        .extend([base_cls_site, sub_cls_site]);
    reactive.sdk_lifecycle_classes.insert(ab_cls_site);
    let _ = (b_sup_iid, s_sup_iid, a_sup_iid);
    let base_cg = CallGraph::build_with_reactive(&m, &links, &reactive);
    let closed = ClosedDispatchIndex::build_default_with_reactive(
        &m,
        &links,
        &reactive,
        &base_cg,
        &NoAliasOracle,
        harness,
    );

    assert!(
        !closed.is_call_closed(hook_call),
        "`this.hook()` on MidView extending external BaseView must remain open when MidView lacks `hook`"
    );
    assert!(
        !closed.is_call_closed(want_call),
        "`input.cb()` in EntryStage.onCreate must not treat harness input placeholder as a sealed empty literal"
    );
}

#[test]
fn reactive_non_view_method_gating_subclass_custom_getter_and_consume_write_sync() {
    let mut m = mk_module();
    let base_view_sym = m.sym.intern("BaseView");
    let obs_sym = m.sym.intern("CellBox");

    let (fn_init, fi_bb, _) = add_fn(&mut m, "fnInit", FunctionKind::Function, 0);
    emit_void(&mut m, fi_bb, Op::Return { value: None });
    let (fn_cons_write, fc_bb, _) = add_fn(&mut m, "fnConsWrite", FunctionKind::Function, 0);
    emit_void(&mut m, fc_bb, Op::Return { value: None });
    let (fn_sub_custom, fs_bb, _) = add_fn(&mut m, "fnSubCustom", FunctionKind::Function, 0);
    emit_void(&mut m, fs_bb, Op::Return { value: None });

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

    let (p_ctor, pvc_bb, pvc_p) = add_fn(&mut m, "ParentView", FunctionKind::Constructor, 2);
    let pv_self = emit(&mut m, pvc_bb, Op::LoadFunction);
    let (pv_sup_iid, pv_this) = emit_call(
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
    let (w_act_iid, w_act) = emit_call(
        &mut m,
        pvc_bb,
        obs_ctor,
        None,
        vec![fn_init_ref, pv_this, act_str],
        CallKind::New,
    );
    store_prop(&mut m, pvc_bb, pv_this, "__action", w_act);
    let shared_sym = intern(&mut m, "shared");
    let sh_str = load_string(&mut m, pvc_bb, "shared");
    let (w_sh_iid, w_sh) = emit_call(
        &mut m,
        pvc_bb,
        obs_ctor,
        None,
        vec![fn_init_ref, pv_this, sh_str],
        CallKind::New,
    );
    store_prop(&mut m, pvc_bb, pv_this, "__shared", w_sh);
    let add_prov_cal = load_prop(&mut m, pvc_bb, pv_this, "addProvidedVar");
    let (prov_sh_iid, _) = emit_call(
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

    let (s_ctor, svc_bb, svc_p) = add_fn(&mut m, "SubView", FunctionKind::Constructor, 2);
    let sv_self = emit(&mut m, svc_bb, Op::LoadFunction);
    let (sv_sup_iid, sv_this) = emit_call(
        &mut m,
        svc_bb,
        sv_self,
        None,
        vec![svc_p[3], svc_p[4]],
        CallKind::Super,
    );
    let ic_cal = load_prop(&mut m, svc_bb, sv_this, "initializeConsume");
    let sh_str_s = load_string(&mut m, svc_bb, "shared");
    let (cw_sh_iid, cw_sh) = emit_call(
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
    let cw_set_load_iid = def_inst(&m, cw_set);
    let write_ref = load_method_ref(&mut m, sir_bb, fn_cons_write);
    let (cw_set_call_iid, _) = emit_call(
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
            name: base_view_sym,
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
    let parent_cls_site = def_inst(&m, parent_cls);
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
    let sub_cls_site = def_inst(&m, sub_cls);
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
    let mut reactive = new_reactive_for(&m, &links, &BTreeMap::new());
    reactive
        .reactive_view_classes
        .extend([parent_cls_site, sub_cls_site]);
    let _ = (pv_sup_iid, sv_sup_iid);
    reactive.wrapper_calls.insert(
        w_act_iid,
        WrapperCallSite {
            func: p_ctor,
            kind: ReactiveWrapperKind::ObservedLocal,
            init_arg: Some(fn_init_ref),
            channel_domain: None,
            channel_key_val: None,
            channel_key: None,
            channel_two_way: false,
        },
    );
    reactive.wrapper_calls.insert(
        w_sh_iid,
        WrapperCallSite {
            func: p_ctor,
            kind: ReactiveWrapperKind::ObservedLocal,
            init_arg: Some(fn_init_ref),
            channel_domain: None,
            channel_key_val: None,
            channel_key: None,
            channel_two_way: false,
        },
    );
    reactive.provide_calls_by_inst.insert(
        prov_sh_iid,
        ContextProvideSite {
            call_inst: prov_sh_iid,
            func: p_ctor,
            alias: shared_sym,
            value: w_sh,
        },
    );
    reactive.wrapper_calls.insert(
        cw_sh_iid,
        WrapperCallSite {
            func: s_ctor,
            kind: ReactiveWrapperKind::ContextConsume { alias: shared_sym },
            init_arg: None,
            channel_domain: None,
            channel_key_val: None,
            channel_key: None,
            channel_two_way: false,
        },
    );
    reactive.wrapper_method_calls.insert(
        cw_set_call_iid,
        WrapperMethodSite {
            func: s_ir,
            load_inst: cw_set_load_iid,
            recv: cw_loaded,
            op: WrapperMethodOp::Set(write_ref),
        },
    );
    reactive.rebuild_derived_tables();

    let base_cg = CallGraph::build_with_reactive(&m, &links, &reactive);
    let reactive_arc = Arc::new(reactive);
    let (pta_cg, _, _) = analyze_with_links_and_roots(
        &m,
        &links,
        &base_cg,
        &PtaConfig {
            reactive_model: Some(Arc::clone(&reactive_arc)),
            ..PtaConfig::default()
        },
        None,
    )
    .into_parts();
    let closed = ClosedDispatchIndex::build_default_with_reactive(
        &m,
        &links,
        &reactive_arc,
        &base_cg,
        &NoAliasOracle,
        None,
    );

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

    assert_eq!(pta_cg.callees_of_call_at(sub_act_call), &[fn_sub_custom]);
    assert_eq!(
        closed.resolved_callees(sub_act_call),
        Some([fn_sub_custom].as_slice())
    );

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
fn root_registration_call_keeps_page_sealed_under_mutator_presence() {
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
    let base_view = try_global(&mut m, main_bb, "BaseView");
    let my_page_cls = define_class(
        &mut m,
        main_bb,
        my_ctor,
        Some(base_view),
        &[("cleanHelper", my_helper, FunctionKind::Function, false)],
    );
    let my_page_cls_site = def_inst(&m, my_page_cls);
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

    let create_fn = load_prop(&mut m, main_bb, base_view, "create");
    let (create_call, _) = emit_call(
        &mut m,
        main_bb,
        create_fn,
        Some(base_view),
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
    let mut reactive = new_reactive_for(&m, &links, &BTreeMap::new());
    reactive.reactive_view_classes.insert(my_page_cls_site);
    reactive.root_registration_calls.insert(create_call);
    assert!(reactive.is_root_registration_call(create_call));

    let base_cg = CallGraph::build_with_reactive(&m, &links, &reactive);
    assert!(!base_cg.edge_at(helper_call).unwrap().resolution_complete);

    let closed = ClosedDispatchIndex::build_default_with_reactive(
        &m,
        &links,
        &reactive,
        &base_cg,
        &NoAliasOracle,
        None,
    );
    assert!(closed.is_call_closed(helper_call));
    assert_eq!(
        closed.resolved_callees(helper_call),
        Some([my_helper].as_slice())
    );
    let ref_cg = CallGraph::refine_with_closed_dispatch(&m, &links, &base_cg, &closed);
    assert!(ref_cg.edge_at(helper_call).unwrap().resolution_complete);
    assert_eq!(ref_cg.callees_of_call_at(helper_call), &[my_helper]);
}
