//! `ViewPU` `super(...)`, `declareWatch`, render closures, `ViewV2` `initParam`/`updateParam`,
//! and `SubscriberManager` bookkeeping PTA & Closed-Dispatch regression test.

use super::ctor_0cfa_and_super::{add_cls_fn, build_class_members_const};
use super::viewpu_sdk_fixture::{ViewPuSdkMethodsFixture, build_viewpu_sdk_methods_fixture};
use super::*;
use erek_ir::{ClassData, EsModule, FunctionKind, ModuleRequest};

#[test]
fn viewpu_super_under_dyn_global_declare_watch_render_closures_bookkeeping_param_sync_and_subscriber_manager()
 {
    let ViewPuSdkMethodsFixture {
        mut m,
        cid,
        about_del_fn,
        album_ctor,
        c_albums_str,
        c_count_str,
        c_empty_obj,
        c_on_count_str,
        c_undef,
        c_zero,
        child_card_read,
        child_card_read_iid,
        child_ctor,
        child_new_iid,
        child_pl_marker_iid,
        child_render,
        ds_ctor,
        ds_get_first,
        ds_mutate_secret,
        fe_call_iid,
        fe_item,
        if_marker_iid,
        init_item_iid,
        init_render_fn,
        s_about_to_be_deleted,
        s_create,
        s_data_source,
        s_declare_watch,
        s_finalize,
        s_get_first,
        s_initial_render,
        s_mutate_secret,
        s_on_albums_changed,
        s_on_count_changed,
        s_render_card,
        s_view_pu,
        s_view_v2,
        super_pl_fn,
        super_pl_marker_iid,
        upd_item_iid,
        wa_album,
        wa_call_iid,
        wa_ds,
        wa_ds_iid,
        watch_albums_fn,
        watch_count_fn,
        wc_ds,
        wc_ds_iid,
    } = build_viewpu_sdk_methods_fixture();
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

    let (aug, harness_fid) = synth_cloned(&m, None).expect("harness");
    let links = ohos_links_with_harness(&aug, Some(harness_fid));
    let arkui = build_ohos_reactive_index(&aug, &links);
    assert!(
        !arkui.is_view_class_escaped(child_cls_iid),
        "ChildCardView passed as args[1] of observeComponentCreation2 must NOT be marked escaped"
    );

    let base = ohos_cg_with_links(&aug, &links);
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
            oracle.site_may_escape_to_host(site),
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
    let lex_env = erek_analysis::dataflow::lex_env::StaticLexEnvIndex::build(&aug, &links);
    let coro = erek_analysis::control::CoroutineIndex::build(&aug);
    let closed = ClosedDispatchIndex::build_with_reactive(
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
