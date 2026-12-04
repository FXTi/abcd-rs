//! Auxiliary `AlbumInfo`, `AlbumSetDataSource`, `ChildCardView extends ViewV2`, and
//! `AlbumSetPage` render/teardown method fixture builder for `ViewPU` SDK PTA tests.

use super::ctor_0cfa_and_super::{add_cls_fn, make_esm_module};
use super::*;
use erek_ir::FunctionKind;

pub(crate) struct ViewPuSdkMethodsFixture {
    pub(crate) m: Module,
    pub(crate) cid: ClassId,
    pub(crate) about_del_fn: FuncId,
    pub(crate) album_ctor: FuncId,
    pub(crate) c_albums_str: erek_ir::ConstId,
    pub(crate) c_count_str: erek_ir::ConstId,
    pub(crate) c_empty_obj: erek_ir::ConstId,
    pub(crate) c_on_count_str: erek_ir::ConstId,
    pub(crate) c_undef: erek_ir::ConstId,
    pub(crate) c_zero: erek_ir::ConstId,
    pub(crate) child_card_read: ValueId,
    pub(crate) child_card_read_iid: InstId,
    pub(crate) child_ctor: FuncId,
    pub(crate) child_new_iid: InstId,
    pub(crate) child_pl_marker_iid: InstId,
    pub(crate) child_render: FuncId,
    pub(crate) ds_ctor: FuncId,
    pub(crate) ds_get_first: FuncId,
    pub(crate) ds_mutate_secret: FuncId,
    pub(crate) fe_call_iid: InstId,
    pub(crate) fe_item: ValueId,
    pub(crate) if_marker_iid: InstId,
    pub(crate) init_item_iid: InstId,
    pub(crate) init_render_fn: FuncId,
    pub(crate) s_about_to_be_deleted: Sym,
    pub(crate) s_create: Sym,
    pub(crate) s_data_source: Sym,
    pub(crate) s_declare_watch: Sym,
    pub(crate) s_finalize: Sym,
    pub(crate) s_get_first: Sym,
    pub(crate) s_initial_render: Sym,
    pub(crate) s_mutate_secret: Sym,
    pub(crate) s_on_albums_changed: Sym,
    pub(crate) s_on_count_changed: Sym,
    pub(crate) s_render_card: Sym,
    pub(crate) s_view_pu: Sym,
    pub(crate) s_view_v2: Sym,
    pub(crate) super_pl_fn: FuncId,
    pub(crate) super_pl_marker_iid: InstId,
    pub(crate) upd_item_iid: InstId,
    pub(crate) wa_album: ValueId,
    pub(crate) wa_call_iid: InstId,
    pub(crate) wa_ds: ValueId,
    pub(crate) wa_ds_iid: InstId,
    pub(crate) watch_albums_fn: FuncId,
    pub(crate) watch_count_fn: FuncId,
    pub(crate) wc_ds: ValueId,
    pub(crate) wc_ds_iid: InstId,
}

pub(crate) fn build_viewpu_sdk_methods_fixture() -> ViewPuSdkMethodsFixture {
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

    ViewPuSdkMethodsFixture {
        m,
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
    }
}
