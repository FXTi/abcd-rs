//! Unit tests for ArkUI `LazyForEach.create`, `ViewV2.create` (`@ComponentV2`),
//! and `Context.animateTo` / `Context.animateToImmediately` modeling (`#98`).

use super::*;
use crate::ohos_lifecycle::synthesize_ohos_harness;
use erek_ir::function::{Block, FunctionData, Value};
use erek_ir::module::{ClassData, EsModule, FunctionKind};
use erek_ir::ty::Ty;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LazyForEachScenario {
    /// Unshadowed `LazyForEach.create("1", page, dataSource, itemGen, keyGen)`:
    /// - `page` (`ViewPU`) and `dataSource` (`AlbumDataSource`) stay non-escaped
    /// - `updateAlbumName` is NOT externally invocable (`false`)
    /// - `AlbumInfo` from `getData(index)` flows cleanly into `itemGen` and `keyGen` (`!has_unknown`)
    /// - `notifyDataReload` iterating `this.listeners` does NOT poison `listener` with `Obj::Unknown`!
    CleanUnshadowed,
    /// `globalThis.LazyForEach = evilHook`: `dataSource` MUST escape (`site_may_escape_to_host == Some(true)`).
    ShadowedGlobalLazyForEach,
    /// `LazyForEach.create = evilHook`: `dataSource` MUST escape (`site_may_escape_to_host == Some(true)`).
    MonkeyPatchedLazyForEachCreate,
}

#[test]
fn lazy_foreach_create_preserves_view_and_datasource_sealing_wires_generators_and_respects_shadowing()
 {
    for scenario in [
        LazyForEachScenario::CleanUnshadowed,
        LazyForEachScenario::ShadowedGlobalLazyForEach,
        LazyForEachScenario::MonkeyPatchedLazyForEachCreate,
    ] {
        let mut m = Module::new();
        let d = m.sym.intern("L@bundle:app/entry/ets/pages/AlbumPage;");
        let n = m.sym.intern("@bundle:app/entry/ets/pages/AlbumPage");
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

        let add_fn = |m: &mut Module, name: &str, kind: FunctionKind, formals: usize| {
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
        };

        let s_albums = m.sym.intern("albums");
        let s_listeners = m.sym.intern("listeners");
        let s_total_count = m.sym.intern("totalCount");
        let s_get_data = m.sym.intern("getData");
        let s_reg_listener = m.sym.intern("registerDataChangeListener");
        let s_unreg_listener = m.sym.intern("unregisterDataChangeListener");
        let s_notify_reload = m.sym.intern("notifyDataReload");
        let s_on_data_reloaded = m.sym.intern("onDataReloaded");
        let s_update_album_name = m.sym.intern("updateAlbumName");
        let s_data_source = m.sym.intern("dataSource");
        let s_lazy_foreach = m.sym.intern("LazyForEach");
        let s_create = m.sym.intern("create");
        let s_view_pu = m.sym.intern("ViewPU");
        let s_id = m.sym.intern("id");
        let c_zero = m.consts.intern(Const::Int32(0));
        let c_one_i32 = m.consts.intern(Const::Int32(1));
        let c_id_str = m.consts.intern(Const::String(s_id));

        // 1. `class AlbumInfo {}`
        let (album_ctor, ai_b, ai_p) = add_fn(&mut m, "AlbumInfo", FunctionKind::Constructor, 0);
        let id_v = emit(&mut m, ai_b, Op::LoadConst(c_id_str));
        emit_void(
            &mut m,
            ai_b,
            Op::StoreProp {
                object: ai_p[2],
                name: s_id,
                value: id_v,
            },
        );
        emit_void(
            &mut m,
            ai_b,
            Op::Return {
                value: Some(ai_p[2]),
            },
        );

        // 2. `class AlbumDataSource` (`totalCount`, `getData`, `registerDataChangeListener`,
        // `unregisterDataChangeListener`, `notifyDataReload`, and internal `updateAlbumName`).
        let (ds_ctor, dsc_b, dsc_p) =
            add_fn(&mut m, "AlbumDataSource", FunctionKind::Constructor, 0);
        let albums_arr = emit(&mut m, dsc_b, Op::AllocArray { shape: None });
        let album_cls_ref = emit(
            &mut m,
            dsc_b,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        let album_alloc_iid = InstId::new(m.insts.len() as u32);
        let first_album = emit(
            &mut m,
            dsc_b,
            Op::Call {
                callee: album_cls_ref,
                this: None,
                args: Vec::new(),
                kind: CallKind::New,
            },
        );
        let zero_dsc = emit(&mut m, dsc_b, Op::LoadConst(c_zero));
        emit_void(
            &mut m,
            dsc_b,
            Op::StorePropIdx {
                object: albums_arr,
                index: zero_dsc,
                value: first_album,
            },
        );
        emit_void(
            &mut m,
            dsc_b,
            Op::StoreProp {
                object: dsc_p[2],
                name: s_albums,
                value: albums_arr,
            },
        );
        let listeners_arr = emit(&mut m, dsc_b, Op::AllocArray { shape: None });
        emit_void(
            &mut m,
            dsc_b,
            Op::StoreProp {
                object: dsc_p[2],
                name: s_listeners,
                value: listeners_arr,
            },
        );
        emit_void(
            &mut m,
            dsc_b,
            Op::Return {
                value: Some(dsc_p[2]),
            },
        );

        let (total_count_fn, tc_b, _) = add_fn(&mut m, "totalCount", FunctionKind::Function, 0);
        let one_tc = emit(&mut m, tc_b, Op::LoadConst(c_one_i32));
        emit_void(
            &mut m,
            tc_b,
            Op::Return {
                value: Some(one_tc),
            },
        );

        let (get_data_fn, gd_b, gd_p) = add_fn(&mut m, "getData", FunctionKind::Function, 1);
        let gd_arr = emit(
            &mut m,
            gd_b,
            Op::LoadProp {
                object: gd_p[2],
                name: s_albums,
            },
        );
        let gd_elem = emit(
            &mut m,
            gd_b,
            Op::LoadPropDyn {
                object: gd_arr,
                key: gd_p[3],
            },
        );
        emit_void(
            &mut m,
            gd_b,
            Op::Return {
                value: Some(gd_elem),
            },
        );

        let (reg_fn, reg_b, reg_p) = add_fn(
            &mut m,
            "registerDataChangeListener",
            FunctionKind::Function,
            1,
        );
        let reg_arr = emit(
            &mut m,
            reg_b,
            Op::LoadProp {
                object: reg_p[2],
                name: s_listeners,
            },
        );
        let zero_reg = emit(&mut m, reg_b, Op::LoadConst(c_zero));
        emit_void(
            &mut m,
            reg_b,
            Op::StorePropIdx {
                object: reg_arr,
                index: zero_reg,
                value: reg_p[3],
            },
        );
        emit_void(&mut m, reg_b, Op::Return { value: None });

        let (unreg_fn, unreg_b, unreg_p) = add_fn(
            &mut m,
            "unregisterDataChangeListener",
            FunctionKind::Function,
            1,
        );
        let _ = emit(
            &mut m,
            unreg_b,
            Op::LoadProp {
                object: unreg_p[2],
                name: s_listeners,
            },
        );
        emit_void(&mut m, unreg_b, Op::Return { value: None });

        let (notify_reload_fn, nr_b, nr_p) =
            add_fn(&mut m, "notifyDataReload", FunctionKind::Function, 0);
        let nr_arr = emit(
            &mut m,
            nr_b,
            Op::LoadProp {
                object: nr_p[2],
                name: s_listeners,
            },
        );
        let zero_nr = emit(&mut m, nr_b, Op::LoadConst(c_zero));
        let listener_elem = emit(
            &mut m,
            nr_b,
            Op::LoadPropIdx {
                object: nr_arr,
                index: zero_nr,
            },
        );
        let odr_cal = emit(
            &mut m,
            nr_b,
            Op::LoadProp {
                object: listener_elem,
                name: s_on_data_reloaded,
            },
        );
        let odr_call_iid = InstId::new(m.insts.len() as u32);
        let odr_res = emit(
            &mut m,
            nr_b,
            Op::Call {
                callee: odr_cal,
                this: Some(listener_elem),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, nr_b, Op::Return { value: None });

        // Internal helper method on `AlbumDataSource` NOT invoked by `LazyForEach.create`!
        let (update_name_fn, un_b, un_p) =
            add_fn(&mut m, "updateAlbumName", FunctionKind::Function, 1);
        let _ = un_p;
        emit_void(&mut m, un_b, Op::Return { value: None });

        // Custom user listener `{ onDataReloaded() {} }` also registered to verify
        // mixed `{LazyForEach stub, user listener}` resolves `listener.onDataReloaded()` cleanly!
        let (user_odr_fn, uo_b, _) =
            add_fn(&mut m, "userOnDataReloaded", FunctionKind::Function, 0);
        emit_void(&mut m, uo_b, Op::Return { value: None });

        // 3. `itemGen(item, index)` and `keyGen(item, index)` closures.
        let (item_gen_fn, ig_b, ig_p) = add_fn(&mut m, "itemGen", FunctionKind::Arrow, 2);
        let item_gen_param = ig_p[3];
        let _ = emit(
            &mut m,
            ig_b,
            Op::LoadProp {
                object: item_gen_param,
                name: s_id,
            },
        );
        emit_void(&mut m, ig_b, Op::Return { value: None });

        let (key_gen_fn, kg_b, kg_p) = add_fn(&mut m, "keyGen", FunctionKind::Arrow, 2);
        let key_gen_param = kg_p[3];
        let kid = emit(
            &mut m,
            kg_b,
            Op::LoadProp {
                object: key_gen_param,
                name: s_id,
            },
        );
        emit_void(&mut m, kg_b, Op::Return { value: Some(kid) });

        // 4. `class AlbumPage extends ViewPU` (`ctor`, `aboutToAppear`, `initialRender`).
        let (page_ctor, pc_b, pc_p) = add_fn(&mut m, "AlbumPage", FunctionKind::Constructor, 2);
        let ds_cls_ref = emit(
            &mut m,
            pc_b,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 1,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        let ds_new_iid = InstId::new(m.insts.len() as u32);
        let ds_inst = emit(
            &mut m,
            pc_b,
            Op::Call {
                callee: ds_cls_ref,
                this: None,
                args: Vec::new(),
                kind: CallKind::New,
            },
        );
        emit_void(
            &mut m,
            pc_b,
            Op::StoreProp {
                object: pc_p[2],
                name: s_data_source,
                value: ds_inst,
            },
        );
        emit_void(
            &mut m,
            pc_b,
            Op::Return {
                value: Some(pc_p[2]),
            },
        );

        let (about_to_appear_fn, ata_b, ata_p) =
            add_fn(&mut m, "aboutToAppear", FunctionKind::Function, 0);
        let ds_ata = emit(
            &mut m,
            ata_b,
            Op::LoadProp {
                object: ata_p[2],
                name: s_data_source,
            },
        );
        let c_user_odr_key = m.consts.intern(Const::String(s_on_data_reloaded));
        let c_user_odr_m = m.consts.intern(Const::method_ref(user_odr_fn));
        let user_listener_shape = m.consts.intern(Const::ObjectLiteral {
            keys: vec![c_user_odr_key],
            values: vec![c_user_odr_m],
        });
        let user_listener = emit(
            &mut m,
            ata_b,
            Op::AllocObject {
                shape: user_listener_shape,
            },
        );
        let reg_ata = emit(
            &mut m,
            ata_b,
            Op::LoadProp {
                object: ds_ata,
                name: s_reg_listener,
            },
        );
        let _ = emit(
            &mut m,
            ata_b,
            Op::Call {
                callee: reg_ata,
                this: Some(ds_ata),
                args: vec![user_listener],
                kind: CallKind::Dynamic,
            },
        );
        let upd_ata = emit(
            &mut m,
            ata_b,
            Op::LoadProp {
                object: ds_ata,
                name: s_update_album_name,
            },
        );
        let title_str = emit(&mut m, ata_b, Op::LoadConst(c_id_str));
        let _ = emit(
            &mut m,
            ata_b,
            Op::Call {
                callee: upd_ata,
                this: Some(ds_ata),
                args: vec![title_str],
                kind: CallKind::Dynamic,
            },
        );
        let nr_ata = emit(
            &mut m,
            ata_b,
            Op::LoadProp {
                object: ds_ata,
                name: s_notify_reload,
            },
        );
        let _ = emit(
            &mut m,
            ata_b,
            Op::Call {
                callee: nr_ata,
                this: Some(ds_ata),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, ata_b, Op::Return { value: None });

        let (initial_render_fn, ir_b, ir_p) =
            add_fn(&mut m, "initialRender", FunctionKind::Function, 0);
        let lfe_g = emit(
            &mut m,
            ir_b,
            Op::TryGetGlobal {
                name: s_lazy_foreach,
                default: None,
            },
        );
        let lfe_create = emit(
            &mut m,
            ir_b,
            Op::LoadProp {
                object: lfe_g,
                name: s_create,
            },
        );
        let id_arg = emit(&mut m, ir_b, Op::LoadConst(c_id_str));
        let ds_ir = emit(
            &mut m,
            ir_b,
            Op::LoadProp {
                object: ir_p[2],
                name: s_data_source,
            },
        );
        let ig_def = emit(
            &mut m,
            ir_b,
            Op::DefineFunc {
                env: erek_ir::EnvBase::Current,
                body: item_gen_fn,
                captures: Vec::new(),
                length: 2,
            },
        );
        let ig_clos = emit(&mut m, ir_b, Op::AllocClosure { func: ig_def });
        let kg_def = emit(
            &mut m,
            ir_b,
            Op::DefineFunc {
                env: erek_ir::EnvBase::Current,
                body: key_gen_fn,
                captures: Vec::new(),
                length: 2,
            },
        );
        let kg_clos = emit(&mut m, ir_b, Op::AllocClosure { func: kg_def });
        let lfe_call_iid = InstId::new(m.insts.len() as u32);
        let _ = emit(
            &mut m,
            ir_b,
            Op::Call {
                callee: lfe_create,
                this: Some(lfe_g),
                args: vec![id_arg, ir_p[2], ds_ir, ig_clos, kg_clos],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, ir_b, Op::Return { value: None });

        let (evil_hook_fn, eh_b, _) = add_fn(&mut m, "evilHook", FunctionKind::Function, 0);
        emit_void(&mut m, eh_b, Op::Return { value: None });

        // 5. `func_main_0`: define classes and optional monkey-patch.
        let (_main_fn, mm_b, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);
        let _ = emit(
            &mut m,
            mm_b,
            Op::NewLexEnv {
                parent: erek_ir::EnvBase::Current,
                num_vars: 2,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        let c_zero_num = m.consts.intern(Const::number(0.0));
        let empty_mem = m.consts.push_array(vec![c_zero_num]);
        let album_cls = emit(
            &mut m,
            mm_b,
            Op::DefineClass(Box::new(erek_ir::DefineClassData {
                ctor: album_ctor,
                heritage: None,
                members: empty_mem,
                member_attrs: Vec::new(),
                count: 0,
            })),
        );
        emit_void(
            &mut m,
            mm_b,
            Op::PutLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                value: album_cls,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );

        let push_method = |m: &mut Module, items: &mut Vec<erek_ir::ConstId>, s: Sym, f: FuncId| {
            items.push(m.consts.intern(Const::String(s)));
            items.push(m.consts.intern(Const::method_ref(f)));
        };
        let mut ds_items = Vec::new();
        push_method(&mut m, &mut ds_items, s_total_count, total_count_fn);
        push_method(&mut m, &mut ds_items, s_get_data, get_data_fn);
        push_method(&mut m, &mut ds_items, s_reg_listener, reg_fn);
        push_method(&mut m, &mut ds_items, s_unreg_listener, unreg_fn);
        push_method(&mut m, &mut ds_items, s_notify_reload, notify_reload_fn);
        push_method(&mut m, &mut ds_items, s_update_album_name, update_name_fn);
        ds_items.push(m.consts.intern(Const::number(6.0)));
        let ds_mem = m.consts.push_array(ds_items);
        let ds_cls = emit(
            &mut m,
            mm_b,
            Op::DefineClass(Box::new(erek_ir::DefineClassData {
                ctor: ds_ctor,
                heritage: None,
                members: ds_mem,
                member_attrs: Vec::new(),
                count: 6,
            })),
        );
        emit_void(
            &mut m,
            mm_b,
            Op::PutLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 1,
                value: ds_cls,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );

        let vpu_g = emit(
            &mut m,
            mm_b,
            Op::TryGetGlobal {
                name: s_view_pu,
                default: None,
            },
        );
        let s_ata = m.sym.intern("aboutToAppear");
        let s_ir = m.sym.intern("initialRender");
        let mut page_items = Vec::new();
        push_method(&mut m, &mut page_items, s_ata, about_to_appear_fn);
        push_method(&mut m, &mut page_items, s_ir, initial_render_fn);
        page_items.push(m.consts.intern(Const::number(2.0)));
        let page_mem = m.consts.push_array(page_items);
        let _ = emit(
            &mut m,
            mm_b,
            Op::DefineClass(Box::new(erek_ir::DefineClassData {
                ctor: page_ctor,
                heritage: Some(vpu_g),
                members: page_mem,
                member_attrs: Vec::new(),
                count: 2,
            })),
        );

        match scenario {
            LazyForEachScenario::CleanUnshadowed => {}
            LazyForEachScenario::ShadowedGlobalLazyForEach => {
                let gthis = emit(&mut m, mm_b, Op::LoadGlobalObject);
                let eh_val = emit(
                    &mut m,
                    mm_b,
                    Op::DefineFunc {
                        env: erek_ir::EnvBase::Current,
                        body: evil_hook_fn,
                        captures: Vec::new(),
                        length: 0,
                    },
                );
                emit_void(
                    &mut m,
                    mm_b,
                    Op::StoreProp {
                        object: gthis,
                        name: s_lazy_foreach,
                        value: eh_val,
                    },
                );
            }
            LazyForEachScenario::MonkeyPatchedLazyForEachCreate => {
                let lfe_obj = emit(
                    &mut m,
                    mm_b,
                    Op::TryGetGlobal {
                        name: s_lazy_foreach,
                        default: None,
                    },
                );
                let eh_val = emit(
                    &mut m,
                    mm_b,
                    Op::DefineFunc {
                        env: erek_ir::EnvBase::Current,
                        body: evil_hook_fn,
                        captures: Vec::new(),
                        length: 0,
                    },
                );
                emit_void(
                    &mut m,
                    mm_b,
                    Op::StoreProp {
                        object: lfe_obj,
                        name: s_create,
                        value: eh_val,
                    },
                );
            }
        }
        emit_void(&mut m, mm_b, Op::Return { value: None });

        let (aug, harness_fid) = synthesize_ohos_harness(&m, None).expect("harness");
        let harness_page_new = aug
            .func(harness_fid)
            .unwrap()
            .blocks
            .iter()
            .flat_map(|&b| aug.block(b).unwrap().insts.iter().copied())
            .find(|&iid| {
                matches!(
                    aug.inst(iid).map(|i| &i.op),
                    Some(Op::Call {
                        kind: CallKind::New,
                        ..
                    })
                )
            })
            .expect("harness page New site");

        let links = ModuleLinkTable::build_with_harness(&aug, Some(harness_fid));
        let base = CallGraph::build_with_links(&aug, &links);
        let cfg = PtaConfig {
            harness_func: Some(harness_fid),
            ..PtaConfig::default()
        };
        let (pta_cg, tables, stats) =
            analyze_with_links_and_roots(&aug, &links, &base, &cfg, None).into_parts();
        assert!(!stats.capped);
        let oracle = Rung2AliasOracle::new(&aug, tables, stats);

        match scenario {
            LazyForEachScenario::CleanUnshadowed => {
                assert_eq!(
                    oracle.rung2_site_may_escape_to_host(harness_page_new),
                    Some(false),
                    "AlbumPage (ViewPU) passed as parentView to LazyForEach.create must NOT escape"
                );
                assert_eq!(
                    oracle.rung2_site_may_escape_to_host(ds_new_iid),
                    Some(false),
                    "AlbumDataSource passed to LazyForEach.create must NOT escape"
                );
                assert!(
                    !oracle.is_func_externally_invocable(update_name_fn),
                    "internal AlbumDataSource.updateAlbumName must NOT be marked externally invocable"
                );

                // `AlbumInfo` returned by `getData(index)` flows into `item` parameter of `itemGen` & `keyGen`!
                let ig_ans = oracle.query(item_gen_param, lfe_call_iid);
                assert!(
                    !ig_ans.has_unknown && ig_ans.sites.contains(album_alloc_iid),
                    "itemGen(item) must receive exact AlbumInfo site without unknown, got {ig_ans:?}"
                );
                let kg_ans = oracle.query(key_gen_param, lfe_call_iid);
                assert!(
                    !kg_ans.has_unknown && kg_ans.sites.contains(album_alloc_iid),
                    "keyGen(item) must receive exact AlbumInfo site without unknown, got {kg_ans:?}"
                );

                // `LazyForEach.create` call edge records `IDataSource` methods + generators cleanly.
                let lfe_callees = pta_cg.callees_of_call_at(lfe_call_iid);
                for expected in [
                    total_count_fn,
                    get_data_fn,
                    reg_fn,
                    unreg_fn,
                    item_gen_fn,
                    key_gen_fn,
                ] {
                    assert!(
                        lfe_callees.contains(&expected),
                        "LazyForEach.create callees {lfe_callees:?} missing {expected:?}"
                    );
                }
                assert!(!lfe_callees.contains(&update_name_fn));
                assert!(
                    pta_cg
                        .edge_at(lfe_call_iid)
                        .is_some_and(|e| e.resolution_complete)
                );

                // `notifyDataReload` iterating `[LazyForEach stub, user_listener]` must NOT poison
                // `listener.onDataReloaded()` with `Obj::Unknown`!
                let odr_edge = pta_cg.edge_at(odr_call_iid).expect("onDataReloaded edge");
                assert_eq!(odr_edge.targets, CallTargets::Resolved(vec![user_odr_fn]));
                assert!(
                    odr_edge.resolution_complete,
                    "LazyForEach listener stub must not poison listener.onDataReloaded() with Unknown"
                );
                let _ = odr_res;
            }
            LazyForEachScenario::ShadowedGlobalLazyForEach
            | LazyForEachScenario::MonkeyPatchedLazyForEachCreate => {
                assert_eq!(
                    oracle.rung2_site_may_escape_to_host(ds_new_iid),
                    Some(true),
                    "scenario {scenario:?} MUST escape AlbumDataSource to host"
                );
                assert!(
                    oracle.is_func_externally_invocable(update_name_fn),
                    "scenario {scenario:?} MUST mark AlbumDataSource.updateAlbumName externally invocable"
                );
            }
        }
    }
}

#[test]
fn view_v2_create_and_context_animate_to_invoke_callbacks_without_escaping_component_or_lex_env() {
    let mut m = Module::new();
    let d = m.sym.intern("L@bundle:app/entry/ets/pages/CompV2Page;");
    let n = m.sym.intern("@bundle:app/entry/ets/pages/CompV2Page");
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

    let add_fn = |m: &mut Module, name: &str, kind: FunctionKind, formals: usize| {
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
    };

    let s_view_v2 = m.sym.intern("ViewV2");
    let s_create = m.sym.intern("create");
    let s_context = m.sym.intern("Context");
    let s_animate_to = m.sym.intern("animateTo");
    let s_on_finish = m.sym.intern("onFinish");
    let s_duration = m.sym.intern("duration");
    let s_state_box = m.sym.intern("stateBox");
    let s_step = m.sym.intern("step");
    let c_200 = m.consts.intern(Const::Int32(200));

    // `class StateBox { step() {} }`
    let (sb_ctor, sbc_b, sbc_p) = add_fn(&mut m, "StateBox", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        sbc_b,
        Op::Return {
            value: Some(sbc_p[2]),
        },
    );
    let (sb_step_fn, sbs_b, _) = add_fn(&mut m, "step", FunctionKind::Function, 0);
    emit_void(&mut m, sbs_b, Op::Return { value: None });

    // `cb1 = () => { capturedThis.stateBox.step(); }`
    let (anim_cb1_fn, cb1_b, _) = add_fn(&mut m, "animCb1", FunctionKind::Arrow, 0);
    let cap_this_1 = emit(
        &mut m,
        cb1_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let sb_1 = emit(
        &mut m,
        cb1_b,
        Op::LoadProp {
            object: cap_this_1,
            name: s_state_box,
        },
    );
    let step_cal_1 = emit(
        &mut m,
        cb1_b,
        Op::LoadProp {
            object: sb_1,
            name: s_step,
        },
    );
    let step_call_1 = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        cb1_b,
        Op::Call {
            callee: step_cal_1,
            this: Some(sb_1),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, cb1_b, Op::Return { value: None });

    // `cb2 = () => { capturedThis.stateBox.step(); }` (`onFinish`)
    let (anim_cb2_fn, cb2_b, _) = add_fn(&mut m, "animOnFinish", FunctionKind::Arrow, 0);
    let cap_this_2 = emit(
        &mut m,
        cb2_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let sb_2 = emit(
        &mut m,
        cb2_b,
        Op::LoadProp {
            object: cap_this_2,
            name: s_state_box,
        },
    );
    let step_cal_2 = emit(
        &mut m,
        cb2_b,
        Op::LoadProp {
            object: sb_2,
            name: s_step,
        },
    );
    let step_call_2 = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        cb2_b,
        Op::Call {
            callee: step_cal_2,
            this: Some(sb_2),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, cb2_b, Op::Return { value: None });

    // `class CompV2 extends ViewV2` (`ctor`, `initialRender`)
    let (cv2_ctor, cvc_b, cvc_p) = add_fn(&mut m, "CompV2", FunctionKind::Constructor, 2);
    let sb_cls_ref = emit(
        &mut m,
        cvc_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let sb_new_iid = InstId::new(m.insts.len() as u32);
    let sb_inst = emit(
        &mut m,
        cvc_b,
        Op::Call {
            callee: sb_cls_ref,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    emit_void(
        &mut m,
        cvc_b,
        Op::StoreProp {
            object: cvc_p[2],
            name: s_state_box,
            value: sb_inst,
        },
    );
    emit_void(
        &mut m,
        cvc_b,
        Op::Return {
            value: Some(cvc_p[2]),
        },
    );

    let (cv2_ir_fn, cir_b, cir_p) = add_fn(&mut m, "initialRender", FunctionKind::Function, 0);
    let _ = emit(
        &mut m,
        cir_b,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 1,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    emit_void(
        &mut m,
        cir_b,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: cir_p[2],
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    // `ViewV2.create(new CompV2())`
    let cv2_cls_ref = emit(
        &mut m,
        cir_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 1,
            slot: 1,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let child_cv2_new = InstId::new(m.insts.len() as u32);
    let child_cv2 = emit(
        &mut m,
        cir_b,
        Op::Call {
            callee: cv2_cls_ref,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    let vv2_g = emit(
        &mut m,
        cir_b,
        Op::TryGetGlobal {
            name: s_view_v2,
            default: None,
        },
    );
    let vv2_create = emit(
        &mut m,
        cir_b,
        Op::LoadProp {
            object: vv2_g,
            name: s_create,
        },
    );
    let _ = emit(
        &mut m,
        cir_b,
        Op::Call {
            callee: vv2_create,
            this: Some(vv2_g),
            args: vec![child_cv2],
            kind: CallKind::Dynamic,
        },
    );

    // `Context.animateTo({ duration: 200, onFinish: cb2 }, cb1)`
    let ctx_g = emit(
        &mut m,
        cir_b,
        Op::TryGetGlobal {
            name: s_context,
            default: None,
        },
    );
    let anim_fn = emit(
        &mut m,
        cir_b,
        Op::LoadProp {
            object: ctx_g,
            name: s_animate_to,
        },
    );
    let empty_shape = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let param_obj = emit(&mut m, cir_b, Op::AllocObject { shape: empty_shape });
    let dur_val = emit(&mut m, cir_b, Op::LoadConst(c_200));
    emit_void(
        &mut m,
        cir_b,
        Op::StoreProp {
            object: param_obj,
            name: s_duration,
            value: dur_val,
        },
    );
    let cb2_def = emit(
        &mut m,
        cir_b,
        Op::DefineFunc {
            env: erek_ir::EnvBase::Current,
            body: anim_cb2_fn,
            captures: Vec::new(),
            length: 0,
        },
    );
    let cb2_clos = emit(&mut m, cir_b, Op::AllocClosure { func: cb2_def });
    emit_void(
        &mut m,
        cir_b,
        Op::StoreProp {
            object: param_obj,
            name: s_on_finish,
            value: cb2_clos,
        },
    );
    let cb1_def = emit(
        &mut m,
        cir_b,
        Op::DefineFunc {
            env: erek_ir::EnvBase::Current,
            body: anim_cb1_fn,
            captures: Vec::new(),
            length: 0,
        },
    );
    let cb1_clos = emit(&mut m, cir_b, Op::AllocClosure { func: cb1_def });
    let anim_call_iid = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        cir_b,
        Op::Call {
            callee: anim_fn,
            this: Some(ctx_g),
            args: vec![param_obj, cb1_clos],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, cir_b, Op::Return { value: None });

    let (_main_fn, mm_b, _) = add_fn(&mut m, "func_main_0", FunctionKind::Function, 0);
    let _ = emit(
        &mut m,
        mm_b,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 2,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    let c_one = m.consts.intern(Const::number(1.0));
    let c_step = m.consts.intern(Const::String(s_step));
    let c_step_m = m.consts.intern(Const::method_ref(sb_step_fn));
    let sb_mem = m.consts.push_array(vec![c_step, c_step_m, c_one]);
    let sb_cls = emit(
        &mut m,
        mm_b,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor: sb_ctor,
            heritage: None,
            members: sb_mem,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    emit_void(
        &mut m,
        mm_b,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: sb_cls,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );

    let vv2_base = emit(
        &mut m,
        mm_b,
        Op::TryGetGlobal {
            name: s_view_v2,
            default: None,
        },
    );
    let s_ir = m.sym.intern("initialRender");
    let c_ir = m.consts.intern(Const::String(s_ir));
    let c_ir_m = m.consts.intern(Const::method_ref(cv2_ir_fn));
    let cv2_mem = m.consts.push_array(vec![c_ir, c_ir_m, c_one]);
    let cv2_cls = emit(
        &mut m,
        mm_b,
        Op::DefineClass(Box::new(erek_ir::DefineClassData {
            ctor: cv2_ctor,
            heritage: Some(vv2_base),
            members: cv2_mem,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    emit_void(
        &mut m,
        mm_b,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 1,
            value: cv2_cls,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    emit_void(&mut m, mm_b, Op::Return { value: None });

    let (aug, harness_fid) = synthesize_ohos_harness(&m, None).expect("ViewV2 harness");
    let links = ModuleLinkTable::build_with_harness(&aug, Some(harness_fid));
    let base = CallGraph::build_with_links(&aug, &links);
    let cfg = PtaConfig {
        harness_func: Some(harness_fid),
        ..PtaConfig::default()
    };
    let (pta_cg, tables, stats) =
        analyze_with_links_and_roots(&aug, &links, &base, &cfg, None).into_parts();
    assert!(!stats.capped);
    let oracle = Rung2AliasOracle::new(&aug, tables, stats);

    // `ViewV2.create(new CompV2())` keeps `child_cv2` and `StateBox` non-escaped!
    assert_eq!(
        oracle.rung2_site_may_escape_to_host(child_cv2_new),
        Some(false),
        "CompV2 passed to ViewV2.create must NOT escape to host"
    );
    assert_eq!(
        oracle.rung2_site_may_escape_to_host(sb_new_iid),
        Some(false),
        "StateBox captured via NewLexEnv inside animateTo closures must NOT escape to host"
    );

    // `Context.animateTo({ duration: 200, onFinish: cb2 }, cb1)` records both `cb1` and `cb2`
    // in `callees_of_call_at` with `resolution_complete == true` and resolves `this.stateBox.step()`!
    let anim_callees = pta_cg.callees_of_call_at(anim_call_iid);
    assert!(anim_callees.contains(&anim_cb1_fn));
    assert!(anim_callees.contains(&anim_cb2_fn));
    assert!(
        pta_cg
            .edge_at(anim_call_iid)
            .is_some_and(|e| e.resolution_complete)
    );
    assert!(!oracle.is_func_externally_invocable(anim_cb1_fn));
    assert!(!oracle.is_func_externally_invocable(anim_cb2_fn));

    for step_iid in [step_call_1, step_call_2] {
        let edge = pta_cg.edge_at(step_iid).expect("step call edge");
        assert_eq!(edge.targets, CallTargets::Resolved(vec![sb_step_fn]));
        assert!(edge.resolution_complete);
    }
}
