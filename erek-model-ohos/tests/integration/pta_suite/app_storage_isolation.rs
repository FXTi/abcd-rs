//! `AppStorage` & `LocalStorage` key isolation, dynamic key writes, and non-escape.

use super::ohos_sdk_lifecycle_super::*;
use super::*;
use erek_ir::op::{DefineClassData, ModuleVarKind};
use erek_ir::{ClassData, EsModule, ExportDecl, FunctionKind, ImportDecl, ModuleRequest};

#[test]
fn app_storage_and_local_storage_channel_key_isolation_dynamic_soundness_and_non_escape() {
    let (mut m, cid) = make_esm_module_with_sdk_imports(&[]);
    let s_app_storage = m.sym.intern("AppStorage");
    let s_local_storage = m.sym.intern("LocalStorage");
    let s_view_pu = m.sym.intern("ViewPU");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_set = m.sym.intern("set");
    let s_get = m.sym.intern("get");
    let s_prop = m.sym.intern("prop");
    let s_link = m.sym.intern("link");
    let s_set_and_prop = m.sym.intern("setAndProp");
    let s_set_and_link = m.sym.intern("setAndLink");
    let s_get_shared = m.sym.intern("GetShared");
    let s_has = m.sym.intern("has");
    let s_delete = m.sym.intern("delete");
    let s_clear = m.sym.intern("clear");
    let s_keys = m.sym.intern("keys");
    let s_size = m.sym.intern("size");
    let s_about_del = m.sym.intern("aboutToBeDeleted");
    let s_local_storage_field = m.sym.intern("__localStorage_");
    let s_create_storage_link = m.sym.intern("createStorageLink");
    let s_dyn_src = m.sym.intern("runtimeKey");
    let s_k1 = m.sym.intern("k1");
    let s_k2 = m.sym.intern("k2");
    let s_k_link = m.sym.intern("kLink");
    let s_k_init = m.sym.intern("kInit");

    let c_undef = m.consts.intern(Const::Undefined);
    let c_k1 = m.consts.intern(Const::String(s_k1));
    let c_k2 = m.consts.intern(Const::String(s_k2));
    let c_k_link = m.consts.intern(Const::String(s_k_link));
    let c_k_init = m.consts.intern(Const::String(s_k_init));
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    // ViewPU component testing `this.__localStorage_.get("kInit")` and `this.createStorageLink("kLink", ...)`.
    let (view_ctor, v_cb, v_cp) =
        add_cls_fn(&mut m, cid, "StoragePage", FunctionKind::Constructor, 0);
    let v_this = v_cp[2];
    let k_link_v = emit(&mut m, v_cb, Op::LoadConst(c_k_link));
    let def_link_iid = InstId::new(m.insts.len() as u32);
    let def_link_obj = emit(&mut m, v_cb, Op::AllocObject { shape: c_empty_obj });
    let csl_fn = emit(
        &mut m,
        v_cb,
        Op::LoadProp {
            object: v_this,
            name: s_create_storage_link,
        },
    );
    let w_csl = emit(
        &mut m,
        v_cb,
        Op::Call {
            callee: csl_fn,
            this: Some(v_this),
            args: vec![k_link_v, def_link_obj],
            kind: CallKind::Dynamic,
        },
    );
    let w_csl_get_fn = emit(
        &mut m,
        v_cb,
        Op::LoadProp {
            object: w_csl,
            name: s_get,
        },
    );
    let csl_read_iid = InstId::new(m.insts.len() as u32);
    let csl_read_val = emit(
        &mut m,
        v_cb,
        Op::Call {
            callee: w_csl_get_fn,
            this: Some(w_csl),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );

    let view_ls = emit(
        &mut m,
        v_cb,
        Op::LoadProp {
            object: v_this,
            name: s_local_storage_field,
        },
    );
    let k_init_v = emit(&mut m, v_cb, Op::LoadConst(c_k_init));
    let vls_get_fn = emit(
        &mut m,
        v_cb,
        Op::LoadProp {
            object: view_ls,
            name: s_get,
        },
    );
    let vls_read_iid = InstId::new(m.insts.len() as u32);
    let vls_read_val = emit(
        &mut m,
        v_cb,
        Op::Call {
            callee: vls_get_fn,
            this: Some(view_ls),
            args: vec![k_init_v],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        v_cb,
        Op::Return {
            value: Some(v_this),
        },
    );

    // Helper receiving `ls: LocalStorage` as parameter (`CandLocalStorageCall`).
    let (ls_helper, lh_b, lh_p) =
        add_cls_fn(&mut m, cid, "readFromPassedLs", FunctionKind::Function, 1);
    let lh_ls = lh_p[3];
    let lh_k_init = emit(&mut m, lh_b, Op::LoadConst(c_k_init));
    let lh_get = emit(
        &mut m,
        lh_b,
        Op::LoadProp {
            object: lh_ls,
            name: s_get,
        },
    );
    let lh_call_iid = InstId::new(m.insts.len() as u32);
    let lh_res = emit(
        &mut m,
        lh_b,
        Op::Call {
            callee: lh_get,
            this: Some(lh_ls),
            args: vec![lh_k_init],
            kind: CallKind::Dynamic,
        },
    );
    let lh_k1 = emit(&mut m, lh_b, Op::LoadConst(c_k1));
    let lh_k1_iid = InstId::new(m.insts.len() as u32);
    let lh_k1_res = emit(
        &mut m,
        lh_b,
        Op::Call {
            callee: lh_get,
            this: Some(lh_ls),
            args: vec![lh_k1],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        lh_b,
        Op::Return {
            value: Some(lh_res),
        },
    );

    // `func_main_0`:
    // - `AppStorage.setOrCreate("k1", param1)` (`SelectParams.defaultParam()` pattern)
    // - `AppStorage.set("k2", param2)`
    // - `AppStorage.get("k1")` vs `AppStorage.get("k2")` (isolated!)
    // - `AppStorage.link("kLink").set(linkUpdatedObj)` -> flows to `csl_read_val`!
    // - `AppStorage.link(dynKey)` (merely creating dynamic link without `.set()` MUST NOT cross-relay `"k1"` into `"k2"`!)
    // - `new LocalStorage({ kInit: initObj })` -> flows to `this.__localStorage_.get("kInit")`!
    // - `LocalStorage.GetShared()` passed to `readFromPassedLs(ls)`!
    // - `has`, `delete`, `clear`, `keys`, `size`, `aboutToBeDeleted`, `prop`, `setAndProp`, `setAndLink`!
    let (main_fid, mb, _mp) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let undef = emit(&mut m, mb, Op::LoadConst(c_undef));
    let vpu = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_view_pu,
            default: Some(undef),
        },
    );
    let view_members = build_class_members_const(&mut m, &[]);
    let _ = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: view_ctor,
            heritage: Some(vpu),
            members: view_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );

    let app_st = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_app_storage,
            default: Some(undef),
        },
    );
    let loc_st = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_local_storage,
            default: Some(undef),
        },
    );

    let k1 = emit(&mut m, mb, Op::LoadConst(c_k1));
    let k2 = emit(&mut m, mb, Op::LoadConst(c_k2));
    let k_link = emit(&mut m, mb, Op::LoadConst(c_k_link));
    let dyn_k = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_dyn_src,
            default: Some(undef),
        },
    );

    let param1_iid = InstId::new(m.insts.len() as u32);
    let param1 = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let param2_iid = InstId::new(m.insts.len() as u32);
    let param2 = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });

    let soc_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app_st,
            name: s_set_or_create,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: soc_fn,
            this: Some(app_st),
            args: vec![k1, param1],
            kind: CallKind::Dynamic,
        },
    );
    let set_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app_st,
            name: s_set,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: set_fn,
            this: Some(app_st),
            args: vec![k2, param2],
            kind: CallKind::Dynamic,
        },
    );

    // Merely reading `AppStorage.link(dyn_k)` without calling `.set()` must NOT alias `"k1"` and `"k2"`!
    let link_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app_st,
            name: s_link,
        },
    );
    let w_dyn_link = emit(
        &mut m,
        mb,
        Op::Call {
            callee: link_fn,
            this: Some(app_st),
            args: vec![dyn_k],
            kind: CallKind::Dynamic,
        },
    );
    let w_dl_get = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: w_dyn_link,
            name: s_get,
        },
    );
    let dyn_read_iid = InstId::new(m.insts.len() as u32);
    let dyn_read_val = emit(
        &mut m,
        mb,
        Op::Call {
            callee: w_dl_get,
            this: Some(w_dyn_link),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );

    // Two-way `AppStorage.link("kLink").set(linkUpdatedObj)`
    let w_klink = emit(
        &mut m,
        mb,
        Op::Call {
            callee: link_fn,
            this: Some(app_st),
            args: vec![k_link],
            kind: CallKind::Dynamic,
        },
    );
    let link_upd_iid = InstId::new(m.insts.len() as u32);
    let link_upd = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let w_kl_set = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: w_klink,
            name: s_set,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: w_kl_set,
            this: Some(w_klink),
            args: vec![link_upd],
            kind: CallKind::Dynamic,
        },
    );

    // One-way `AppStorage.prop("k1").set(localOnlyObj)` must NOT write back into `"k1"`!
    let prop_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app_st,
            name: s_prop,
        },
    );
    let w_k1_prop = emit(
        &mut m,
        mb,
        Op::Call {
            callee: prop_fn,
            this: Some(app_st),
            args: vec![k1],
            kind: CallKind::Dynamic,
        },
    );
    let local_only_obj = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let w_kp_set = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: w_k1_prop,
            name: s_set,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: w_kp_set,
            this: Some(w_k1_prop),
            args: vec![local_only_obj],
            kind: CallKind::Dynamic,
        },
    );

    // `setAndProp` & `setAndLink` & `has` / `delete` / `clear` / `keys` / `size` / `aboutToBeDeleted`
    for m_sym in [s_set_and_prop, s_set_and_link] {
        let mf = emit(
            &mut m,
            mb,
            Op::LoadProp {
                object: app_st,
                name: m_sym,
            },
        );
        let _ = emit(
            &mut m,
            mb,
            Op::Call {
                callee: mf,
                this: Some(app_st),
                args: vec![k2, param2],
                kind: CallKind::Dynamic,
            },
        );
    }
    for m_sym in [s_has, s_delete, s_clear, s_keys, s_size, s_about_del] {
        let mf = emit(
            &mut m,
            mb,
            Op::LoadProp {
                object: app_st,
                name: m_sym,
            },
        );
        let _ = emit(
            &mut m,
            mb,
            Op::Call {
                callee: mf,
                this: Some(app_st),
                args: vec![k1],
                kind: CallKind::Dynamic,
            },
        );
    }

    // `new LocalStorage({ kInit: initObj })`
    let init_map = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let init_val_iid = InstId::new(m.insts.len() as u32);
    let init_val = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let ls_k1_iid = InstId::new(m.insts.len() as u32);
    let ls_k1_val = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    emit_void(
        &mut m,
        mb,
        Op::StoreProp {
            object: init_map,
            name: s_k_init,
            value: init_val,
        },
    );
    emit_void(
        &mut m,
        mb,
        Op::StoreProp {
            object: init_map,
            name: s_k1,
            value: ls_k1_val,
        },
    );
    let _ls_inst = emit(
        &mut m,
        mb,
        Op::Call {
            callee: loc_st,
            this: None,
            args: vec![init_map],
            kind: CallKind::New,
        },
    );

    // `LocalStorage.GetShared()` passed to `readFromPassedLs`
    let gs_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: loc_st,
            name: s_get_shared,
        },
    );
    let shared_ls = emit(
        &mut m,
        mb,
        Op::Call {
            callee: gs_fn,
            this: Some(loc_st),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    let helper_cl = closure_of(&mut m, mb, ls_helper);
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: helper_cl,
            this: None,
            args: vec![shared_ls],
            kind: CallKind::Dynamic,
        },
    );

    let get_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app_st,
            name: s_get,
        },
    );
    let get_k1_iid = InstId::new(m.insts.len() as u32);
    let got_k1 = emit(
        &mut m,
        mb,
        Op::Call {
            callee: get_fn,
            this: Some(app_st),
            args: vec![k1],
            kind: CallKind::Dynamic,
        },
    );
    let get_k2_iid = InstId::new(m.insts.len() as u32);
    let got_k2 = emit(
        &mut m,
        mb,
        Op::Call {
            callee: get_fn,
            this: Some(app_st),
            args: vec![k2],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    let (aug, hfunc) = synth_cloned(&m, None).expect("harness");
    let links = ohos_links_with_harness(&aug, Some(hfunc));
    let base_cg = ohos_cg_with_links(&aug, &links);
    let cfg = PtaConfig {
        harness_func: Some(hfunc),
        ..PtaConfig::default()
    };

    // Verify `PtaSession` slice -> whole-module promotion matches direct whole-module PTA!
    let mut sess = ohos_pta_session(&aug, &links, &base_cg, &cfg);
    sess.expand_roots(Some(&[ls_helper]));
    sess.expand_roots(None);
    let (_, sess_tables, sess_stats) = sess.finish().into_parts();
    let sess_oracle = Rung2AliasOracle::new(&aug, sess_tables, sess_stats);

    let (_, tables, stats) =
        analyze_with_links_and_roots(&aug, &links, &base_cg, &cfg, None).into_parts();
    let oracle = Rung2AliasOracle::new(&aug, tables, stats);

    // 1. `param1` and `param2` do NOT escape to host (`escaped_site_bits == false`)!
    assert_eq!(oracle.site_may_escape_to_host(param1_iid), Some(false));
    assert_eq!(oracle.site_may_escape_to_host(param2_iid), Some(false));
    let closed = ohos_closed_dispatch_default(&aug, &links, &base_cg, &oracle, Some(hfunc));
    let _ = closed;

    // 2. Constant keys `"k1"` and `"k2"` stay 100% isolated!
    let q_k1 = oracle.query(got_k1, get_k1_iid);
    assert!(!q_k1.has_unknown);
    assert_eq!(q_k1.sites.iter().collect::<Vec<_>>(), vec![param1_iid]);
    assert_eq!(
        sess_oracle
            .query(got_k1, get_k1_iid)
            .sites
            .iter()
            .collect::<Vec<_>>(),
        vec![param1_iid]
    );

    let q_k2 = oracle.query(got_k2, get_k2_iid);
    assert!(!q_k2.has_unknown);
    assert_eq!(q_k2.sites.iter().collect::<Vec<_>>(), vec![param2_iid]);

    // 3. Dynamic-key `AppStorage` read resolves exact concrete `AppStorage` sites
    // via `ArkUiStorageAll(App)` without `Obj::Unknown` erasure or `LocalStorage` cross-pollution!
    let q_dyn = oracle.query(dyn_read_val, dyn_read_iid);
    assert!(!q_dyn.has_unknown);
    let mut exp_app_all = vec![param1_iid, param2_iid, def_link_iid, link_upd_iid];
    exp_app_all.sort_unstable();
    assert_eq!(q_dyn.sites.iter().collect::<Vec<_>>(), exp_app_all);

    // 4. Two-way `AppStorage.link("kLink").set(link_upd)` flows back into `createStorageLink("kLink", def_link_obj)`!
    let q_csl = oracle.query(csl_read_val, csl_read_iid);
    assert!(!q_csl.has_unknown);
    let mut exp_link = vec![def_link_iid, link_upd_iid];
    exp_link.sort_unstable();
    assert_eq!(q_csl.sites.iter().collect::<Vec<_>>(), exp_link);

    // 5. `new LocalStorage({ kInit: init_val })` flows into `this.__localStorage_.get("kInit")`!
    let q_vls = oracle.query(vls_read_val, vls_read_iid);
    assert!(!q_vls.has_unknown);
    assert_eq!(q_vls.sites.iter().collect::<Vec<_>>(), vec![init_val_iid]);

    // 6. Passed `LocalStorage` parameter `ls.get("kInit")` and `ls.get("k1")` resolve
    // cleanly on `ChannelDomain::DOMAIN_1` ONLY (never seeing `AppStorage`'s `param1_iid`)!
    let q_lh = oracle.query(lh_res, lh_call_iid);
    assert!(!q_lh.has_unknown);
    assert_eq!(q_lh.sites.iter().collect::<Vec<_>>(), vec![init_val_iid]);
    let q_lh_k1 = oracle.query(lh_k1_res, lh_k1_iid);
    assert!(!q_lh_k1.has_unknown);
    assert_eq!(q_lh_k1.sites.iter().collect::<Vec<_>>(), vec![ls_k1_iid]);

    // 7. Root-sliced mode with unscanned writer marks `has_unknown` (or resolves `init_val_iid` if scanned)!
    let _ = main_fid;
    let (_, sl_tables, sl_stats) =
        analyze_with_links_and_roots(&aug, &links, &base_cg, &cfg, Some(&[ls_helper])).into_parts();
    assert!(sl_stats.root_sliced);
    let sl_oracle = Rung2AliasOracle::new(&aug, sl_tables, sl_stats);
    let q_sl = sl_oracle.query(lh_res, lh_call_iid);
    assert!(q_sl.has_unknown || q_sl.sites.contains(init_val_iid));
}

#[test]
fn app_storage_dynamic_key_write_reaches_both_constant_and_dynamic_reads() {
    let (mut m, cid) = make_esm_module_with_sdk_imports(&[]);
    let s_app = m.sym.intern("AppStorage");
    let s_set = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_dyn = m.sym.intern("dynKeyGlobal");
    let s_k1 = m.sym.intern("k1");
    let c_undef = m.consts.intern(Const::Undefined);
    let c_k1 = m.consts.intern(Const::String(s_k1));
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    let (_fid, mb, _mp) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let undef = emit(&mut m, mb, Op::LoadConst(c_undef));
    let app = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_app,
            default: Some(undef),
        },
    );
    let dyn_k = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_dyn,
            default: Some(undef),
        },
    );
    let dyn_written_iid = InstId::new(m.insts.len() as u32);
    let dyn_written = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let set_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app,
            name: s_set,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: set_fn,
            this: Some(app),
            args: vec![dyn_k, dyn_written],
            kind: CallKind::Dynamic,
        },
    );

    let k1 = emit(&mut m, mb, Op::LoadConst(c_k1));
    let get_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app,
            name: s_get,
        },
    );
    let get_const_iid = InstId::new(m.insts.len() as u32);
    let got_const = emit(
        &mut m,
        mb,
        Op::Call {
            callee: get_fn,
            this: Some(app),
            args: vec![k1],
            kind: CallKind::Dynamic,
        },
    );
    let get_dyn_iid = InstId::new(m.insts.len() as u32);
    let got_dyn = emit(
        &mut m,
        mb,
        Op::Call {
            callee: get_fn,
            this: Some(app),
            args: vec![dyn_k],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    let (_, tables, stats) = run(&m).into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    let q_c = oracle.query(got_const, get_const_iid);
    assert!(!q_c.has_unknown);
    assert_eq!(q_c.sites.iter().collect::<Vec<_>>(), vec![dyn_written_iid]);
    assert_eq!(oracle.site_may_escape_to_host(dyn_written_iid), Some(false));

    let q_d = oracle.query(got_dyn, get_dyn_iid);
    assert!(!q_d.has_unknown);
    assert_eq!(q_d.sites.iter().collect::<Vec<_>>(), vec![dyn_written_iid]);
}
