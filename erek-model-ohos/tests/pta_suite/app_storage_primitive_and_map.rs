//! `AppStorage` constant-string carriers, primitive dynamic writes, and `Map` root-slicing.

use super::ohos_sdk_lifecycle_super::*;
use super::*;
use erek_ir::op::{DefineClassData, LexEnvKind, MemberAttrs, ModuleVarKind};
use erek_ir::{ClassData, EsModule, ExportDecl, FunctionKind, ImportDecl, ModuleRequest};

#[test]
fn app_storage_dynamic_primitive_write_does_not_pollute_constant_key_reads() {
    let (mut m, cid) = make_esm_module_with_sdk_imports(&[]);
    let s_app = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_set = m.sym.intern("set");
    let s_get = m.sym.intern("get");
    let s_k1 = m.sym.intern("k1");
    let s_toast_prefix = m.sym.intern("toast_");
    let s_dyn_id = m.sym.intern("dynToastId");

    let c_undef = m.consts.intern(Const::Undefined);
    let c_true = m.consts.intern(Const::Bool(true));
    let c_k1 = m.consts.intern(Const::String(s_k1));
    let c_prefix = m.consts.intern(Const::String(s_toast_prefix));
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
    let soc_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app,
            name: s_set_or_create,
        },
    );
    let set_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app,
            name: s_set,
        },
    );
    let get_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app,
            name: s_get,
        },
    );

    let k1 = emit(&mut m, mb, Op::LoadConst(c_k1));
    let param1_iid = InstId::new(m.insts.len() as u32);
    let param1 = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: soc_fn,
            this: Some(app),
            args: vec![k1, param1],
            kind: CallKind::Dynamic,
        },
    );

    // Dynamic-key primitive writes: `AppStorage.setOrCreate("toast_" + id, true)` and `AppStorage.set("toast_" + id, prefix + id)`.
    let prefix = emit(&mut m, mb, Op::LoadConst(c_prefix));
    let dyn_id = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_dyn_id,
            default: Some(undef),
        },
    );
    let dyn_toast_key = emit(
        &mut m,
        mb,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: prefix,
            rhs: dyn_id,
        },
    );
    let bool_true = emit(&mut m, mb, Op::LoadConst(c_true));
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: soc_fn,
            this: Some(app),
            args: vec![dyn_toast_key, bool_true],
            kind: CallKind::Dynamic,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: set_fn,
            this: Some(app),
            args: vec![dyn_toast_key, dyn_toast_key],
            kind: CallKind::Dynamic,
        },
    );

    let read_k1_iid = InstId::new(m.insts.len() as u32);
    let got_k1 = emit(
        &mut m,
        mb,
        Op::Call {
            callee: get_fn,
            this: Some(app),
            args: vec![k1],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    let (_, tables, stats) = run(&m).into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    let q_k1 = oracle.query(got_k1, read_k1_iid);
    assert!(!q_k1.has_unknown);
    assert_eq!(q_k1.sites.iter().collect::<Vec<_>>(), vec![param1_iid]);
}

#[test]
fn root_sliced_pta_unrelated_map_get_and_set_do_not_activate_map_writers() {
    let (mut m, cid) = make_esm_module_with_sdk_imports(&[]);
    let s_loc_st = m.sym.intern("LocalStorage");
    let s_get_shared = m.sym.intern("GetShared");
    let s_map_global = m.sym.intern("globalCacheMap");
    let s_get = m.sym.intern("get");
    let s_set = m.sym.intern("set");
    let s_k = m.sym.intern("cacheKey");

    let c_undef = m.consts.intern(Const::Undefined);
    let c_k = m.consts.intern(Const::String(s_k));
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    // Root function calling `globalCacheMap.get("cacheKey")`.
    let (root_fn, rb, _rp) = add_cls_fn(&mut m, cid, "targetReader", FunctionKind::Function, 0);
    let r_undef = emit(&mut m, rb, Op::LoadConst(c_undef));
    let some_map = emit(
        &mut m,
        rb,
        Op::TryGetGlobal {
            name: s_map_global,
            default: Some(r_undef),
        },
    );
    let rk = emit(&mut m, rb, Op::LoadConst(c_k));
    let map_get = emit(
        &mut m,
        rb,
        Op::LoadProp {
            object: some_map,
            name: s_get,
        },
    );
    let _ = emit(
        &mut m,
        rb,
        Op::Call {
            callee: map_get,
            this: Some(some_map),
            args: vec![rk],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, rb, Op::Return { value: None });

    // Unrelated function calling `globalCacheMap.set("cacheKey", obj)` (must NOT enter `storage_writer_funcs`).
    let (_unrel_writer, wb, _wp) =
        add_cls_fn(&mut m, cid, "unrelatedMapSetter", FunctionKind::Function, 0);
    let w_undef = emit(&mut m, wb, Op::LoadConst(c_undef));
    let other_map = emit(
        &mut m,
        wb,
        Op::TryGetGlobal {
            name: s_map_global,
            default: Some(w_undef),
        },
    );
    let wk = emit(&mut m, wb, Op::LoadConst(c_k));
    let wobj = emit(&mut m, wb, Op::AllocObject { shape: c_empty_obj });
    let map_set = emit(
        &mut m,
        wb,
        Op::LoadProp {
            object: other_map,
            name: s_set,
        },
    );
    let _ = emit(
        &mut m,
        wb,
        Op::Call {
            callee: map_set,
            this: Some(other_map),
            args: vec![wk, wobj],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, wb, Op::Return { value: None });

    // Uncalled function referencing `LocalStorage.GetShared()` so even with a `LocalStorage`
    // source in the module, `someMap.get` still does NOT activate `unrelatedMapSetter`!
    let (_uncalled_ls, lb, _lp) =
        add_cls_fn(&mut m, cid, "uncalledLsHolder", FunctionKind::Function, 0);
    let l_undef = emit(&mut m, lb, Op::LoadConst(c_undef));
    let ls_glob = emit(
        &mut m,
        lb,
        Op::TryGetGlobal {
            name: s_loc_st,
            default: Some(l_undef),
        },
    );
    let gs_fn = emit(
        &mut m,
        lb,
        Op::LoadProp {
            object: ls_glob,
            name: s_get_shared,
        },
    );
    let _ = emit(
        &mut m,
        lb,
        Op::Call {
            callee: gs_fn,
            this: Some(ls_glob),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, lb, Op::Return { value: None });

    let links = ohos_links(&m);
    let base_cg = ohos_cg_with_links(&m, &links);
    let (_, _, stats) = analyze_with_links_and_roots(
        &m,
        &links,
        &base_cg,
        &PtaConfig::default(),
        Some(&[root_fn]),
    )
    .into_parts();
    assert!(stats.root_sliced);
    assert_eq!(
        stats.activations, 1,
        "only `targetReader` must be activated; `unrelatedMapSetter` must not be pulled in"
    );
}

#[test]
fn ohos_reactive_index_populates_domains_0_and_1_leaving_2_and_3_empty() {
    let (mut m, cid) = make_esm_module_with_sdk_imports(&[]);
    let s_app = m.sym.intern("AppStorage");
    let s_ls = m.sym.intern("LocalStorage");
    let s_soc = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_map_global = m.sym.intern("globalCacheMap");
    let s_dyn_k = m.sym.intern("dynKey");
    let s_k0 = m.sym.intern("appKey");

    let c_undef = m.consts.intern(Const::Undefined);
    let c_k0 = m.consts.intern(Const::String(s_k0));
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    let (main_fid, mb, _) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let undef = emit(&mut m, mb, Op::LoadConst(c_undef));

    // AppStorage (`DOMAIN_0`) non-primitive constant-key write.
    let app = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_app,
            default: Some(undef),
        },
    );
    let soc_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app,
            name: s_soc,
        },
    );
    let k0 = emit(&mut m, mb, Op::LoadConst(c_k0));
    let obj0 = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: soc_fn,
            this: Some(app),
            args: vec![k0, obj0],
            kind: CallKind::Dynamic,
        },
    );

    // `new LocalStorage(undefined)` (`DOMAIN_1` source with 0 non-nullish writes)
    // plus an unrelated dynamic `globalCacheMap.get(dynKey)` candidate handle call.
    let ls_ctor = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_ls,
            default: Some(undef),
        },
    );
    let _ls_inst = emit(
        &mut m,
        mb,
        Op::Call {
            callee: ls_ctor,
            this: None,
            args: vec![undef],
            kind: CallKind::New,
        },
    );
    let some_map = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_map_global,
            default: Some(undef),
        },
    );
    let dyn_k = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_dyn_k,
            default: Some(undef),
        },
    );
    let map_get = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: some_map,
            name: s_get,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: map_get,
            this: Some(some_map),
            args: vec![dyn_k],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    let links = ohos_links(&m);
    let idx = build_ohos_reactive_index(&m, &links);
    assert_eq!(ChannelDomain::COUNT, 4);

    // `DOMAIN_0` (`AppStorage`) records the constant-key writer.
    assert_eq!(
        idx.all_channel_writer_funcs(ChannelDomain::DOMAIN_0),
        &[main_fid]
    );
    assert!(
        idx.dyn_channel_writer_funcs(ChannelDomain::DOMAIN_0)
            .is_empty()
    );
    assert_eq!(
        idx.channel_writer_funcs_for_key(ChannelDomain::DOMAIN_0, s_k0),
        &[main_fid]
    );
    assert!(!idx.has_any_dyn_channel_read(ChannelDomain::DOMAIN_0));
    assert_eq!(idx.channel_write_site_count(ChannelDomain::DOMAIN_0), 1);
    assert_eq!(idx.dyn_channel_write_site_count(ChannelDomain::DOMAIN_0), 0);

    // `DOMAIN_1` (`LocalStorage`) stays at 0 writes and `false` static dyn-read
    // despite `new LocalStorage(undefined)` and candidate `globalCacheMap.get(dynKey)`.
    assert!(
        idx.all_channel_writer_funcs(ChannelDomain::DOMAIN_1)
            .is_empty()
    );
    assert!(
        idx.dyn_channel_writer_funcs(ChannelDomain::DOMAIN_1)
            .is_empty()
    );
    assert!(idx.channel_writer_funcs_by_key[ChannelDomain::DOMAIN_1.idx()].is_empty());
    assert!(!idx.has_any_dyn_channel_read(ChannelDomain::DOMAIN_1));
    assert_eq!(idx.channel_write_site_count(ChannelDomain::DOMAIN_1), 0);
    assert_eq!(idx.dyn_channel_write_site_count(ChannelDomain::DOMAIN_1), 0);

    // `DOMAIN_2` and `DOMAIN_3` remain completely empty in `erek-model-ohos`.
    for dom in [ChannelDomain::DOMAIN_2, ChannelDomain::DOMAIN_3] {
        assert!(idx.all_channel_writer_funcs(dom).is_empty());
        assert!(idx.dyn_channel_writer_funcs(dom).is_empty());
        assert!(idx.channel_writer_funcs_by_key[dom.idx()].is_empty());
        assert!(!idx.has_any_dyn_channel_read(dom));
        assert_eq!(idx.channel_write_site_count(dom), 0);
        assert_eq!(idx.dyn_channel_write_site_count(dom), 0);
    }
}
