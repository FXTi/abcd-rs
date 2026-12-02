//! Thresholded dynamic storage canary, TDZ hole-checked static initializers, and concrete sites.

use super::mega_channel_canaries::*;
use super::*;
use erek_ir::op::{DefineClassData, LexEnvKind, MemberAttrs};
use erek_ir::{ClassData, EsModule, FunctionKind};

#[test]
fn thresholded_dyn_storage_canary_isolates_const_keys_and_scopes_dyn_mutation() {
    let (mut m, cid) = make_single_esm_module();
    let c_undef = m.consts.intern(Const::Undefined);
    let c_empty = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let c_empty_arr = m.consts.intern(Const::ArrayLiteral(Vec::new()));
    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_view_pu = m.sym.intern("ViewPU");
    let s_create_storage_link = m.sym.intern("createStorageLink");
    let s_json = m.sym.intern("JSON");
    let s_stringify = m.sym.intern("stringify");
    let s_ext_sink = m.sym.intern("extHostSink");
    let s_dyn_key = m.sym.intern("dynRuntimeKey");
    let s_prim_prop = m.sym.intern("primProp");
    let s_child_obj = m.sym.intern("childObj");
    let s_mutated = m.sym.intern("mutated");
    let s_clean_k = m.sym.intern("clean_const_key");
    let s_prim_str = m.sym.intern("safe_prim_str");
    let c_clean_k = m.consts.intern(Const::String(s_clean_k));
    let c_prim_str = m.consts.intern(Const::String(s_prim_str));

    // Shared `setProp(k, v)` helper (`1` syntactic `key: None` write site, `10` callers -> pressure `> 8`).
    let (set_prop_fn, b_sp, sp_params) =
        add_cls_fn(&mut m, cid, "setProp", FunctionKind::Function, 2);
    let sp_undef = emit(&mut m, b_sp, Op::LoadConst(c_undef));
    let sp_app = emit(
        &mut m,
        b_sp,
        Op::TryGetGlobal {
            name: s_app_storage,
            default: Some(sp_undef),
        },
    );
    let sp_set = emit(
        &mut m,
        b_sp,
        Op::LoadProp {
            object: sp_app,
            name: s_set_or_create,
        },
    );
    let _ = emit(
        &mut m,
        b_sp,
        Op::Call {
            callee: sp_set,
            this: Some(sp_app),
            args: vec![sp_params[3], sp_params[4]],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, b_sp, Op::Return { value: None });

    let mut caller_fns = Vec::with_capacity(10);
    let mut dyn_obj_iids = Vec::with_capacity(10);
    let mut nested_child_iid = InstId::new(0);
    for i in 0..10 {
        let (cfn, cb, _) = add_cls_fn(
            &mut m,
            cid,
            &format!("dynCaller_{i}"),
            FunctionKind::Function,
            0,
        );
        let c_u = emit(&mut m, cb, Op::LoadConst(c_undef));
        let dk = emit(
            &mut m,
            cb,
            Op::TryGetGlobal {
                name: s_dyn_key,
                default: Some(c_u),
            },
        );
        let obj_iid = InstId::new(m.insts.len() as u32);
        let obj_v = emit(&mut m, cb, Op::AllocObject { shape: c_empty });
        dyn_obj_iids.push(obj_iid);
        let prim_v = emit(&mut m, cb, Op::LoadConst(c_prim_str));
        emit_void(
            &mut m,
            cb,
            Op::StoreProp {
                object: obj_v,
                name: s_prim_prop,
                value: prim_v,
            },
        );
        if i == 3 {
            nested_child_iid = InstId::new(m.insts.len() as u32);
            let child_v = emit(&mut m, cb, Op::AllocObject { shape: c_empty });
            emit_void(
                &mut m,
                cb,
                Op::StoreProp {
                    object: obj_v,
                    name: s_child_obj,
                    value: child_v,
                },
            );
        }
        let sp_cl = closure_of(&mut m, cb, set_prop_fn);
        let _ = emit(
            &mut m,
            cb,
            Op::Call {
                callee: sp_cl,
                this: None,
                args: vec![dk, obj_v],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, cb, Op::Return { value: None });
        caller_fns.push(cfn);
    }

    // `ViewPU` subclass holding `20` two-way `@StorageLink("flag_i")` bindings.
    let mut flag_cids = Vec::with_capacity(20);
    for i in 0..20 {
        let fsym = m.sym.intern(&format!("flag_{i}"));
        flag_cids.push(m.consts.intern(Const::String(fsym)));
    }
    let (view_ctor, b_vc, vc_params) =
        add_cls_fn(&mut m, cid, "BarView", FunctionKind::Constructor, 0);
    let vc_this = vc_params[2];
    for &fcid in &flag_cids {
        let fk = emit(&mut m, b_vc, Op::LoadConst(fcid));
        let f_init = emit(&mut m, b_vc, Op::LoadConst(c_prim_str));
        let csl_m = emit(
            &mut m,
            b_vc,
            Op::LoadProp {
                object: vc_this,
                name: s_create_storage_link,
            },
        );
        let _ = emit(
            &mut m,
            b_vc,
            Op::Call {
                callee: csl_m,
                this: Some(vc_this),
                args: vec![fk, f_init],
                kind: CallKind::Dynamic,
            },
        );
    }
    emit_void(&mut m, b_vc, Op::Return { value: None });

    let (_, mb, _) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let undef = emit(&mut m, mb, Op::LoadConst(c_undef));
    for cfn in caller_fns {
        let cl = closure_of(&mut m, mb, cfn);
        let _ = emit(
            &mut m,
            mb,
            Op::Call {
                callee: cl,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
    }

    // Constant-key `AppStorage.setOrCreate("clean_const_key", clean_obj)`.
    let clean_obj_iid = InstId::new(m.insts.len() as u32);
    let clean_obj = emit(&mut m, mb, Op::AllocObject { shape: c_empty });
    let clean_k_v = emit(&mut m, mb, Op::LoadConst(c_clean_k));
    let app_st = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_app_storage,
            default: Some(undef),
        },
    );
    let set_m = emit(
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
            callee: set_m,
            this: Some(app_st),
            args: vec![clean_k_v, clean_obj],
            kind: CallKind::Dynamic,
        },
    );

    let vpu_base = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_view_pu,
            default: Some(undef),
        },
    );
    let view_cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: view_ctor,
            heritage: Some(vpu_base),
            members: c_empty_arr,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: view_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );

    let get_m = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app_st,
            name: s_get,
        },
    );
    let mut flag_reads = Vec::with_capacity(20);
    for &fcid in &flag_cids {
        let fk = emit(&mut m, mb, Op::LoadConst(fcid));
        let riid = InstId::new(m.insts.len() as u32);
        let rval = emit(
            &mut m,
            mb,
            Op::Call {
                callee: get_m,
                this: Some(app_st),
                args: vec![fk],
                kind: CallKind::Dynamic,
            },
        );
        flag_reads.push((rval, riid));
    }

    // `extHostSink(flag_0.primProp)` + `JSON.stringify(flag_0)` must NOT taint any site!
    let (flag0_val, _) = flag_reads[0];
    let prim_read = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: flag0_val,
            name: s_prim_prop,
        },
    );
    let ext_sink = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_ext_sink,
            default: Some(undef),
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: ext_sink,
            this: None,
            args: vec![prim_read],
            kind: CallKind::Dynamic,
        },
    );
    let json_g = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_json,
            default: Some(undef),
        },
    );
    let str_m = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: json_g,
            name: s_stringify,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: str_m,
            this: Some(json_g),
            args: vec![flag0_val],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    // Sub-case A: compact `pts` + zero false `site_may_escape_to_host`.
    let links = ohos_links(&m);
    let arkui = build_ohos_reactive_index(&m, &links);
    let base = ohos_cg(&m);
    assert_eq!(
        arkui.dyn_channel_write_site_count(ChannelDomain::DOMAIN_0),
        1
    );
    assert!(arkui.dyn_channel_write_pressure(ChannelDomain::DOMAIN_0, &base) > 8);

    let (_, tables, stats) = run(&m).into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);
    for &(rval, riid) in &flag_reads {
        let q = oracle.query(rval, riid);
        assert!(q.has_unknown);
        for &diid in &dyn_obj_iids {
            assert!(!q.sites.contains(diid));
        }
        assert!(!q.sites.contains(clean_obj_iid));
    }
    for &diid in &dyn_obj_iids {
        assert_eq!(oracle.site_may_escape_to_host(diid), Some(false));
    }
    assert_eq!(
        oracle.site_may_escape_to_host(nested_child_iid),
        Some(false)
    );
    assert_eq!(oracle.site_may_escape_to_host(clean_obj_iid), Some(false));

    // Sub-case B: exact 2-hop `.childObj` projection escapes ONLY `nested_child`.
    let mut m_proj = m.clone();
    m_proj.blocks[mb.index()].insts.pop();
    let child_read = emit(
        &mut m_proj,
        mb,
        Op::LoadProp {
            object: flag0_val,
            name: s_child_obj,
        },
    );
    let _ = emit(
        &mut m_proj,
        mb,
        Op::Call {
            callee: ext_sink,
            this: None,
            args: vec![child_read],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m_proj, mb, Op::Return { value: None });

    let (_, tables_p, stats_p) = run(&m_proj).into_parts();
    let oracle_p = Rung2AliasOracle::new(&m_proj, tables_p, stats_p);
    assert_eq!(
        oracle_p.site_may_escape_to_host(nested_child_iid),
        Some(true)
    );
    for &diid in &dyn_obj_iids {
        assert_eq!(oracle_p.site_may_escape_to_host(diid), Some(false));
    }
    assert_eq!(oracle_p.site_may_escape_to_host(clean_obj_iid), Some(false));

    // Sub-case C: 1-hop `flag_0.mutated = x` taints `Dyn(App)` objects (`dyn_obj_0..9`
    // + `nested_child`) while leaving constant-key `clean_obj` (`"clean_const_key"`) untainted!
    let mut m_mut = m.clone();
    m_mut.blocks[mb.index()].insts.pop();
    let payload_v = emit(&mut m_mut, mb, Op::LoadConst(c_prim_str));
    emit_void(
        &mut m_mut,
        mb,
        Op::StoreProp {
            object: flag0_val,
            name: s_mutated,
            value: payload_v,
        },
    );
    emit_void(&mut m_mut, mb, Op::Return { value: None });

    let (_, tables_m, stats_m) = run(&m_mut).into_parts();
    let oracle_m = Rung2AliasOracle::new(&m_mut, tables_m, stats_m);
    for &diid in &dyn_obj_iids {
        assert_eq!(oracle_m.site_may_escape_to_host(diid), Some(true));
    }
    assert_eq!(
        oracle_m.site_may_escape_to_host(nested_child_iid),
        Some(true)
    );
    assert_eq!(oracle_m.site_may_escape_to_host(clean_obj_iid), Some(false));
}

#[test]
fn arkui_property_index_resolve_const_string_sym_handles_static_initializer_and_tdz_hole_checks() {
    let (mut m, cid) = make_single_esm_module();
    let c_empty_arr = m.consts.intern(Const::ArrayLiteral(Vec::new()));
    let s_empty = m.sym.intern("");
    let s_key_field = m.sym.intern("KEY");
    let s_mut_field = m.sym.intern("MUT_KEY");
    let s_carrier_name = m.sym.intern("Constants");
    let s_exact = m.sym.intern("exact_const_val");
    let s_lit = m.sym.intern("tdz_lit_val");
    let s_mut_b = m.sym.intern("mutated_val");
    let c_exact = m.consts.intern(Const::String(s_exact));
    let c_lit = m.consts.intern(Const::String(s_lit));
    let c_mut_b = m.consts.intern(Const::String(s_mut_b));

    let (const_ctor, b_cc, _) = add_cls_fn(&mut m, cid, "Constants", FunctionKind::Constructor, 0);
    emit_void(&mut m, b_cc, Op::Return { value: None });

    let (static_init_fn, b_si, si_params) = add_cls_fn(
        &mut m,
        cid,
        "#static_initializer",
        FunctionKind::Function,
        0,
    );
    let si_this = si_params[2];
    let v_exact = emit(&mut m, b_si, Op::LoadConst(c_exact));
    emit_void(
        &mut m,
        b_si,
        Op::StoreOwnPropName {
            object: si_this,
            name: s_key_field,
            value: v_exact,
            kind: erek_ir::op::OwnStoreKind::OwnProp,
        },
    );
    emit_void(
        &mut m,
        b_si,
        Op::StoreOwnPropName {
            object: si_this,
            name: s_mut_field,
            value: v_exact,
            kind: erek_ir::op::OwnStoreKind::OwnProp,
        },
    );
    emit_void(&mut m, b_si, Op::Return { value: None });

    let (_, mb, _) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let r_cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: const_ctor,
            heritage: None,
            members: c_empty_arr,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let r_fn = emit(
        &mut m,
        mb,
        Op::DefineFunc {
            env: erek_ir::EnvBase::Current,
            body: static_init_fn,
            captures: Vec::new(),
            length: 0,
        },
    );
    let r_clos = emit(&mut m, mb, Op::AllocClosure { func: r_fn });
    let r_meth = emit(
        &mut m,
        mb,
        Op::DefineMethod {
            object: r_cls,
            name: s_empty,
            func: r_clos,
            length: 0,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: r_meth,
            this: Some(r_cls),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );

    // Overwrite `MUT_KEY` outside `#static_initializer` to verify soundness.
    let v_mut_b = emit(&mut m, mb, Op::LoadConst(c_mut_b));
    emit_void(
        &mut m,
        mb,
        Op::StoreProp {
            object: r_cls,
            name: s_mut_field,
            value: v_mut_b,
        },
    );

    let emit_raw_result = |m: &mut Module, b: BlockId, op: Op| -> ValueId {
        let inst = push_inst(m, b, op);
        let val = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Inst(inst),
            ty: Ty::Any,
        });
        m.inst_mut(inst).unwrap().result = Some(val);
        val
    };

    // 1. Direct `Constants.KEY` read + real void `ThrowUndefinedIfHoleWithName` + `Mov`.
    emit_void(
        &mut m,
        mb,
        Op::ThrowUndefinedIfHoleWithName {
            value: r_cls,
            name: s_carrier_name,
        },
    );
    let mov_cls = emit(&mut m, mb, Op::Mov { src: r_cls });
    let direct_read = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: mov_cls,
            name: s_key_field,
        },
    );
    // 2. Defensive `peel_movs_and_hole_checks` through result-bearing `ThrowUndefinedIfHoleWithName`.
    let guarded_cls = emit_raw_result(
        &mut m,
        mb,
        Op::ThrowUndefinedIfHoleWithName {
            value: r_cls,
            name: s_carrier_name,
        },
    );
    let read_from_guarded_cls = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: guarded_cls,
            name: s_key_field,
        },
    );
    let guarded_read = emit_raw_result(
        &mut m,
        mb,
        Op::ThrowUndefinedIfHoleWithName {
            value: read_from_guarded_cls,
            name: s_key_field,
        },
    );
    // 3. Defensive `peel_movs_and_hole_checks` through `ThrowUndefinedIfHole` + `Mov` on local `LoadConst`.
    let lit_v = emit(&mut m, mb, Op::LoadConst(c_lit));
    let hole_lit = emit_raw_result(
        &mut m,
        mb,
        Op::ThrowUndefinedIfHole {
            name: lit_v,
            value: lit_v,
        },
    );
    let mov_hole_lit = emit(&mut m, mb, Op::Mov { src: hole_lit });
    // 4. Mutated `Constants.MUT_KEY` must NOT resolve as constant.
    let mut_read = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: r_cls,
            name: s_mut_field,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    let links = ohos_links(&m);
    let arkui = build_ohos_reactive_index(&m, &links);

    assert_eq!(
        arkui.resolve_const_string_sym(&m, direct_read),
        Some(s_exact)
    );
    assert_eq!(
        arkui.resolve_const_string_sym(&m, read_from_guarded_cls),
        Some(s_exact)
    );
    assert_eq!(
        arkui.resolve_const_string_sym(&m, guarded_read),
        Some(s_exact)
    );
    assert_eq!(
        arkui.resolve_const_string_sym(&m, mov_hole_lit),
        Some(s_lit)
    );
    assert_eq!(arkui.resolve_const_string_sym(&m, mut_read), None);
}

#[test]
fn wave24_scanned_concrete_sites_at_preserves_sites_despite_mega_storage_canary() {
    let (mut m, cid) = make_single_esm_module();
    let (main_fn, mb, _) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let fx = build_70_app_storage_writes(&mut m, mb);

    let c_empty = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let undef = emit(&mut m, mb, Op::LoadConst(fx.c_undef));
    let dyn_k = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: fx.s_dyn_key,
            default: Some(undef),
        },
    );
    let app_st = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: fx.s_app_storage,
            default: Some(undef),
        },
    );
    let get_m = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app_st,
            name: fx.s_get,
        },
    );
    let dyn_info_iid = InstId::new(m.insts.len() as u32);
    let dyn_info = emit(
        &mut m,
        mb,
        Op::Call {
            callee: get_m,
            this: Some(app_st),
            args: vec![dyn_k],
            kind: CallKind::Dynamic,
        },
    );

    let concrete_iid = InstId::new(m.insts.len() as u32);
    let concrete_obj = emit(&mut m, mb, Op::AllocObject { shape: c_empty });

    // Diamond merge of `concrete_obj` (`Obj::Site { keyed: true }`) and `dyn_info`
    // (`Obj::Proto(ObjLoc::ArkUiStorageAll)` mega-channel canary).
    let b_left = add_block(&mut m, main_fn);
    let b_right = add_block(&mut m, main_fn);
    let b_join = add_block(&mut m, main_fn);
    emit_void(
        &mut m,
        mb,
        Op::CondBranch {
            cond: dyn_k,
            true_dest: b_left,
            false_dest: b_right,
        },
    );
    link(&mut m, mb, b_left);
    link(&mut m, mb, b_right);
    emit_void(&mut m, b_left, Op::Branch { dest: b_join });
    link(&mut m, b_left, b_join);
    emit_void(&mut m, b_right, Op::Branch { dest: b_join });
    link(&mut m, b_right, b_join);

    let merged_iid = InstId::new(m.insts.len() as u32);
    let merged_val = emit(
        &mut m,
        b_join,
        Op::Phi {
            entries: vec![
                (
                    erek_ir::Edge {
                        from: b_left,
                        kind: erek_ir::EdgeKind::Normal,
                    },
                    concrete_obj,
                ),
                (
                    erek_ir::Edge {
                        from: b_right,
                        kind: erek_ir::EdgeKind::Normal,
                    },
                    dyn_info,
                ),
            ],
        },
    );
    emit_void(
        &mut m,
        b_join,
        Op::Return {
            value: Some(merged_val),
        },
    );

    // Unreached helper function (`!scanned_funcs.contains(&dead_fn)`).
    let (_dead_fn, dead_b, _) =
        add_cls_fn(&mut m, cid, "unreached_helper", FunctionKind::Function, 0);
    let dead_obj = emit(&mut m, dead_b, Op::AllocObject { shape: c_empty });
    emit_void(
        &mut m,
        dead_b,
        Op::Return {
            value: Some(dead_obj),
        },
    );

    // 1. Whole-module uncapped Rung-2 PTA with `harness_func: Some(main_fn)` so
    //    `main_fn` is scanned while `unreached_helper` stays genuinely unscanned:
    let base = ohos_cg(&m);
    let whole_cfg = PtaConfig {
        harness_func: Some(main_fn),
        ..PtaConfig::default()
    };
    let (_, tables, stats) = analyze(&m, &base, &whole_cfg).into_parts();
    assert!(!stats.capped && !stats.root_sliced);
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    // `ClosedDispatchOracle::known_sites_ignoring_unknown` stays `None` on canary-bearing
    // `dyn_info` and `merged_val` so class sealing never treats mega-storage values as sealed:
    assert_eq!(
        oracle.known_sites_ignoring_unknown(dyn_info, dyn_info_iid),
        None
    );
    assert_eq!(
        oracle.known_sites_ignoring_unknown(merged_val, merged_iid),
        None
    );
    assert_eq!(
        oracle
            .known_sites_ignoring_unknown(concrete_obj, concrete_iid)
            .map(|s| s.iter().collect::<Vec<_>>()),
        Some(vec![concrete_iid])
    );

    // `scanned_concrete_sites_at` returns `Some` even when `mega_canary_vids` is set!
    assert_eq!(
        oracle
            .scanned_concrete_sites_at(merged_val)
            .map(|s| s.iter().collect::<Vec<_>>()),
        Some(vec![concrete_iid])
    );
    assert_eq!(
        oracle
            .scanned_concrete_sites_at(dyn_info)
            .map(|s| s.iter().collect::<Vec<_>>()),
        Some(Vec::new())
    );
    assert_eq!(
        oracle
            .scanned_concrete_sites_at(concrete_obj)
            .map(|s| s.iter().collect::<Vec<_>>()),
        Some(vec![concrete_iid])
    );
    assert_eq!(
        oracle
            .scanned_concrete_sites_at(undef)
            .map(|s| s.iter().collect::<Vec<_>>()),
        Some(Vec::new())
    );
    // Unscanned function value and out-of-range `ValueId` return `None`:
    assert_eq!(oracle.scanned_concrete_sites_at(dead_obj), None);
    assert_eq!(
        oracle.scanned_concrete_sites_at(ValueId::new(u32::MAX)),
        None
    );

    // 2. Root-sliced PTA (`stats.root_sliced == true`) returns `None` everywhere:
    let links = ohos_links(&m);
    let mut sliced_session = ohos_pta_session(&m, &links, &base, &PtaConfig::default());
    sliced_session.expand_roots(Some(&[main_fn]));
    let (_, sliced_tables, sliced_stats) = sliced_session.finish().into_parts();
    assert!(sliced_stats.root_sliced);
    let sliced_oracle = Rung2AliasOracle::new(&m, sliced_tables, sliced_stats);
    assert_eq!(sliced_oracle.scanned_concrete_sites_at(merged_val), None);
    assert_eq!(sliced_oracle.scanned_concrete_sites_at(concrete_obj), None);
    assert_eq!(sliced_oracle.scanned_concrete_sites_at(dead_obj), None);

    // 3. Budget-capped PTA (`stats.capped == true`) also returns `None`:
    let capped_cfg = PtaConfig {
        step_budget: 1,
        ..PtaConfig::default()
    };
    let (_, capped_tables, capped_stats) = analyze(&m, &base, &capped_cfg).into_parts();
    assert!(capped_stats.capped);
    let capped_oracle = Rung2AliasOracle::new(&m, capped_tables, capped_stats);
    assert_eq!(capped_oracle.scanned_concrete_sites_at(merged_val), None);
}
