//! Direct-table engine unit tests for [`ReactiveModelIndex`], [`ChannelDomain`],
//! [`ChannelCanaryPolicy`], [`DataSourceIterCall`], and [`ConstStringAnalysis`].

use super::*;
use crate::callgraph::{
    CandChannelHandleCall, CandChannelOp, ChannelApiCall, ChannelCanaryPolicy, ChannelDomain,
    ClosedDispatchOracle, DataSourceIterCall, DataSourceMethodKind, ReactiveModelIndex,
};
use crate::dataflow::const_strings::ConstStringAnalysis;
use erek_ir::DefineClassData;
use erek_ir::function::{Block, FunctionData, Value};
use erek_ir::module::{ClassData, EsModule, FunctionKind};
use erek_ir::ty::Ty;
use std::sync::Arc;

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

#[test]
fn channel_domains_and_candidate_handles_isolate_keys_and_preserve_non_escape() {
    let (mut m, cid) = make_esm_module();
    let s_k1 = m.sym.intern("sharedKey");
    let s_k2 = m.sym.intern("otherKey");
    let s_chan0 = m.sym.intern("ChanDomain0");
    let s_chan1 = m.sym.intern("ChanDomain1");
    let s_set = m.sym.intern("set");
    let s_get = m.sym.intern("get");
    let c_empty = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    let (main_fn, mb, _) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let obj_d0_k1_iid = InstId::new(m.insts.len() as u32);
    let obj_d0_k1 = emit(&mut m, mb, Op::AllocObject { shape: c_empty });
    let obj_d0_k2 = emit(&mut m, mb, Op::AllocObject { shape: c_empty });
    let obj_d1_k1_iid = InstId::new(m.insts.len() as u32);
    let obj_d1_k1 = emit(&mut m, mb, Op::AllocObject { shape: c_empty });

    let c0 = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_chan0,
            default: None,
        },
    );
    let c0_set = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: c0,
            name: s_set,
        },
    );
    let c0_get = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: c0,
            name: s_get,
        },
    );
    let k1_v = load_string(&mut m, mb, "sharedKey");
    let k2_v = load_string(&mut m, mb, "otherKey");

    let w_d0_k1 = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: c0_set,
            this: Some(c0),
            args: vec![k1_v, obj_d0_k1],
            kind: CallKind::Dynamic,
        },
    );
    let w_d0_k2 = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: c0_set,
            this: Some(c0),
            args: vec![k2_v, obj_d0_k2],
            kind: CallKind::Dynamic,
        },
    );
    let r_d0_k1_iid = InstId::new(m.insts.len() as u32);
    let r_d0_k1 = emit(
        &mut m,
        mb,
        Op::Call {
            callee: c0_get,
            this: Some(c0),
            args: vec![k1_v],
            kind: CallKind::Dynamic,
        },
    );

    // `DOMAIN_1` via `NewHandle` + `CandChannelHandleCall` (`Write` + `Read`).
    let c1_ctor = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_chan1,
            default: None,
        },
    );
    let new_h_iid = InstId::new(m.insts.len() as u32);
    let h1 = emit(
        &mut m,
        mb,
        Op::Call {
            callee: c1_ctor,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    let h1_set_load = InstId::new(m.insts.len() as u32);
    let h1_set = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: h1,
            name: s_set,
        },
    );
    let w_d1_k1 = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: h1_set,
            this: Some(h1),
            args: vec![k1_v, obj_d1_k1],
            kind: CallKind::Dynamic,
        },
    );
    let h1_get_load = InstId::new(m.insts.len() as u32);
    let h1_get = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: h1,
            name: s_get,
        },
    );
    let r_d1_k1_iid = InstId::new(m.insts.len() as u32);
    let r_d1_k1 = emit(
        &mut m,
        mb,
        Op::Call {
            callee: h1_get,
            this: Some(h1),
            args: vec![k1_v],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    let links = ModuleLinkTable::build(&m);
    let mut reactive = ReactiveModelIndex::from_es_accessors(&m);
    reactive.channel_api_calls.insert(
        w_d0_k1,
        ChannelApiCall::Write {
            domain: ChannelDomain::DOMAIN_0,
            key: Some(s_k1),
            value: obj_d0_k1,
        },
    );
    reactive.channel_api_calls.insert(
        w_d0_k2,
        ChannelApiCall::Write {
            domain: ChannelDomain::DOMAIN_0,
            key: Some(s_k2),
            value: obj_d0_k2,
        },
    );
    reactive.channel_api_calls.insert(
        r_d0_k1_iid,
        ChannelApiCall::Read {
            domain: ChannelDomain::DOMAIN_0,
            key: Some(s_k1),
        },
    );
    reactive.channel_api_calls.insert(
        new_h_iid,
        ChannelApiCall::NewHandle {
            domain: ChannelDomain::DOMAIN_1,
            init_obj: None,
        },
    );
    reactive.cand_channel_handle_calls.insert(
        w_d1_k1,
        CandChannelHandleCall {
            func: main_fn,
            domain: ChannelDomain::DOMAIN_1,
            load_inst: h1_set_load,
            recv: h1,
            method_sym: s_set,
            op: CandChannelOp::Write {
                key: Some(s_k1),
                value: obj_d1_k1,
            },
        },
    );
    reactive.cand_channel_handle_calls.insert(
        r_d1_k1_iid,
        CandChannelHandleCall {
            func: main_fn,
            domain: ChannelDomain::DOMAIN_1,
            load_inst: h1_get_load,
            recv: h1,
            method_sym: s_get,
            op: CandChannelOp::Read { key: Some(s_k1) },
        },
    );
    reactive.rebuild_derived_tables();

    let base = CallGraph::build_with_reactive(&m, &links, &reactive);
    let cfg = PtaConfig {
        reactive_model: Some(Arc::new(reactive)),
        ..PtaConfig::default()
    };
    let (_, tables, stats) = analyze(&m, &base, &cfg).into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    // `DOMAIN_0["sharedKey"]` and `DOMAIN_1["sharedKey"]` stay completely isolated!
    let q0 = oracle.query(r_d0_k1, r_d0_k1_iid);
    assert!(!q0.has_unknown);
    assert_eq!(q0.sites.as_slice(), &[obj_d0_k1_iid]);
    assert_eq!(oracle.site_may_escape_to_host(obj_d0_k1_iid), Some(false));

    let q1 = oracle.query(r_d1_k1, r_d1_k1_iid);
    assert!(!q1.has_unknown);
    assert_eq!(q1.sites.as_slice(), &[obj_d1_k1_iid]);
    assert_eq!(oracle.site_may_escape_to_host(obj_d1_k1_iid), Some(false));
}

#[test]
fn custom_channel_canary_policy_promotes_catchall_without_escaping_clean_const_keys() {
    let (mut m, cid) = make_esm_module();
    let s_chan0 = m.sym.intern("ChanDomain0");
    let s_set = m.sym.intern("set");
    let s_get = m.sym.intern("get");
    let s_json = m.sym.intern("JSON");
    let s_stringify = m.sym.intern("stringify");
    let c_empty = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    let (_main, mb, mp) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 1);
    let dyn_key = mp[3];
    let c0 = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_chan0,
            default: None,
        },
    );
    let c0_set = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: c0,
            name: s_set,
        },
    );
    let c0_get = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: c0,
            name: s_get,
        },
    );

    let mut reactive = ReactiveModelIndex::from_es_accessors(&m);
    let mut stored_sites = Vec::new();
    for idx in 0..6 {
        let key_str = format!("k_{idx}");
        let key_sym = m.sym.intern(&key_str);
        let key_val = load_string(&mut m, mb, &key_str);
        let obj_site = InstId::new(m.insts.len() as u32);
        let obj_val = emit(&mut m, mb, Op::AllocObject { shape: c_empty });
        stored_sites.push((obj_site, obj_val));
        let w_iid = InstId::new(m.insts.len() as u32);
        let _ = emit(
            &mut m,
            mb,
            Op::Call {
                callee: c0_set,
                this: Some(c0),
                args: vec![key_val, obj_val],
                kind: CallKind::Dynamic,
            },
        );
        reactive.channel_api_calls.insert(
            w_iid,
            ChannelApiCall::Write {
                domain: ChannelDomain::DOMAIN_0,
                key: Some(key_sym),
                value: obj_val,
            },
        );
    }

    // Dynamic read `let v = c0.get(dynKey); JSON.stringify(v);`
    let dyn_read_iid = InstId::new(m.insts.len() as u32);
    let dyn_read_val = emit(
        &mut m,
        mb,
        Op::Call {
            callee: c0_get,
            this: Some(c0),
            args: vec![dyn_key],
            kind: CallKind::Dynamic,
        },
    );
    reactive.channel_api_calls.insert(
        dyn_read_iid,
        ChannelApiCall::Read {
            domain: ChannelDomain::DOMAIN_0,
            key: None,
        },
    );
    let json_g = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_json,
            default: None,
        },
    );
    let str_fn = emit(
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
            callee: str_fn,
            this: Some(json_g),
            args: vec![dyn_read_val],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });
    reactive.rebuild_derived_tables();

    let links = ModuleLinkTable::build(&m);
    let base = CallGraph::build_with_reactive(&m, &links, &reactive);

    // Lower `max_exact_catchall_writes` from 64 to 4 so the 6 writes trigger canary mode!
    let cfg = PtaConfig {
        reactive_model: Some(Arc::new(reactive)),
        canary_policy: ChannelCanaryPolicy {
            max_exact_catchall_writes: 4,
            max_exact_wildcard_writes: 2,
        },
        ..PtaConfig::default()
    };
    let (_, tables, stats) = analyze(&m, &base, &cfg).into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    // Clean `JSON.stringify` over mega-channel canary does NOT mark any stored object escaped,
    // and `scanned_concrete_sites_at` preserves individual allocation sites!
    for &(site, val) in &stored_sites {
        assert_eq!(oracle.site_may_escape_to_host(site), Some(false));
        assert_eq!(
            oracle.scanned_concrete_sites_at(val),
            Some(AllocSiteSet::one(site))
        );
    }
}

#[test]
fn data_source_iter_call_wires_methods_and_generators_without_escaping_component() {
    let (mut m, cid) = make_esm_module();
    let s_total = m.sym.intern("totalCount");
    let s_get_data = m.sym.intern("getData");
    let s_reg_listener = m.sym.intern("registerDataChangeListener");
    let s_repeater = m.sym.intern("DataRepeater");
    let s_create = m.sym.intern("create");
    let c_zero = m.consts.intern(Const::Int32(0));
    let c_three = m.consts.intern(Const::number(3.0));

    let (ds_ctor, dsc_b, dsc_p) =
        add_cls_fn(&mut m, cid, "ItemSource", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        dsc_b,
        Op::Return {
            value: Some(dsc_p[2]),
        },
    );
    let (fn_total, ft_b, _) = add_cls_fn(&mut m, cid, "totalCount", FunctionKind::Function, 0);
    let zero_v = emit(&mut m, ft_b, Op::LoadConst(c_zero));
    emit_void(
        &mut m,
        ft_b,
        Op::Return {
            value: Some(zero_v),
        },
    );
    let (fn_get_data, fg_b, _) = add_cls_fn(&mut m, cid, "getData", FunctionKind::Function, 1);
    let item_site = InstId::new(m.insts.len() as u32);
    let item_obj = alloc_object(&mut m, fg_b);
    emit_void(
        &mut m,
        fg_b,
        Op::Return {
            value: Some(item_obj),
        },
    );
    let (fn_reg, fr_b, _) = add_cls_fn(
        &mut m,
        cid,
        "registerDataChangeListener",
        FunctionKind::Function,
        1,
    );
    emit_void(&mut m, fr_b, Op::Return { value: None });

    let (item_gen, ig_b, ig_p) = add_cls_fn(&mut m, cid, "itemGen", FunctionKind::Function, 1);
    let ig_ret_iid = emit_void(&mut m, ig_b, Op::Return { value: None });

    let (_main, mb, _) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let c_t = m.consts.intern(Const::String(s_total));
    let c_tm = m.consts.intern(Const::method_ref(fn_total));
    let c_g = m.consts.intern(Const::String(s_get_data));
    let c_gm = m.consts.intern(Const::method_ref(fn_get_data));
    let c_r = m.consts.intern(Const::String(s_reg_listener));
    let c_rm = m.consts.intern(Const::method_ref(fn_reg));
    let ds_mem = m
        .consts
        .push_array(vec![c_t, c_tm, c_g, c_gm, c_r, c_rm, c_three]);
    let ds_cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ds_ctor,
            heritage: None,
            members: ds_mem,
            member_attrs: Vec::new(),
            count: 3,
        })),
    );

    let parent_site = InstId::new(m.insts.len() as u32);
    let parent_view = alloc_object(&mut m, mb);
    let ds_inst_site = InstId::new(m.insts.len() as u32);
    let ds_inst = emit(
        &mut m,
        mb,
        Op::Call {
            callee: ds_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    let ig_clos = closure_of(&mut m, mb, item_gen);
    let rep_g = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_repeater,
            default: None,
        },
    );
    let rep_create = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: rep_g,
            name: s_create,
        },
    );
    let id_str = load_string(&mut m, mb, "1");
    let create_iid = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: rep_create,
            this: Some(rep_g),
            args: vec![id_str, parent_view, ds_inst, ig_clos],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    let links = ModuleLinkTable::build(&m);
    let mut reactive = ReactiveModelIndex::from_es_accessors(&m);
    reactive.data_source_method_syms = vec![
        (s_total, DataSourceMethodKind::TotalCount),
        (s_get_data, DataSourceMethodKind::GetData),
        (s_reg_listener, DataSourceMethodKind::RegisterListener),
    ]
    .into_boxed_slice();
    reactive.data_source_calls.insert(
        create_iid,
        DataSourceIterCall {
            data_source: ds_inst,
            generators: vec![ig_clos].into_boxed_slice(),
        },
    );

    let base = CallGraph::build_with_reactive(&m, &links, &reactive);
    let cfg = PtaConfig {
        reactive_model: Some(Arc::new(reactive)),
        ..PtaConfig::default()
    };
    let (pta_cg, tables, stats) = analyze(&m, &base, &cfg).into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    assert_eq!(oracle.site_may_escape_to_host(parent_site), Some(false));
    assert_eq!(oracle.site_may_escape_to_host(ds_inst_site), Some(false));
    let callees = pta_cg.callees_of_call_at(create_iid);
    for expected in [fn_total, fn_get_data, fn_reg, item_gen] {
        assert!(
            callees.contains(&expected),
            "missing {expected:?} in {callees:?}"
        );
    }
    let item_param_ans = oracle.query(ig_p[3], ig_ret_iid);
    assert!(!item_param_ans.has_unknown);
    assert_eq!(item_param_ans.sites.as_slice(), &[item_site]);
}

#[test]
fn const_string_analysis_resolves_static_initializer_and_tdz_hole_checks() {
    let (mut m, cid) = make_esm_module();
    let s_key = m.sym.intern("KEY");
    let s_val = m.sym.intern("resolved_const_token");
    let s_static_init = m.sym.intern("#static_initializer");
    let c_zero = m.consts.intern(Const::Int32(0));

    let (ctor, cb, cp) = add_cls_fn(&mut m, cid, "Holder", FunctionKind::Constructor, 0);
    emit_void(&mut m, cb, Op::Return { value: Some(cp[2]) });
    let (static_init, ccb, ccp) = add_cls_fn(
        &mut m,
        cid,
        "#static_initializer",
        FunctionKind::Function,
        0,
    );
    let k_str = load_string(&mut m, ccb, "resolved_const_token");
    emit_void(
        &mut m,
        ccb,
        Op::StoreProp {
            object: ccp[2],
            name: s_key,
            value: k_str,
        },
    );
    emit_void(&mut m, ccb, Op::Return { value: None });

    let (_main, mb, _) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let empty_mem = m.consts.push_array(vec![c_zero]);
    let cls_v = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor,
            heritage: None,
            members: empty_mem,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let init_ref = load_method_ref(&mut m, mb, static_init);
    let dm_fn = emit(
        &mut m,
        mb,
        Op::DefineMethod {
            object: cls_v,
            name: s_static_init,
            func: init_ref,
            length: 0,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: dm_fn,
            this: Some(cls_v),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        mb,
        Op::ThrowUndefinedIfHoleWithName {
            name: s_key,
            value: cls_v,
        },
    );
    let cls_mov = emit(&mut m, mb, Op::Mov { src: cls_v });
    let loaded = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: cls_mov,
            name: s_key,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    let links = ModuleLinkTable::build(&m);
    let cs = ConstStringAnalysis::build(&m, &links);
    assert_eq!(cs.const_string_sym(&m, loaded), Some(s_val));
}

#[test]
fn root_sliced_pta_unrelated_map_get_and_set_do_not_activate_map_writers() {
    let (mut m, cid) = make_esm_module();
    let s_chan_global = m.sym.intern("ChanDomain1");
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

    let (unrel_writer, wb, _wp) =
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
    let map_set_load = InstId::new(m.insts.len() as u32);
    let map_set = emit(
        &mut m,
        wb,
        Op::LoadProp {
            object: other_map,
            name: s_set,
        },
    );
    let map_set_call = InstId::new(m.insts.len() as u32);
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

    let (_uncalled_ls, lb, _lp) = add_cls_fn(
        &mut m,
        cid,
        "uncalledHandleHolder",
        FunctionKind::Function,
        0,
    );
    let l_undef = emit(&mut m, lb, Op::LoadConst(c_undef));
    let ls_glob = emit(
        &mut m,
        lb,
        Op::TryGetGlobal {
            name: s_chan_global,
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
    let gs_call = InstId::new(m.insts.len() as u32);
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

    let links = ModuleLinkTable::build(&m);
    let mut reactive = ReactiveModelIndex::from_es_accessors(&m);
    reactive.channel_api_calls.insert(
        gs_call,
        ChannelApiCall::SharedHandle {
            domain: ChannelDomain::DOMAIN_1,
        },
    );
    reactive.cand_channel_handle_calls.insert(
        map_set_call,
        CandChannelHandleCall {
            func: unrel_writer,
            domain: ChannelDomain::DOMAIN_1,
            load_inst: map_set_load,
            recv: other_map,
            method_sym: s_set,
            op: CandChannelOp::Write {
                key: Some(s_k),
                value: wobj,
            },
        },
    );
    reactive.rebuild_derived_tables();

    let base_cg = CallGraph::build_with_reactive(&m, &links, &reactive);
    let (_, _, stats) = analyze_with_links_and_roots(
        &m,
        &links,
        &base_cg,
        &PtaConfig {
            reactive_model: Some(Arc::new(reactive)),
            ..PtaConfig::default()
        },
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
fn domain0_handle_passed_into_cand_channel_handle_call_propagates_through_domain0() {
    let (mut m, cid) = make_esm_module();
    let s_k0 = m.sym.intern("domain0Key");
    let s_chan0 = m.sym.intern("ChanDomain0");
    let s_chan1 = m.sym.intern("ChanDomain1");
    let s_set = m.sym.intern("set");
    let s_get = m.sym.intern("get");

    // `helperWrite(h, v) { h.set("domain0Key", v); }` registered with `cand.domain = DOMAIN_1`,
    // proving `DynamicChannelHandleCall` routes onto `h`'s confirmed `DOMAIN_0` identity!
    let (helper_write, hwb, hwp) =
        add_cls_fn(&mut m, cid, "helperWrite", FunctionKind::Function, 2);
    let hw_handle = hwp[3];
    let hw_val = hwp[4];
    let hw_key = load_string(&mut m, hwb, "domain0Key");
    let hw_set_load = InstId::new(m.insts.len() as u32);
    let hw_set = emit(
        &mut m,
        hwb,
        Op::LoadProp {
            object: hw_handle,
            name: s_set,
        },
    );
    let hw_call_iid = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        hwb,
        Op::Call {
            callee: hw_set,
            this: Some(hw_handle),
            args: vec![hw_key, hw_val],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, hwb, Op::Return { value: None });

    // `helperRead(h) { return h.get("domain0Key"); }` also registered with `cand.domain = DOMAIN_1`.
    let (helper_read, hrb, hrp) = add_cls_fn(&mut m, cid, "helperRead", FunctionKind::Function, 1);
    let hr_handle = hrp[3];
    let hr_key = load_string(&mut m, hrb, "domain0Key");
    let hr_get_load = InstId::new(m.insts.len() as u32);
    let hr_get = emit(
        &mut m,
        hrb,
        Op::LoadProp {
            object: hr_handle,
            name: s_get,
        },
    );
    let hr_call_iid = InstId::new(m.insts.len() as u32);
    let hr_res = emit(
        &mut m,
        hrb,
        Op::Call {
            callee: hr_get,
            this: Some(hr_handle),
            args: vec![hr_key],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        hrb,
        Op::Return {
            value: Some(hr_res),
        },
    );

    let (_main, mb, _) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let obj_site = InstId::new(m.insts.len() as u32);
    let obj_val = alloc_object(&mut m, mb);

    let c0_ctor = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_chan0,
            default: None,
        },
    );
    let new_h0_iid = InstId::new(m.insts.len() as u32);
    let h0 = emit(
        &mut m,
        mb,
        Op::Call {
            callee: c0_ctor,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );

    let hw_fn_val = closure_of(&mut m, mb, helper_write);
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: hw_fn_val,
            this: None,
            args: vec![h0, obj_val],
            kind: CallKind::Dynamic,
        },
    );

    let hr_fn_val = closure_of(&mut m, mb, helper_read);
    let via_cand_read_iid = InstId::new(m.insts.len() as u32);
    let via_cand_read = emit(
        &mut m,
        mb,
        Op::Call {
            callee: hr_fn_val,
            this: None,
            args: vec![h0],
            kind: CallKind::Dynamic,
        },
    );

    // Direct `DOMAIN_0` and `DOMAIN_1` static reads of `"domain0Key"`.
    let m_key = load_string(&mut m, mb, "domain0Key");
    let c0_get = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: c0_ctor,
            name: s_get,
        },
    );
    let d0_read_iid = InstId::new(m.insts.len() as u32);
    let d0_read = emit(
        &mut m,
        mb,
        Op::Call {
            callee: c0_get,
            this: Some(c0_ctor),
            args: vec![m_key],
            kind: CallKind::Dynamic,
        },
    );
    let c1_glob = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_chan1,
            default: None,
        },
    );
    let c1_get = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: c1_glob,
            name: s_get,
        },
    );
    let d1_read_iid = InstId::new(m.insts.len() as u32);
    let d1_read = emit(
        &mut m,
        mb,
        Op::Call {
            callee: c1_get,
            this: Some(c1_glob),
            args: vec![m_key],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    let links = ModuleLinkTable::build(&m);
    let mut reactive = ReactiveModelIndex::from_es_accessors(&m);
    reactive.channel_api_calls.insert(
        new_h0_iid,
        ChannelApiCall::NewHandle {
            domain: ChannelDomain::DOMAIN_0,
            init_obj: None,
        },
    );
    reactive.cand_channel_handle_calls.insert(
        hw_call_iid,
        CandChannelHandleCall {
            func: helper_write,
            domain: ChannelDomain::DOMAIN_1,
            load_inst: hw_set_load,
            recv: hw_handle,
            method_sym: s_set,
            op: CandChannelOp::Write {
                key: Some(s_k0),
                value: hw_val,
            },
        },
    );
    reactive.cand_channel_handle_calls.insert(
        hr_call_iid,
        CandChannelHandleCall {
            func: helper_read,
            domain: ChannelDomain::DOMAIN_1,
            load_inst: hr_get_load,
            recv: hr_handle,
            method_sym: s_get,
            op: CandChannelOp::Read { key: Some(s_k0) },
        },
    );
    reactive.channel_api_calls.insert(
        d0_read_iid,
        ChannelApiCall::Read {
            domain: ChannelDomain::DOMAIN_0,
            key: Some(s_k0),
        },
    );
    reactive.channel_api_calls.insert(
        d1_read_iid,
        ChannelApiCall::Read {
            domain: ChannelDomain::DOMAIN_1,
            key: Some(s_k0),
        },
    );
    reactive.rebuild_derived_tables();

    let base = CallGraph::build_with_reactive(&m, &links, &reactive);
    let cfg = PtaConfig {
        reactive_model: Some(Arc::new(reactive)),
        ..PtaConfig::default()
    };
    let (_, tables, stats) = analyze(&m, &base, &cfg).into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    let q_d0 = oracle.query(d0_read, d0_read_iid);
    assert!(!q_d0.has_unknown);
    assert_eq!(q_d0.sites.as_slice(), &[obj_site]);

    let q_cand = oracle.query(via_cand_read, via_cand_read_iid);
    assert!(!q_cand.has_unknown);
    assert_eq!(q_cand.sites.as_slice(), &[obj_site]);

    assert_eq!(
        oracle.scanned_concrete_sites_at(d1_read),
        Some(AllocSiteSet::new()),
        "DOMAIN_0 handle write must not leak into DOMAIN_1"
    );
}

#[test]
fn rebuild_derived_tables_with_module_derives_non_primitive_writers_for_root_sliced_pta() {
    let (mut m, cid) = make_esm_module();
    let s_k = m.sym.intern("slicedKey");
    let s_chan0 = m.sym.intern("ChanDomain0");
    let s_set = m.sym.intern("set");
    let s_get = m.sym.intern("get");
    let c_int = m.consts.intern(Const::Int32(42));

    // Unscanned heap-object writer for `"slicedKey"`.
    let (obj_writer, owb, _) =
        add_cls_fn(&mut m, cid, "unscannedObjWriter", FunctionKind::Function, 0);
    let written_site = InstId::new(m.insts.len() as u32);
    let written_obj = alloc_object(&mut m, owb);
    let ow_c0 = emit(
        &mut m,
        owb,
        Op::TryGetGlobal {
            name: s_chan0,
            default: None,
        },
    );
    let ow_set = emit(
        &mut m,
        owb,
        Op::LoadProp {
            object: ow_c0,
            name: s_set,
        },
    );
    let ow_key = load_string(&mut m, owb, "slicedKey");
    let ow_call_iid = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        owb,
        Op::Call {
            callee: ow_set,
            this: Some(ow_c0),
            args: vec![ow_key, written_obj],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, owb, Op::Return { value: None });

    // Unscanned pure-primitive writer for `"slicedKey"` (must be filtered out of writer tables).
    let (_prim_writer, pwb, _) = add_cls_fn(
        &mut m,
        cid,
        "unscannedPrimWriter",
        FunctionKind::Function,
        0,
    );
    let pw_val = emit(&mut m, pwb, Op::LoadConst(c_int));
    let pw_c0 = emit(
        &mut m,
        pwb,
        Op::TryGetGlobal {
            name: s_chan0,
            default: None,
        },
    );
    let pw_set = emit(
        &mut m,
        pwb,
        Op::LoadProp {
            object: pw_c0,
            name: s_set,
        },
    );
    let pw_key = load_string(&mut m, pwb, "slicedKey");
    let pw_call_iid = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        pwb,
        Op::Call {
            callee: pw_set,
            this: Some(pw_c0),
            args: vec![pw_key, pw_val],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, pwb, Op::Return { value: None });

    // Root reader function reading `"slicedKey"`.
    let (root_reader, rrb, _) = add_cls_fn(&mut m, cid, "rootReader", FunctionKind::Function, 0);
    let rr_c0 = emit(
        &mut m,
        rrb,
        Op::TryGetGlobal {
            name: s_chan0,
            default: None,
        },
    );
    let rr_get = emit(
        &mut m,
        rrb,
        Op::LoadProp {
            object: rr_c0,
            name: s_get,
        },
    );
    let rr_key = load_string(&mut m, rrb, "slicedKey");
    let rr_call_iid = InstId::new(m.insts.len() as u32);
    let rr_val = emit(
        &mut m,
        rrb,
        Op::Call {
            callee: rr_get,
            this: Some(rr_c0),
            args: vec![rr_key],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, rrb, Op::Return { value: None });

    let links = ModuleLinkTable::build(&m);
    let mut reactive = ReactiveModelIndex::from_es_accessors(&m);
    // Insert a stale load entry to verify non-grow-only rebuild when calls are present.
    reactive
        .cand_channel_handle_loads
        .insert(InstId::new(999_999), rr_val);
    reactive.cand_channel_handle_calls.insert(
        rr_call_iid,
        CandChannelHandleCall {
            func: root_reader,
            domain: ChannelDomain::DOMAIN_1,
            load_inst: InstId::new(0),
            recv: rr_c0,
            method_sym: s_get,
            op: CandChannelOp::PrimitiveNoop,
        },
    );
    reactive.rebuild_derived_tables();
    assert!(
        !reactive
            .cand_channel_handle_loads
            .contains_key(&InstId::new(999_999))
    );
    reactive.cand_channel_handle_calls.clear();
    reactive.cand_channel_handle_loads.clear();

    reactive.channel_api_calls.insert(
        ow_call_iid,
        ChannelApiCall::Write {
            domain: ChannelDomain::DOMAIN_0,
            key: Some(s_k),
            value: written_obj,
        },
    );
    reactive.channel_api_calls.insert(
        pw_call_iid,
        ChannelApiCall::Write {
            domain: ChannelDomain::DOMAIN_0,
            key: Some(s_k),
            value: pw_val,
        },
    );
    reactive.channel_api_calls.insert(
        rr_call_iid,
        ChannelApiCall::Read {
            domain: ChannelDomain::DOMAIN_0,
            key: Some(s_k),
        },
    );
    reactive.rebuild_derived_tables_with_module(&m, &links);

    assert_eq!(
        reactive.all_channel_writer_funcs(ChannelDomain::DOMAIN_0),
        &[obj_writer]
    );
    assert_eq!(
        reactive.channel_writer_funcs_for_key(ChannelDomain::DOMAIN_0, s_k),
        &[obj_writer]
    );
    assert!(
        reactive
            .dyn_channel_writer_funcs(ChannelDomain::DOMAIN_0)
            .is_empty()
    );
    assert_eq!(
        reactive.channel_write_site_count(ChannelDomain::DOMAIN_0),
        1
    );
    assert_eq!(
        reactive.dyn_channel_write_site_count(ChannelDomain::DOMAIN_0),
        0
    );

    let base_cg = CallGraph::build_with_reactive(&m, &links, &reactive);
    let cfg = PtaConfig {
        reactive_model: Some(Arc::new(reactive)),
        ..PtaConfig::default()
    };
    let (_, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base_cg, &cfg, Some(&[root_reader])).into_parts();
    assert!(stats.root_sliced);
    assert_eq!(
        stats.activations, 2,
        "`rootReader` and `unscannedObjWriter` must be activated while `unscannedPrimWriter` is skipped"
    );
    let oracle = Rung2AliasOracle::new(&m, tables, stats);
    let q = oracle.query(rr_val, rr_call_iid);
    assert!(!q.has_unknown);
    assert_eq!(q.sites.as_slice(), &[written_site]);
}

#[test]
fn domain2_and_domain3_isolate_writers_readers_and_canaries_across_all_four_domains() {
    assert_eq!(ChannelDomain::COUNT, 4);
    assert_eq!(
        ChannelDomain::ALL,
        [
            ChannelDomain::DOMAIN_0,
            ChannelDomain::DOMAIN_1,
            ChannelDomain::DOMAIN_2,
            ChannelDomain::DOMAIN_3,
        ]
    );
    for (expected_idx, dom) in ChannelDomain::ALL.into_iter().enumerate() {
        assert_eq!(dom.idx(), expected_idx);
    }

    let (mut m, cid) = make_esm_module();
    let s_shared = m.sym.intern("sharedKey");
    let s_set = m.sym.intern("set");
    let s_get = m.sym.intern("get");
    let s_chan: [Sym; ChannelDomain::COUNT] = [
        m.sym.intern("ChanDomain0"),
        m.sym.intern("ChanDomain1"),
        m.sym.intern("ChanDomain2"),
        m.sym.intern("ChanDomain3"),
    ];
    let c_empty = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    // Four separate writer functions, one per `ChannelDomain`, each writing `"sharedKey"`.
    let mut writer_fns = Vec::new();
    let mut shared_sites = Vec::new();
    let mut write_iids = Vec::new();
    for (di, &ch_sym) in s_chan.iter().enumerate() {
        let fname = format!("writerDomain{di}");
        let (wf, wb, _) = add_cls_fn(&mut m, cid, &fname, FunctionKind::Function, 0);
        let obj_site = InstId::new(m.insts.len() as u32);
        let obj_val = emit(&mut m, wb, Op::AllocObject { shape: c_empty });
        let ch_g = emit(
            &mut m,
            wb,
            Op::TryGetGlobal {
                name: ch_sym,
                default: None,
            },
        );
        let ch_set = emit(
            &mut m,
            wb,
            Op::LoadProp {
                object: ch_g,
                name: s_set,
            },
        );
        let k_val = load_string(&mut m, wb, "sharedKey");
        let w_iid = InstId::new(m.insts.len() as u32);
        let _ = emit(
            &mut m,
            wb,
            Op::Call {
                callee: ch_set,
                this: Some(ch_g),
                args: vec![k_val, obj_val],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, wb, Op::Return { value: None });
        writer_fns.push(wf);
        shared_sites.push(obj_site);
        write_iids.push((w_iid, obj_val));
    }

    // Extra writes on `DOMAIN_2` so `DOMAIN_2` exceeds `max_exact_catchall_writes: 2`
    // (activating `StorageCanaryGroup` catch-all canary for `DOMAIN_2`!) and escapes via `Throw`.
    let (d2_mega_writer, d2b, _) =
        add_cls_fn(&mut m, cid, "writerDomain2Mega", FunctionKind::Function, 0);
    let d2_g = emit(
        &mut m,
        d2b,
        Op::TryGetGlobal {
            name: s_chan[2],
            default: None,
        },
    );
    let d2_set = emit(
        &mut m,
        d2b,
        Op::LoadProp {
            object: d2_g,
            name: s_set,
        },
    );
    let mut d2_extra_writes = Vec::new();
    for idx in 0..3 {
        let k_str = format!("d2_extra_{idx}");
        let k_sym = m.sym.intern(&k_str);
        let k_val = load_string(&mut m, d2b, &k_str);
        let extra_site = InstId::new(m.insts.len() as u32);
        let extra_obj = emit(&mut m, d2b, Op::AllocObject { shape: c_empty });
        let w_iid = InstId::new(m.insts.len() as u32);
        let _ = emit(
            &mut m,
            d2b,
            Op::Call {
                callee: d2_set,
                this: Some(d2_g),
                args: vec![k_val, extra_obj],
                kind: CallKind::Dynamic,
            },
        );
        d2_extra_writes.push((w_iid, k_sym, extra_obj, extra_site));
    }
    emit_void(&mut m, d2b, Op::Return { value: None });

    let (main_fn, mb, mp) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 1);
    let dyn_key = mp[3];
    for &wf in &writer_fns {
        let f_val = closure_of(&mut m, mb, wf);
        let _ = emit(
            &mut m,
            mb,
            Op::Call {
                callee: f_val,
                this: None,
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
        );
    }
    let d2m_val = closure_of(&mut m, mb, d2_mega_writer);
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: d2m_val,
            this: None,
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );

    // Read `"sharedKey"` from each of the 4 domains (`DOMAIN_3` via `NewHandle` + `CandChannelHandleCall`).
    let mut read_calls = Vec::new();
    for &ch_sym in &s_chan[..3] {
        let ch_g = emit(
            &mut m,
            mb,
            Op::TryGetGlobal {
                name: ch_sym,
                default: None,
            },
        );
        let ch_get = emit(
            &mut m,
            mb,
            Op::LoadProp {
                object: ch_g,
                name: s_get,
            },
        );
        let k_val = load_string(&mut m, mb, "sharedKey");
        let r_iid = InstId::new(m.insts.len() as u32);
        let r_val = emit(
            &mut m,
            mb,
            Op::Call {
                callee: ch_get,
                this: Some(ch_g),
                args: vec![k_val],
                kind: CallKind::Dynamic,
            },
        );
        read_calls.push((r_iid, r_val));
    }

    let d3_ctor = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_chan[3],
            default: None,
        },
    );
    let d3_handle_iid = InstId::new(m.insts.len() as u32);
    let d3_handle = emit(
        &mut m,
        mb,
        Op::Call {
            callee: d3_ctor,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    let d3_get_load = InstId::new(m.insts.len() as u32);
    let d3_get = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: d3_handle,
            name: s_get,
        },
    );
    let d3_key = load_string(&mut m, mb, "sharedKey");
    let d3_read_iid = InstId::new(m.insts.len() as u32);
    let d3_read_val = emit(
        &mut m,
        mb,
        Op::Call {
            callee: d3_get,
            this: Some(d3_handle),
            args: vec![d3_key],
            kind: CallKind::Dynamic,
        },
    );
    read_calls.push((d3_read_iid, d3_read_val));

    // Dynamic read on `DOMAIN_2` followed by `Throw` to taint `DOMAIN_2`'s canary group ONLY!
    let d2_glob = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_chan[2],
            default: None,
        },
    );
    let d2_get = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: d2_glob,
            name: s_get,
        },
    );
    let d2_dyn_read_iid = InstId::new(m.insts.len() as u32);
    let d2_dyn_read_val = emit(
        &mut m,
        mb,
        Op::Call {
            callee: d2_get,
            this: Some(d2_glob),
            args: vec![dyn_key],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        mb,
        Op::Throw {
            value: d2_dyn_read_val,
        },
    );

    let links = ModuleLinkTable::build(&m);
    let mut reactive = ReactiveModelIndex::from_es_accessors(&m);
    for (di, &(w_iid, obj_val)) in write_iids.iter().enumerate() {
        reactive.channel_api_calls.insert(
            w_iid,
            ChannelApiCall::Write {
                domain: ChannelDomain::ALL[di],
                key: Some(s_shared),
                value: obj_val,
            },
        );
    }
    for &(w_iid, k_sym, extra_obj, _) in &d2_extra_writes {
        reactive.channel_api_calls.insert(
            w_iid,
            ChannelApiCall::Write {
                domain: ChannelDomain::DOMAIN_2,
                key: Some(k_sym),
                value: extra_obj,
            },
        );
    }
    for (&(r_iid, _), &dom) in read_calls[..3].iter().zip(&ChannelDomain::ALL[..3]) {
        reactive.channel_api_calls.insert(
            r_iid,
            ChannelApiCall::Read {
                domain: dom,
                key: Some(s_shared),
            },
        );
    }
    reactive.channel_api_calls.insert(
        d3_handle_iid,
        ChannelApiCall::NewHandle {
            domain: ChannelDomain::DOMAIN_3,
            init_obj: None,
        },
    );
    reactive.cand_channel_handle_calls.insert(
        d3_read_iid,
        CandChannelHandleCall {
            func: main_fn,
            domain: ChannelDomain::DOMAIN_3,
            load_inst: d3_get_load,
            recv: d3_handle,
            method_sym: s_get,
            op: CandChannelOp::Read {
                key: Some(s_shared),
            },
        },
    );
    reactive.channel_api_calls.insert(
        d2_dyn_read_iid,
        ChannelApiCall::Read {
            domain: ChannelDomain::DOMAIN_2,
            key: None,
        },
    );
    reactive.rebuild_derived_tables_with_module(&m, &links);

    // Verify per-domain `ReactiveModelIndex` tables are disjoint across all 4 domains.
    assert_eq!(
        reactive.all_channel_writer_funcs(ChannelDomain::DOMAIN_0),
        &[writer_fns[0]]
    );
    assert_eq!(
        reactive.all_channel_writer_funcs(ChannelDomain::DOMAIN_1),
        &[writer_fns[1]]
    );
    assert_eq!(
        reactive.all_channel_writer_funcs(ChannelDomain::DOMAIN_2),
        &[writer_fns[2], d2_mega_writer]
    );
    assert_eq!(
        reactive.all_channel_writer_funcs(ChannelDomain::DOMAIN_3),
        &[writer_fns[3]]
    );
    for (di, &dom) in ChannelDomain::ALL.iter().enumerate() {
        assert_eq!(
            reactive.channel_writer_funcs_for_key(dom, s_shared),
            &[writer_fns[di]]
        );
        assert!(reactive.dyn_channel_writer_funcs(dom).is_empty());
        assert_eq!(
            reactive.has_any_dyn_channel_read(dom),
            dom == ChannelDomain::DOMAIN_2
        );
    }
    assert_eq!(
        reactive.channel_write_site_count(ChannelDomain::DOMAIN_2),
        4
    );
    assert_eq!(
        reactive.channel_write_site_count(ChannelDomain::DOMAIN_3),
        1
    );

    let base = CallGraph::build_with_reactive(&m, &links, &reactive);
    let cfg = PtaConfig {
        reactive_model: Some(Arc::new(reactive)),
        canary_policy: ChannelCanaryPolicy {
            max_exact_catchall_writes: 2,
            max_exact_wildcard_writes: 2,
        },
        ..PtaConfig::default()
    };
    let (_, tables, stats) = analyze(&m, &base, &cfg).into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    // Every domain reads ONLY its own `"sharedKey"` allocation site (zero cross-domain collision).
    for (di, (&(r_iid, r_val), &expected_site)) in read_calls.iter().zip(&shared_sites).enumerate()
    {
        let q = oracle.query(r_val, r_iid);
        assert!(!q.has_unknown, "domain {di} read must remain complete");
        assert_eq!(
            q.sites.as_slice(),
            &[expected_site],
            "domain {di} read must resolve solely to its own domain writer"
        );
    }

    // `DOMAIN_2`'s canary group escaped via `Throw`, tainting `DOMAIN_2` sites ONLY,
    // while `DOMAIN_0`, `DOMAIN_1`, and `DOMAIN_3` sites remain completely unescaped!
    assert_eq!(
        oracle.rung2_site_may_escape_to_host(shared_sites[0]),
        Some(false)
    );
    assert_eq!(
        oracle.rung2_site_may_escape_to_host(shared_sites[1]),
        Some(false)
    );
    assert_eq!(
        oracle.rung2_site_may_escape_to_host(shared_sites[2]),
        Some(true)
    );
    assert_eq!(
        oracle.rung2_site_may_escape_to_host(shared_sites[3]),
        Some(false)
    );
    for &(_, _, _, extra_site) in &d2_extra_writes {
        assert_eq!(oracle.rung2_site_may_escape_to_host(extra_site), Some(true));
    }
}
