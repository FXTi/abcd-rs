//! Regression tests for `es2abc` `heritage = Some(LoadConst(Const::Hole))` (`ldhole`)
//! on root user classes in `ThisFilterIndex` and `ConstStringAnalysis`, and
//! unshadowed 1-arg `JSON.stringify(obj)` non-retention / `toJSON` invocation (`#97`, `#98`).

use super::*;
use crate::callgraph::{ChannelApiCall, ChannelDomain, ClosedDispatchOracle, ReactiveModelIndex};
use crate::dataflow::const_strings::ConstStringAnalysis;
use erek_ir::DefineClassData;
use erek_ir::function::{Block, FunctionData, Value};
use erek_ir::module::FunctionKind;
use erek_ir::ty::Ty;
use std::sync::Arc;

fn add_cls_method(
    m: &mut Module,
    cid: ClassId,
    name: &str,
    kind: FunctionKind,
    formals: u16,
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
            def: ValueDef::Param(i),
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
fn root_class_hole_heritage_enables_this_filter_and_static_const_strings() {
    let mut m = mk_module();
    let s_load_data = m.sym.intern("loadData");
    let s_reload = m.sym.intern("reloadData");
    let s_select_params = m.sym.intern("SELECT_PARAMS");
    let s_select_key = m.sym.intern("selectParams");
    let s_chan = m.sym.intern("ChanDomain0");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");

    let c_hole = m.consts.intern(Const::Hole);
    let c_zero = m.consts.intern(Const::Int32(0));
    let c_one = m.consts.intern(Const::Int32(1));

    // Root `class DataSource` (emitted with `heritage = Some(LoadConst(Hole))`!).
    let (ds_ctor, ds_b, ds_p) = add_cls_method(
        &mut m,
        ClassId::new(0),
        "DataSource",
        FunctionKind::Constructor,
        0,
    );
    emit_void(
        &mut m,
        ds_b,
        Op::Return {
            value: Some(ds_p[2]),
        },
    );

    // `class AbsDataSource extends DataSource { reloadData() { return this.loadData(); } }`
    let (abs_ctor, abs_b, _abs_p) = add_cls_method(
        &mut m,
        ClassId::new(0),
        "AbsDataSource",
        FunctionKind::Constructor,
        0,
    );
    let abs_self = emit(&mut m, abs_b, Op::LoadFunction);
    let abs_sup = emit(
        &mut m,
        abs_b,
        Op::Call {
            callee: abs_self,
            this: None,
            args: Vec::new(),
            kind: CallKind::Super,
        },
    );
    emit_void(
        &mut m,
        abs_b,
        Op::Return {
            value: Some(abs_sup),
        },
    );

    let (reload_fn, rel_b, rel_p) = add_cls_method(
        &mut m,
        ClassId::new(0),
        "reloadData",
        FunctionKind::Function,
        0,
    );
    let ld_cal = emit(
        &mut m,
        rel_b,
        Op::LoadProp {
            object: rel_p[2],
            name: s_load_data,
        },
    );
    let ld_res = emit(
        &mut m,
        rel_b,
        Op::Call {
            callee: ld_cal,
            this: Some(rel_p[2]),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        rel_b,
        Op::Return {
            value: Some(ld_res),
        },
    );

    // Subclasses `AlbumSetDataSource` and `MediaDataSource` overriding `loadData()`.
    let (album_ctor, alb_cb, _) = add_cls_method(
        &mut m,
        ClassId::new(0),
        "AlbumSetDataSource",
        FunctionKind::Constructor,
        0,
    );
    let alb_self = emit(&mut m, alb_cb, Op::LoadFunction);
    let alb_sup = emit(
        &mut m,
        alb_cb,
        Op::Call {
            callee: alb_self,
            this: None,
            args: Vec::new(),
            kind: CallKind::Super,
        },
    );
    emit_void(
        &mut m,
        alb_cb,
        Op::Return {
            value: Some(alb_sup),
        },
    );
    let (album_load, alb_lb, alb_lp) = add_cls_method(
        &mut m,
        ClassId::new(0),
        "albumLoadData",
        FunctionKind::Function,
        0,
    );
    let album_this_probe = emit(&mut m, alb_lb, Op::Mov { src: alb_lp[2] });
    let alb_ret_iid = emit_void(
        &mut m,
        alb_lb,
        Op::Return {
            value: Some(album_this_probe),
        },
    );

    let (media_ctor, med_cb, _) = add_cls_method(
        &mut m,
        ClassId::new(0),
        "MediaDataSource",
        FunctionKind::Constructor,
        0,
    );
    let med_self = emit(&mut m, med_cb, Op::LoadFunction);
    let med_sup = emit(
        &mut m,
        med_cb,
        Op::Call {
            callee: med_self,
            this: None,
            args: Vec::new(),
            kind: CallKind::Super,
        },
    );
    emit_void(
        &mut m,
        med_cb,
        Op::Return {
            value: Some(med_sup),
        },
    );
    let (media_load, med_lb, med_lp) = add_cls_method(
        &mut m,
        ClassId::new(0),
        "mediaLoadData",
        FunctionKind::Function,
        0,
    );
    let media_this_probe = emit(&mut m, med_lb, Op::Mov { src: med_lp[2] });
    let med_ret_iid = emit_void(
        &mut m,
        med_lb,
        Op::Return {
            value: Some(media_this_probe),
        },
    );

    // Root `class Constants` (ALSO with `heritage = Some(LoadConst(Hole))`!).
    let (const_ctor, cc_b, cc_p) = add_cls_method(
        &mut m,
        ClassId::new(0),
        "Constants",
        FunctionKind::Constructor,
        0,
    );
    emit_void(
        &mut m,
        cc_b,
        Op::Return {
            value: Some(cc_p[2]),
        },
    );

    let (_main_fid, mb, _) = add_cls_method(
        &mut m,
        ClassId::new(0),
        "func_main_0",
        FunctionKind::Function,
        0,
    );

    let hole_ds = emit(&mut m, mb, Op::LoadConst(c_hole));
    let empty_mem = m.consts.push_array(vec![c_zero]);
    let ds_cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ds_ctor,
            heritage: Some(hole_ds),
            members: empty_mem,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );

    let c_reload_s = m.consts.intern(Const::String(s_reload));
    let c_reload_m = m.consts.intern(Const::method_ref(reload_fn));
    let abs_mem = m.consts.push_array(vec![c_reload_s, c_reload_m, c_one]);
    let abs_cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: abs_ctor,
            heritage: Some(ds_cls),
            members: abs_mem,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );

    let c_ld_s = m.consts.intern(Const::String(s_load_data));
    let c_alb_m = m.consts.intern(Const::method_ref(album_load));
    let alb_mem = m.consts.push_array(vec![c_ld_s, c_alb_m, c_one]);
    let alb_cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: album_ctor,
            heritage: Some(abs_cls),
            members: alb_mem,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );

    let c_med_m = m.consts.intern(Const::method_ref(media_load));
    let med_mem = m.consts.push_array(vec![c_ld_s, c_med_m, c_one]);
    let med_cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: media_ctor,
            heritage: Some(abs_cls),
            members: med_mem,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );

    let new_alb_iid = InstId::new(m.insts.len() as u32);
    let alb_inst = emit(
        &mut m,
        mb,
        Op::Call {
            callee: alb_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    let new_med_iid = InstId::new(m.insts.len() as u32);
    let med_inst = emit(
        &mut m,
        mb,
        Op::Call {
            callee: med_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );

    for inst in [alb_inst, med_inst] {
        let rc = emit(
            &mut m,
            mb,
            Op::LoadProp {
                object: inst,
                name: s_reload,
            },
        );
        let _ = emit(
            &mut m,
            mb,
            Op::Call {
                callee: rc,
                this: Some(inst),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
        );
    }

    // `Constants` with `heritage = Some(LoadConst(Hole))` + `Constants.SELECT_PARAMS = 'selectParams'`.
    let hole_const = emit(&mut m, mb, Op::LoadConst(c_hole));
    let const_cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: const_ctor,
            heritage: Some(hole_const),
            members: empty_mem,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let c_sel_str = m.consts.intern(Const::String(s_select_key));
    let sel_str_val = emit(&mut m, mb, Op::LoadConst(c_sel_str));
    emit_void(
        &mut m,
        mb,
        Op::StoreProp {
            object: const_cls,
            name: s_select_params,
            value: sel_str_val,
        },
    );

    let payload_iid = InstId::new(m.insts.len() as u32);
    let c_empty_obj = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let payload = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let unrelated = emit(&mut m, mb, Op::AllocObject { shape: c_empty_obj });
    let s_other_key = m.sym.intern("otherKey");
    let c_other_key = m.consts.intern(Const::String(s_other_key));
    let other_key_v = emit(&mut m, mb, Op::LoadConst(c_other_key));

    let chan_obj = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_chan,
            default: None,
        },
    );
    let set_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: chan_obj,
            name: s_set_or_create,
        },
    );
    let key_from_cls = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: const_cls,
            name: s_select_params,
        },
    );
    let write1_iid = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: set_fn,
            this: Some(chan_obj),
            args: vec![key_from_cls, payload],
            kind: CallKind::Dynamic,
        },
    );
    let write2_iid = InstId::new(m.insts.len() as u32);
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: set_fn,
            this: Some(chan_obj),
            args: vec![other_key_v, unrelated],
            kind: CallKind::Dynamic,
        },
    );

    let get_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: chan_obj,
            name: s_get,
        },
    );
    let key_read = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: const_cls,
            name: s_select_params,
        },
    );
    let read_iid = InstId::new(m.insts.len() as u32);
    let read_res = emit(
        &mut m,
        mb,
        Op::Call {
            callee: get_fn,
            this: Some(chan_obj),
            args: vec![key_read],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    let links = ModuleLinkTable::build(&m);
    let const_strs = ConstStringAnalysis::build(&m, &links);
    let resolved_key = const_strs.const_string_sym(&m, key_from_cls);
    assert_eq!(resolved_key, Some(s_select_key));

    let mut reactive = ReactiveModelIndex::from_es_accessors(&m);
    reactive.channel_api_calls.insert(
        write1_iid,
        ChannelApiCall::Write {
            domain: ChannelDomain::DOMAIN_0,
            key: resolved_key,
            value: payload,
        },
    );
    reactive.channel_api_calls.insert(
        write2_iid,
        ChannelApiCall::Write {
            domain: ChannelDomain::DOMAIN_0,
            key: Some(s_other_key),
            value: unrelated,
        },
    );
    reactive.channel_api_calls.insert(
        read_iid,
        ChannelApiCall::Read {
            domain: ChannelDomain::DOMAIN_0,
            key: const_strs.const_string_sym(&m, key_read),
        },
    );
    reactive.rebuild_derived_tables();

    let base = CallGraph::build_with_reactive(&m, &links, &reactive);
    let cfg = PtaConfig {
        context_collapse_threshold: Some(0),
        reactive_model: Some(Arc::new(reactive)),
        ..PtaConfig::default()
    };
    let (_cg, tables, stats) = analyze(&m, &base, &cfg).into_parts();
    assert!(!stats.capped);
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    // 1. `ThisFilterIndex` isolated `AlbumSetDataSource` vs `MediaDataSource` even under 0-CFA!
    let alb_ans = oracle.query(album_this_probe, alb_ret_iid);
    assert!(!alb_ans.has_unknown);
    assert_eq!(alb_ans.sites.iter().collect::<Vec<_>>(), vec![new_alb_iid]);

    let med_ans = oracle.query(media_this_probe, med_ret_iid);
    assert!(!med_ans.has_unknown);
    assert_eq!(med_ans.sites.iter().collect::<Vec<_>>(), vec![new_med_iid]);

    // 2. `Constants.SELECT_PARAMS` resolved cleanly to `'selectParams'`, NOT `None`!
    let read_ans = oracle.query(read_res, read_iid);
    assert!(!read_ans.has_unknown);
    assert_eq!(read_ans.sites.iter().collect::<Vec<_>>(), vec![payload_iid]);
}

#[test]
fn unshadowed_one_arg_json_stringify_preserves_non_escaped_alloc_and_fires_to_json() {
    let mut m = mk_module();
    let s_json = m.sym.intern("JSON");
    let s_stringify = m.sym.intern("stringify");
    let s_uri = m.sym.intern("uri");
    let s_to_json = m.sym.intern("toJSON");
    let s_leaked = m.sym.intern("leaked");

    let c_empty = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    // Malicious `toJSON() { globalThis.leaked = this; return {}; }`
    let (evil_to_json, etj_p) = add_static_func(&mut m, "evilToJson", 0);
    let etj_b = entry_of(&m, evil_to_json);
    emit_void(
        &mut m,
        etj_b,
        Op::StoreGlobal {
            name: s_leaked,
            value: etj_p[2],
        },
    );
    let dummy_ret = emit(&mut m, etj_b, Op::AllocObject { shape: c_empty });
    emit_void(
        &mut m,
        etj_b,
        Op::Return {
            value: Some(dummy_ret),
        },
    );

    let (_main_fn, mb) = {
        let f = add_func_named(&mut m, "func_main_0");
        m.func_mut(f).unwrap().modifiers = Modifiers::STATIC;
        (f, entry_of(&m, f))
    };

    // 1. Clean `selectParam = { uri: itemObj }`; `const logged = JSON.stringify(selectParam)`.
    let item_site = InstId::new(m.insts.len() as u32);
    let item_obj = emit(&mut m, mb, Op::AllocObject { shape: c_empty });
    let select_param_site = InstId::new(m.insts.len() as u32);
    let select_param = emit(&mut m, mb, Op::AllocObject { shape: c_empty });
    emit_void(
        &mut m,
        mb,
        Op::StoreProp {
            object: select_param,
            name: s_uri,
            value: item_obj,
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
    let stringify_fn = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: json_g,
            name: s_stringify,
        },
    );
    let logged_str = emit(
        &mut m,
        mb,
        Op::Call {
            callee: stringify_fn,
            this: Some(json_g),
            args: vec![select_param],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        mb,
        Op::StoreProp {
            object: select_param,
            name: s_uri,
            value: logged_str,
        },
    );
    let loaded_uri = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: select_param,
            name: s_uri,
        },
    );

    // 2. Malicious `evilObj = { toJSON: evilToJson }`; `JSON.stringify(evilObj)`.
    let c_tj_k = m.consts.intern(Const::String(s_to_json));
    let c_tj_m = m.consts.intern(Const::method_ref(evil_to_json));
    let c_evil_shape = m.consts.intern(Const::ObjectLiteral {
        keys: vec![c_tj_k],
        values: vec![c_tj_m],
    });
    let evil_obj_site = InstId::new(m.insts.len() as u32);
    let evil_obj = emit(
        &mut m,
        mb,
        Op::AllocObject {
            shape: c_evil_shape,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: stringify_fn,
            this: Some(json_g),
            args: vec![evil_obj],
            kind: CallKind::Dynamic,
        },
    );
    let main_ret_iid = emit_void(&mut m, mb, Op::Return { value: None });

    let base = CallGraph::build(&m);
    let (_cg, tables, stats) = analyze(&m, &base, &PtaConfig::default()).into_parts();
    assert!(!stats.capped);

    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    let uri_ans = oracle.query(loaded_uri, main_ret_iid);
    assert!(!uri_ans.has_unknown);
    assert_eq!(uri_ans.sites.iter().collect::<Vec<_>>(), vec![item_site]);

    assert_eq!(
        oracle.site_may_escape_to_host(select_param_site),
        Some(false),
        "1-arg JSON.stringify(selectParam) must NOT mark plain AllocObject host-escaped"
    );
    assert_eq!(
        oracle.site_may_escape_to_host(item_site),
        Some(false),
        "nested field object of 1-arg JSON.stringify(selectParam) must NOT host-escape"
    );
    assert_eq!(
        oracle.site_may_escape_to_host(evil_obj_site),
        Some(true),
        "1-arg JSON.stringify(evilObj) with `toJSON() {{ globalThis.leaked = this }}` MUST soundly mark evilObj host-escaped"
    );
}
