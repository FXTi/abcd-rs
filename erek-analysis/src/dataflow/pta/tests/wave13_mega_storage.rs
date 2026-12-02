//! Wave 13 & Wave 14 regression tests for:
//! 1. Thresholded mega-channel (`> 64` write sites) `ObjLoc::ArkUiStorageAll`
//!    canary model: compact `pts` (`O(1)` `JSON.stringify` + primitive `.title`
//!    load with zero false `site_may_escape_to_host`),
//! 2. Exact 2-hop field projection (`let inner = AppStorage.get(dynKey).inner; extSink(inner)`)
//!    escaping `childObj` without tainting unrelated `AppStorage` entries,
//! 3. 1-hop direct mutation / host escape (`info.mutated = x` and `extSink(info)`)
//!    transitively marking all `AppStorage` objects escaped,
//! 4. Lazy `dyn_storage_read_active` on `CandLocalStorageCall`: unconfirmed
//!    `m.get(dynKey)` on non-`LocalStorage` receivers never triggers `LocalStorage`
//!    catch-all wiring, while confirmed `LocalStorage` receivers replay buffered writes,
//! 5. Wave 14 Part 1: closed `Op::DefineMethod` `#static_initializer`s inside cyclic ESM
//!    bundles (`export class Constants { static MGR = Mgr.getInstance(); static readonly KEY = "..."; }`)
//!    resolving exact `AppStorage` constant keys and `@Provide` / `@Consume` aliases, and
//! 6. Wave 14 Part 2: symmetric thresholded `ObjLoc::ArkUiStorageDyn` canary (`> 8` dynamic
//!    write pressure) keeping `pts` compact across constant-key `AppStorage` reads/links,
//!    supporting `O(1)` `JSON.stringify` + 2-hop projection, and scoping `Dyn(ch)` mutation
//!    without tainting constant-key `AppStorage` entries.

use super::*;
use crate::callgraph::ArkUiPropertyIndex;
use crate::callgraph::ClosedDispatchOracle;
use crate::callgraph::arkui_state::StorageChannel;
use crate::dataflow::pta::env::EnvState;
use crate::dataflow::pta::scan::ConstMethodRefMemo;
use crate::dataflow::pta::solver::Pta;
use crate::module_link::ModuleLinkTable;
use erek_ir::DefineClassData;
use erek_ir::function::{Block, FunctionData, Value};
use erek_ir::module::{ClassData, EsModule, FunctionKind};
use erek_ir::ty::Ty;
use erek_ir::{ConstId, Sym};

fn make_single_esm_module() -> (Module, ClassId) {
    let mut m = Module::new();
    let cid = ClassId::new(0);
    let d_sym = m.sym.intern("Lbundle/entry/Index;");
    let n_sym = m.sym.intern("&entry/src/main/ets/pages/Index&");
    m.classes.push(ClassData::new(d_sym, n_sym));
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
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    fd.blocks.push(bid);
    let mut params = Vec::new();
    for i in 0..(3 + formals) {
        let vid = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Param(i as u16),
            ty: Ty::Any,
        });
        fd.params.push(vid);
        params.push(vid);
    }
    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);
    (fid, bid, params)
}

struct MegaStorageFixture {
    c_undef: ConstId,
    s_app_storage: Sym,
    s_get: Sym,
    s_dyn_key: Sym,
    s_ext_sink: Sym,
    s_title: Sym,
    s_inner: Sym,
    s_mutated: Sym,
    k7_str_cid: ConstId,
    obj_iids: Vec<InstId>,
    child_iid: InstId,
}

/// Populate `mb` with `70` `AppStorage.setOrCreate("k_i", obj_i)` writes (`> 64`),
/// giving every `obj_i` a primitive `.title` and giving `obj_7` a nested `obj_7.inner = childObj`.
fn build_70_app_storage_writes(m: &mut Module, mb: BlockId) -> MegaStorageFixture {
    let c_undef = m.consts.intern(Const::Undefined);
    let c_empty = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_dyn_key = m.sym.intern("dynStorageKey");
    let s_ext_sink = m.sym.intern("extHostSink");
    let s_title = m.sym.intern("title");
    let s_inner = m.sym.intern("inner");
    let s_mutated = m.sym.intern("mutated");
    let s_hello = m.sym.intern("photo_title");
    let c_hello = m.consts.intern(Const::String(s_hello));

    let undef = emit(m, mb, Op::LoadConst(c_undef));
    let title_v = emit(m, mb, Op::LoadConst(c_hello));
    let child_iid = InstId::new(m.insts.len() as u32);
    let child_obj = emit(m, mb, Op::AllocObject { shape: c_empty });

    let mut obj_iids = Vec::with_capacity(70);
    let mut k7_str_cid = c_undef;
    for i in 0..70 {
        let k_sym = m.sym.intern(&format!("k_{i}"));
        let k_cid = m.consts.intern(Const::String(k_sym));
        if i == 7 {
            k7_str_cid = k_cid;
        }
        let k_val = emit(m, mb, Op::LoadConst(k_cid));
        let obj_iid = InstId::new(m.insts.len() as u32);
        let obj_v = emit(m, mb, Op::AllocObject { shape: c_empty });
        obj_iids.push(obj_iid);

        emit_void(
            m,
            mb,
            Op::StoreProp {
                object: obj_v,
                name: s_title,
                value: title_v,
            },
        );
        if i == 7 {
            emit_void(
                m,
                mb,
                Op::StoreProp {
                    object: obj_v,
                    name: s_inner,
                    value: child_obj,
                },
            );
        }

        let app_st = emit(
            m,
            mb,
            Op::TryGetGlobal {
                name: s_app_storage,
                default: Some(undef),
            },
        );
        let set_m = emit(
            m,
            mb,
            Op::LoadProp {
                object: app_st,
                name: s_set_or_create,
            },
        );
        let _ = emit(
            m,
            mb,
            Op::Call {
                callee: set_m,
                this: Some(app_st),
                args: vec![k_val, obj_v],
                kind: CallKind::Dynamic,
            },
        );
    }

    MegaStorageFixture {
        c_undef,
        s_app_storage,
        s_get,
        s_dyn_key,
        s_ext_sink,
        s_title,
        s_inner,
        s_mutated,
        k7_str_cid,
        obj_iids,
        child_iid,
    }
}

#[test]
fn mega_channel_json_stringify_and_primitive_prop_load_keep_pts_compact_and_untainted() {
    let (mut m, cid) = make_single_esm_module();
    let s_json = m.sym.intern("JSON");
    let s_stringify = m.sym.intern("stringify");
    let (_, mb, _) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let fx = build_70_app_storage_writes(&mut m, mb);

    // 1. Constant-key `AppStorage.get("k_7")` still resolves to exact `[obj_7]`!
    let undef = emit(&mut m, mb, Op::LoadConst(fx.c_undef));
    let k7_val = emit(&mut m, mb, Op::LoadConst(fx.k7_str_cid));
    let app_st_const = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: fx.s_app_storage,
            default: Some(undef),
        },
    );
    let get_const_m = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app_st_const,
            name: fx.s_get,
        },
    );
    let exact7_iid = InstId::new(m.insts.len() as u32);
    let exact7 = emit(
        &mut m,
        mb,
        Op::Call {
            callee: get_const_m,
            this: Some(app_st_const),
            args: vec![k7_val],
            kind: CallKind::Dynamic,
        },
    );

    // 2. Dynamic-key `let info = AppStorage.get(dynKey); JSON.stringify(info); let t = info.title; extLog(t);`
    let dyn_k = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: fx.s_dyn_key,
            default: Some(undef),
        },
    );
    let app_st_dyn = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: fx.s_app_storage,
            default: Some(undef),
        },
    );
    let get_dyn_m = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: app_st_dyn,
            name: fx.s_get,
        },
    );
    let info_iid = InstId::new(m.insts.len() as u32);
    let info = emit(
        &mut m,
        mb,
        Op::Call {
            callee: get_dyn_m,
            this: Some(app_st_dyn),
            args: vec![dyn_k],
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
            args: vec![info],
            kind: CallKind::Dynamic,
        },
    );

    let title_iid = InstId::new(m.insts.len() as u32);
    let t_val = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: info,
            name: fx.s_title,
        },
    );
    let ext_log = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: fx.s_ext_sink,
            default: Some(undef),
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: ext_log,
            this: None,
            args: vec![t_val],
            kind: CallKind::Direct,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    let (_, tables, stats) = run(&m).into_parts();
    assert!(!stats.capped);
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    // Exact constant-key read unaffected:
    let q_exact7 = oracle.query(exact7, exact7_iid);
    assert!(!q_exact7.has_unknown);
    assert_eq!(
        q_exact7.sites.iter().collect::<Vec<_>>(),
        vec![fx.obj_iids[7]]
    );

    // Dynamic-key read & primitive `.title` load have `has_unknown == true` and ZERO poured sites:
    let q_info = oracle.query(info, info_iid);
    assert!(q_info.has_unknown);
    assert!(q_info.sites.is_empty());

    let q_title = oracle.query(t_val, title_iid);
    assert!(q_title.has_unknown);
    assert!(q_title.sites.is_empty());

    // ZERO `AppStorage` objects (and `childObj`) escaped to host!
    for &oid in &fx.obj_iids {
        assert_eq!(oracle.site_may_escape_to_host(oid), Some(false));
    }
    assert_eq!(oracle.site_may_escape_to_host(fx.child_iid), Some(false));
}

#[test]
fn mega_channel_two_hop_field_projection_escapes_only_matching_child_obj() {
    let (mut m, cid) = make_single_esm_module();
    let (_, mb, _) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let fx = build_70_app_storage_writes(&mut m, mb);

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
    let info = emit(
        &mut m,
        mb,
        Op::Call {
            callee: get_m,
            this: Some(app_st),
            args: vec![dyn_k],
            kind: CallKind::Dynamic,
        },
    );
    let inner_iid = InstId::new(m.insts.len() as u32);
    let inner = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: info,
            name: fx.s_inner,
        },
    );
    let ext_sink = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: fx.s_ext_sink,
            default: Some(undef),
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: ext_sink,
            this: None,
            args: vec![inner],
            kind: CallKind::Direct,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    let (_, tables, stats) = run(&m).into_parts();
    assert!(!stats.capped);
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    // `inner` projected `[child_iid]` alongside `has_unknown == true`.
    let q_inner = oracle.query(inner, inner_iid);
    assert!(q_inner.has_unknown);
    assert_eq!(q_inner.sites.iter().collect::<Vec<_>>(), vec![fx.child_iid]);

    // `childObj` escaped to host, while `obj_0..obj_69` (none of which escaped directly) stayed unescaped!
    assert_eq!(oracle.site_may_escape_to_host(fx.child_iid), Some(true));
    for &oid in &fx.obj_iids {
        assert_eq!(oracle.site_may_escape_to_host(oid), Some(false));
    }
}

#[test]
fn mega_channel_direct_mutation_and_host_escape_taint_all_stored_objects() {
    for use_direct_sink in [false, true] {
        let (mut m, cid) = make_single_esm_module();
        let (_, mb, _) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
        let fx = build_70_app_storage_writes(&mut m, mb);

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
        let info = emit(
            &mut m,
            mb,
            Op::Call {
                callee: get_m,
                this: Some(app_st),
                args: vec![dyn_k],
                kind: CallKind::Dynamic,
            },
        );

        let c_empty = m.consts.intern(Const::ObjectLiteral {
            keys: Vec::new(),
            values: Vec::new(),
        });
        let payload_iid = InstId::new(m.insts.len() as u32);
        let payload = emit(&mut m, mb, Op::AllocObject { shape: c_empty });

        if use_direct_sink {
            let ext_sink = emit(
                &mut m,
                mb,
                Op::TryGetGlobal {
                    name: fx.s_ext_sink,
                    default: Some(undef),
                },
            );
            let _ = emit(
                &mut m,
                mb,
                Op::Call {
                    callee: ext_sink,
                    this: None,
                    args: vec![info],
                    kind: CallKind::Direct,
                },
            );
        } else {
            emit_void(
                &mut m,
                mb,
                Op::StoreProp {
                    object: info,
                    name: fx.s_mutated,
                    value: payload,
                },
            );
        }
        emit_void(&mut m, mb, Op::Return { value: None });

        let (_, tables, stats) = run(&m).into_parts();
        assert!(!stats.capped);
        let oracle = Rung2AliasOracle::new(&m, tables, stats);

        for &oid in &fx.obj_iids {
            assert_eq!(oracle.site_may_escape_to_host(oid), Some(true));
        }
        assert_eq!(oracle.site_may_escape_to_host(fx.child_iid), Some(true));
        if !use_direct_sink {
            assert_eq!(oracle.site_may_escape_to_host(payload_iid), Some(true));
        }
    }
}

#[test]
fn unconfirmed_map_get_dyn_key_does_not_activate_local_storage_dyn_read_until_confirmed() {
    let (mut m, cid) = make_single_esm_module();
    let c_undef = m.consts.intern(Const::Undefined);
    let c_empty = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let s_ls = m.sym.intern("LocalStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_ka = m.sym.intern("k_a");
    let c_ka = m.consts.intern(Const::String(s_ka));
    let s_dyn_k = m.sym.intern("dynKey");

    // Plain user class `FakeMap` with `.get(k)` returning `map_entry`.
    let (fmap_ctor, fcb, fcp) = add_cls_fn(&mut m, cid, "FakeMap", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        fcb,
        Op::Return {
            value: Some(fcp[2]),
        },
    );
    let (fmap_get, fgb, _) = add_cls_fn(&mut m, cid, "fakeMapGet", FunctionKind::Function, 1);
    let map_entry_iid = InstId::new(m.insts.len() as u32);
    let map_entry = emit(&mut m, fgb, Op::AllocObject { shape: c_empty });
    emit_void(
        &mut m,
        fgb,
        Op::Return {
            value: Some(map_entry),
        },
    );

    // Helper 1: `readPlainMap(m, k) { return m.get(k); }` (called ONLY on `new FakeMap()`)
    let (read_map_fn, rmb, rmp) =
        add_cls_fn(&mut m, cid, "readPlainMap", FunctionKind::Function, 2);
    let rm_cal = emit(
        &mut m,
        rmb,
        Op::LoadProp {
            object: rmp[3],
            name: s_get,
        },
    );
    let rm_res_iid = InstId::new(m.insts.len() as u32);
    let rm_res = emit(
        &mut m,
        rmb,
        Op::Call {
            callee: rm_cal,
            this: Some(rmp[3]),
            args: vec![rmp[4]],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        rmb,
        Op::Return {
            value: Some(rm_res),
        },
    );

    let (_, mb, _) = add_cls_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let undef = emit(&mut m, mb, Op::LoadConst(c_undef));
    let ls_ctor = emit(
        &mut m,
        mb,
        Op::TryGetGlobal {
            name: s_ls,
            default: Some(undef),
        },
    );
    let ls_inst = emit(
        &mut m,
        mb,
        Op::Call {
            callee: ls_ctor,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    let ka_v = emit(&mut m, mb, Op::LoadConst(c_ka));
    let ls_obj_iid = InstId::new(m.insts.len() as u32);
    let ls_obj = emit(&mut m, mb, Op::AllocObject { shape: c_empty });
    let ls_set_m = emit(
        &mut m,
        mb,
        Op::LoadProp {
            object: ls_inst,
            name: s_set_or_create,
        },
    );
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: ls_set_m,
            this: Some(ls_inst),
            args: vec![ka_v, ls_obj],
            kind: CallKind::Dynamic,
        },
    );

    let m_method_cid = m.consts.intern(Const::MethodRef {
        func: fmap_get,
        kind: erek_ir::LitMethodKind::Method,
    });
    let m_name_cid = m.consts.intern(Const::String(s_get));
    let c_one = m.consts.intern(Const::Int32(1));
    let members_cid = m
        .consts
        .intern(Const::ArrayLiteral(vec![m_name_cid, m_method_cid, c_one]));
    let fmap_cls = emit(
        &mut m,
        mb,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: fmap_ctor,
            heritage: None,
            members: members_cid,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    let fmap_inst = emit(
        &mut m,
        mb,
        Op::Call {
            callee: fmap_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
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
    let rm_cl = closure_of(&mut m, mb, read_map_fn);
    let _ = emit(
        &mut m,
        mb,
        Op::Call {
            callee: rm_cl,
            this: None,
            args: vec![fmap_inst, dyn_k],
            kind: CallKind::Direct,
        },
    );
    emit_void(&mut m, mb, Op::Return { value: None });

    // Static `has_any_dyn_storage_read(Local)` MUST remain `false` despite `m.get(dynKey)`!
    let links = ModuleLinkTable::build(&m);
    let arkui = ArkUiPropertyIndex::build(&m, &links);
    assert!(!arkui.has_any_dyn_storage_read(StorageChannel::Local));

    let base = CallGraph::build(&m);
    let empty_env = std::sync::Arc::new(EnvState::default());
    let mut pta = Pta::new(
        &m,
        &links,
        &base,
        PtaConfig::default(),
        vec![empty_env; m.insts.len()],
        None,
        ConstMethodRefMemo::default(),
    );
    let mut steps = 0usize;
    pta.promote_to_whole_module(&mut steps);
    assert!(!pta.dyn_storage_read_active[StorageChannel::Local.idx()]);
    assert!(pta.graph.pts_is_empty(Ptr::Field(
        ObjLoc::ArkUiStorageAll(StorageChannel::Local, false),
        Slot::ArkUiWrapperVal,
    )));

    let (_, tables, stats) = run(&m).into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);
    let q_rm = oracle.query(rm_res, rm_res_iid);
    assert!(!q_rm.has_unknown);
    assert_eq!(q_rm.sites.iter().collect::<Vec<_>>(), vec![map_entry_iid]);
    assert!(!q_rm.sites.contains(ls_obj_iid));

    // Converse soundness check: passing `ls_inst` into a dynamic `s.get(dynKey)` helper
    // lazily activates `dyn_storage_read_active[Local]` and replays `ls_obj`!
    let mut m2 = m.clone();
    let (read_ls_fn, rlb, rlp) =
        add_cls_fn(&mut m2, cid, "readActualLs", FunctionKind::Function, 2);
    let rl_cal = emit(
        &mut m2,
        rlb,
        Op::LoadProp {
            object: rlp[3],
            name: s_get,
        },
    );
    let rl_res_iid = InstId::new(m2.insts.len() as u32);
    let rl_res = emit(
        &mut m2,
        rlb,
        Op::Call {
            callee: rl_cal,
            this: Some(rlp[3]),
            args: vec![rlp[4]],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m2,
        rlb,
        Op::Return {
            value: Some(rl_res),
        },
    );
    // Pop the trailing `Return` of `func_main_0` in `m2`, call `readActualLs(ls_inst, dyn_k)`, then `Return`.
    m2.blocks[mb.index()].insts.pop();
    let rl_cl = closure_of(&mut m2, mb, read_ls_fn);
    let _ = emit(
        &mut m2,
        mb,
        Op::Call {
            callee: rl_cl,
            this: None,
            args: vec![ls_inst, dyn_k],
            kind: CallKind::Direct,
        },
    );
    emit_void(&mut m2, mb, Op::Return { value: None });

    let (_, tables2, stats2) = run(&m2).into_parts();
    let oracle2 = Rung2AliasOracle::new(&m2, tables2, stats2);
    let q_rl = oracle2.query(rl_res, rl_res_iid);
    assert!(q_rl.sites.contains(ls_obj_iid));
}

#[test]
fn define_method_static_initializer_in_cyclic_esm_resolves_const_strings_and_provide_aliases() {
    use erek_ir::module::{ExportDecl, ImportDecl, ModuleRequest};
    use erek_ir::op::{MemberAttrs, ModuleVarKind};

    let mut m = Module::new();
    let c_undef = m.consts.intern(Const::Undefined);
    let c_empty = m.consts.intern(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let c_empty_arr = m.consts.intern(Const::ArrayLiteral(Vec::new()));

    let s_constants = m.sym.intern("Constants");
    let s_mgr = m.sym.intern("Mgr");
    let s_req_mgr = m.sym.intern("./Mgr");
    let s_req_constants = m.sym.intern("./Constants");
    let s_empty_name = m.sym.intern("");
    let s_get_instance = m.sym.intern("getInstance");
    let s_mgr_field = m.sym.intern("MGR");
    let s_storage_key_field = m.sym.intern("STORAGE_KEY");
    let s_provide_key_field = m.sym.intern("PROVIDE_KEY");
    let s_exact_key_val = m.sym.intern("my_exact_storage_key");
    let s_other_key_val = m.sym.intern("other_storage_key");
    let s_provide_alias_val = m.sym.intern("my_exact_provide_alias");
    let s_other_provide_val = m.sym.intern("other_provide_alias");
    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_view_pu = m.sym.intern("ViewPU");
    let s_obs_obj_pu = m.sym.intern("ObservedPropertyObjectPU");
    let s_add_provided_var = m.sym.intern("addProvidedVar");
    let s_init_consume = m.sym.intern("initializeConsume");
    let s_prop_p = m.sym.intern("provProp");
    let s_prop_c = m.sym.intern("consProp");

    let c_exact_key = m.consts.intern(Const::String(s_exact_key_val));
    let c_other_key = m.consts.intern(Const::String(s_other_key_val));
    let c_provide_alias = m.consts.intern(Const::String(s_provide_alias_val));
    let c_other_provide = m.consts.intern(Const::String(s_other_provide_val));
    let c_prop_p = m.consts.intern(Const::String(s_prop_p));
    let c_prop_c = m.consts.intern(Const::String(s_prop_c));

    // Record 0: `Constants` <-> Record 1: `Mgr` (cyclic ESM import graph!)
    let cid_const = ClassId::new(0);
    let d0 = m
        .sym
        .intern("L@bundle:com.demo.app/entry/ets/common/Constants;");
    let n0 = m
        .sym
        .intern("@bundle:com.demo.app/entry/ets/common/Constants");
    m.classes.push(ClassData::new(d0, n0));
    set_class_es_module(
        &mut m,
        cid_const,
        EsModule {
            imports: vec![ImportDecl::Regular {
                local_name: s_mgr,
                import_name: s_mgr,
                module_request: s_req_mgr,
            }],
            exports: vec![ExportDecl::Local {
                export_name: s_constants,
                local_name: s_constants,
            }],
            module_requests: vec![ModuleRequest {
                specifier: s_req_mgr,
                lazy: false,
            }],
        },
    );

    let cid_mgr = ClassId::new(1);
    let d1 = m.sym.intern("L@bundle:com.demo.app/entry/ets/common/Mgr;");
    let n1 = m.sym.intern("@bundle:com.demo.app/entry/ets/common/Mgr");
    m.classes.push(ClassData::new(d1, n1));
    set_class_es_module(
        &mut m,
        cid_mgr,
        EsModule {
            imports: vec![ImportDecl::Regular {
                local_name: s_constants,
                import_name: s_constants,
                module_request: s_req_constants,
            }],
            exports: vec![ExportDecl::Local {
                export_name: s_mgr,
                local_name: s_mgr,
            }],
            module_requests: vec![ModuleRequest {
                specifier: s_req_constants,
                lazy: false,
            }],
        },
    );

    // Record 0: `class Constants` + `#static_initializer` attached via `DefineMethod("")`
    let (const_ctor, b_cc, _) =
        add_cls_fn(&mut m, cid_const, "Constants", FunctionKind::Constructor, 0);
    emit_void(&mut m, b_cc, Op::Return { value: None });

    let (static_init_fn, b_si, si_params) = add_cls_fn(
        &mut m,
        cid_const,
        "#static_initializer",
        FunctionKind::Function,
        0,
    );
    let si_this = si_params[2];
    // Call `Mgr.getInstance()` BEFORE storing static string constants onto `this`!
    let imp_mgr = emit(
        &mut m,
        b_si,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
    );
    let get_inst_m = emit(
        &mut m,
        b_si,
        Op::LoadProp {
            object: imp_mgr,
            name: s_get_instance,
        },
    );
    let mgr_inst = emit(
        &mut m,
        b_si,
        Op::Call {
            callee: get_inst_m,
            this: Some(imp_mgr),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        b_si,
        Op::StoreOwnPropName {
            object: si_this,
            name: s_mgr_field,
            value: mgr_inst,
            kind: erek_ir::op::OwnStoreKind::OwnProp,
        },
    );
    let v_exact_key = emit(&mut m, b_si, Op::LoadConst(c_exact_key));
    emit_void(
        &mut m,
        b_si,
        Op::StoreOwnPropName {
            object: si_this,
            name: s_storage_key_field,
            value: v_exact_key,
            kind: erek_ir::op::OwnStoreKind::OwnProp,
        },
    );
    let v_provide_alias = emit(&mut m, b_si, Op::LoadConst(c_provide_alias));
    emit_void(
        &mut m,
        b_si,
        Op::StoreOwnPropName {
            object: si_this,
            name: s_provide_key_field,
            value: v_provide_alias,
            kind: erek_ir::op::OwnStoreKind::OwnProp,
        },
    );
    emit_void(&mut m, b_si, Op::Return { value: None });

    let (_, b_m0, _) = add_cls_fn(&mut m, cid_const, "func_main_0", FunctionKind::Function, 0);
    let r_cls = emit(
        &mut m,
        b_m0,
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
        b_m0,
        Op::DefineFunc {
            env: erek_ir::EnvBase::Current,
            body: static_init_fn,
            captures: Vec::new(),
            length: 0,
        },
    );
    let r_clos = emit(&mut m, b_m0, Op::AllocClosure { func: r_fn });
    let r_meth = emit(
        &mut m,
        b_m0,
        Op::DefineMethod {
            object: r_cls,
            name: s_empty_name,
            func: r_clos,
            length: 0,
        },
    );
    let _ = emit(
        &mut m,
        b_m0,
        Op::Call {
            callee: r_meth,
            this: Some(r_cls),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(
        &mut m,
        b_m0,
        Op::StoreModuleVar {
            index: 0,
            value: r_cls,
        },
    );
    emit_void(&mut m, b_m0, Op::Return { value: None });

    // Record 1: `class Mgr { static getInstance() { return {}; } }` + `MyPage extends ViewPU`
    let (mgr_ctor, b_mc, _) = add_cls_fn(&mut m, cid_mgr, "Mgr", FunctionKind::Constructor, 0);
    emit_void(&mut m, b_mc, Op::Return { value: None });
    let (mgr_gi_fn, b_mgi, _) =
        add_cls_fn(&mut m, cid_mgr, "getInstance", FunctionKind::Function, 0);
    let gi_obj = emit(&mut m, b_mgi, Op::AllocObject { shape: c_empty });
    emit_void(
        &mut m,
        b_mgi,
        Op::Return {
            value: Some(gi_obj),
        },
    );

    let (page_ctor, b_pc, pc_params) =
        add_cls_fn(&mut m, cid_mgr, "MyPage", FunctionKind::Constructor, 0);
    let pc_this = pc_params[2];
    let pc_undef = emit(&mut m, b_pc, Op::LoadConst(c_undef));
    let obs_ctor = emit(
        &mut m,
        b_pc,
        Op::TryGetGlobal {
            name: s_obs_obj_pu,
            default: Some(pc_undef),
        },
    );
    let provided_obj_iid = InstId::new(m.insts.len() as u32);
    let provided_obj = emit(&mut m, b_pc, Op::AllocObject { shape: c_empty });
    let prop_p_v = emit(&mut m, b_pc, Op::LoadConst(c_prop_p));
    let prov_wrap = emit(
        &mut m,
        b_pc,
        Op::Call {
            callee: obs_ctor,
            this: None,
            args: vec![provided_obj, pc_this, prop_p_v],
            kind: CallKind::New,
        },
    );
    let imp_const_pc = emit(
        &mut m,
        b_pc,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
    );
    let prov_key_pc = emit(
        &mut m,
        b_pc,
        Op::LoadProp {
            object: imp_const_pc,
            name: s_provide_key_field,
        },
    );
    let add_prov_m = emit(
        &mut m,
        b_pc,
        Op::LoadProp {
            object: pc_this,
            name: s_add_provided_var,
        },
    );
    let _ = emit(
        &mut m,
        b_pc,
        Op::Call {
            callee: add_prov_m,
            this: Some(pc_this),
            args: vec![prov_key_pc, prov_wrap],
            kind: CallKind::Dynamic,
        },
    );
    let init_cons_m = emit(
        &mut m,
        b_pc,
        Op::LoadProp {
            object: pc_this,
            name: s_init_consume,
        },
    );
    let prop_c_v = emit(&mut m, b_pc, Op::LoadConst(c_prop_c));
    let cons_wrap = emit(
        &mut m,
        b_pc,
        Op::Call {
            callee: init_cons_m,
            this: Some(pc_this),
            args: vec![prov_key_pc, prop_c_v],
            kind: CallKind::Dynamic,
        },
    );
    let cons_get_m = emit(
        &mut m,
        b_pc,
        Op::LoadProp {
            object: cons_wrap,
            name: s_get,
        },
    );
    let cons_val_iid = InstId::new(m.insts.len() as u32);
    let cons_val = emit(
        &mut m,
        b_pc,
        Op::Call {
            callee: cons_get_m,
            this: Some(cons_wrap),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    let other_prov_v = emit(&mut m, b_pc, Op::LoadConst(c_other_provide));
    let unrel_wrap = emit(
        &mut m,
        b_pc,
        Op::Call {
            callee: init_cons_m,
            this: Some(pc_this),
            args: vec![other_prov_v, prop_c_v],
            kind: CallKind::Dynamic,
        },
    );
    let unrel_get_m = emit(
        &mut m,
        b_pc,
        Op::LoadProp {
            object: unrel_wrap,
            name: s_get,
        },
    );
    let unrel_val_iid = InstId::new(m.insts.len() as u32);
    let unrel_val = emit(
        &mut m,
        b_pc,
        Op::Call {
            callee: unrel_get_m,
            this: Some(unrel_wrap),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, b_pc, Op::Return { value: None });

    let (_, b_m1, _) = add_cls_fn(&mut m, cid_mgr, "func_main_0", FunctionKind::Function, 0);
    let c_s_gi = m.consts.intern(Const::String(s_get_instance));
    let c_m_gi = m.consts.intern(Const::method_ref(mgr_gi_fn));
    let mgr_members = m.consts.intern(Const::ArrayLiteral(vec![c_s_gi, c_m_gi]));
    let mgr_cls = emit(
        &mut m,
        b_m1,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: mgr_ctor,
            heritage: None,
            members: mgr_members,
            member_attrs: vec![MemberAttrs {
                is_static: true,
                kind: FunctionKind::Function,
            }],
            count: 0,
        })),
    );
    emit_void(
        &mut m,
        b_m1,
        Op::StoreModuleVar {
            index: 0,
            value: mgr_cls,
        },
    );

    let m1_undef = emit(&mut m, b_m1, Op::LoadConst(c_undef));
    let vpu_base = emit(
        &mut m,
        b_m1,
        Op::TryGetGlobal {
            name: s_view_pu,
            default: Some(m1_undef),
        },
    );
    let page_cls = emit(
        &mut m,
        b_m1,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: page_ctor,
            heritage: Some(vpu_base),
            members: c_empty_arr,
            member_attrs: Vec::new(),
            count: 0,
        })),
    );
    let _ = emit(
        &mut m,
        b_m1,
        Op::Call {
            callee: page_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );

    let imp_const_m1 = emit(
        &mut m,
        b_m1,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
    );
    let storage_k = emit(
        &mut m,
        b_m1,
        Op::LoadProp {
            object: imp_const_m1,
            name: s_storage_key_field,
        },
    );
    let exact_obj_iid = InstId::new(m.insts.len() as u32);
    let exact_obj = emit(&mut m, b_m1, Op::AllocObject { shape: c_empty });
    let app_st = emit(
        &mut m,
        b_m1,
        Op::TryGetGlobal {
            name: s_app_storage,
            default: Some(m1_undef),
        },
    );
    let set_m = emit(
        &mut m,
        b_m1,
        Op::LoadProp {
            object: app_st,
            name: s_set_or_create,
        },
    );
    let _ = emit(
        &mut m,
        b_m1,
        Op::Call {
            callee: set_m,
            this: Some(app_st),
            args: vec![storage_k, exact_obj],
            kind: CallKind::Dynamic,
        },
    );
    let get_m = emit(
        &mut m,
        b_m1,
        Op::LoadProp {
            object: app_st,
            name: s_get,
        },
    );
    let read_exact_iid = InstId::new(m.insts.len() as u32);
    let read_exact = emit(
        &mut m,
        b_m1,
        Op::Call {
            callee: get_m,
            this: Some(app_st),
            args: vec![storage_k],
            kind: CallKind::Dynamic,
        },
    );
    let other_k = emit(&mut m, b_m1, Op::LoadConst(c_other_key));
    let read_other_iid = InstId::new(m.insts.len() as u32);
    let read_other = emit(
        &mut m,
        b_m1,
        Op::Call {
            callee: get_m,
            this: Some(app_st),
            args: vec![other_k],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, b_m1, Op::Return { value: None });

    let links = ModuleLinkTable::build(&m);
    let arkui = ArkUiPropertyIndex::build(&m, &links);
    assert!(!arkui.has_dynamic_provide_alias());
    assert_eq!(arkui.dyn_storage_write_site_count(StorageChannel::App), 0);

    let (_, tables, stats) = run(&m).into_parts();
    let oracle = Rung2AliasOracle::new(&m, tables, stats);

    let q_exact = oracle.query(read_exact, read_exact_iid);
    assert!(!q_exact.has_unknown);
    assert_eq!(
        q_exact.sites.iter().collect::<Vec<_>>(),
        vec![exact_obj_iid]
    );

    let q_other = oracle.query(read_other, read_other_iid);
    assert!(!q_other.sites.contains(exact_obj_iid));

    let q_cons = oracle.query(cons_val, cons_val_iid);
    assert!(!q_cons.has_unknown);
    assert_eq!(
        q_cons.sites.iter().collect::<Vec<_>>(),
        vec![provided_obj_iid]
    );

    let q_unrel = oracle.query(unrel_val, unrel_val_iid);
    assert!(!q_unrel.sites.contains(provided_obj_iid));
}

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
    let links = ModuleLinkTable::build(&m);
    let arkui = ArkUiPropertyIndex::build(&m, &links);
    let base = CallGraph::build(&m);
    assert_eq!(arkui.dyn_storage_write_site_count(StorageChannel::App), 1);
    assert!(arkui.dyn_storage_write_pressure(StorageChannel::App, &base) > 8);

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

    let links = ModuleLinkTable::build(&m);
    let arkui = ArkUiPropertyIndex::build(&m, &links);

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
    let base = CallGraph::build(&m);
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
    let links = ModuleLinkTable::build(&m);
    let mut sliced_session = PtaSession::new(&m, &links, &base, &PtaConfig::default());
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
