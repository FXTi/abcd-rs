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
use erek_analysis::callgraph::ClosedDispatchOracle;
use erek_analysis::callgraph::reactive::ReactiveModelIndex;
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::DefineClassData;
use erek_ir::function::{Block, FunctionData, Value};
use erek_ir::module::{ClassData, EsModule, FunctionKind};
use erek_ir::ty::Ty;
use erek_ir::{ConstId, Sym};

pub(crate) fn make_single_esm_module() -> (Module, ClassId) {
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

pub(crate) fn add_cls_fn(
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

pub(crate) struct MegaStorageFixture {
    pub(crate) c_undef: ConstId,
    pub(crate) s_app_storage: Sym,
    pub(crate) s_get: Sym,
    pub(crate) s_dyn_key: Sym,
    pub(crate) s_ext_sink: Sym,
    pub(crate) s_title: Sym,
    pub(crate) s_inner: Sym,
    pub(crate) s_mutated: Sym,
    k7_str_cid: ConstId,
    pub(crate) obj_iids: Vec<InstId>,
    pub(crate) child_iid: InstId,
}

/// Populate `mb` with `70` `AppStorage.setOrCreate("k_i", obj_i)` writes (`> 64`),
/// giving every `obj_i` a primitive `.title` and giving `obj_7` a nested `obj_7.inner = childObj`.
pub(crate) fn build_70_app_storage_writes(m: &mut Module, mb: BlockId) -> MegaStorageFixture {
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
    let links = ohos_links(&m);
    let arkui = build_ohos_reactive_index(&m, &links);
    assert!(!arkui.has_any_dyn_channel_read(ChannelDomain::DOMAIN_1));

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
