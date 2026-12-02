//! Wave 2.3a (`#97`, `#98`, `#99`, `#100`) regression & evolution suite:
//! - `#97`: ArkUI `ViewPU` reactive property bridges (`ObservedPropertyObjectPU` +
//!   `DefineGetterSetterByValue` `moreAlbums <-> __moreAlbums`, `ObservedPropertySimplePU`
//!   scalar `@State`, and `@Provide` / `@Consume` cross-component taint) + upstream
//!   `ClosedDispatchIndex` / `StaticLexEnvIndex` / `CoroutineIndex` integration.
//! - `#98`: Whole-module adaptive PTA (`pta_root_sliced == false`).
//! - `#99`: Sink-corridor (`S_corridor_safe`) + Root-SCC `Zero` seeding pruning of
//!   sink-free sibling pages, continuation-observer (`retain_returned_fact`) soundness
//!   and dead-heap pruning, and `ifds_step_budget` telemetry & determinism.

use erek_ir::consts::Const;
use erek_ir::module::{ClassData, EsModule, ImportDecl, Modifiers, ModuleRequest};
use erek_ir::{
    BlockId, CallKind, ClassId, DefineClassData, FuncId, FunctionKind, LitMethodKind, MemberAttrs,
    Module, ModuleVarKind, Op, ValueId,
};
use erek_taint::{
    Fact, PreparedModule, SinkSpec, SourceSpec, TaintBase, TaintConfig, ohos_preset, run_taint,
    run_taint_full, run_taint_prepared_full,
};

use crate::common::{
    add_func_named, add_param, alloc_array, alloc_object, emit, emit_void, entry_of, intern,
    load_method_ref, load_number, load_string, mk_module, push_const, push_inst, try_get_global,
};

fn add_static_method(
    m: &mut Module,
    cid: ClassId,
    name: &str,
    kind: FunctionKind,
    formals: usize,
) -> (FuncId, BlockId, ValueId, Vec<ValueId>) {
    let sym = m.sym.intern(name);
    let fid = FuncId::new(m.functions.len() as u32);
    let mut fd = erek_ir::function::FunctionData::new(cid, sym, kind);
    fd.modifiers = Modifiers::STATIC;
    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);
    let b = crate::common::add_block(m, fid);
    let _func_slot = add_param(m, fid, 0);
    let _new_target = add_param(m, fid, 1);
    let this_v = add_param(m, fid, 2);
    let mut args = Vec::with_capacity(formals);
    for i in 0..formals {
        args.push(add_param(m, fid, (3 + i) as u16));
    }
    (fid, b, this_v, args)
}

fn attach_reactive_bridge(
    m: &mut Module,
    cid: ClassId,
    b_main: BlockId,
    cls_val: ValueId,
    prop_name: &str,
    backing_name: &str,
    unwraps_observed: bool,
) {
    let prop_sym = intern(m, prop_name);
    let backing_sym = intern(m, backing_name);
    let proto_sym = intern(m, "prototype");
    let get_sym = intern(m, "get");
    let set_sym = intern(m, "set");
    let raw_sym = intern(m, "GetRawObject");

    let (getter_fid, bg, g_this, _) =
        add_static_method(m, cid, &format!("get_{prop_name}"), FunctionKind::Getter, 0);
    {
        let w = emit(
            m,
            bg,
            Op::LoadProp {
                object: g_this,
                name: backing_sym,
            },
        );
        let get_fn = emit(
            m,
            bg,
            Op::LoadProp {
                object: w,
                name: get_sym,
            },
        );
        let val = emit(
            m,
            bg,
            Op::Call {
                callee: get_fn,
                this: Some(w),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
        );
        let ret_val = if unwraps_observed {
            let obs = try_get_global(m, bg, "ObservedObject");
            let gro = emit(
                m,
                bg,
                Op::LoadProp {
                    object: obs,
                    name: raw_sym,
                },
            );
            emit(
                m,
                bg,
                Op::Call {
                    callee: gro,
                    this: Some(obs),
                    args: vec![val],
                    kind: CallKind::Dynamic,
                },
            )
        } else {
            val
        };
        emit_void(
            m,
            bg,
            Op::Return {
                value: Some(ret_val),
            },
        );
    }

    let (setter_fid, bs, s_this, s_args) =
        add_static_method(m, cid, &format!("set_{prop_name}"), FunctionKind::Setter, 1);
    {
        let w = emit(
            m,
            bs,
            Op::LoadProp {
                object: s_this,
                name: backing_sym,
            },
        );
        let set_fn = emit(
            m,
            bs,
            Op::LoadProp {
                object: w,
                name: set_sym,
            },
        );
        push_inst(
            m,
            bs,
            Op::Call {
                callee: set_fn,
                this: Some(w),
                args: vec![s_args[0]],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(m, bs, Op::Return { value: None });
    }

    let proto = emit(
        m,
        b_main,
        Op::LoadProp {
            object: cls_val,
            name: proto_sym,
        },
    );
    let key_v = push_const(m, Const::String(prop_sym));
    let key_inst = emit(m, b_main, Op::LoadConst(key_v));
    let g_ref = load_method_ref(m, b_main, getter_fid);
    let s_ref = load_method_ref(m, b_main, setter_fid);
    let false_cid = push_const(m, Const::Bool(false));
    let set_name_val = emit(m, b_main, Op::LoadConst(false_cid));
    let _ = emit(
        m,
        b_main,
        Op::DefineGetterSetterByValue {
            obj: proto,
            key: key_inst,
            getter: g_ref,
            setter: s_ref,
            set_name: set_name_val,
        },
    );
}

fn define_class_in(
    m: &mut Module,
    b_main: BlockId,
    ctor: FuncId,
    heritage: Option<ValueId>,
    methods: &[(&str, FuncId)],
) -> ValueId {
    let mut items = Vec::with_capacity(methods.len() * 2 + 1);
    let mut attrs = Vec::with_capacity(methods.len());
    for &(mname, mfid) in methods {
        let s = intern(m, mname);
        items.push(push_const(m, Const::String(s)));
        items.push(push_const(
            m,
            Const::MethodRef {
                func: mfid,
                kind: LitMethodKind::Method,
            },
        ));
        attrs.push(MemberAttrs {
            is_static: false,
            kind: FunctionKind::Function,
        });
    }
    items.push(push_const(m, Const::Int32(methods.len() as u32)));
    let members = push_const(m, Const::ArrayLiteral(items));
    emit(
        m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor,
            heritage,
            members,
            member_attrs: attrs,
            count: 0,
        })),
    )
}

/// `#97`: End-to-end ArkUI `@State` `ObservedPropertyObjectPU` (`AlbumSetPage` ->
/// `this.moreAlbums.loadData()` -> `this.moreAlbums.items` -> `@ohos.hilog.info`),
/// direct scalar `ObservedPropertySimplePU`, and `@Provide` / `@Consume` propagation.
#[test]
fn arkui_viewpu_state_object_bridge_scalar_and_provide_consume_end_to_end() {
    let mut m = Module::new();
    let cls_sym = m.sym.intern("LAlbumSetPage;");
    let mut cls_data = ClassData::new(cls_sym, cls_sym);
    let req_pb = m.sym.intern("@ohos.pasteboard");
    let req_hilog = m.sym.intern("@ohos.hilog");
    let def_sym = m.sym.intern("default");
    let pb_local = m.sym.intern("pasteboard");
    let hilog_local = m.sym.intern("hilog");
    cls_data.role = erek_ir::ClassRole::ModuleRecord;
    m.classes.push(cls_data);
    let cid = ClassId::new(0);
    m.add_module_record(erek_ir::ModuleRecord {
        name: cls_sym,
        owner_class: Some(cid),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            module_requests: vec![
                ModuleRequest {
                    specifier: req_pb,
                    lazy: false,
                },
                ModuleRequest {
                    specifier: req_hilog,
                    lazy: false,
                },
            ],
            imports: vec![
                ImportDecl::Regular {
                    module_request: req_pb,
                    import_name: def_sym,
                    local_name: pb_local,
                },
                ImportDecl::Regular {
                    module_request: req_hilog,
                    import_name: def_sym,
                    local_name: hilog_local,
                },
            ],
            exports: Vec::new(),
        }),
    });

    let items_sym = intern(&mut m, "items");
    let more_sym = intern(&mut m, "moreAlbums");
    let back_more_sym = intern(&mut m, "__moreAlbums");
    let secret_sym = intern(&mut m, "secret");
    let back_secret_sym = intern(&mut m, "__secret");
    let token_sym = intern(&mut m, "token");
    let back_token_sym = intern(&mut m, "__token");
    let load_data_sym = intern(&mut m, "loadData");
    let get_sys_pb_sym = intern(&mut m, "getSystemPasteboard");
    let get_data_sync_sym = intern(&mut m, "getDataSync");
    let info_sym = intern(&mut m, "info");
    let add_prov_sym = intern(&mut m, "addProvidedVar");
    let init_cons_sym = intern(&mut m, "initializeConsume");

    // 1. `MoreAlbumsDataSource`: `loadData()` reads `@ohos.pasteboard.SystemPasteboard.getDataSync`
    //    and writes `this.items = data`.
    let (ds_ctor, b_ds_ctor, ds_ctor_this, _) = add_static_method(
        &mut m,
        cid,
        "MoreAlbumsDataSource",
        FunctionKind::Constructor,
        0,
    );
    emit_void(
        &mut m,
        b_ds_ctor,
        Op::Return {
            value: Some(ds_ctor_this),
        },
    );

    let (ds_load, b_ds_load, ds_this, _) =
        add_static_method(&mut m, cid, "loadData", FunctionKind::Function, 0);
    {
        let pb_mod = emit(
            &mut m,
            b_ds_load,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let get_sys_fn = emit(
            &mut m,
            b_ds_load,
            Op::LoadProp {
                object: pb_mod,
                name: get_sys_pb_sym,
            },
        );
        let sys_pb = emit(
            &mut m,
            b_ds_load,
            Op::Call {
                callee: get_sys_fn,
                this: Some(pb_mod),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
        );
        let gds_fn = emit(
            &mut m,
            b_ds_load,
            Op::LoadProp {
                object: sys_pb,
                name: get_data_sync_sym,
            },
        );
        let tainted_data = emit(
            &mut m,
            b_ds_load,
            Op::Call {
                callee: gds_fn,
                this: Some(sys_pb),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
        );
        emit_void(
            &mut m,
            b_ds_load,
            Op::StoreProp {
                object: ds_this,
                name: items_sym,
                value: tainted_data,
            },
        );
        emit_void(&mut m, b_ds_load, Op::Return { value: None });
    }

    // 2. `AlbumSetPage extends ViewPU`:
    //    - ctor initializes `this.__moreAlbums = new ObservedPropertyObjectPU(new MoreAlbumsDataSource(), this, "moreAlbums")`,
    //      `this.__secret = new ObservedPropertySimplePU(pasteboardData, this, "secret")`,
    //      and `this.addProvidedVar("sharedToken", pasteboardData)`.
    //    - `onPageShow()` calls `this.moreAlbums.loadData()` (resolved via ClosedDispatch + ArkUiPropertyIndex!).
    //    - `initialRender()` reads `this.moreAlbums.items` and `this.secret` into `hilog.info`.
    let ds_cls_slot = 0u32;
    let (page_ctor, b_pctor, p_this, _) =
        add_static_method(&mut m, cid, "AlbumSetPage", FunctionKind::Constructor, 0);
    {
        let ds_cls = emit(
            &mut m,
            b_pctor,
            Op::LoadModuleVar {
                index: ds_cls_slot,
                kind: ModuleVarKind::Local,
            },
        );
        let ds_inst = emit(
            &mut m,
            b_pctor,
            Op::Call {
                callee: ds_cls,
                this: None,
                args: Vec::new(),
                kind: CallKind::New,
            },
        );
        let obs_obj_pu = try_get_global(&mut m, b_pctor, "ObservedPropertyObjectPU");
        let more_name_v = load_string(&mut m, b_pctor, "moreAlbums");
        let w_more = emit(
            &mut m,
            b_pctor,
            Op::Call {
                callee: obs_obj_pu,
                this: None,
                args: vec![ds_inst, p_this, more_name_v],
                kind: CallKind::New,
            },
        );
        emit_void(
            &mut m,
            b_pctor,
            Op::StoreProp {
                object: p_this,
                name: back_more_sym,
                value: w_more,
            },
        );

        let want_taint = try_get_global(&mut m, b_pctor, "__ohos_want__");
        let obs_sim_pu = try_get_global(&mut m, b_pctor, "ObservedPropertySimplePU");
        let sec_name_v = load_string(&mut m, b_pctor, "secret");
        let w_sec = emit(
            &mut m,
            b_pctor,
            Op::Call {
                callee: obs_sim_pu,
                this: None,
                args: vec![want_taint, p_this, sec_name_v],
                kind: CallKind::New,
            },
        );
        emit_void(
            &mut m,
            b_pctor,
            Op::StoreProp {
                object: p_this,
                name: back_secret_sym,
                value: w_sec,
            },
        );

        let add_prov_fn = emit(
            &mut m,
            b_pctor,
            Op::LoadProp {
                object: p_this,
                name: add_prov_sym,
            },
        );
        let alias_str = load_string(&mut m, b_pctor, "sharedToken");
        push_inst(
            &mut m,
            b_pctor,
            Op::Call {
                callee: add_prov_fn,
                this: Some(p_this),
                args: vec![alias_str, want_taint],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(
            &mut m,
            b_pctor,
            Op::Return {
                value: Some(p_this),
            },
        );
    }

    let (page_show, b_pshow, ps_this, _) =
        add_static_method(&mut m, cid, "onPageShow", FunctionKind::Function, 0);
    {
        let ma = emit(
            &mut m,
            b_pshow,
            Op::LoadProp {
                object: ps_this,
                name: more_sym,
            },
        );
        let ld_fn = emit(
            &mut m,
            b_pshow,
            Op::LoadProp {
                object: ma,
                name: load_data_sym,
            },
        );
        push_inst(
            &mut m,
            b_pshow,
            Op::Call {
                callee: ld_fn,
                this: Some(ma),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, b_pshow, Op::Return { value: None });
    }

    let sink_more_items;
    let sink_scalar_secret;
    let (page_render, b_prend, pr_this, _) =
        add_static_method(&mut m, cid, "initialRender", FunctionKind::Function, 0);
    {
        let ma = emit(
            &mut m,
            b_prend,
            Op::LoadProp {
                object: pr_this,
                name: more_sym,
            },
        );
        let items = emit(
            &mut m,
            b_prend,
            Op::LoadProp {
                object: ma,
                name: items_sym,
            },
        );
        let hilog_mod = emit(
            &mut m,
            b_prend,
            Op::LoadModuleVar {
                index: 1,
                kind: ModuleVarKind::External,
            },
        );
        let info_fn = emit(
            &mut m,
            b_prend,
            Op::LoadProp {
                object: hilog_mod,
                name: info_sym,
            },
        );
        let dom = load_number(&mut m, b_prend, 0.0);
        let tag = load_string(&mut m, b_prend, "AlbumSet");
        sink_more_items = push_inst(
            &mut m,
            b_prend,
            Op::Call {
                callee: info_fn,
                this: Some(hilog_mod),
                args: vec![dom, tag, items],
                kind: CallKind::Dynamic,
            },
        );

        let sec_val = emit(
            &mut m,
            b_prend,
            Op::LoadProp {
                object: pr_this,
                name: secret_sym,
            },
        );
        sink_scalar_secret = push_inst(
            &mut m,
            b_prend,
            Op::Call {
                callee: info_fn,
                this: Some(hilog_mod),
                args: vec![dom, tag, sec_val],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, b_prend, Op::Return { value: None });
    }

    // 3. `ChildBadgeView extends ViewPU`: `@Consume("sharedToken") token` -> `hilog.info`.
    let (child_ctor, b_cctor, c_this, _) =
        add_static_method(&mut m, cid, "ChildBadgeView", FunctionKind::Constructor, 0);
    {
        let init_fn = emit(
            &mut m,
            b_cctor,
            Op::LoadProp {
                object: c_this,
                name: init_cons_sym,
            },
        );
        let alias_str = load_string(&mut m, b_cctor, "sharedToken");
        let prop_str = load_string(&mut m, b_cctor, "token");
        let w_tok = emit(
            &mut m,
            b_cctor,
            Op::Call {
                callee: init_fn,
                this: Some(c_this),
                args: vec![alias_str, prop_str],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(
            &mut m,
            b_cctor,
            Op::StoreProp {
                object: c_this,
                name: back_token_sym,
                value: w_tok,
            },
        );
        emit_void(
            &mut m,
            b_cctor,
            Op::Return {
                value: Some(c_this),
            },
        );
    }

    let sink_consume_token;
    let (child_render, b_crend, cr_this, _) =
        add_static_method(&mut m, cid, "initialRender", FunctionKind::Function, 0);
    {
        let tok_val = emit(
            &mut m,
            b_crend,
            Op::LoadProp {
                object: cr_this,
                name: token_sym,
            },
        );
        let hilog_mod = emit(
            &mut m,
            b_crend,
            Op::LoadModuleVar {
                index: 1,
                kind: ModuleVarKind::External,
            },
        );
        let info_fn = emit(
            &mut m,
            b_crend,
            Op::LoadProp {
                object: hilog_mod,
                name: info_sym,
            },
        );
        let dom = load_number(&mut m, b_crend, 0.0);
        let tag = load_string(&mut m, b_crend, "ChildBadge");
        sink_consume_token = push_inst(
            &mut m,
            b_crend,
            Op::Call {
                callee: info_fn,
                this: Some(hilog_mod),
                args: vec![dom, tag, tok_val],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, b_crend, Op::Return { value: None });
    }

    let (_, b_main, _, _) =
        add_static_method(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    {
        let ds_cls = define_class_in(&mut m, b_main, ds_ctor, None, &[("loadData", ds_load)]);
        emit_void(
            &mut m,
            b_main,
            Op::StoreModuleVar {
                index: ds_cls_slot,
                value: ds_cls,
            },
        );

        let view_pu = try_get_global(&mut m, b_main, "ViewPU");
        let page_cls = define_class_in(
            &mut m,
            b_main,
            page_ctor,
            Some(view_pu),
            &[("onPageShow", page_show), ("initialRender", page_render)],
        );
        attach_reactive_bridge(
            &mut m,
            cid,
            b_main,
            page_cls,
            "moreAlbums",
            "__moreAlbums",
            true,
        );
        attach_reactive_bridge(&mut m, cid, b_main, page_cls, "secret", "__secret", false);

        let child_cls = define_class_in(
            &mut m,
            b_main,
            child_ctor,
            Some(view_pu),
            &[("initialRender", child_render)],
        );
        attach_reactive_bridge(&mut m, cid, b_main, child_cls, "token", "__token", false);
        emit_void(&mut m, b_main, Op::Return { value: None });
    }

    let cfg = ohos_preset();
    let report = run_taint(&m, &cfg);
    assert_eq!(report.alias_rung_used, 2);
    assert!(!report.pta_root_sliced);
    assert!(!report.ifds_capped);
    assert!(report.ifds_steps > 0);
    assert!(
        report.hits.iter().any(|h| h.call == sink_more_items),
        "expected ObservedPropertyObjectPU + ReactiveAccessorBridge flow `this.moreAlbums.loadData()` -> `this.moreAlbums.items` -> hilog.info: {:?}",
        report.hits
    );
    assert!(
        report.hits.iter().any(|h| h.call == sink_scalar_secret),
        "expected ObservedPropertySimplePU scalar `@State secret` -> hilog.info: {:?}",
        report.hits
    );
    assert!(
        report.hits.iter().any(|h| h.call == sink_consume_token),
        "expected `@Provide` -> `@Consume` flow across ViewPU components -> hilog.info: {:?}",
        report.hits
    );
}

/// `#99`: Source-cone unbalanced return + balanced downstream helper + sink-free
/// sibling UI page pruning (`S_corridor_safe` + iterative Tarjan Root-SCC `Zero` seeding).
#[test]
fn corridor_unbalanced_return_balanced_helper_and_sink_free_sibling_page_pruning() {
    let mut m = mk_module();
    let cid = ClassId::new(0);

    // Shared `0 -> d` source utility `getSecret()`.
    let (get_secret, b_gs, _, _) =
        add_static_method(&mut m, cid, "getSecret", FunctionKind::Function, 0);
    {
        let t = try_get_global(&mut m, b_gs, "TAINT");
        emit_void(&mut m, b_gs, Op::Return { value: Some(t) });
    }

    // Balanced downstream helper `formatPayload(x) -> x + "_fmt"`.
    let (fmt_payload, b_fp, _, fp_args) =
        add_static_method(&mut m, cid, "formatPayload", FunctionKind::Function, 1);
    {
        let suffix = load_string(&mut m, b_fp, "_fmt");
        let combined = crate::common::add(&mut m, b_fp, fp_args[0], suffix);
        emit_void(
            &mut m,
            b_fp,
            Op::Return {
                value: Some(combined),
            },
        );
    }

    // Sub-helper called only by `PageClean` (no sinks anywhere in `PageClean` subtree).
    let clean_sub_probe;
    let (clean_sub, b_cs, _, cs_args) =
        add_static_method(&mut m, cid, "cleanSubHelper", FunctionKind::Function, 1);
    {
        let obj = alloc_object(&mut m, b_cs);
        let val_sym = intern(&mut m, "v");
        clean_sub_probe = emit_void(
            &mut m,
            b_cs,
            Op::StoreProp {
                object: obj,
                name: val_sym,
                value: cs_args[0],
            },
        );
        emit_void(&mut m, b_cs, Op::Return { value: Some(obj) });
    }

    // `PageSink extends ViewPU`: calls `getSecret()` -> `formatPayload(s)` -> `print(out)`.
    let (ps_ctor, b_ps_ctor, ps_c_this, _) =
        add_static_method(&mut m, cid, "PageSink", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        b_ps_ctor,
        Op::Return {
            value: Some(ps_c_this),
        },
    );

    let sink_call_iid;
    let (ps_show, b_ps_show, _, _) =
        add_static_method(&mut m, cid, "onPageShow", FunctionKind::Function, 0);
    {
        let gs_fn = load_method_ref(&mut m, b_ps_show, get_secret);
        let raw_s = emit(
            &mut m,
            b_ps_show,
            Op::Call {
                callee: gs_fn,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let fp_fn = load_method_ref(&mut m, b_ps_show, fmt_payload);
        let formatted = emit(
            &mut m,
            b_ps_show,
            Op::Call {
                callee: fp_fn,
                this: None,
                args: vec![raw_s],
                kind: CallKind::Direct,
            },
        );
        let print_fn = try_get_global(&mut m, b_ps_show, "print");
        sink_call_iid = push_inst(
            &mut m,
            b_ps_show,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![formatted],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_ps_show, Op::Return { value: None });
    }

    // `PageClean extends ViewPU`: ALSO calls `getSecret()` -> `cleanSubHelper(s)`, zero sinks!
    let (pc_ctor, b_pc_ctor, pc_c_this, _) =
        add_static_method(&mut m, cid, "PageClean", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        b_pc_ctor,
        Op::Return {
            value: Some(pc_c_this),
        },
    );

    let clean_page_ret_iid;
    let (pc_show, b_pc_show, _, _) =
        add_static_method(&mut m, cid, "onPageShow_clean", FunctionKind::Function, 0);
    // Rename `pc_show`'s symbol to `"onPageShow"` so `OhosHarness` invokes both pages!
    let on_page_show_sym = intern(&mut m, "onPageShow");
    m.func_mut(pc_show).unwrap().name = on_page_show_sym;
    {
        let gs_fn = load_method_ref(&mut m, b_pc_show, get_secret);
        let raw_s = emit(
            &mut m,
            b_pc_show,
            Op::Call {
                callee: gs_fn,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let cs_fn = load_method_ref(&mut m, b_pc_show, clean_sub);
        let _ = emit(
            &mut m,
            b_pc_show,
            Op::Call {
                callee: cs_fn,
                this: None,
                args: vec![raw_s],
                kind: CallKind::Direct,
            },
        );
        clean_page_ret_iid = emit_void(&mut m, b_pc_show, Op::Return { value: None });
    }

    let (_, b_main, _, _) =
        add_static_method(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    {
        let view_pu = try_get_global(&mut m, b_main, "ViewPU");
        let _ = define_class_in(
            &mut m,
            b_main,
            ps_ctor,
            Some(view_pu),
            &[("onPageShow", ps_show)],
        );
        let _ = define_class_in(
            &mut m,
            b_main,
            pc_ctor,
            Some(view_pu),
            &[("onPageShow", pc_show)],
        );
        emit_void(&mut m, b_main, Op::Return { value: None });
    }

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "print".to_owned(),
        }],
        ohos_lifecycle: true,
        ..TaintConfig::default()
    };

    let (report, result) = run_taint_full(&m, &cfg);
    assert!(
        report.hits.iter().any(|h| h.call == sink_call_iid),
        "PageSink flow must reach print via balanced formatPayload: {:?}",
        report.hits
    );
    assert!(
        result.edge_indices_at(clean_page_ret_iid).is_empty(),
        "PageClean::onPageShow must have zero propagated path edges under S_corridor_safe + Root-SCC seeding"
    );
    assert!(
        result.edge_indices_at(clean_sub_probe).is_empty(),
        "PageClean's sub-helper must have zero propagated path edges"
    );
}

/// `#99`: Continuation-observer (`retain_returned_fact`) soundness (`parent -> wrapper -> taintBox`)
/// and dead local-heap pruning (`controller -> taintBox(tmp); print("done")`).
#[test]
fn continuation_observer_retain_returned_fact_soundness_and_pruning() {
    // 1. Soundness case: `parent()` allocates `box = {}`, calls `wrapper(box)` which calls
    //    `taintBox(box)` (`box.f = TAINT`) and returns immediately without reading `box`,
    //    and `parent()` then calls `print(box.f)` -> hit MUST fire!
    {
        let mut m = mk_module();
        let cid = ClassId::new(0);
        let f_sym = intern(&mut m, "f");

        let (taint_box, b_tb, _, tb_args) =
            add_static_method(&mut m, cid, "taintBox", FunctionKind::Function, 1);
        {
            let t = try_get_global(&mut m, b_tb, "TAINT");
            emit_void(
                &mut m,
                b_tb,
                Op::StoreProp {
                    object: tb_args[0],
                    name: f_sym,
                    value: t,
                },
            );
            emit_void(&mut m, b_tb, Op::Return { value: None });
        }

        let (wrapper, b_wr, _, wr_args) =
            add_static_method(&mut m, cid, "wrapper", FunctionKind::Function, 1);
        {
            let tb_fn = load_method_ref(&mut m, b_wr, taint_box);
            push_inst(
                &mut m,
                b_wr,
                Op::Call {
                    callee: tb_fn,
                    this: None,
                    args: vec![wr_args[0]],
                    kind: CallKind::Direct,
                },
            );
            // `wrapper` never touches `wr_args[0]` after `taintBox` returns!
            emit_void(&mut m, b_wr, Op::Return { value: None });
        }

        let sink_iid;
        let (_, b_parent, _, _) =
            add_static_method(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
        {
            let bx = alloc_object(&mut m, b_parent);
            let wr_fn = load_method_ref(&mut m, b_parent, wrapper);
            push_inst(
                &mut m,
                b_parent,
                Op::Call {
                    callee: wr_fn,
                    this: None,
                    args: vec![bx],
                    kind: CallKind::Direct,
                },
            );
            let leaked = emit(
                &mut m,
                b_parent,
                Op::LoadProp {
                    object: bx,
                    name: f_sym,
                },
            );
            let print_fn = try_get_global(&mut m, b_parent, "print");
            sink_iid = push_inst(
                &mut m,
                b_parent,
                Op::Call {
                    callee: print_fn,
                    this: None,
                    args: vec![leaked],
                    kind: CallKind::Direct,
                },
            );
            emit_void(&mut m, b_parent, Op::Return { value: None });
        }

        let cfg = TaintConfig {
            sources: vec![SourceSpec::GlobalLoad {
                name: "TAINT".to_owned(),
            }],
            sinks: vec![SinkSpec::Call {
                name: "print".to_owned(),
            }],
            ohos_lifecycle: false,
            ..TaintConfig::default()
        };
        let report = run_taint(&m, &cfg);
        assert!(
            report.hits.iter().any(|h| h.call == sink_iid),
            "strict_ancestors must keep Heap({{box}}).f alive across wrapper() back to parent(): {:?}",
            report.hits
        );
    }

    // 2. Pruning case: `controller()` allocates local `tmp = {}`, calls `taintBox(tmp)`
    //    (`tmp.f = TAINT`), and after `taintBox(tmp)` returns (`return_site`), `controller()`
    //    only logs a clean constant `print("done")` without ever touching `tmp` again.
    {
        let mut m = mk_module();
        let cid = ClassId::new(0);
        let f_sym = intern(&mut m, "f");

        let (taint_box, b_tb, _, tb_args) =
            add_static_method(&mut m, cid, "taintBox", FunctionKind::Function, 1);
        {
            let t = try_get_global(&mut m, b_tb, "TAINT");
            emit_void(
                &mut m,
                b_tb,
                Op::StoreProp {
                    object: tb_args[0],
                    name: f_sym,
                    value: t,
                },
            );
            emit_void(&mut m, b_tb, Op::Return { value: None });
        }

        let tmp_alloc_iid;
        let return_site_iid;
        let (_, b_ctrl, _, _) =
            add_static_method(&mut m, cid, "controller", FunctionKind::Function, 0);
        {
            let tmp = alloc_object(&mut m, b_ctrl);
            let erek_ir::ValueDef::Inst(aiid) = m.value(tmp).unwrap().def else {
                panic!("alloc inst");
            };
            tmp_alloc_iid = aiid;
            let tb_fn = load_method_ref(&mut m, b_ctrl, taint_box);
            push_inst(
                &mut m,
                b_ctrl,
                Op::Call {
                    callee: tb_fn,
                    this: None,
                    args: vec![tmp],
                    kind: CallKind::Direct,
                },
            );
            let done_str = load_string(&mut m, b_ctrl, "done");
            let erek_ir::ValueDef::Inst(rsiid) = m.value(done_str).unwrap().def else {
                panic!("load_string inst");
            };
            return_site_iid = rsiid;
            let print_fn = try_get_global(&mut m, b_ctrl, "print");
            push_inst(
                &mut m,
                b_ctrl,
                Op::Call {
                    callee: print_fn,
                    this: None,
                    args: vec![done_str],
                    kind: CallKind::Direct,
                },
            );
            emit_void(&mut m, b_ctrl, Op::Return { value: None });
        }

        let cfg = TaintConfig {
            sources: vec![SourceSpec::GlobalLoad {
                name: "TAINT".to_owned(),
            }],
            sinks: vec![SinkSpec::Call {
                name: "print".to_owned(),
            }],
            ohos_lifecycle: false,
            ..TaintConfig::default()
        };
        let (report, result) = run_taint_full(&m, &cfg);
        assert!(report.hits.is_empty());
        let facts_after_call = result.facts_at(return_site_iid, &Fact::Zero);
        let has_tmp_heap_fact = facts_after_call.iter().any(|f| {
            matches!(
                f,
                Fact::Taint(tf)
                    if matches!(&tf.base, TaintBase::Heap(sites) if sites.contains(tmp_alloc_iid))
            )
        });
        assert!(
            !has_tmp_heap_fact,
            "retain_returned_fact must drop dead Heap({{tmp}}).f at taintBox return_site, got {facts_after_call:?}"
        );
    }
}

/// `#99`: `ifds_step_budget` telemetry (`ifds_steps`, `ifds_capped`) and determinism (`N20`).
#[test]
fn ifds_step_budget_telemetry_cap_and_determinism() {
    let mut m = mk_module();
    let f = add_func_named(&mut m, "func_main_0");
    let b = entry_of(&m, f);
    let t = try_get_global(&mut m, b, "TAINT");
    let one = load_number(&mut m, b, 1.0);
    let sum = crate::common::add(&mut m, b, t, one);
    let print_fn = try_get_global(&mut m, b, "print");
    let sink_iid = push_inst(
        &mut m,
        b,
        Op::Call {
            callee: print_fn,
            this: None,
            args: vec![sum],
            kind: CallKind::Direct,
        },
    );
    emit_void(&mut m, b, Op::Return { value: None });

    let base_cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "print".to_owned(),
        }],
        ohos_lifecycle: false,
        ..TaintConfig::default()
    };

    for budget in [0usize, 1usize] {
        let mut capped_cfg = base_cfg.clone();
        capped_cfg.ifds_step_budget = Some(budget);
        let r1 = run_taint(&m, &capped_cfg);
        let r2 = run_taint(&m, &capped_cfg);
        assert!(r1.ifds_capped, "expected ifds_capped for budget={budget}");
        assert!(r1.ifds_steps <= budget);
        assert_eq!(r1.ifds_steps, r2.ifds_steps);
        assert_eq!(r1.ifds_capped, r2.ifds_capped);
        assert_eq!(r1.path_edges, r2.path_edges);
        assert_eq!(r1.hits, r2.hits);
    }

    let full_rep = run_taint(&m, &base_cfg);
    assert!(!full_rep.ifds_capped);
    assert!(full_rep.ifds_steps > 1);
    assert!(full_rep.hits.iter().any(|h| h.call == sink_iid));
}

/// `#98`: Transitive diamond `store_edges` across `HarnessHeapEscape` (`any_hr`,
/// `any_gl`, `any_mc` + lazy `labels_for` backward BFS) preserves component
/// isolation while passing multi-hop nested heap taint within the owning page.
#[test]
fn harness_heap_escape_diamond_store_edges_preserves_isolation_and_multi_hop_flow() {
    let mut m = mk_module();
    let cid = ClassId::new(0);
    let mid_a_sym = intern(&mut m, "midA");
    let mid_b_sym = intern(&mut m, "midB");
    let leaf_sym = intern(&mut m, "leaf");
    let payload_sym = intern(&mut m, "payload");

    // `PageOwner`: `onPageShow` builds a 3-hop diamond `this.midA = a; this.midB = b;
    // a.leaf = leaf; b.leaf = leaf; leaf.payload = TAINT`, and `initialRender` reads
    // `this.midA.leaf.payload` -> `print(...)`.
    let (po_ctor, b_po_ctor, po_c_this, _) =
        add_static_method(&mut m, cid, "PageOwner", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        b_po_ctor,
        Op::Return {
            value: Some(po_c_this),
        },
    );

    let (po_show, b_po_show, po_s_this, _) =
        add_static_method(&mut m, cid, "onPageShow", FunctionKind::Function, 0);
    {
        let mid_a = alloc_object(&mut m, b_po_show);
        let mid_b = alloc_object(&mut m, b_po_show);
        let leaf = alloc_object(&mut m, b_po_show);
        emit_void(
            &mut m,
            b_po_show,
            Op::StoreProp {
                object: po_s_this,
                name: mid_a_sym,
                value: mid_a,
            },
        );
        emit_void(
            &mut m,
            b_po_show,
            Op::StoreProp {
                object: po_s_this,
                name: mid_b_sym,
                value: mid_b,
            },
        );
        emit_void(
            &mut m,
            b_po_show,
            Op::StoreProp {
                object: mid_a,
                name: leaf_sym,
                value: leaf,
            },
        );
        emit_void(
            &mut m,
            b_po_show,
            Op::StoreProp {
                object: mid_b,
                name: leaf_sym,
                value: leaf,
            },
        );
        let t = try_get_global(&mut m, b_po_show, "TAINT");
        emit_void(
            &mut m,
            b_po_show,
            Op::StoreProp {
                object: leaf,
                name: payload_sym,
                value: t,
            },
        );
        emit_void(&mut m, b_po_show, Op::Return { value: None });
    }

    let owner_sink_iid;
    let (po_render, b_po_render, po_r_this, _) =
        add_static_method(&mut m, cid, "initialRender", FunctionKind::Function, 0);
    {
        let a = emit(
            &mut m,
            b_po_render,
            Op::LoadProp {
                object: po_r_this,
                name: mid_a_sym,
            },
        );
        let l = emit(
            &mut m,
            b_po_render,
            Op::LoadProp {
                object: a,
                name: leaf_sym,
            },
        );
        let p = emit(
            &mut m,
            b_po_render,
            Op::LoadProp {
                object: l,
                name: payload_sym,
            },
        );
        let print_fn = try_get_global(&mut m, b_po_render, "print");
        owner_sink_iid = push_inst(
            &mut m,
            b_po_render,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![p],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_po_render, Op::Return { value: None });
    }

    // `PageStranger`: unrelated sibling `ViewPU` reading `this.midA.leaf.payload` -> `print(...)`
    // without tainting its own instance; must NOT receive `PageOwner`'s `leaf` heap fact!
    let (ps_ctor, b_ps_ctor, ps_c_this, _) =
        add_static_method(&mut m, cid, "PageStranger", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        b_ps_ctor,
        Op::Return {
            value: Some(ps_c_this),
        },
    );

    let stranger_sink_iid;
    let (ps_render, b_ps_render, ps_r_this, _) = add_static_method(
        &mut m,
        cid,
        "initialRender_stranger",
        FunctionKind::Function,
        0,
    );
    let init_render_sym = intern(&mut m, "initialRender");
    m.func_mut(ps_render).unwrap().name = init_render_sym;
    {
        let a = emit(
            &mut m,
            b_ps_render,
            Op::LoadProp {
                object: ps_r_this,
                name: mid_a_sym,
            },
        );
        let l = emit(
            &mut m,
            b_ps_render,
            Op::LoadProp {
                object: a,
                name: leaf_sym,
            },
        );
        let p = emit(
            &mut m,
            b_ps_render,
            Op::LoadProp {
                object: l,
                name: payload_sym,
            },
        );
        let print_fn = try_get_global(&mut m, b_ps_render, "print");
        stranger_sink_iid = push_inst(
            &mut m,
            b_ps_render,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![p],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_ps_render, Op::Return { value: None });
    }

    let (_, b_main, _, _) =
        add_static_method(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    {
        let view_pu = try_get_global(&mut m, b_main, "ViewPU");
        let _ = define_class_in(
            &mut m,
            b_main,
            po_ctor,
            Some(view_pu),
            &[("onPageShow", po_show), ("initialRender", po_render)],
        );
        let _ = define_class_in(
            &mut m,
            b_main,
            ps_ctor,
            Some(view_pu),
            &[("initialRender", ps_render)],
        );
        emit_void(&mut m, b_main, Op::Return { value: None });
    }

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "print".to_owned(),
        }],
        ohos_lifecycle: true,
        ..TaintConfig::default()
    };
    let report = run_taint(&m, &cfg);
    assert_eq!(report.alias_rung_used, 2);
    assert!(
        report.hits.iter().any(|h| h.call == owner_sink_iid),
        "expected multi-hop diamond `leaf.payload` taint in PageOwner::initialRender: {:?}",
        report.hits
    );
    assert!(
        !report.hits.iter().any(|h| h.call == stranger_sink_iid),
        "PageStranger must stay isolated from PageOwner's harness root: {:?}",
        report.hits
    );
}

/// `#99`: Variadic `CopyRestArgs` -> `AllocArray` -> `ArraySpread` -> `CallKind::Apply`
/// logging wrapper (`LogUtil.info(tag, ...rest)`) must NOT escape `Heap({CopyRestArgs})`
/// or `Heap({AllocArray})` upward into callers, while nested container spreads
/// (`outer = [inner]; copy = [...outer]; return copy`) stay sound.
#[test]
fn copy_rest_args_array_spread_apply_logger_does_not_escape_heap_fact_to_callers() {
    let mut m = Module::new();
    let cls_sym = m.sym.intern("LLoggerTest;");
    let mut cls_data = ClassData::new(cls_sym, cls_sym);
    let req_hilog = m.sym.intern("@ohos.hilog");
    let def_sym = m.sym.intern("default");
    let hilog_local = m.sym.intern("hilog");
    cls_data.role = erek_ir::ClassRole::ModuleRecord;
    m.classes.push(cls_data);
    let cid = ClassId::new(0);
    m.add_module_record(erek_ir::ModuleRecord {
        name: cls_sym,
        owner_class: Some(cid),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            module_requests: vec![ModuleRequest {
                specifier: req_hilog,
                lazy: false,
            }],
            imports: vec![ImportDecl::Regular {
                module_request: req_hilog,
                import_name: def_sym,
                local_name: hilog_local,
            }],
            exports: Vec::new(),
        }),
    });
    let info_sym = intern(&mut m, "info");
    let secret_sym = intern(&mut m, "secret");

    // 1. `innerLog(domain, tag, ...rest2)` -> `hilog.info(domain, tag, rest2[0])`.
    let inner_sink_iid;
    let (inner_log, b_inner, _, inner_args) =
        add_static_method(&mut m, cid, "innerLog", FunctionKind::Function, 2);
    {
        let rest2 = emit(&mut m, b_inner, Op::CopyRestArgs { start_index: 2 });
        let idx0 = load_number(&mut m, b_inner, 0.0);
        let msg = emit(
            &mut m,
            b_inner,
            Op::LoadPropIdx {
                object: rest2,
                index: idx0,
            },
        );
        let hilog_mod = emit(
            &mut m,
            b_inner,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let info_fn = emit(
            &mut m,
            b_inner,
            Op::LoadProp {
                object: hilog_mod,
                name: info_sym,
            },
        );
        inner_sink_iid = push_inst(
            &mut m,
            b_inner,
            Op::Call {
                callee: info_fn,
                this: Some(hilog_mod),
                args: vec![inner_args[0], inner_args[1], msg],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, b_inner, Op::Return { value: None });
    }

    // 2. `logWrapper(tag, ...rest)`: `CopyRestArgs` -> `AllocArray` -> `ArraySpread`
    //    -> `CallKind::Apply(innerLog, [tmp])` -> `return undefined`.
    let copy_rest_site;
    let tmp_spread_site;
    let (log_wrapper, b_wrap, _, wrap_args) =
        add_static_method(&mut m, cid, "logWrapper", FunctionKind::Function, 1);
    {
        let rest = emit(&mut m, b_wrap, Op::CopyRestArgs { start_index: 1 });
        let erek_ir::ValueDef::Inst(criid) = m.value(rest).unwrap().def else {
            panic!("CopyRestArgs inst");
        };
        copy_rest_site = criid;

        let tmp = alloc_array(&mut m, b_wrap);
        let erek_ir::ValueDef::Inst(tiid) = m.value(tmp).unwrap().def else {
            panic!("AllocArray inst");
        };
        tmp_spread_site = tiid;

        let idx0 = load_number(&mut m, b_wrap, 0.0);
        let idx1 = load_number(&mut m, b_wrap, 1.0);
        let idx2 = load_number(&mut m, b_wrap, 2.0);
        let dom = load_number(&mut m, b_wrap, 0.0);
        emit_void(
            &mut m,
            b_wrap,
            Op::StorePropIdx {
                object: tmp,
                index: idx0,
                value: dom,
            },
        );
        emit_void(
            &mut m,
            b_wrap,
            Op::StorePropIdx {
                object: tmp,
                index: idx1,
                value: wrap_args[0],
            },
        );
        let _ = emit(
            &mut m,
            b_wrap,
            Op::ArraySpread {
                dst: tmp,
                index: idx2,
                src: rest,
            },
        );
        let inner_fn = load_method_ref(&mut m, b_wrap, inner_log);
        push_inst(
            &mut m,
            b_wrap,
            Op::Call {
                callee: inner_fn,
                this: None,
                args: vec![tmp],
                kind: CallKind::Apply,
            },
        );
        emit_void(&mut m, b_wrap, Op::Return { value: None });
    }

    // 3. `taintedCaller()` calls `logWrapper("LeakTag", __ohos_want__)`.
    let tainted_post_call_iid;
    let (tainted_caller, b_tc, _, _) =
        add_static_method(&mut m, cid, "taintedCaller", FunctionKind::Function, 0);
    {
        let want = try_get_global(&mut m, b_tc, "__ohos_want__");
        let tag = load_string(&mut m, b_tc, "LeakTag");
        let wrap_fn = load_method_ref(&mut m, b_tc, log_wrapper);
        push_inst(
            &mut m,
            b_tc,
            Op::Call {
                callee: wrap_fn,
                this: None,
                args: vec![tag, want],
                kind: CallKind::Direct,
            },
        );
        let after = load_string(&mut m, b_tc, "after");
        let erek_ir::ValueDef::Inst(pciid) = m.value(after).unwrap().def else {
            panic!("post-call inst");
        };
        tainted_post_call_iid = pciid;
        emit_void(&mut m, b_tc, Op::Return { value: None });
    }

    // 4. Multiple `cleanCaller_i()` call `logWrapper("ok", "benign")` and then pass
    //    `localArr[0]` to `hilog.info`.
    let mut clean_callers = Vec::new();
    let mut clean_sink_iids = Vec::new();
    for i in 0..4usize {
        let (cf, bc, _, _) = add_static_method(
            &mut m,
            cid,
            &format!("cleanCaller_{i}"),
            FunctionKind::Function,
            0,
        );
        let ok_tag = load_string(&mut m, bc, "ok");
        let benign = load_string(&mut m, bc, "benign");
        let wrap_fn = load_method_ref(&mut m, bc, log_wrapper);
        push_inst(
            &mut m,
            bc,
            Op::Call {
                callee: wrap_fn,
                this: None,
                args: vec![ok_tag, benign],
                kind: CallKind::Direct,
            },
        );
        let arr = alloc_array(&mut m, bc);
        let idx0 = load_number(&mut m, bc, 0.0);
        let safe_elem = load_string(&mut m, bc, "safe");
        emit_void(
            &mut m,
            bc,
            Op::StorePropIdx {
                object: arr,
                index: idx0,
                value: safe_elem,
            },
        );
        let elem = emit(
            &mut m,
            bc,
            Op::LoadPropIdx {
                object: arr,
                index: idx0,
            },
        );
        let hilog_mod = emit(
            &mut m,
            bc,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let info_fn = emit(
            &mut m,
            bc,
            Op::LoadProp {
                object: hilog_mod,
                name: info_sym,
            },
        );
        let dom = load_number(&mut m, bc, 0.0);
        let c_sink = push_inst(
            &mut m,
            bc,
            Op::Call {
                callee: info_fn,
                this: Some(hilog_mod),
                args: vec![dom, ok_tag, elem],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, bc, Op::Return { value: None });
        clean_callers.push(cf);
        clean_sink_iids.push(c_sink);
    }

    // 5. Soundness guard for `stored_into_container == true`:
    //    `buildNestedSpread()` stores `inner = { secret: __ohos_want__ }` inside
    //    `outer = [inner]` (`stored_into_container = true`), spreads `copy = [...outer]`,
    //    and returns `copy`; caller reads `copy[0].secret -> hilog.info`.
    let (nested_builder, b_nb, _, _) =
        add_static_method(&mut m, cid, "buildNestedSpread", FunctionKind::Function, 0);
    {
        let inner = alloc_object(&mut m, b_nb);
        let want = try_get_global(&mut m, b_nb, "__ohos_want__");
        emit_void(
            &mut m,
            b_nb,
            Op::StoreProp {
                object: inner,
                name: secret_sym,
                value: want,
            },
        );
        let outer = alloc_array(&mut m, b_nb);
        let idx0 = load_number(&mut m, b_nb, 0.0);
        emit_void(
            &mut m,
            b_nb,
            Op::StorePropIdx {
                object: outer,
                index: idx0,
                value: inner,
            },
        );
        let copy = alloc_array(&mut m, b_nb);
        let _ = emit(
            &mut m,
            b_nb,
            Op::ArraySpread {
                dst: copy,
                index: idx0,
                src: outer,
            },
        );
        emit_void(&mut m, b_nb, Op::Return { value: Some(copy) });
    }

    let nested_sink_iid;
    let (_, b_main, _, _) =
        add_static_method(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    {
        let tc_fn = load_method_ref(&mut m, b_main, tainted_caller);
        push_inst(
            &mut m,
            b_main,
            Op::Call {
                callee: tc_fn,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        for &cf in &clean_callers {
            let c_fn = load_method_ref(&mut m, b_main, cf);
            push_inst(
                &mut m,
                b_main,
                Op::Call {
                    callee: c_fn,
                    this: None,
                    args: Vec::new(),
                    kind: CallKind::Direct,
                },
            );
        }

        let nb_fn = load_method_ref(&mut m, b_main, nested_builder);
        let copy_arr = emit(
            &mut m,
            b_main,
            Op::Call {
                callee: nb_fn,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let idx0 = load_number(&mut m, b_main, 0.0);
        let inner_out = emit(
            &mut m,
            b_main,
            Op::LoadPropIdx {
                object: copy_arr,
                index: idx0,
            },
        );
        let leaked_sec = emit(
            &mut m,
            b_main,
            Op::LoadProp {
                object: inner_out,
                name: secret_sym,
            },
        );
        let hilog_mod = emit(
            &mut m,
            b_main,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let info_fn = emit(
            &mut m,
            b_main,
            Op::LoadProp {
                object: hilog_mod,
                name: info_sym,
            },
        );
        let dom = load_number(&mut m, b_main, 0.0);
        let ntag = load_string(&mut m, b_main, "Nested");
        nested_sink_iid = push_inst(
            &mut m,
            b_main,
            Op::Call {
                callee: info_fn,
                this: Some(hilog_mod),
                args: vec![dom, ntag, leaked_sec],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, b_main, Op::Return { value: None });
    }

    let cfg = ohos_preset();
    let (report, result) = run_taint_full(&m, &cfg);
    assert!(
        report.hits.iter().any(|h| h.call == inner_sink_iid),
        "taintedCaller -> logWrapper -> innerLog -> hilog.info must fire: {:?}",
        report.hits
    );
    for c_sink in clean_sink_iids {
        assert!(
            !report.hits.iter().any(|h| h.call == c_sink),
            "cleanCaller must produce zero false positives at {c_sink:?}: {:?}",
            report.hits
        );
    }
    assert!(
        report.hits.iter().any(|h| h.call == nested_sink_iid),
        "nested container ArraySpread (`outer = [inner]; [...outer]`) must remain sound: {:?}",
        report.hits
    );

    let post_call_facts = result.facts_at(tainted_post_call_iid, &Fact::Zero);
    let leaked_logger_heap = post_call_facts.iter().any(|f| {
        matches!(
            f,
            Fact::Taint(tf)
                if matches!(
                    &tf.base,
                    TaintBase::Heap(sites)
                        if sites.contains(copy_rest_site) || sites.contains(tmp_spread_site)
                )
        )
    });
    assert!(
        !leaked_logger_heap,
        "Heap({{CopyRestArgs}}) / Heap({{AllocArray}}) must NOT escape logWrapper into caller return_site, got {post_call_facts:?}"
    );
}

/// `#99`: `coalesce_uncaught_call_exits` + `can_unbalanced_exit_return` preserves
/// multi-frame uncaught-throw taint and unbalanced returns across multiple unprotected
/// call sites while filtering dead `Zero` / non-returned `Local` Phase-2 exits.
#[test]
fn unbalanced_exit_filter_and_coalesced_uncaught_calls_preserve_throws_and_prune_dead_locals() {
    let mut m = mk_module();
    let cid = ClassId::new(0);

    let (noop, b_noop, _, _) =
        add_static_method(&mut m, cid, "noopHelper", FunctionKind::Function, 0);
    emit_void(&mut m, b_noop, Op::Return { value: None });

    // 1. `deepThrower()`: creates multiple dead local temporaries from `TAINT` AND throws
    //    `thrown = TAINT + "_err"`.
    let (deep_thrower, b_dt, _, _) =
        add_static_method(&mut m, cid, "deepThrower", FunctionKind::Function, 0);
    {
        let raw = try_get_global(&mut m, b_dt, "TAINT");
        let s1 = load_string(&mut m, b_dt, "_dead1");
        let _dead1 = crate::common::add(&mut m, b_dt, raw, s1);
        let s2 = load_string(&mut m, b_dt, "_dead2");
        let _dead2 = crate::common::add(&mut m, b_dt, raw, s2);
        let err_suf = load_string(&mut m, b_dt, "_err");
        let thrown = crate::common::add(&mut m, b_dt, raw, err_suf);
        emit_void(&mut m, b_dt, Op::Throw { value: thrown });
    }

    // 2. `midRelay()`: invokes `deepThrower()` and three sequential unprotected `noopHelper()`
    //    calls so `coalesce_uncaught_call_exits` coalesces the multi-call uncaught frame.
    let (mid_relay, b_mr, _, _) =
        add_static_method(&mut m, cid, "midRelay", FunctionKind::Function, 0);
    {
        let dt_fn = load_method_ref(&mut m, b_mr, deep_thrower);
        push_inst(
            &mut m,
            b_mr,
            Op::Call {
                callee: dt_fn,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        for _ in 0..3 {
            let np_fn = load_method_ref(&mut m, b_mr, noop);
            push_inst(
                &mut m,
                b_mr,
                Op::Call {
                    callee: np_fn,
                    this: None,
                    args: Vec::new(),
                    kind: CallKind::Direct,
                },
            );
        }
        emit_void(&mut m, b_mr, Op::Return { value: None });
    }

    // 3. `leafReturner()`: creates dead tainted locals + non-escaping local heap object,
    //    and returns `ret = TAINT + "_ok"`.
    let (leaf_ret, b_lr, _, _) =
        add_static_method(&mut m, cid, "leafReturner", FunctionKind::Function, 0);
    {
        let raw = try_get_global(&mut m, b_lr, "TAINT");
        let local_box = alloc_object(&mut m, b_lr);
        let tmp_sym = intern(&mut m, "tmp");
        emit_void(
            &mut m,
            b_lr,
            Op::StoreProp {
                object: local_box,
                name: tmp_sym,
                value: raw,
            },
        );
        let ok_suf = load_string(&mut m, b_lr, "_ok");
        let ret = crate::common::add(&mut m, b_lr, raw, ok_suf);
        emit_void(&mut m, b_lr, Op::Return { value: Some(ret) });
    }

    // 4. `topCatcher` (`func_main_0`): wraps `midRelay()` in `try / catch (e) { print(e) }`
    //    and calls `r = leafReturner(); print(r)`.
    let catch_sink_iid;
    let ret_sink_iid;
    let (top_fn, b_try, _, _) =
        add_static_method(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    let b_catch = crate::common::add_block(&mut m, top_fn);
    let b_after = crate::common::add_block(&mut m, top_fn);
    let exc_val = crate::common::add_exception_param(&mut m, b_catch);
    crate::common::add_try(&mut m, top_fn, vec![b_try], b_catch, exc_val);
    {
        let mr_fn = load_method_ref(&mut m, b_try, mid_relay);
        push_inst(
            &mut m,
            b_try,
            Op::Call {
                callee: mr_fn,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_try, Op::Branch { dest: b_after });
        crate::common::link(&mut m, b_try, b_after);
    }
    {
        let print_fn = try_get_global(&mut m, b_catch, "print");
        catch_sink_iid = push_inst(
            &mut m,
            b_catch,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![exc_val],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_catch, Op::Branch { dest: b_after });
        crate::common::link(&mut m, b_catch, b_after);
    }
    {
        let lr_fn = load_method_ref(&mut m, b_after, leaf_ret);
        let r = emit(
            &mut m,
            b_after,
            Op::Call {
                callee: lr_fn,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        let print_fn = try_get_global(&mut m, b_after, "print");
        ret_sink_iid = push_inst(
            &mut m,
            b_after,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![r],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_after, Op::Return { value: None });
    }

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "print".to_owned(),
        }],
        ohos_lifecycle: false,
        ..TaintConfig::default()
    };
    let report = run_taint(&m, &cfg);
    let catch_hit = report
        .hits
        .iter()
        .find(|h| h.call == catch_sink_iid)
        .expect("expected multi-frame uncaught throw hit in catch block");
    assert!(!catch_hit.path.is_empty());
    let ret_hit = report
        .hits
        .iter()
        .find(|h| h.call == ret_sink_iid)
        .expect("expected unbalanced return hit after try/catch");
    assert!(!ret_hit.path.is_empty());
}

/// `#99`: Unread component-private `Heap(inst_obj)._unreadPrivate` written in
/// `aboutToAppear` is pruned upon returning to `__erek_ohos_harness__`, while
/// `this.visibleTitle` read in `initialRender` and a cross-component `func_main_0`
/// singleton property read by another component still flow end-to-end to sinks.
#[test]
fn harness_component_unread_prop_pruned_while_read_prop_and_singleton_flow() {
    let mut m = mk_module();
    let cid = ClassId::new(0);
    let unread_sym = intern(&mut m, "_unreadPrivate");
    let visible_sym = intern(&mut m, "visibleTitle");
    let shared_sec_sym = intern(&mut m, "sharedSecret");
    let singleton_slot = 0u32;

    // 1. `PageA extends ViewPU`:
    //    - `aboutToAppear()`: writes `this._unreadPrivate = TAINT` and `this.visibleTitle = TAINT`.
    //    - `initialRender()`: reads `this.visibleTitle -> print(...)` (`_unreadPrivate` is never read!).
    //    - `rerender()`: writes `sharedSingleton.sharedSecret = TAINT`.
    let (pa_ctor, b_pa_ctor, pa_c_this, _) =
        add_static_method(&mut m, cid, "PageA", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        b_pa_ctor,
        Op::Return {
            value: Some(pa_c_this),
        },
    );

    let (pa_appear, b_pa_appear, pa_a_this, _) =
        add_static_method(&mut m, cid, "aboutToAppear", FunctionKind::Function, 0);
    {
        let t = try_get_global(&mut m, b_pa_appear, "TAINT");
        emit_void(
            &mut m,
            b_pa_appear,
            Op::StoreProp {
                object: pa_a_this,
                name: unread_sym,
                value: t,
            },
        );
        emit_void(
            &mut m,
            b_pa_appear,
            Op::StoreProp {
                object: pa_a_this,
                name: visible_sym,
                value: t,
            },
        );
        emit_void(&mut m, b_pa_appear, Op::Return { value: None });
    }

    let page_a_sink_iid;
    let (pa_render, b_pa_render, pa_r_this, _) =
        add_static_method(&mut m, cid, "initialRender", FunctionKind::Function, 0);
    {
        let title = emit(
            &mut m,
            b_pa_render,
            Op::LoadProp {
                object: pa_r_this,
                name: visible_sym,
            },
        );
        let print_fn = try_get_global(&mut m, b_pa_render, "print");
        page_a_sink_iid = push_inst(
            &mut m,
            b_pa_render,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![title],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_pa_render, Op::Return { value: None });
    }

    let (pa_rerender, b_pa_rerender, _, _) =
        add_static_method(&mut m, cid, "rerender", FunctionKind::Function, 0);
    {
        let shared = emit(
            &mut m,
            b_pa_rerender,
            Op::LoadModuleVar {
                index: singleton_slot,
                kind: ModuleVarKind::Local,
            },
        );
        let t = try_get_global(&mut m, b_pa_rerender, "TAINT");
        emit_void(
            &mut m,
            b_pa_rerender,
            Op::StoreProp {
                object: shared,
                name: shared_sec_sym,
                value: t,
            },
        );
        emit_void(&mut m, b_pa_rerender, Op::Return { value: None });
    }

    // 2. `PageB extends ViewPU`: `initialRender()` reads `sharedSingleton.sharedSecret -> print(...)`.
    let (pb_ctor, b_pb_ctor, pb_c_this, _) =
        add_static_method(&mut m, cid, "PageB", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        b_pb_ctor,
        Op::Return {
            value: Some(pb_c_this),
        },
    );

    let page_b_sink_iid;
    let (pb_render, b_pb_render, _, _) =
        add_static_method(&mut m, cid, "initialRender_b", FunctionKind::Function, 0);
    let init_render_sym = intern(&mut m, "initialRender");
    m.func_mut(pb_render).unwrap().name = init_render_sym;
    {
        let shared = emit(
            &mut m,
            b_pb_render,
            Op::LoadModuleVar {
                index: singleton_slot,
                kind: ModuleVarKind::Local,
            },
        );
        let sec = emit(
            &mut m,
            b_pb_render,
            Op::LoadProp {
                object: shared,
                name: shared_sec_sym,
            },
        );
        let print_fn = try_get_global(&mut m, b_pb_render, "print");
        page_b_sink_iid = push_inst(
            &mut m,
            b_pb_render,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![sec],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_pb_render, Op::Return { value: None });
    }

    // 3. `func_main_0`: allocates `sharedSingleton = {}` into `ModuleVar(0)` and defines
    //    `PageA` and `PageB`.
    let (_, b_main, _, _) =
        add_static_method(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    {
        let shared = alloc_object(&mut m, b_main);
        emit_void(
            &mut m,
            b_main,
            Op::StoreModuleVar {
                index: singleton_slot,
                value: shared,
            },
        );
        let view_pu = try_get_global(&mut m, b_main, "ViewPU");
        let _ = define_class_in(
            &mut m,
            b_main,
            pa_ctor,
            Some(view_pu),
            &[
                ("aboutToAppear", pa_appear),
                ("initialRender", pa_render),
                ("rerender", pa_rerender),
            ],
        );
        let _ = define_class_in(
            &mut m,
            b_main,
            pb_ctor,
            Some(view_pu),
            &[("initialRender", pb_render)],
        );
        emit_void(&mut m, b_main, Op::Return { value: None });
    }

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "print".to_owned(),
        }],
        ohos_lifecycle: true,
        ..TaintConfig::default()
    };

    let prepared = PreparedModule::borrowed(&m, &cfg);
    let (report, result) = run_taint_prepared_full(&prepared, &cfg);
    assert!(
        report.hits.iter().any(|h| h.call == page_a_sink_iid),
        "PageA::initialRender must receive `this.visibleTitle` from `aboutToAppear`: {:?}",
        report.hits
    );
    assert!(
        report.hits.iter().any(|h| h.call == page_b_sink_iid),
        "PageB::initialRender must receive `func_main_0` singleton `sharedSecret` from `PageA::rerender`: {:?}",
        report.hits
    );

    // Verify `Heap(inst_obj)._unreadPrivate` was pruned upon returning from
    // `aboutToAppear` into `__erek_ohos_harness__` (zero harness instructions carry `_unreadPrivate`).
    let harness_fid = prepared
        .harness()
        .and_then(|h| h.func)
        .expect("expected synthesized OHOS harness");
    let work_mod = prepared.module();
    let h_fd = work_mod.func(harness_fid).unwrap();
    for &hb in &h_fd.blocks {
        let hbb = work_mod.block(hb).unwrap();
        for &hiid in &hbb.insts {
            let facts = result.facts_at(hiid, &Fact::Zero);
            let has_unread_prop = facts.iter().any(|f| {
                matches!(
                    f,
                    Fact::Taint(tf)
                        if matches!(tf.base, TaintBase::Heap(_))
                            && tf.fields.elements().first()
                                == Some(&erek_analysis::dataflow::heap::FieldKey::Named(unread_sym))
                )
            });
            assert!(
                !has_unread_prop,
                "unread component property `_unreadPrivate` must be pruned before entering `__erek_ohos_harness__` at {hiid:?}, got {facts:?}"
            );
        }
    }
}

#[test]
fn direct_source_only_zero_seeding_vs_balanced_tarjan_root_scc() {
    let mut m = mk_module();
    let cid = ClassId::new(0);

    // 1. `directSource()`: directly loads `TAINT` (`0 -> Local(taint)`) and returns it.
    let (direct_src_fid, b_src, _, _) =
        add_static_method(&mut m, cid, "directSource", FunctionKind::Function, 0);
    let taint_val = try_get_global(&mut m, b_src, "TAINT");
    emit_void(
        &mut m,
        b_src,
        Op::Return {
            value: Some(taint_val),
        },
    );

    // 2. `wrapHelper(x)`: non-Zero helper (`Local(x) -> Local(x)`).
    let (helper_fid, b_help, _, help_params) =
        add_static_method(&mut m, cid, "wrapHelper", FunctionKind::Function, 1);
    emit_void(
        &mut m,
        b_help,
        Op::Return {
            value: Some(help_params[0]),
        },
    );

    // 3. `midCaller()`: calls `directSource()`, passes result to balanced `wrapHelper(v)`, returns.
    let (mid_fid, b_mid, _, _) =
        add_static_method(&mut m, cid, "midCaller", FunctionKind::Function, 0);
    let fn_src = load_method_ref(&mut m, b_mid, direct_src_fid);
    let v_mid = emit(
        &mut m,
        b_mid,
        Op::Call {
            callee: fn_src,
            this: None,
            args: vec![],
            kind: CallKind::Direct,
        },
    );
    let fn_help = load_method_ref(&mut m, b_mid, helper_fid);
    let w_mid = emit(
        &mut m,
        b_mid,
        Op::Call {
            callee: fn_help,
            this: None,
            args: vec![v_mid],
            kind: CallKind::Direct,
        },
    );
    emit_void(&mut m, b_mid, Op::Return { value: Some(w_mid) });

    // 4. `grandparent()`: calls `midCaller()` and passes result into `print(...)`.
    let (_gp_fid, b_gp, _, _) =
        add_static_method(&mut m, cid, "grandparent", FunctionKind::Function, 0);
    let fn_mid = load_method_ref(&mut m, b_gp, mid_fid);
    let res_gp = emit(
        &mut m,
        b_gp,
        Op::Call {
            callee: fn_mid,
            this: None,
            args: vec![],
            kind: CallKind::Direct,
        },
    );
    let print_fn = try_get_global(&mut m, b_gp, "print");
    let sink_iid = push_inst(
        &mut m,
        b_gp,
        Op::Call {
            callee: print_fn,
            this: None,
            args: vec![res_gp],
            kind: CallKind::Direct,
        },
    );
    emit_void(&mut m, b_gp, Op::Return { value: None });

    let src_sp = m.block(b_src).unwrap().insts[0];
    let mid_sp = m.block(b_mid).unwrap().insts[0];
    let gp_sp = m.block(b_gp).unwrap().insts[0];

    // Mode A: `seed_all_functions && follow_returns_past_seeds` -> direct-source-only Zero seeding.
    let cfg_unbal = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "print".to_owned(),
        }],
        seed_all_functions: true,
        follow_returns_past_seeds: true,
        ..TaintConfig::default()
    };
    let prep_unbal = PreparedModule::borrowed(&m, &cfg_unbal);
    let (rep_unbal, res_unbal) = run_taint_prepared_full(&prep_unbal, &cfg_unbal);
    let hit_unbal = rep_unbal
        .hits
        .iter()
        .find(|h| h.call == sink_iid)
        .expect("unbalanced mode must hit sink in grandparent");
    assert_eq!(hit_unbal.seed.0, direct_src_fid);
    assert!(hit_unbal.path.iter().any(|s| s.inst == src_sp));
    assert!(res_unbal.is_reached(src_sp, &Fact::Zero));
    assert!(
        !res_unbal.is_reached(mid_sp, &Fact::Zero),
        "intermediate caller `midCaller` must not receive `Fact::Zero` at entry"
    );
    assert!(
        !res_unbal.is_reached(gp_sp, &Fact::Zero),
        "root caller `grandparent` must not receive `Fact::Zero` at entry under direct-source seeding"
    );

    // Mode B: `seed_all_functions && !follow_returns_past_seeds` -> Tarjan Root-SCC seeding.
    let cfg_bal = TaintConfig {
        follow_returns_past_seeds: false,
        ..cfg_unbal
    };
    let prep_bal = PreparedModule::borrowed(&m, &cfg_bal);
    let (rep_bal, res_bal) = run_taint_prepared_full(&prep_bal, &cfg_bal);
    assert!(
        rep_bal.hits.iter().any(|h| h.call == sink_iid),
        "balanced Tarjan Root-SCC mode must still hit sink in grandparent: {:?}",
        rep_bal.hits
    );
    assert!(
        res_bal.is_reached(gp_sp, &Fact::Zero),
        "Tarjan Root-SCC mode must seed `Fact::Zero` at root caller `grandparent`"
    );
    assert!(
        res_bal.is_reached(mid_sp, &Fact::Zero) && res_bal.is_reached(src_sp, &Fact::Zero),
        "balanced mode must propagate `Fact::Zero` down `grandparent -> midCaller -> directSource`"
    );
}
