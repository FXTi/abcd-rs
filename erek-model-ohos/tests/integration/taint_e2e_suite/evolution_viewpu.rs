//! End-to-end ArkUI `ViewPU` `@State`, `@ObjectLink`, `@Provide`/`@Consume` taint evolution test.

use crate::taint_ohos_e2e::taint_common::{
    add_func_named, add_param, alloc_array, alloc_object, emit, emit_void, entry_of, intern,
    load_method_ref, load_number, load_string, mk_module, push_const, push_inst, try_get_global,
};
use erek_ir::consts::Const;
use erek_ir::module::{ClassData, EsModule, ImportDecl, Modifiers, ModuleRequest};
use erek_ir::{
    BlockId, CallKind, ClassId, DefineClassData, FuncId, FunctionKind, LitMethodKind, MemberAttrs,
    Module, ModuleVarKind, Op, ValueId,
};
use erek_taint::{
    Fact, PreparedModule, SinkSpec, SourceSpec, TaintBase, TaintConfig, run_taint, run_taint_full,
    run_taint_prepared_full,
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
    let b = crate::taint_ohos_e2e::taint_common::add_block(m, fid);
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

    let cfg = erek_model_ohos::ohos_preset();
    let report = crate::taint_ohos_e2e::ohos_run_taint(&m, &cfg);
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
