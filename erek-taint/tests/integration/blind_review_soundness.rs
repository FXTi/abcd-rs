//! Post-blind-review soundness & scaling regression suite (`#97`–`#100`):
//! - Sound `SinkCorridor` across lifecycle components (`aboutToAppear -> S.refresh()`,
//!   `getS().secret = src`, `ctor { this.model = S }; load() { this.model.secret = src }`,
//!   `ScopedStore.getShared().setOrCreate(...)`) under both `follow_returns_past_seeds` modes.
//! - Container-mutating `Summary` calls (`items.push(box); box.token = source();`).
//! - `GlobalStore` / `ScopedStore` channels and `ReactiveModelIndex::view_related_funcs` gating.
//! - Bidirectional `@Provide <-> @Consume` & `@Link` (`SynchedTwoWay`) and adjacent-`Sym` isolation.
//! - Caught coroutine synthetic rethrow (`await Promise.reject(box)`) & incomplete generator pairing.
//! - Unmodeled native identity calls (`unknownNativeTransform(shared) -> sink`) without direct `LoadProp`.
//! - Non-numeric loop induction `Phi` (`for (let i = "secret"; cond; i++) { sink(o[i]); }`).
//! - `uncaught_observer_cone` 3-frame `try/catch` unwind vs catchless lifecycle harness subtree pruning.

use erek_analysis::dataflow::ifds::IfdsProblem;
use erek_ir::consts::Const;
use erek_ir::module::{ClassData, EsModule, ExportDecl, ImportDecl, Modifiers, ModuleRequest};
use erek_ir::{
    BlockId, CallKind, ClassId, CmpOp, DefineClassData, Edge, EdgeKind, FuncId, FunctionKind,
    InstId, LitMethodKind, MemberAttrs, Module, ModuleVarKind, Op, Sym, ValueDef, ValueId,
};
use erek_taint::{
    Oracle, PreparedModule, SinkSpec, SourceSpec, SummaryRegistry, TaintConfig, TaintProblem,
    run_taint_prepared,
};

use crate::common::{
    add, add_block, add_exception_param, add_param, add_try, alloc_array, alloc_object, emit,
    emit_void, intern, link, load_number, load_string, mk_module, push_const, try_get_global,
};

fn load_method_ref(m: &mut Module, b: BlockId, body: FuncId) -> ValueId {
    let cid = push_const(
        m,
        Const::MethodRef {
            func: body,
            kind: LitMethodKind::Method,
        },
    );
    let val = ValueId::new(m.values.len() as u32);
    m.values.push(erek_ir::function::Value {
        def: ValueDef::Const(cid),
        ty: erek_ir::ty::Ty::Any,
    });
    let owner = m
        .functions
        .iter()
        .position(|fd| fd.blocks.contains(&b))
        .map(|i| FuncId::new(i as u32))
        .unwrap();
    m.func_mut(owner).unwrap().frame_init_consts.push(val);
    val
}

fn emit_inst(m: &mut Module, b: BlockId, op: Op) -> InstId {
    let v = emit(m, b, op);
    match m.value(v).unwrap().def {
        ValueDef::Inst(iid) => iid,
        _ => unreachable!(),
    }
}

fn assert_valid_ir(m: &Module) {
    let rep = erek_ir::verify_module(m);
    assert!(rep.is_ok(), "invalid synthetic IR: {:?}", rep.errors);
}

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
    let b = add_block(m, fid);
    let _func_slot = add_param(m, fid, 0);
    let _new_target = add_param(m, fid, 1);
    let this_v = add_param(m, fid, 2);
    let mut args = Vec::with_capacity(formals);
    for i in 0..formals {
        args.push(add_param(m, fid, (3 + i) as u16));
    }
    (fid, b, this_v, args)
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

fn attach_reactive_bridge(
    m: &mut Module,
    cid: ClassId,
    b_main: BlockId,
    cls_val: ValueId,
    prop_name: &str,
    backing_name: &str,
) {
    let backing_sym = intern(m, backing_name);
    let proto_sym = intern(m, "prototype");
    let get_sym = intern(m, "get");
    let set_sym = intern(m, "set");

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
                args: vec![],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(m, bg, Op::Return { value: Some(val) });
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
        let _ = emit(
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
    let prop_key = load_string(m, b_main, prop_name);
    let g_fn = emit(
        m,
        b_main,
        Op::DefineFunc {
            body: getter_fid,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
    );
    let s_fn = emit(
        m,
        b_main,
        Op::DefineFunc {
            body: setter_fid,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
    );
    let false_cid = push_const(m, Const::Bool(false));
    let flag_false = emit(m, b_main, Op::LoadConst(false_cid));
    let _ = emit(
        m,
        b_main,
        Op::DefineGetterSetterByValue {
            obj: proto,
            key: prop_key,
            getter: g_fn,
            setter: s_fn,
            set_name: flag_false,
        },
    );
}

fn add_empty_ctor(m: &mut Module, cid: ClassId, name: &str) -> FuncId {
    let (ctor, b, c_this, _) = add_static_method(m, cid, name, FunctionKind::Constructor, 0);
    emit_void(
        m,
        b,
        Op::Return {
            value: Some(c_this),
        },
    );
    ctor
}

fn call_member(
    m: &mut Module,
    b: BlockId,
    recv: ValueId,
    method: Sym,
    args: Vec<ValueId>,
) -> ValueId {
    let callee = emit(
        m,
        b,
        Op::LoadProp {
            object: recv,
            name: method,
        },
    );
    emit(
        m,
        b,
        Op::Call {
            callee,
            this: Some(recv),
            args,
            kind: CallKind::Dynamic,
        },
    )
}

fn emit_print_sink(m: &mut Module, b: BlockId, val: ValueId) -> InstId {
    let print_fn = try_get_global(m, b, "print");
    emit_inst(
        m,
        b,
        Op::Call {
            callee: print_fn,
            this: None,
            args: vec![val],
            kind: CallKind::Direct,
        },
    )
}

/// `Claude C1` & `Gemini S4` (Part 2): All cross-component lifecycle writer shapes
/// (`S1.refresh()`, `getS2().secret = src`, `ctor { this.model = S3 }; load() { this.model.secret = src }`,
/// and `ScopedStore.getShared().setOrCreate(...)`) fire under both `follow_returns_past_seeds = true`
/// and `follow_returns_past_seeds = false`.
#[test]
fn corridor_cross_component_singleton_writer_shapes_fire_across_seed_modes() {
    let mut m = Module::new();
    let add_esm = |m: &mut Module, desc: &str, esm: EsModule| -> ClassId {
        let cid = ClassId::new(m.classes.len() as u32);
        let dsym = m.sym.intern(desc);
        let mut cls = ClassData::new(dsym, dsym);
        cls.role = erek_ir::ClassRole::ModuleRecord;
        m.classes.push(cls);
        m.add_module_record(erek_ir::ModuleRecord {
            name: dsym,
            owner_class: Some(cid),
            entry_func: None,
            kind: erek_ir::ModuleRecordKind::Esm(esm),
        });
        cid
    };

    let sym_s1 = m.sym.intern("S1");
    let sym_s2 = m.sym.intern("S2");
    let sym_s3 = m.sym.intern("S3");
    let sym_get_s2 = m.sym.intern("getS2");
    let req_store = m.sym.intern("./store");
    let secret_sym = m.sym.intern("secret");
    let refresh_sym = m.sym.intern("refresh");
    let model_sym = m.sym.intern("model");
    let appear_sym = m.sym.intern("aboutToAppear");
    let render_sym = m.sym.intern("initialRender");

    let cid_store = add_esm(
        &mut m,
        "Lstore;",
        EsModule {
            imports: vec![],
            exports: vec![
                ExportDecl::Local {
                    export_name: sym_s1,
                    local_name: sym_s1,
                },
                ExportDecl::Local {
                    export_name: sym_s2,
                    local_name: sym_s2,
                },
                ExportDecl::Local {
                    export_name: sym_s3,
                    local_name: sym_s3,
                },
                ExportDecl::Local {
                    export_name: sym_get_s2,
                    local_name: sym_get_s2,
                },
            ],
            module_requests: vec![],
        },
    );
    let imports_from_store = || {
        vec![
            ImportDecl::Regular {
                module_request: req_store,
                import_name: sym_s1,
                local_name: sym_s1,
            },
            ImportDecl::Regular {
                module_request: req_store,
                import_name: sym_s2,
                local_name: sym_s2,
            },
            ImportDecl::Regular {
                module_request: req_store,
                import_name: sym_s3,
                local_name: sym_s3,
            },
            ImportDecl::Regular {
                module_request: req_store,
                import_name: sym_get_s2,
                local_name: sym_get_s2,
            },
        ]
    };
    let cid_writer = add_esm(
        &mut m,
        "Lwriter;",
        EsModule {
            imports: imports_from_store(),
            exports: vec![],
            module_requests: vec![ModuleRequest {
                specifier: req_store,
                lazy: false,
            }],
        },
    );
    let cid_reader = add_esm(
        &mut m,
        "Lreader;",
        EsModule {
            imports: imports_from_store(),
            exports: vec![],
            module_requests: vec![ModuleRequest {
                specifier: req_store,
                lazy: false,
            }],
        },
    );

    // `store.ts`: `class S1Class { refresh() { this.secret = TAINT; } }`, `S1`, `S2`, `S3`, `getS2()`.
    let (s1_ctor, b_s1_ctor, s1_this, _) =
        add_static_method(&mut m, cid_store, "S1Class", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        b_s1_ctor,
        Op::Return {
            value: Some(s1_this),
        },
    );
    let (s1_refresh, b_s1_ref, s1_r_this, _) =
        add_static_method(&mut m, cid_store, "refresh", FunctionKind::Function, 0);
    {
        let t = try_get_global(&mut m, b_s1_ref, "TAINT");
        emit_void(
            &mut m,
            b_s1_ref,
            Op::StoreProp {
                object: s1_r_this,
                name: secret_sym,
                value: t,
            },
        );
        emit_void(&mut m, b_s1_ref, Op::Return { value: None });
    }
    let (get_s2_fn, b_gs2, _, _) =
        add_static_method(&mut m, cid_store, "getS2", FunctionKind::Function, 0);
    {
        let s2 = emit(
            &mut m,
            b_gs2,
            Op::LoadModuleVar {
                index: 1,
                kind: ModuleVarKind::Local,
            },
        );
        emit_void(&mut m, b_gs2, Op::Return { value: Some(s2) });
    }
    let (_, b_main_s, _, _) =
        add_static_method(&mut m, cid_store, "func_main_0", FunctionKind::Function, 0);
    {
        let s1_cls = define_class_in(&mut m, b_main_s, s1_ctor, None, &[("refresh", s1_refresh)]);
        let s1_inst = emit(
            &mut m,
            b_main_s,
            Op::Call {
                callee: s1_cls,
                this: None,
                args: vec![],
                kind: CallKind::New,
            },
        );
        let s2_inst = alloc_object(&mut m, b_main_s);
        let s3_inst = alloc_object(&mut m, b_main_s);
        let gs2_clos = emit(
            &mut m,
            b_main_s,
            Op::DefineFunc {
                body: get_s2_fn,
                env: erek_ir::EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
        );
        for (slot, val) in [(0, s1_inst), (1, s2_inst), (2, s3_inst), (3, gs2_clos)] {
            emit_void(
                &mut m,
                b_main_s,
                Op::StoreModuleVar {
                    index: slot,
                    value: val,
                },
            );
        }
        emit_void(&mut m, b_main_s, Op::Return { value: None });
    }

    // `WriterPage` (zero sinks in `cid_writer`!):
    // - `ctor`: `this.model = S3`
    // - `helperViaGetter()`: `getS2().secret = TAINT` + `ScopedStore.getShared().setOrCreate("lsKey", TAINT)`
    // - `aboutToAppear`: `S1.refresh()`, `helperViaGetter()`, `this.model.secret = TAINT`
    let (wp_ctor, b_wp_ctor, wp_c_this, _) = add_static_method(
        &mut m,
        cid_writer,
        "WriterPage",
        FunctionKind::Constructor,
        0,
    );
    {
        let s3 = emit(
            &mut m,
            b_wp_ctor,
            Op::LoadModuleVar {
                index: 2,
                kind: ModuleVarKind::External,
            },
        );
        emit_void(
            &mut m,
            b_wp_ctor,
            Op::StoreProp {
                object: wp_c_this,
                name: model_sym,
                value: s3,
            },
        );
        emit_void(
            &mut m,
            b_wp_ctor,
            Op::Return {
                value: Some(wp_c_this),
            },
        );
    }

    let ls_write_iid: InstId;
    let ls_t_val: ValueId;
    let (helper_gs2, b_hgs2, _, _) = add_static_method(
        &mut m,
        cid_writer,
        "helperViaGetter",
        FunctionKind::Function,
        0,
    );
    {
        let gs2_fn = emit(
            &mut m,
            b_hgs2,
            Op::LoadModuleVar {
                index: 3,
                kind: ModuleVarKind::External,
            },
        );
        let s2_obj = emit(
            &mut m,
            b_hgs2,
            Op::Call {
                callee: gs2_fn,
                this: None,
                args: vec![],
                kind: CallKind::Dynamic,
            },
        );
        let t = try_get_global(&mut m, b_hgs2, "TAINT");
        ls_t_val = t;
        emit_void(
            &mut m,
            b_hgs2,
            Op::StoreProp {
                object: s2_obj,
                name: secret_sym,
                value: t,
            },
        );
        let ls_cls = try_get_global(&mut m, b_hgs2, "ScopedStore");
        let get_shared_sym = intern(&mut m, "getShared");
        let get_shared_fn = emit(
            &mut m,
            b_hgs2,
            Op::LoadProp {
                object: ls_cls,
                name: get_shared_sym,
            },
        );
        let shared_ls = emit(
            &mut m,
            b_hgs2,
            Op::Call {
                callee: get_shared_fn,
                this: Some(ls_cls),
                args: vec![],
                kind: CallKind::Dynamic,
            },
        );
        let set_oc_sym = intern(&mut m, "setOrCreate");
        let set_oc_fn = emit(
            &mut m,
            b_hgs2,
            Op::LoadProp {
                object: shared_ls,
                name: set_oc_sym,
            },
        );
        let ls_key = load_string(&mut m, b_hgs2, "lsKey");
        ls_write_iid = emit_inst(
            &mut m,
            b_hgs2,
            Op::Call {
                callee: set_oc_fn,
                this: Some(shared_ls),
                args: vec![ls_key, t],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, b_hgs2, Op::Return { value: None });
    }

    let (wp_appear, b_wp_app, wp_a_this, _) =
        add_static_method(&mut m, cid_writer, "wp_appear", FunctionKind::Function, 0);
    m.func_mut(wp_appear).unwrap().name = appear_sym;
    {
        let s1 = emit(
            &mut m,
            b_wp_app,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let ref_fn = emit(
            &mut m,
            b_wp_app,
            Op::LoadProp {
                object: s1,
                name: refresh_sym,
            },
        );
        let _ = emit(
            &mut m,
            b_wp_app,
            Op::Call {
                callee: ref_fn,
                this: Some(s1),
                args: vec![],
                kind: CallKind::Dynamic,
            },
        );
        let h_ref = load_method_ref(&mut m, b_wp_app, helper_gs2);
        let _ = emit(
            &mut m,
            b_wp_app,
            Op::Call {
                callee: h_ref,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        let mdl = emit(
            &mut m,
            b_wp_app,
            Op::LoadProp {
                object: wp_a_this,
                name: model_sym,
            },
        );
        let t = try_get_global(&mut m, b_wp_app, "TAINT");
        emit_void(
            &mut m,
            b_wp_app,
            Op::StoreProp {
                object: mdl,
                name: secret_sym,
                value: t,
            },
        );
        emit_void(&mut m, b_wp_app, Op::Return { value: None });
    }

    let (wp_render, b_wp_ren, _, _) =
        add_static_method(&mut m, cid_writer, "wp_render", FunctionKind::Function, 0);
    m.func_mut(wp_render).unwrap().name = render_sym;
    emit_void(&mut m, b_wp_ren, Op::Return { value: None });

    let (_, b_main_w, _, _) =
        add_static_method(&mut m, cid_writer, "func_main_0", FunctionKind::Function, 0);
    {
        let view_pu = try_get_global(&mut m, b_main_w, "BaseView");
        let _ = define_class_in(
            &mut m,
            b_main_w,
            wp_ctor,
            Some(view_pu),
            &[("aboutToAppear", wp_appear), ("initialRender", wp_render)],
        );
        emit_void(&mut m, b_main_w, Op::Return { value: None });
    }

    // `ReaderPage`: reads `S1.secret`, `S2.secret`, `S3.secret`, and `ScopedStore.getShared().get("lsKey")` -> `print`.
    let (rp_ctor, b_rp_ctor, rp_c_this, _) = add_static_method(
        &mut m,
        cid_reader,
        "ReaderPage",
        FunctionKind::Constructor,
        0,
    );
    emit_void(
        &mut m,
        b_rp_ctor,
        Op::Return {
            value: Some(rp_c_this),
        },
    );
    let sink_s1: InstId;
    let sink_s2: InstId;
    let sink_s3: InstId;
    let sink_ls: InstId;
    let ls_read_iid: InstId;
    let (rp_render, b_rp_ren, _, _) =
        add_static_method(&mut m, cid_reader, "rp_render", FunctionKind::Function, 0);
    m.func_mut(rp_render).unwrap().name = render_sym;
    {
        let print_fn = try_get_global(&mut m, b_rp_ren, "print");
        let mut read_slot_sink = |slot: u32| -> InstId {
            let obj = emit(
                &mut m,
                b_rp_ren,
                Op::LoadModuleVar {
                    index: slot,
                    kind: ModuleVarKind::External,
                },
            );
            let sec = emit(
                &mut m,
                b_rp_ren,
                Op::LoadProp {
                    object: obj,
                    name: secret_sym,
                },
            );
            emit_inst(
                &mut m,
                b_rp_ren,
                Op::Call {
                    callee: print_fn,
                    this: None,
                    args: vec![sec],
                    kind: CallKind::Direct,
                },
            )
        };
        sink_s1 = read_slot_sink(0);
        sink_s2 = read_slot_sink(1);
        sink_s3 = read_slot_sink(2);

        let ls_cls = try_get_global(&mut m, b_rp_ren, "ScopedStore");
        let get_shared_sym = intern(&mut m, "getShared");
        let get_shared_fn = emit(
            &mut m,
            b_rp_ren,
            Op::LoadProp {
                object: ls_cls,
                name: get_shared_sym,
            },
        );
        let shared_ls = emit(
            &mut m,
            b_rp_ren,
            Op::Call {
                callee: get_shared_fn,
                this: Some(ls_cls),
                args: vec![],
                kind: CallKind::Dynamic,
            },
        );
        let get_sym = intern(&mut m, "get");
        let get_fn = emit(
            &mut m,
            b_rp_ren,
            Op::LoadProp {
                object: shared_ls,
                name: get_sym,
            },
        );
        let ls_key = load_string(&mut m, b_rp_ren, "lsKey");
        let ls_val = emit(
            &mut m,
            b_rp_ren,
            Op::Call {
                callee: get_fn,
                this: Some(shared_ls),
                args: vec![ls_key],
                kind: CallKind::Dynamic,
            },
        );
        ls_read_iid = match m.value(ls_val).unwrap().def {
            ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        sink_ls = emit_inst(
            &mut m,
            b_rp_ren,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![ls_val],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_rp_ren, Op::Return { value: None });
    }

    let (_, b_main_r, _, _) =
        add_static_method(&mut m, cid_reader, "func_main_0", FunctionKind::Function, 0);
    {
        let view_pu = try_get_global(&mut m, b_main_r, "BaseView");
        let _ = define_class_in(
            &mut m,
            b_main_r,
            rp_ctor,
            Some(view_pu),
            &[("initialRender", rp_render)],
        );
        emit_void(&mut m, b_main_r, Op::Return { value: None });
    }

    assert_valid_ir(&m);

    let ls_key_sym = intern(&mut m, "lsKey");
    let ls_chan_sym = erek_taint::reactive::channel_sym(
        erek_taint::reactive::ChannelDomain::DOMAIN_1,
        ls_key_sym,
    );
    let model = crate::common::TestHostModel::new()
        .with_reactive_model(move |_m, _links, rm| {
            use erek_analysis::callgraph::reactive::ChannelApiCall;
            rm.channel_api_calls.insert(
                ls_write_iid,
                ChannelApiCall::Write {
                    domain: erek_taint::reactive::ChannelDomain::DOMAIN_1,
                    key: Some(ls_key_sym),
                    value: ls_t_val,
                },
            );
            rm.channel_api_calls.insert(
                ls_read_iid,
                ChannelApiCall::Read {
                    domain: erek_taint::reactive::ChannelDomain::DOMAIN_1,
                    key: Some(ls_key_sym),
                },
            );
            rm.all_channel_writer_funcs[1] = Box::new([helper_gs2]);
            rm.channel_writer_funcs_by_key[1].insert(ls_key_sym, Box::new([helper_gs2]));
            rm.channel_write_site_count[1] = 1;
        })
        .with_taint(move |_ctx, idx| {
            idx.channel_write_calls
                .insert(ls_write_iid, vec![(ls_chan_sym, ls_t_val)]);
            idx.channel_value_operands
                .push((ls_chan_sym, ls_write_iid, ls_t_val));
            idx.channel_read_calls.insert(ls_read_iid, ls_chan_sym);
            idx.channel_global_readers.push((ls_chan_sym, rp_render));
        })
        .into_arc();

    for follow_returns in [true, false] {
        let cfg = TaintConfig {
            sources: vec![SourceSpec::GlobalLoad {
                name: "TAINT".to_owned(),
            }],
            sinks: vec![SinkSpec::Call {
                name: "print".to_owned(),
            }],
            lifecycle_harness: true,
            follow_returns_past_seeds: follow_returns,
            platform_model: Some(std::sync::Arc::clone(&model)),
            ..TaintConfig::default()
        };
        let prepared = PreparedModule::borrowed(&m, &cfg);
        let report = run_taint_prepared(&prepared, &cfg);
        for (label, sink_iid) in [
            ("S1.refresh()", sink_s1),
            ("getS2().secret", sink_s2),
            ("this.model = S3", sink_s3),
            ("ScopedStore.getShared()", sink_ls),
        ] {
            assert!(
                report.hits.iter().any(|h| h.call == sink_iid),
                "follow_returns={follow_returns}: writer shape `{label}` must hit sink: {:?}",
                report.hits
            );
        }
    }
}

/// `Gemini S5.1`: `items.push(box); box.token = source();` in Component A reaches
/// `sink(items[0].token)` in Component B under Rung 2.
#[test]
fn container_mutating_summary_push_with_post_store_field_taint_crosses_harness() {
    let mut m = mk_module();
    let cid = ClassId::new(0);
    let push_sym = intern(&mut m, "push");
    let token_sym = intern(&mut m, "token");

    let ca_ctor = add_empty_ctor(&mut m, cid, "CompA");
    let (ca_appear, b_ca_app, _, _) =
        add_static_method(&mut m, cid, "aboutToAppear", FunctionKind::Function, 0);
    {
        let items = emit(
            &mut m,
            b_ca_app,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::Local,
            },
        );
        let box_obj = alloc_object(&mut m, b_ca_app);
        let _ = call_member(&mut m, b_ca_app, items, push_sym, vec![box_obj]);
        let t = try_get_global(&mut m, b_ca_app, "TAINT");
        emit_void(
            &mut m,
            b_ca_app,
            Op::StoreProp {
                object: box_obj,
                name: token_sym,
                value: t,
            },
        );
        emit_void(&mut m, b_ca_app, Op::Return { value: None });
    }
    let (ca_render, b_ca_ren, _, _) =
        add_static_method(&mut m, cid, "initialRender", FunctionKind::Function, 0);
    emit_void(&mut m, b_ca_ren, Op::Return { value: None });

    let cb_ctor = add_empty_ctor(&mut m, cid, "CompB");
    let sink_iid: InstId;
    let (cb_render, b_cb_ren, _, _) =
        add_static_method(&mut m, cid, "cb_render", FunctionKind::Function, 0);
    let render_sym = intern(&mut m, "initialRender");
    m.func_mut(cb_render).unwrap().name = render_sym;
    {
        let items = emit(
            &mut m,
            b_cb_ren,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::Local,
            },
        );
        let idx0 = load_number(&mut m, b_cb_ren, 0.0);
        let elem = emit(
            &mut m,
            b_cb_ren,
            Op::LoadPropIdx {
                object: items,
                index: idx0,
            },
        );
        let tok = emit(
            &mut m,
            b_cb_ren,
            Op::LoadProp {
                object: elem,
                name: token_sym,
            },
        );
        sink_iid = emit_print_sink(&mut m, b_cb_ren, tok);
        emit_void(&mut m, b_cb_ren, Op::Return { value: None });
    }

    let (_, b_main, _, _) =
        add_static_method(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    {
        let items = alloc_array(&mut m, b_main);
        emit_void(
            &mut m,
            b_main,
            Op::StoreModuleVar {
                index: 0,
                value: items,
            },
        );
        let view_pu = try_get_global(&mut m, b_main, "BaseView");
        let _ = define_class_in(
            &mut m,
            b_main,
            ca_ctor,
            Some(view_pu),
            &[("aboutToAppear", ca_appear), ("initialRender", ca_render)],
        );
        let _ = define_class_in(
            &mut m,
            b_main,
            cb_ctor,
            Some(view_pu),
            &[("initialRender", cb_render)],
        );
        emit_void(&mut m, b_main, Op::Return { value: None });
    }

    assert_valid_ir(&m);
    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "print".to_owned(),
        }],
        lifecycle_harness: true,
        platform_model: Some(crate::common::TestHostModel::arc()),
        ..TaintConfig::default()
    };
    let prepared = PreparedModule::borrowed(&m, &cfg);
    let report = run_taint_prepared(&prepared, &cfg);
    assert_eq!(report.alias_rung_used, 2);
    assert!(
        report.hits.iter().any(|h| h.call == sink_iid),
        "`items.push(box); box.token = TAINT` must reach `items[0].token` in CompB: {:?}",
        report.hits
    );
}

/// `Gemini S5.2` & `S10.1`: `GlobalStore.setOrCreate("tok", ...)` (scalar & post-store heap)
/// flows across `__erek_lifecycle_harness__` to `GlobalStore.get("tok")`, while non-`BaseView` decoy
/// `addProvidedVar` methods are never hijacked.
#[test]
fn global_store_scalar_and_post_store_heap_cross_harness_and_non_view_not_hijacked() {
    let mut m = mk_module();
    let cid = ClassId::new(0);
    let set_oc_sym = intern(&mut m, "setOrCreate");
    let get_sym = intern(&mut m, "get");
    let add_prov_sym = intern(&mut m, "addProvidedVar");
    let init_cons_sym = intern(&mut m, "initializeConsume");
    let token_sym = intern(&mut m, "token");
    let render_sym = intern(&mut m, "initialRender");

    let plain_ctor = add_empty_ctor(&mut m, cid, "PlainService");
    let (plain_add, b_pa, _, _) =
        add_static_method(&mut m, cid, "addProvidedVar", FunctionKind::Function, 2);
    emit_void(&mut m, b_pa, Op::Return { value: None });

    let ca_ctor = add_empty_ctor(&mut m, cid, "CompA");
    let gs_w1_iid: InstId;
    let gs_w2_iid: InstId;
    let gs_t_val: ValueId;
    let gs_box_val: ValueId;
    let (ca_appear, b_ca_app, _, _) =
        add_static_method(&mut m, cid, "aboutToAppear", FunctionKind::Function, 0);
    {
        let app_st = try_get_global(&mut m, b_ca_app, "GlobalStore");
        let t = try_get_global(&mut m, b_ca_app, "TAINT");
        gs_t_val = t;
        let k_scalar = load_string(&mut m, b_ca_app, "tokScalar");
        let w1_v = call_member(&mut m, b_ca_app, app_st, set_oc_sym, vec![k_scalar, t]);
        gs_w1_iid = match m.value(w1_v).unwrap().def {
            ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        let box_obj = alloc_object(&mut m, b_ca_app);
        gs_box_val = box_obj;
        let k_obj = load_string(&mut m, b_ca_app, "tokObj");
        let w2_v = call_member(&mut m, b_ca_app, app_st, set_oc_sym, vec![k_obj, box_obj]);
        gs_w2_iid = match m.value(w2_v).unwrap().def {
            ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        emit_void(
            &mut m,
            b_ca_app,
            Op::StoreProp {
                object: box_obj,
                name: token_sym,
                value: t,
            },
        );
        let plain_svc = emit(
            &mut m,
            b_ca_app,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::Local,
            },
        );
        let decoy_k = load_string(&mut m, b_ca_app, "decoyKey");
        let _ = call_member(&mut m, b_ca_app, plain_svc, add_prov_sym, vec![decoy_k, t]);
        emit_void(&mut m, b_ca_app, Op::Return { value: None });
    }
    let (ca_render, b_ca_ren, _, _) =
        add_static_method(&mut m, cid, "ca_render", FunctionKind::Function, 0);
    m.func_mut(ca_render).unwrap().name = render_sym;
    emit_void(&mut m, b_ca_ren, Op::Return { value: None });

    // Non-View helper calling `svc.addProvidedVar("nonViewKey", TAINT)` directly!
    let (non_view_fn, b_nv, _, _) =
        add_static_method(&mut m, cid, "nonViewHelper", FunctionKind::Function, 0);
    {
        let svc = emit(
            &mut m,
            b_nv,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::Local,
            },
        );
        let nv_k = load_string(&mut m, b_nv, "nonViewKey");
        let t = try_get_global(&mut m, b_nv, "TAINT");
        let _ = call_member(&mut m, b_nv, svc, add_prov_sym, vec![nv_k, t]);
        emit_void(&mut m, b_nv, Op::Return { value: None });
    }

    let cb_ctor = add_empty_ctor(&mut m, cid, "CompB");
    let sink_scalar: InstId;
    let sink_obj: InstId;
    let sink_non_view_decoy: InstId;
    let gs_r1_iid: InstId;
    let gs_r2_iid: InstId;
    let nv_cons_iid: InstId;
    let (cb_render, b_cb_ren, cb_r_this, _) =
        add_static_method(&mut m, cid, "cb_render", FunctionKind::Function, 0);
    m.func_mut(cb_render).unwrap().name = render_sym;
    {
        let nv_ref = load_method_ref(&mut m, b_cb_ren, non_view_fn);
        let _ = emit(
            &mut m,
            b_cb_ren,
            Op::Call {
                callee: nv_ref,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        let app_st = try_get_global(&mut m, b_cb_ren, "GlobalStore");
        let k_scalar = load_string(&mut m, b_cb_ren, "tokScalar");
        let v_scalar = call_member(&mut m, b_cb_ren, app_st, get_sym, vec![k_scalar]);
        gs_r1_iid = match m.value(v_scalar).unwrap().def {
            ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        sink_scalar = emit_print_sink(&mut m, b_cb_ren, v_scalar);

        let k_obj = load_string(&mut m, b_cb_ren, "tokObj");
        let v_obj = call_member(&mut m, b_cb_ren, app_st, get_sym, vec![k_obj]);
        gs_r2_iid = match m.value(v_obj).unwrap().def {
            ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        let v_tok = emit(
            &mut m,
            b_cb_ren,
            Op::LoadProp {
                object: v_obj,
                name: token_sym,
            },
        );
        sink_obj = emit_print_sink(&mut m, b_cb_ren, v_tok);

        let nv_k = load_string(&mut m, b_cb_ren, "nonViewKey");
        let nv_val = call_member(&mut m, b_cb_ren, cb_r_this, init_cons_sym, vec![nv_k, nv_k]);
        nv_cons_iid = match m.value(nv_val).unwrap().def {
            ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        sink_non_view_decoy = emit_print_sink(&mut m, b_cb_ren, nv_val);
        emit_void(&mut m, b_cb_ren, Op::Return { value: None });
    }

    let (_, b_main, _, _) =
        add_static_method(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    {
        let plain_cls = define_class_in(
            &mut m,
            b_main,
            plain_ctor,
            None,
            &[("addProvidedVar", plain_add)],
        );
        let plain_inst = emit(
            &mut m,
            b_main,
            Op::Call {
                callee: plain_cls,
                this: None,
                args: vec![],
                kind: CallKind::New,
            },
        );
        emit_void(
            &mut m,
            b_main,
            Op::StoreModuleVar {
                index: 0,
                value: plain_inst,
            },
        );
        let view_pu = try_get_global(&mut m, b_main, "BaseView");
        let _ = define_class_in(
            &mut m,
            b_main,
            ca_ctor,
            Some(view_pu),
            &[("aboutToAppear", ca_appear), ("initialRender", ca_render)],
        );
        let _ = define_class_in(
            &mut m,
            b_main,
            cb_ctor,
            Some(view_pu),
            &[("initialRender", cb_render)],
        );
        emit_void(&mut m, b_main, Op::Return { value: None });
    }

    let tok_scalar_sym = intern(&mut m, "tokScalar");
    let tok_obj_sym = intern(&mut m, "tokObj");
    let nv_key_sym = intern(&mut m, "nonViewKey");
    assert_valid_ir(&m);
    let ch_scalar = erek_taint::reactive::channel_sym(
        erek_taint::reactive::ChannelDomain::DOMAIN_0,
        tok_scalar_sym,
    );
    let ch_obj = erek_taint::reactive::channel_sym(
        erek_taint::reactive::ChannelDomain::DOMAIN_0,
        tok_obj_sym,
    );
    let ctx_nv = erek_taint::reactive::context_sym(nv_key_sym);
    let model = crate::common::TestHostModel::new()
        .with_reactive_model(move |_m, _links, rm| {
            use erek_analysis::callgraph::ChannelDomain;
            use erek_analysis::callgraph::reactive::ChannelApiCall;
            rm.channel_api_calls.insert(
                gs_w1_iid,
                ChannelApiCall::Write {
                    domain: ChannelDomain::DOMAIN_0,
                    key: Some(tok_scalar_sym),
                    value: gs_t_val,
                },
            );
            rm.channel_api_calls.insert(
                gs_w2_iid,
                ChannelApiCall::Write {
                    domain: ChannelDomain::DOMAIN_0,
                    key: Some(tok_obj_sym),
                    value: gs_box_val,
                },
            );
            rm.channel_api_calls.insert(
                gs_r1_iid,
                ChannelApiCall::Read {
                    domain: ChannelDomain::DOMAIN_0,
                    key: Some(tok_scalar_sym),
                },
            );
            rm.channel_api_calls.insert(
                gs_r2_iid,
                ChannelApiCall::Read {
                    domain: ChannelDomain::DOMAIN_0,
                    key: Some(tok_obj_sym),
                },
            );
        })
        .with_taint(move |_ctx, idx| {
            idx.channel_write_calls
                .insert(gs_w1_iid, vec![(ch_scalar, gs_t_val)]);
            idx.channel_write_calls
                .insert(gs_w2_iid, vec![(ch_obj, gs_box_val)]);
            idx.channel_value_operands
                .push((ch_scalar, gs_w1_iid, gs_t_val));
            idx.channel_value_operands
                .push((ch_obj, gs_w2_iid, gs_box_val));
            idx.channel_read_calls.insert(gs_r1_iid, ch_scalar);
            idx.channel_read_calls.insert(gs_r2_iid, ch_obj);
            idx.channel_read_calls.insert(nv_cons_iid, ctx_nv);
            idx.channel_global_readers.push((ch_scalar, cb_render));
            idx.channel_global_readers.push((ch_obj, cb_render));
            idx.channel_global_readers.push((ctx_nv, cb_render));
        })
        .into_arc();

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "print".to_owned(),
        }],
        lifecycle_harness: true,
        platform_model: Some(model),
        ..TaintConfig::default()
    };
    let prepared = PreparedModule::borrowed(&m, &cfg);
    let report = run_taint_prepared(&prepared, &cfg);
    assert!(report.hits.iter().any(|h| h.call == sink_scalar));
    assert!(report.hits.iter().any(|h| h.call == sink_obj));
    assert!(
        !report.hits.iter().any(|h| h.call == sink_non_view_decoy),
        "non-BaseView `addProvidedVar` must not hijack context channel: {:?}",
        report.hits
    );
}

/// `Gemini S5.3` / `S10.5` / `S12`: Child `@Consume` write -> Parent `@Provide` read -> `sink`,
/// Child `@Link` (`SynchedTwoWay`) `.set(TAINT)` -> Parent `@State` read -> `sink`, and
/// adjacent symbol indices `Sym(2k)` vs `Sym(2k + 1)` have zero false-positive `@Provide` collision.
#[test]
fn bidirectional_consume_to_provide_and_link_two_way_and_adjacent_sym_isolation() {
    let mut m = mk_module();
    let cid = ClassId::new(0);

    // Intern adjacent symbols `Sym(2k)` and `Sym(2k + 1)` cleanly.
    let s_first = intern(&mut m, "adj_alias_a");
    let s_second = intern(&mut m, "adj_alias_b");
    let s_third = intern(&mut m, "adj_alias_c");
    let (even_sym, odd_sym) = if s_first.index().is_multiple_of(2) {
        (s_first, s_second)
    } else {
        (s_second, s_third)
    };
    assert_eq!(even_sym.index() + 1, odd_sym.index());
    let even_name = m.sym.resolve(even_sym).unwrap().to_owned();
    let odd_name = m.sym.resolve(odd_sym).unwrap().to_owned();

    let chan_prop_sym = intern(&mut m, "chan");
    let chan_back_sym = intern(&mut m, "__chan");
    let link_prop_sym = intern(&mut m, "linked");
    let link_back_sym = intern(&mut m, "__linked");
    let odd_prop_sym = intern(&mut m, "oddVal");
    let odd_back_sym = intern(&mut m, "__oddVal");
    let add_prov_sym = intern(&mut m, "addProvidedVar");
    let init_cons_sym = intern(&mut m, "initializeConsume");
    let set_sym = intern(&mut m, "set");
    let render_sym = intern(&mut m, "initialRender");
    let appear_sym = intern(&mut m, "aboutToAppear");

    // `ChildComp`:
    // - `ctor(parent, params)`: `this.__chan = this.initializeConsume(even_name, "chan")`,
    //   `this.__linked = new TwoWayCell(params.linked, this, "linked")`,
    //   `this.__oddVal = this.initializeConsume(odd_name, "oddVal")`.
    // - `aboutToAppear`: writes `this.chan = TAINT` AND `this.__linked.set(TAINT)`.
    // - `initialRender`: reads `this.oddVal -> print` (must NOT fire!).
    let ch_w_chan_iid: InstId;
    let ch_w_chan_v: ValueId;
    let ch_w_odd_iid: InstId;
    let ch_w_odd_v: ValueId;
    let ch_w_link_iid: InstId;
    let ch_w_link_v: ValueId;
    let ch_link_src_v: ValueId;
    let (ch_ctor, b_ch_c, ch_c_this, ch_c_args) =
        add_static_method(&mut m, cid, "ChildComp", FunctionKind::Constructor, 2);
    {
        let init_fn = emit(
            &mut m,
            b_ch_c,
            Op::LoadProp {
                object: ch_c_this,
                name: init_cons_sym,
            },
        );
        let k_even = load_string(&mut m, b_ch_c, &even_name);
        let p_chan = load_string(&mut m, b_ch_c, "chan");
        let w_chan = emit(
            &mut m,
            b_ch_c,
            Op::Call {
                callee: init_fn,
                this: Some(ch_c_this),
                args: vec![k_even, p_chan],
                kind: CallKind::Dynamic,
            },
        );
        ch_w_chan_v = w_chan;
        ch_w_chan_iid = match m.value(w_chan).unwrap().def {
            ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        emit_void(
            &mut m,
            b_ch_c,
            Op::StoreProp {
                object: ch_c_this,
                name: chan_back_sym,
                value: w_chan,
            },
        );

        let k_odd = load_string(&mut m, b_ch_c, &odd_name);
        let p_odd = load_string(&mut m, b_ch_c, "oddVal");
        let w_odd = emit(
            &mut m,
            b_ch_c,
            Op::Call {
                callee: init_fn,
                this: Some(ch_c_this),
                args: vec![k_odd, p_odd],
                kind: CallKind::Dynamic,
            },
        );
        ch_w_odd_v = w_odd;
        ch_w_odd_iid = match m.value(w_odd).unwrap().def {
            ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        emit_void(
            &mut m,
            b_ch_c,
            Op::StoreProp {
                object: ch_c_this,
                name: odd_back_sym,
                value: w_odd,
            },
        );

        let sync_ctor = try_get_global(&mut m, b_ch_c, "TwoWayCell");
        let p_link_src = emit(
            &mut m,
            b_ch_c,
            Op::LoadProp {
                object: ch_c_args[1],
                name: link_prop_sym,
            },
        );
        ch_link_src_v = p_link_src;
        let p_link_s = load_string(&mut m, b_ch_c, "linked");
        let w_link = emit(
            &mut m,
            b_ch_c,
            Op::Call {
                callee: sync_ctor,
                this: None,
                args: vec![p_link_src, ch_c_this, p_link_s],
                kind: CallKind::New,
            },
        );
        ch_w_link_v = w_link;
        ch_w_link_iid = match m.value(w_link).unwrap().def {
            ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        emit_void(
            &mut m,
            b_ch_c,
            Op::StoreProp {
                object: ch_c_this,
                name: link_back_sym,
                value: w_link,
            },
        );
        emit_void(
            &mut m,
            b_ch_c,
            Op::Return {
                value: Some(ch_c_this),
            },
        );
    }

    let ch_store_chan_iid: InstId;
    let ch_set_link_iid: InstId;
    let ch_app_w_link_v: ValueId;
    let ch_t_val: ValueId;
    let (ch_appear, b_ch_app, ch_a_this, _) =
        add_static_method(&mut m, cid, "ch_appear", FunctionKind::Function, 0);
    m.func_mut(ch_appear).unwrap().name = appear_sym;
    {
        let t = try_get_global(&mut m, b_ch_app, "TAINT");
        ch_t_val = t;
        ch_store_chan_iid = emit_void(
            &mut m,
            b_ch_app,
            Op::StoreProp {
                object: ch_a_this,
                name: chan_prop_sym,
                value: t,
            },
        );
        let w_link = emit(
            &mut m,
            b_ch_app,
            Op::LoadProp {
                object: ch_a_this,
                name: link_back_sym,
            },
        );
        ch_app_w_link_v = w_link;
        let set_fn = emit(
            &mut m,
            b_ch_app,
            Op::LoadProp {
                object: w_link,
                name: set_sym,
            },
        );
        ch_set_link_iid = emit_inst(
            &mut m,
            b_ch_app,
            Op::Call {
                callee: set_fn,
                this: Some(w_link),
                args: vec![t],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, b_ch_app, Op::Return { value: None });
    }

    let odd_sink_iid: InstId;
    let (ch_render, b_ch_ren, ch_r_this, _) =
        add_static_method(&mut m, cid, "ch_render", FunctionKind::Function, 0);
    m.func_mut(ch_render).unwrap().name = render_sym;
    {
        let odd_v = emit(
            &mut m,
            b_ch_ren,
            Op::LoadProp {
                object: ch_r_this,
                name: odd_prop_sym,
            },
        );
        let print_fn = try_get_global(&mut m, b_ch_ren, "print");
        odd_sink_iid = emit_inst(
            &mut m,
            b_ch_ren,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![odd_v],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_ch_ren, Op::Return { value: None });
    }

    // `ParentComp`:
    // - `ctor`: `@Provide(even_name)` on `this.__chan` (init untainted `"clean"`),
    //   `@State` on `this.__linked` (init untainted `"clean"`).
    // - `initialRender`: constructs `new ChildComp(this, { linked: this.__linked })`,
    //   reads `this.chan -> print` AND `this.linked -> print`.
    let pa_w_chan_iid: InstId;
    let pa_w_chan_v: ValueId;
    let pa_w_link_iid: InstId;
    let pa_w_link_v: ValueId;
    let pa_store_link_iid: InstId;
    let pa_clean_v: ValueId;
    let pa_add_prov_iid: InstId;
    let (pa_ctor, b_pa_c, pa_c_this, _) =
        add_static_method(&mut m, cid, "ParentComp", FunctionKind::Constructor, 0);
    {
        let obs_ctor = try_get_global(&mut m, b_pa_c, "StateCell");
        let clean = load_string(&mut m, b_pa_c, "clean");
        pa_clean_v = clean;
        let s_chan = load_string(&mut m, b_pa_c, "chan");
        let w_chan = emit(
            &mut m,
            b_pa_c,
            Op::Call {
                callee: obs_ctor,
                this: None,
                args: vec![clean, pa_c_this, s_chan],
                kind: CallKind::New,
            },
        );
        pa_w_chan_v = w_chan;
        pa_w_chan_iid = match m.value(w_chan).unwrap().def {
            ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        emit_void(
            &mut m,
            b_pa_c,
            Op::StoreProp {
                object: pa_c_this,
                name: chan_back_sym,
                value: w_chan,
            },
        );
        let add_fn = emit(
            &mut m,
            b_pa_c,
            Op::LoadProp {
                object: pa_c_this,
                name: add_prov_sym,
            },
        );
        let k_even = load_string(&mut m, b_pa_c, &even_name);
        pa_add_prov_iid = emit_inst(
            &mut m,
            b_pa_c,
            Op::Call {
                callee: add_fn,
                this: Some(pa_c_this),
                args: vec![k_even, w_chan],
                kind: CallKind::Dynamic,
            },
        );

        let s_link = load_string(&mut m, b_pa_c, "linked");
        let w_link = emit(
            &mut m,
            b_pa_c,
            Op::Call {
                callee: obs_ctor,
                this: None,
                args: vec![clean, pa_c_this, s_link],
                kind: CallKind::New,
            },
        );
        pa_w_link_v = w_link;
        pa_w_link_iid = match m.value(w_link).unwrap().def {
            ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        pa_store_link_iid = emit_void(
            &mut m,
            b_pa_c,
            Op::StoreProp {
                object: pa_c_this,
                name: link_back_sym,
                value: w_link,
            },
        );
        emit_void(
            &mut m,
            b_pa_c,
            Op::Return {
                value: Some(pa_c_this),
            },
        );
    }

    let parent_provide_sink: InstId;
    let parent_link_sink: InstId;
    let (pa_render, b_pa_ren, pa_r_this, _) =
        add_static_method(&mut m, cid, "pa_render", FunctionKind::Function, 0);
    m.func_mut(pa_render).unwrap().name = render_sym;
    {
        let child_cls = emit(
            &mut m,
            b_pa_ren,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::Local,
            },
        );
        let params_obj = alloc_object(&mut m, b_pa_ren);
        let w_link = emit(
            &mut m,
            b_pa_ren,
            Op::LoadProp {
                object: pa_r_this,
                name: link_back_sym,
            },
        );
        emit_void(
            &mut m,
            b_pa_ren,
            Op::StoreProp {
                object: params_obj,
                name: link_prop_sym,
                value: w_link,
            },
        );
        let _ = emit(
            &mut m,
            b_pa_ren,
            Op::Call {
                callee: child_cls,
                this: None,
                args: vec![pa_r_this, params_obj],
                kind: CallKind::New,
            },
        );

        let print_fn = try_get_global(&mut m, b_pa_ren, "print");
        let chan_v = emit(
            &mut m,
            b_pa_ren,
            Op::LoadProp {
                object: pa_r_this,
                name: chan_prop_sym,
            },
        );
        parent_provide_sink = emit_inst(
            &mut m,
            b_pa_ren,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![chan_v],
                kind: CallKind::Direct,
            },
        );
        let link_v = emit(
            &mut m,
            b_pa_ren,
            Op::LoadProp {
                object: pa_r_this,
                name: link_prop_sym,
            },
        );
        parent_link_sink = emit_inst(
            &mut m,
            b_pa_ren,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![link_v],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_pa_ren, Op::Return { value: None });
    }

    let child_cls_iid: InstId;
    let parent_cls_iid: InstId;
    let (_, b_main, _, _) =
        add_static_method(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    {
        let view_pu = try_get_global(&mut m, b_main, "BaseView");
        let child_cls = define_class_in(
            &mut m,
            b_main,
            ch_ctor,
            Some(view_pu),
            &[("aboutToAppear", ch_appear), ("initialRender", ch_render)],
        );
        child_cls_iid = match m.value(child_cls).unwrap().def {
            ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        attach_reactive_bridge(&mut m, cid, b_main, child_cls, "chan", "__chan");
        attach_reactive_bridge(&mut m, cid, b_main, child_cls, "linked", "__linked");
        attach_reactive_bridge(&mut m, cid, b_main, child_cls, "oddVal", "__oddVal");
        emit_void(
            &mut m,
            b_main,
            Op::StoreModuleVar {
                index: 0,
                value: child_cls,
            },
        );

        let parent_cls = define_class_in(
            &mut m,
            b_main,
            pa_ctor,
            Some(view_pu),
            &[("initialRender", pa_render)],
        );
        parent_cls_iid = match m.value(parent_cls).unwrap().def {
            ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        attach_reactive_bridge(&mut m, cid, b_main, parent_cls, "chan", "__chan");
        attach_reactive_bridge(&mut m, cid, b_main, parent_cls, "linked", "__linked");
        emit_void(&mut m, b_main, Op::Return { value: None });
    }

    assert_valid_ir(&m);
    let ctx_even = erek_taint::reactive::context_sym(even_sym);
    let ctx_odd = erek_taint::reactive::context_sym(odd_sym);
    let model = crate::common::TestHostModel::new()
        .with_reactive_model(move |_m, _links, rm| {
            use erek_analysis::callgraph::reactive::ContextProvideSite;
            rm.wrapper_calls.insert(
                ch_w_chan_iid,
                crate::common::consume_wrapper_site(ch_ctor, even_sym),
            );
            rm.wrapper_calls.insert(
                ch_w_odd_iid,
                crate::common::consume_wrapper_site(ch_ctor, odd_sym),
            );
            rm.wrapper_calls.insert(
                ch_w_link_iid,
                crate::common::two_way_wrapper_site(ch_ctor, Some(ch_link_src_v)),
            );
            rm.wrapper_calls.insert(
                pa_w_chan_iid,
                crate::common::observed_wrapper_site(pa_ctor, Some(pa_clean_v)),
            );
            rm.wrapper_calls.insert(
                pa_w_link_iid,
                crate::common::observed_wrapper_site(pa_ctor, Some(pa_clean_v)),
            );
            let prov = ContextProvideSite {
                call_inst: pa_add_prov_iid,
                func: pa_ctor,
                alias: even_sym,
                value: pa_w_chan_v,
            };
            rm.provide_calls_by_inst.insert(pa_add_prov_iid, prov);
            rm.providers_by_alias
                .entry(even_sym)
                .or_default()
                .push(prov);
        })
        .with_taint(move |_ctx, idx| {
            idx.wrapper_sites.extend([
                ch_w_chan_iid,
                ch_w_odd_iid,
                ch_w_link_iid,
                pa_w_chan_iid,
                pa_w_link_iid,
            ]);
            idx.wrapper_val_sites.extend([
                ch_w_chan_v,
                ch_w_odd_v,
                ch_w_link_v,
                ch_app_w_link_v,
                pa_w_chan_v,
                pa_w_link_v,
            ]);
            idx.wrapper_init_args.insert(ch_w_link_iid, ch_link_src_v);
            idx.wrapper_init_args.insert(pa_w_chan_iid, pa_clean_v);
            idx.wrapper_init_args.insert(pa_w_link_iid, pa_clean_v);
            idx.bookkeeping_noop_calls.insert(pa_add_prov_iid);
            idx.synched_two_way_inits
                .push((ch_w_link_iid, ch_link_src_v));
            idx.wrapper_set_calls
                .insert(ch_set_link_iid, (ch_app_w_link_v, ch_t_val));
            idx.wrapper_owner_props.insert(
                pa_w_link_iid,
                vec![
                    (pa_store_link_iid, pa_c_this, link_back_sym),
                    (pa_store_link_iid, pa_c_this, link_prop_sym),
                ],
            );
            for prop in [chan_prop_sym, chan_back_sym] {
                idx.writable_channel_props
                    .insert((cid, Some(child_cls_iid), prop), vec![ctx_even]);
                idx.readable_channel_props
                    .insert((cid, Some(parent_cls_iid), prop), vec![ctx_even]);
            }
            for prop in [odd_prop_sym, odd_back_sym] {
                idx.readable_channel_props
                    .insert((cid, Some(child_cls_iid), prop), vec![ctx_odd]);
            }
            idx.channel_value_operands
                .push((ctx_even, ch_store_chan_iid, ch_t_val));
            idx.channel_global_readers.push((ctx_even, pa_render));
            idx.channel_global_readers.push((ctx_odd, ch_render));
        })
        .into_arc();

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "print".to_owned(),
        }],
        lifecycle_harness: true,
        platform_model: Some(model),
        ..TaintConfig::default()
    };
    let prepared = PreparedModule::borrowed(&m, &cfg);
    let report = run_taint_prepared(&prepared, &cfg);

    assert!(
        report.hits.iter().any(|h| h.call == parent_provide_sink),
        "Child `@Consume` write must flow back to Parent `@Provide` read: {:?}",
        report.hits
    );
    assert!(
        report.hits.iter().any(|h| h.call == parent_link_sink),
        "Child `@Link` `.set(TAINT)` must flow back to Parent `@State` read: {:?}",
        report.hits
    );
    assert!(
        !report.hits.iter().any(|h| h.call == odd_sink_iid),
        "adjacent `Sym(2k)` (`{even_name}`) must NEVER collide with `Sym(2k+1)` (`{odd_name}`): {:?}",
        report.hits
    );
}

/// `Gemini S3` / `Claude M3.2` & Part 1.2: `async function helper() { const box = { token: TAINT };
/// await Promise.reject(box); }` caught by `try { await helper(); } catch (e) { sink(e.token); }`,
/// plus incomplete `Phi` coroutine handle pairing on `Op::ResumeGenerator`.
#[test]
fn async_caught_promise_reject_rethrow_and_incomplete_coro_pairing_preserve_taint() {
    let mut m = mk_module();
    let cid = ClassId::new(0);
    let token_sym = intern(&mut m, "token");
    let reject_sym = intern(&mut m, "reject");

    // 1. `async helper()`: `gen = AsyncFunctionEnter`, `try { box = { token: TAINT };
    //    p = Promise.reject(box); AwaitUncaught(p); SuspendGenerator(gen, aw);
    //    res = ResumeGenerator(gen); if (GetResumeMode(gen) == 1) throw res; return AsyncResolve(gen, res); }
    //    catch (eh) { return AsyncReject(gen, eh); }`
    let (helper_fn, b_h_entry, _, _) =
        add_static_method(&mut m, cid, "asyncHelper", FunctionKind::Async, 0);
    let b_h_try = add_block(&mut m, helper_fn);
    let b_h_rethrow = add_block(&mut m, helper_fn);
    let b_h_norm = add_block(&mut m, helper_fn);
    let b_h_catch = add_block(&mut m, helper_fn);
    let h_exc = add_exception_param(&mut m, b_h_catch);
    add_try(
        &mut m,
        helper_fn,
        vec![b_h_try, b_h_rethrow],
        b_h_catch,
        h_exc,
    );

    let gen_h = emit(&mut m, b_h_entry, Op::AsyncFunctionEnter);
    emit_void(&mut m, b_h_entry, Op::Branch { dest: b_h_try });
    link(&mut m, b_h_entry, b_h_try);

    let res_h: ValueId;
    {
        let box_obj = alloc_object(&mut m, b_h_try);
        let t = try_get_global(&mut m, b_h_try, "TAINT");
        emit_void(
            &mut m,
            b_h_try,
            Op::StoreProp {
                object: box_obj,
                name: token_sym,
                value: t,
            },
        );
        let prom_cls = try_get_global(&mut m, b_h_try, "Promise");
        let rej_fn = emit(
            &mut m,
            b_h_try,
            Op::LoadProp {
                object: prom_cls,
                name: reject_sym,
            },
        );
        let rej_p = emit(
            &mut m,
            b_h_try,
            Op::Call {
                callee: rej_fn,
                this: Some(prom_cls),
                args: vec![box_obj],
                kind: CallKind::Dynamic,
            },
        );
        let aw = emit(
            &mut m,
            b_h_try,
            Op::AwaitUncaught {
                funcobj: gen_h,
                value: rej_p,
            },
        );
        let _ = emit(
            &mut m,
            b_h_try,
            Op::SuspendGenerator {
                genobj: gen_h,
                value: aw,
            },
        );
        res_h = emit(&mut m, b_h_try, Op::ResumeGenerator { genobj: gen_h });
        let mode = emit(&mut m, b_h_try, Op::GetResumeMode { genobj: gen_h });
        let one = load_number(&mut m, b_h_try, 1.0);
        let is_throw = emit(
            &mut m,
            b_h_try,
            Op::Compare {
                op: CmpOp::StrictEq,
                lhs: mode,
                rhs: one,
            },
        );
        emit_void(
            &mut m,
            b_h_try,
            Op::CondBranch {
                cond: is_throw,
                true_dest: b_h_rethrow,
                false_dest: b_h_norm,
            },
        );
        link(&mut m, b_h_try, b_h_rethrow);
        link(&mut m, b_h_try, b_h_norm);
    }
    emit_void(&mut m, b_h_rethrow, Op::Throw { value: res_h });
    emit_void(&mut m, b_h_rethrow, Op::Unreachable);
    {
        let resolved = emit(
            &mut m,
            b_h_norm,
            Op::AsyncResolve {
                funcobj: gen_h,
                value: res_h,
            },
        );
        emit_void(
            &mut m,
            b_h_norm,
            Op::Return {
                value: Some(resolved),
            },
        );
    }
    {
        let rejected = emit(
            &mut m,
            b_h_catch,
            Op::AsyncReject {
                funcobj: gen_h,
                value: h_exc,
            },
        );
        emit_void(
            &mut m,
            b_h_catch,
            Op::Return {
                value: Some(rejected),
            },
        );
    }

    // 2. `incompleteCoroDriver(flag)`: `Phi`-merged coroutine handle (`is_pairing_incomplete == true`).
    let sink_incomplete_coro: InstId;
    let (inc_fn, b_i_entry, _, inc_args) =
        add_static_method(&mut m, cid, "incompleteCoro", FunctionKind::Async, 1);
    let b_i_left = add_block(&mut m, inc_fn);
    let b_i_right = add_block(&mut m, inc_fn);
    let b_i_join = add_block(&mut m, inc_fn);
    {
        emit_void(
            &mut m,
            b_i_entry,
            Op::CondBranch {
                cond: inc_args[0],
                true_dest: b_i_left,
                false_dest: b_i_right,
            },
        );
        link(&mut m, b_i_entry, b_i_left);
        link(&mut m, b_i_entry, b_i_right);

        let g1 = emit(&mut m, b_i_left, Op::AsyncFunctionEnter);
        let t = try_get_global(&mut m, b_i_left, "TAINT");
        let _ = emit(
            &mut m,
            b_i_left,
            Op::SuspendGenerator {
                genobj: g1,
                value: t,
            },
        );
        emit_void(&mut m, b_i_left, Op::Branch { dest: b_i_join });
        link(&mut m, b_i_left, b_i_join);

        let g2 = emit(&mut m, b_i_right, Op::AsyncFunctionEnter);
        emit_void(&mut m, b_i_right, Op::Branch { dest: b_i_join });
        link(&mut m, b_i_right, b_i_join);

        let g_phi = emit(
            &mut m,
            b_i_join,
            Op::Phi {
                entries: vec![
                    (
                        Edge {
                            from: b_i_left,
                            kind: EdgeKind::Normal,
                        },
                        g1,
                    ),
                    (
                        Edge {
                            from: b_i_right,
                            kind: EdgeKind::Normal,
                        },
                        g2,
                    ),
                ],
            },
        );
        let resumed = emit(&mut m, b_i_join, Op::ResumeGenerator { genobj: g_phi });
        let print_fn = try_get_global(&mut m, b_i_join, "print");
        sink_incomplete_coro = emit_inst(
            &mut m,
            b_i_join,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![resumed],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_i_join, Op::Return { value: None });
    }

    // 3. `caller` (`func_main_0`): `try { await asyncHelper(); } catch (e) { print(e.token); }` + `incompleteCoro`.
    let sink_caught_reject: InstId;
    let (caller_fn, b_c_entry, _, _) =
        add_static_method(&mut m, cid, "func_main_0", FunctionKind::Async, 0);
    let b_c_try = add_block(&mut m, caller_fn);
    let b_c_rethrow = add_block(&mut m, caller_fn);
    let b_c_after = add_block(&mut m, caller_fn);
    let b_c_catch = add_block(&mut m, caller_fn);
    let c_exc = add_exception_param(&mut m, b_c_catch);
    add_try(
        &mut m,
        caller_fn,
        vec![b_c_try, b_c_rethrow],
        b_c_catch,
        c_exc,
    );

    let gen_c = emit(&mut m, b_c_entry, Op::AsyncFunctionEnter);
    emit_void(&mut m, b_c_entry, Op::Branch { dest: b_c_try });
    link(&mut m, b_c_entry, b_c_try);

    let res_c: ValueId;
    {
        let h_ref = load_method_ref(&mut m, b_c_try, helper_fn);
        let p = emit(
            &mut m,
            b_c_try,
            Op::Call {
                callee: h_ref,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        let aw = emit(
            &mut m,
            b_c_try,
            Op::AwaitUncaught {
                funcobj: gen_c,
                value: p,
            },
        );
        let _ = emit(
            &mut m,
            b_c_try,
            Op::SuspendGenerator {
                genobj: gen_c,
                value: aw,
            },
        );
        res_c = emit(&mut m, b_c_try, Op::ResumeGenerator { genobj: gen_c });
        let mode = emit(&mut m, b_c_try, Op::GetResumeMode { genobj: gen_c });
        let one = load_number(&mut m, b_c_try, 1.0);
        let is_throw = emit(
            &mut m,
            b_c_try,
            Op::Compare {
                op: CmpOp::StrictEq,
                lhs: mode,
                rhs: one,
            },
        );
        emit_void(
            &mut m,
            b_c_try,
            Op::CondBranch {
                cond: is_throw,
                true_dest: b_c_rethrow,
                false_dest: b_c_after,
            },
        );
        link(&mut m, b_c_try, b_c_rethrow);
        link(&mut m, b_c_try, b_c_after);
    }
    emit_void(&mut m, b_c_rethrow, Op::Throw { value: res_c });
    emit_void(&mut m, b_c_rethrow, Op::Unreachable);
    {
        let tok = emit(
            &mut m,
            b_c_catch,
            Op::LoadProp {
                object: c_exc,
                name: token_sym,
            },
        );
        let print_fn = try_get_global(&mut m, b_c_catch, "print");
        sink_caught_reject = emit_inst(
            &mut m,
            b_c_catch,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![tok],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_c_catch, Op::Branch { dest: b_c_after });
        link(&mut m, b_c_catch, b_c_after);
    }
    {
        let inc_ref = load_method_ref(&mut m, b_c_after, inc_fn);
        let flag = load_number(&mut m, b_c_after, 1.0);
        let _ = emit(
            &mut m,
            b_c_after,
            Op::Call {
                callee: inc_ref,
                this: None,
                args: vec![flag],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_c_after, Op::Return { value: None });
    }

    assert_valid_ir(&m);
    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "print".to_owned(),
        }],
        ..TaintConfig::default()
    };
    let prepared = PreparedModule::borrowed(&m, &cfg);
    let report = run_taint_prepared(&prepared, &cfg);
    assert!(
        report.hits.iter().any(|h| h.call == sink_caught_reject),
        "caught `await Promise.reject(box)` must propagate `box.token` to `catch (e) {{ print(e.token) }}`: {:?}",
        report.hits
    );
    assert!(
        report.hits.iter().any(|h| h.call == sink_incomplete_coro),
        "incomplete `Phi`-handle `ResumeGenerator` must preserve suspended taint: {:?}",
        report.hits
    );
}

/// `Gemini S9`: `const out = unknownNativeTransform(shared); sink(out);` where `seedShared()`
/// writes `shared.token = TAINT` and `leak()` never reads `.token` directly.
#[test]
fn unmodeled_native_identity_call_preserves_heap_prop_without_direct_load() {
    let mut m = mk_module();
    let cid = ClassId::new(0);
    let token_sym = intern(&mut m, "token");

    let (seed_fn, b_seed, _, _) =
        add_static_method(&mut m, cid, "seedShared", FunctionKind::Function, 0);
    {
        let shared = emit(
            &mut m,
            b_seed,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::Local,
            },
        );
        let t = try_get_global(&mut m, b_seed, "TAINT");
        emit_void(
            &mut m,
            b_seed,
            Op::StoreProp {
                object: shared,
                name: token_sym,
                value: t,
            },
        );
        emit_void(&mut m, b_seed, Op::Return { value: None });
    }

    let sink_iid: InstId;
    let (leak_fn, b_leak, _, _) = add_static_method(&mut m, cid, "leak", FunctionKind::Function, 0);
    {
        let shared = emit(
            &mut m,
            b_leak,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::Local,
            },
        );
        let native_fn = try_get_global(&mut m, b_leak, "unknownNativeTransform");
        let out_v = emit(
            &mut m,
            b_leak,
            Op::Call {
                callee: native_fn,
                this: None,
                args: vec![shared],
                kind: CallKind::Direct,
            },
        );
        let print_fn = try_get_global(&mut m, b_leak, "print");
        sink_iid = emit_inst(
            &mut m,
            b_leak,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![out_v],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_leak, Op::Return { value: None });
    }

    let (_, b_main, _, _) =
        add_static_method(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    {
        let shared = alloc_object(&mut m, b_main);
        emit_void(
            &mut m,
            b_main,
            Op::StoreModuleVar {
                index: 0,
                value: shared,
            },
        );
        let s_ref = load_method_ref(&mut m, b_main, seed_fn);
        let _ = emit(
            &mut m,
            b_main,
            Op::Call {
                callee: s_ref,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        let l_ref = load_method_ref(&mut m, b_main, leak_fn);
        let _ = emit(
            &mut m,
            b_main,
            Op::Call {
                callee: l_ref,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_main, Op::Return { value: None });
    }

    assert_valid_ir(&m);
    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "print".to_owned(),
        }],
        ..TaintConfig::default()
    };
    let prepared = PreparedModule::borrowed(&m, &cfg);
    let report = run_taint_prepared(&prepared, &cfg);
    assert!(
        report.hits.iter().any(|h| h.call == sink_iid),
        "`unknownNativeTransform(shared) -> print(out)` must retain `Heap(shared).token`: {:?}",
        report.hits
    );
}

/// `Claude H3` / `Gemini S1`: `o.secret = source(); for (let i = "secret"; cond; i++) { sink(o[i]); }`
/// classifies `i = Phi("secret", i + 1)` as `FieldKey::AnyDynamic` (never `AnyIndex`) and hits `sink`.
#[test]
fn for_loop_non_numeric_string_seed_induction_phi_hits_named_prop_sink() {
    let mut m = mk_module();
    let cid = ClassId::new(0);
    let secret_sym = intern(&mut m, "secret");

    let (fn_id, b_entry, _, args) =
        add_static_method(&mut m, cid, "func_main_0", FunctionKind::Function, 1);
    let b_head = add_block(&mut m, fn_id);
    let b_body = add_block(&mut m, fn_id);
    let b_exit = add_block(&mut m, fn_id);

    let obj = alloc_object(&mut m, b_entry);
    let t = try_get_global(&mut m, b_entry, "TAINT");
    emit_void(
        &mut m,
        b_entry,
        Op::StoreProp {
            object: obj,
            name: secret_sym,
            value: t,
        },
    );
    let init_i = load_string(&mut m, b_entry, "secret");
    emit_void(&mut m, b_entry, Op::Branch { dest: b_head });
    link(&mut m, b_entry, b_head);
    // Reserve backedge pred before building `Phi`.
    link(&mut m, b_body, b_head);

    let i_next_placeholder = load_number(&mut m, b_body, 1.0);
    let i_phi = emit(
        &mut m,
        b_head,
        Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: b_entry,
                        kind: EdgeKind::Normal,
                    },
                    init_i,
                ),
                (
                    Edge {
                        from: b_body,
                        kind: EdgeKind::Normal,
                    },
                    i_next_placeholder,
                ),
            ],
        },
    );
    emit_void(
        &mut m,
        b_head,
        Op::CondBranch {
            cond: args[0],
            true_dest: b_body,
            false_dest: b_exit,
        },
    );
    link(&mut m, b_head, b_body);
    link(&mut m, b_head, b_exit);

    let loaded = emit(
        &mut m,
        b_body,
        Op::LoadPropDyn {
            object: obj,
            key: i_phi,
        },
    );
    let print_fn = try_get_global(&mut m, b_body, "print");
    let sink_iid = emit_inst(
        &mut m,
        b_body,
        Op::Call {
            callee: print_fn,
            this: None,
            args: vec![loaded],
            kind: CallKind::Direct,
        },
    );
    let i_next = add(&mut m, b_body, i_phi, i_next_placeholder);
    // Patch the backedge `Phi` incoming value to `i_next = i_phi + 1`!
    let phi_iid = match m.value(i_phi).unwrap().def {
        ValueDef::Inst(iid) => iid,
        _ => unreachable!(),
    };
    if let Op::Phi { entries } = &mut m.inst_mut(phi_iid).unwrap().op {
        entries[1].1 = i_next;
    }
    emit_void(&mut m, b_body, Op::Branch { dest: b_head });
    emit_void(&mut m, b_exit, Op::Return { value: None });

    assert_valid_ir(&m);
    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "print".to_owned(),
        }],
        ..TaintConfig::default()
    };
    let prepared = PreparedModule::borrowed(&m, &cfg);
    let report = run_taint_prepared(&prepared, &cfg);
    assert!(
        report.hits.iter().any(|h| h.call == sink_iid),
        "`for (let i = \"secret\"; cond; i++) {{ print(o[i]); }}` must hit sink: {:?}",
        report.hits
    );
}

/// Part 4 (`uncaught_observer_cone`): 3-frame uncaught throw (`A -> B -> C` where `A` has
/// `try/catch` and `C` throws `TAINT`) hits `sink`, whereas `harness -> B_nc -> C_nc` with
/// zero `try/catch` anywhere reports `has_uncaught_exit_observers == false`.
#[test]
fn uncaught_observer_cone_routes_three_frame_catch_and_prunes_catchless_harness_tree() {
    let mut m = mk_module();
    let cid = ClassId::new(0);
    let render_sym = intern(&mut m, "initialRender");

    // 1. Catching chain `compA_render (try/catch) -> midB -> leafC (throw TAINT)`.
    let (leaf_c, b_lc, _, _) = add_static_method(&mut m, cid, "leafC", FunctionKind::Function, 0);
    {
        let t = try_get_global(&mut m, b_lc, "TAINT");
        emit_void(&mut m, b_lc, Op::Throw { value: t });
        emit_void(&mut m, b_lc, Op::Unreachable);
    }
    let (mid_b, b_mb, _, _) = add_static_method(&mut m, cid, "midB", FunctionKind::Function, 0);
    {
        let lc_ref = load_method_ref(&mut m, b_mb, leaf_c);
        let _ = emit(
            &mut m,
            b_mb,
            Op::Call {
                callee: lc_ref,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_mb, Op::Return { value: None });
    }

    let (ca_ctor, b_ca_c, ca_this, _) =
        add_static_method(&mut m, cid, "CatchComp", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        b_ca_c,
        Op::Return {
            value: Some(ca_this),
        },
    );
    let catch_sink_iid: InstId;
    let (ca_render, b_ca_try, _, _) =
        add_static_method(&mut m, cid, "ca_render", FunctionKind::Function, 0);
    m.func_mut(ca_render).unwrap().name = render_sym;
    let b_ca_catch = add_block(&mut m, ca_render);
    let b_ca_done = add_block(&mut m, ca_render);
    let ca_exc = add_exception_param(&mut m, b_ca_catch);
    add_try(&mut m, ca_render, vec![b_ca_try], b_ca_catch, ca_exc);
    {
        let mb_ref = load_method_ref(&mut m, b_ca_try, mid_b);
        let _ = emit(
            &mut m,
            b_ca_try,
            Op::Call {
                callee: mb_ref,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_ca_try, Op::Branch { dest: b_ca_done });
        link(&mut m, b_ca_try, b_ca_done);

        let print_fn = try_get_global(&mut m, b_ca_catch, "print");
        catch_sink_iid = emit_inst(
            &mut m,
            b_ca_catch,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![ca_exc],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_ca_catch, Op::Branch { dest: b_ca_done });
        link(&mut m, b_ca_catch, b_ca_done);
        emit_void(&mut m, b_ca_done, Op::Return { value: None });
    }

    // 2. Catchless chain `NoCatchComp::initialRender -> midNoCatch -> leafNoCatch`.
    let (leaf_nc, b_lnc, _, _) =
        add_static_method(&mut m, cid, "leafNoCatch", FunctionKind::Function, 0);
    emit_void(&mut m, b_lnc, Op::Return { value: None });
    let (mid_nc, b_mnc, _, _) =
        add_static_method(&mut m, cid, "midNoCatch", FunctionKind::Function, 0);
    {
        let lnc_ref = load_method_ref(&mut m, b_mnc, leaf_nc);
        let _ = emit(
            &mut m,
            b_mnc,
            Op::Call {
                callee: lnc_ref,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_mnc, Op::Return { value: None });
    }
    let (nc_ctor, b_nc_c, nc_this, _) =
        add_static_method(&mut m, cid, "NoCatchComp", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        b_nc_c,
        Op::Return {
            value: Some(nc_this),
        },
    );
    let (nc_render, b_nc_ren, _, _) =
        add_static_method(&mut m, cid, "nc_render", FunctionKind::Function, 0);
    m.func_mut(nc_render).unwrap().name = render_sym;
    {
        let mnc_ref = load_method_ref(&mut m, b_nc_ren, mid_nc);
        let _ = emit(
            &mut m,
            b_nc_ren,
            Op::Call {
                callee: mnc_ref,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_nc_ren, Op::Return { value: None });
    }

    let (_, b_main, _, _) =
        add_static_method(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    {
        let view_pu = try_get_global(&mut m, b_main, "BaseView");
        let _ = define_class_in(
            &mut m,
            b_main,
            ca_ctor,
            Some(view_pu),
            &[("initialRender", ca_render)],
        );
        let _ = define_class_in(
            &mut m,
            b_main,
            nc_ctor,
            Some(view_pu),
            &[("initialRender", nc_render)],
        );
        emit_void(&mut m, b_main, Op::Return { value: None });
    }

    assert_valid_ir(&m);
    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "print".to_owned(),
        }],
        lifecycle_harness: true,
        platform_model: Some(crate::common::TestHostModel::arc()),
        ..TaintConfig::default()
    };
    let prepared = PreparedModule::borrowed(&m, &cfg);
    let report = run_taint_prepared(&prepared, &cfg);
    assert!(
        report.hits.iter().any(|h| h.call == catch_sink_iid),
        "3-frame uncaught throw `ca_render -> midB -> leafC` must hit catch sink: {:?}",
        report.hits
    );

    let work_mod = prepared.module();
    let links = prepared.links().clone();
    let cg = erek_analysis::callgraph::CallGraph::build_with_links(work_mod, &links);
    let hfid = prepared.harness().and_then(|h| h.func);
    let reg = SummaryRegistry::with_builtins();
    let prob = TaintProblem::new_with_harness(
        work_mod,
        links,
        &cg,
        Oracle::Rung0(erek_analysis::dataflow::heap::Rung0AliasOracle::new(
            work_mod,
        )),
        &reg,
        &cfg,
        hfid,
    );
    assert!(prob.has_uncaught_exit_observers(mid_b));
    assert!(prob.has_uncaught_exit_observers(leaf_c));
    assert!(!prob.has_uncaught_exit_observers(nc_render));
    assert!(!prob.has_uncaught_exit_observers(mid_nc));
    assert!(!prob.has_uncaught_exit_observers(leaf_nc));
}
