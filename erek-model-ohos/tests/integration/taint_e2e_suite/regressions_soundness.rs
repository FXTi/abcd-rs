//! Blind-review `AppStorage` & `#105` `hilog` narrow-escape regressions.

mod blind_review_ohos {
    use crate::taint_ohos_e2e::taint_common::{
        add, add_block, add_exception_param, add_param, add_try, alloc_array, alloc_object, emit,
        emit_void, intern, link, load_number, load_string, mk_module, push_const, try_get_global,
    };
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

    #[test]
    fn app_storage_scalar_and_post_store_heap_cross_harness_and_non_view_not_hijacked() {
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
        let (ca_appear, b_ca_app, _, _) =
            add_static_method(&mut m, cid, "aboutToAppear", FunctionKind::Function, 0);
        {
            let app_st = try_get_global(&mut m, b_ca_app, "AppStorage");
            let t = try_get_global(&mut m, b_ca_app, "TAINT");
            let k_scalar = load_string(&mut m, b_ca_app, "tokScalar");
            let _ = call_member(&mut m, b_ca_app, app_st, set_oc_sym, vec![k_scalar, t]);
            let box_obj = alloc_object(&mut m, b_ca_app);
            let k_obj = load_string(&mut m, b_ca_app, "tokObj");
            let _ = call_member(&mut m, b_ca_app, app_st, set_oc_sym, vec![k_obj, box_obj]);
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
            let app_st = try_get_global(&mut m, b_cb_ren, "AppStorage");
            let k_scalar = load_string(&mut m, b_cb_ren, "tokScalar");
            let v_scalar = call_member(&mut m, b_cb_ren, app_st, get_sym, vec![k_scalar]);
            sink_scalar = emit_print_sink(&mut m, b_cb_ren, v_scalar);

            let k_obj = load_string(&mut m, b_cb_ren, "tokObj");
            let v_obj = call_member(&mut m, b_cb_ren, app_st, get_sym, vec![k_obj]);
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
            let view_pu = try_get_global(&mut m, b_main, "ViewPU");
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
            platform_model: Some(erek_model_ohos::ohos_platform_model()),
            ..TaintConfig::default()
        };
        let prepared = PreparedModule::borrowed(&m, &cfg);
        let report = run_taint_prepared(&prepared, &cfg);
        assert!(report.hits.iter().any(|h| h.call == sink_scalar));
        assert!(report.hits.iter().any(|h| h.call == sink_obj));
        assert!(
            !report.hits.iter().any(|h| h.call == sink_non_view_decoy),
            "non-ViewPU `addProvidedVar` must not hijack `@Provide` channel: {:?}",
            report.hits
        );
    }
}

mod issue105_hilog_narrow_escape {
    use crate::taint_ohos_e2e::taint_common::*;
    use erek_ir::consts::Const;
    use erek_ir::function::FunctionData;
    use erek_ir::module::{
        ClassData, EsModule, ExportDecl, FunctionKind, ImportDecl, ModuleRequest,
    };
    use erek_ir::op::{DefineClassData, MemberAttrs, ModuleVarKind};
    use erek_ir::{
        CallKind, ClassId, Edge, EdgeKind, FuncId, InstId, LexEnvKind, LitMethodKind, Modifiers,
        Module, Op, UnOp, ValueId,
    };
    use erek_taint::summary::{Endpoint, Summary};
    use erek_taint::{
        PreparedModule, SinkSpec, SourceSpec, TaintConfig, run_taint, run_taint_prepared,
    };

    fn cfg_at_rung(rung: u8) -> TaintConfig {
        TaintConfig {
            sources: vec![SourceSpec::FunctionParams {
                name: "func_main_0".to_owned(),
                params: None,
            }],
            sinks: vec![SinkSpec::Call {
                name: "print".to_owned(),
            }],
            builtin_summaries: false,
            alias_rung: rung,
            platform_model: Some(erek_model_ohos::ohos_platform_model()),
            ..TaintConfig::default()
        }
    }

    fn emit_print_sink(m: &mut Module, b: erek_ir::BlockId, arg: ValueId) -> InstId {
        let p = try_get_global(m, b, "print");
        push_inst(
            m,
            b,
            Op::Call {
                callee: p,
                this: None,
                args: vec![arg],
                kind: CallKind::Dynamic,
            },
        )
    }

    fn add_esm_record(m: &mut Module, desc: &str, esm: EsModule) -> ClassId {
        let cid = ClassId::new(m.classes.len() as u32);
        let dsym = m.sym.intern(desc);
        let mut cls = ClassData::new(dsym, dsym);
        cls.role = if desc == "L_GLOBAL;" {
            erek_ir::ClassRole::Global
        } else {
            erek_ir::ClassRole::ModuleRecord
        };
        m.classes.push(cls);
        m.add_module_record(erek_ir::ModuleRecord {
            name: dsym,
            owner_class: Some(cid),
            entry_func: None,
            kind: erek_ir::ModuleRecordKind::Esm(esm),
        });
        cid
    }

    fn add_static_fn_in(m: &mut Module, cid: ClassId, name: &str, kind: FunctionKind) -> FuncId {
        let nsym = m.sym.intern(name);
        let fid = FuncId::new(m.functions.len() as u32);
        let mut fd = FunctionData::new(cid, nsym, kind);
        fd.modifiers = Modifiers::STATIC;
        if name == "func_main_0" {
            fd.role = erek_ir::FuncRole::ModuleInit;
        }
        m.functions.push(fd);
        m.classes[cid.index()].methods.push(fid);
        add_block(m, fid);
        fid
    }

    #[test]
    fn p3_taint_4d_narrow_ext_void_custom_storage_escapes_while_hilog_does_not() {
        let mut m = Module::new();
        let sym_storage_req = m.sym.intern("@my/customStorage");
        let sym_hilog_req = m.sym.intern("@ohos.hilog");
        let sym_default = m.sym.intern("default");
        let sym_storage = m.sym.intern("customStorage");
        let sym_hilog = m.sym.intern("hilog");
        let sym_put = m.sym.intern("putSync");
        let sym_get = m.sym.intern("getSync");
        let sym_info = m.sym.intern("info");
        let sym_secret = m.sym.intern("secret");
        let sym_logged_only = m.sym.intern("loggedOnly");
        let sym_helper_req = m.sym.intern("./helper");
        let sym_read_back = m.sym.intern("readBack");

        let helper_cid = add_esm_record(
            &mut m,
            "Lhelper;",
            EsModule {
                imports: vec![ImportDecl::Regular {
                    local_name: sym_storage,
                    import_name: sym_default,
                    module_request: sym_storage_req,
                }],
                exports: vec![ExportDecl::Local {
                    export_name: sym_read_back,
                    local_name: sym_read_back,
                }],
                module_requests: vec![ModuleRequest {
                    specifier: sym_storage_req,
                    lazy: false,
                }],
            },
        );
        let entry_cid = add_esm_record(
            &mut m,
            "Lentry;",
            EsModule {
                imports: vec![
                    ImportDecl::Regular {
                        local_name: sym_storage,
                        import_name: sym_default,
                        module_request: sym_storage_req,
                    },
                    ImportDecl::Regular {
                        local_name: sym_hilog,
                        import_name: sym_default,
                        module_request: sym_hilog_req,
                    },
                    ImportDecl::Regular {
                        local_name: sym_read_back,
                        import_name: sym_read_back,
                        module_request: sym_helper_req,
                    },
                ],
                exports: vec![],
                module_requests: vec![
                    ModuleRequest {
                        specifier: sym_storage_req,
                        lazy: false,
                    },
                    ModuleRequest {
                        specifier: sym_hilog_req,
                        lazy: false,
                    },
                    ModuleRequest {
                        specifier: sym_helper_req,
                        lazy: false,
                    },
                ],
            },
        );

        let read_back_fn =
            add_static_fn_in(&mut m, helper_cid, "readBackBody", FunctionKind::Function);
        let sink_stored;
        let sink_logged_only;
        {
            let b = entry_of(&m, read_back_fn);
            for i in 0..3 {
                add_param(&mut m, read_back_fn, i);
            }
            let st = emit(
                &mut m,
                b,
                Op::LoadModuleVar {
                    index: 0,
                    kind: ModuleVarKind::External,
                },
            );
            let get_fn = emit(
                &mut m,
                b,
                Op::LoadProp {
                    object: st,
                    name: sym_get,
                },
            );
            let key = load_string(&mut m, b, "k");
            let got = emit(
                &mut m,
                b,
                Op::Call {
                    callee: get_fn,
                    this: Some(st),
                    args: vec![key],
                    kind: CallKind::Dynamic,
                },
            );
            let v_sec = emit(
                &mut m,
                b,
                Op::LoadProp {
                    object: got,
                    name: sym_secret,
                },
            );
            let v_log = emit(
                &mut m,
                b,
                Op::LoadProp {
                    object: got,
                    name: sym_logged_only,
                },
            );
            sink_stored = emit_print_sink(&mut m, b, v_sec);
            sink_logged_only = emit_print_sink(&mut m, b, v_log);
            emit_void(&mut m, b, Op::Return { value: None });
        }

        let helper_main =
            add_static_fn_in(&mut m, helper_cid, "func_main_0", FunctionKind::Function);
        {
            let b = entry_of(&m, helper_main);
            let fref = load_method_ref(&mut m, b, read_back_fn);
            emit_void(
                &mut m,
                b,
                Op::StoreModuleVar {
                    index: 0,
                    value: fref,
                },
            );
            emit_void(&mut m, b, Op::Return { value: None });
        }

        let store_worker =
            add_static_fn_in(&mut m, entry_cid, "storeWorker", FunctionKind::Function);
        {
            let b = entry_of(&m, store_worker);
            for i in 0..3 {
                add_param(&mut m, store_worker, i);
            }
            let src = add_param(&mut m, store_worker, 3);

            // `stored_box` passed to `customStorage.putSync("k", stored_box)` (unused result!).
            let stored_box = alloc_object(&mut m, b);
            emit_void(
                &mut m,
                b,
                Op::StoreProp {
                    object: stored_box,
                    name: sym_secret,
                    value: src,
                },
            );
            let st = emit(
                &mut m,
                b,
                Op::LoadModuleVar {
                    index: 0,
                    kind: ModuleVarKind::External,
                },
            );
            let put_fn = emit(
                &mut m,
                b,
                Op::LoadProp {
                    object: st,
                    name: sym_put,
                },
            );
            let k_str = load_string(&mut m, b, "k");
            let _unused = emit(
                &mut m,
                b,
                Op::Call {
                    callee: put_fn,
                    this: Some(st),
                    args: vec![k_str, stored_box],
                    kind: CallKind::Dynamic,
                },
            );

            // `logged_box` passed ONLY to `@ohos.hilog.info(...)` (non-escaping logging sink!).
            let logged_box = alloc_object(&mut m, b);
            emit_void(
                &mut m,
                b,
                Op::StoreProp {
                    object: logged_box,
                    name: sym_logged_only,
                    value: src,
                },
            );
            let hl = emit(
                &mut m,
                b,
                Op::LoadModuleVar {
                    index: 1,
                    kind: ModuleVarKind::External,
                },
            );
            let info_fn = emit(
                &mut m,
                b,
                Op::LoadProp {
                    object: hl,
                    name: sym_info,
                },
            );
            let dom = load_number(&mut m, b, 0.0);
            let tag = load_string(&mut m, b, "tag");
            let _unused_log = emit(
                &mut m,
                b,
                Op::Call {
                    callee: info_fn,
                    this: Some(hl),
                    args: vec![dom, tag, logged_box],
                    kind: CallKind::Dynamic,
                },
            );
            emit_void(&mut m, b, Op::Return { value: None });
        }

        let entry_main = add_static_fn_in(&mut m, entry_cid, "func_main_0", FunctionKind::Function);
        {
            let b = entry_of(&m, entry_main);
            let src = try_get_global(&mut m, b, "SECRET_TOKEN");
            let sw_ref = load_method_ref(&mut m, b, store_worker);
            let _ = emit(
                &mut m,
                b,
                Op::Call {
                    callee: sw_ref,
                    this: None,
                    args: vec![src],
                    kind: CallKind::Direct,
                },
            );
            let rb = emit(
                &mut m,
                b,
                Op::LoadModuleVar {
                    index: 2,
                    kind: ModuleVarKind::External,
                },
            );
            let _ = emit(
                &mut m,
                b,
                Op::Call {
                    callee: rb,
                    this: None,
                    args: vec![],
                    kind: CallKind::Dynamic,
                },
            );
            emit_void(&mut m, b, Op::Return { value: None });
        }

        let cfg = TaintConfig {
            sources: vec![SourceSpec::GlobalLoad {
                name: "SECRET_TOKEN".to_owned(),
            }],
            sinks: vec![SinkSpec::Call {
                name: "print".to_owned(),
            }],
            builtin_summaries: false,
            alias_rung: 2,
            platform_model: Some(erek_model_ohos::ohos_platform_model()),
            ..TaintConfig::default()
        };
        let report = crate::taint_ohos_e2e::ohos_run_taint(&m, &cfg);
        let hit_calls: Vec<_> = report.hits.iter().map(|h| h.call).collect();
        assert!(
            hit_calls.contains(&sink_stored),
            "Rung 2: unmodeled external void call `customStorage.putSync` must escape `stored_box`: {hit_calls:?}"
        );
        assert!(
            !hit_calls.contains(&sink_logged_only),
            "Rung 2: `@ohos.hilog.info` must NOT mark `logged_box` as escaped into `customStorage`: {hit_calls:?}"
        );
    }
}
