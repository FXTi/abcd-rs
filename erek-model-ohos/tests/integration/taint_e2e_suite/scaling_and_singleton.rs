//! Multi-record OHOS exported singleton harness scoping & upward observability test.

use crate::taint_ohos_e2e::taint_common::{
    add_block, add_param, alloc_object, emit, emit_void, intern, load_string, mk_module,
    push_const, try_get_global,
};
use erek_ir::consts::Const;
use erek_ir::module::Modifiers;
use erek_ir::{
    BlockId, CallKind, ClassId, DefineClassData, FuncId, FunctionKind, InstId, LitMethodKind,
    MemberAttrs, Module, ModuleVarKind, Op, ValueId,
};
use erek_taint::{
    Fact, PreparedModule, SinkSpec, SourceSpec, TaintBase, TaintConfig, UNCAUGHT_EXCEPTION_VALUE,
    run_taint_prepared_full,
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
        def: erek_ir::ValueDef::Const(cid),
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
        erek_ir::ValueDef::Inst(iid) => iid,
        _ => unreachable!(),
    }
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
    let prop_sym = intern(m, prop_name);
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
                args: Vec::new(),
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
    let key = load_string(m, b_main, prop_name);
    let g_ref = load_method_ref(m, b_main, getter_fid);
    let s_ref = load_method_ref(m, b_main, setter_fid);
    let false_c = push_const(m, Const::Bool(false));
    let set_name_val = emit(m, b_main, Op::LoadConst(false_c));
    let _ = prop_sym;
    let _ = emit(
        m,
        b_main,
        Op::DefineGetterSetterByValue {
            obj: proto,
            key,
            getter: g_ref,
            setter: s_ref,
            set_name: set_name_val,
        },
    );
}

#[test]
fn multi_record_ohos_exported_singleton_scopes_harness_and_upward_observability() {
    use erek_analysis::dataflow::heap::FieldKey;
    use erek_ir::module::{ClassData, EsModule, ExportDecl, ImportDecl, ModuleRequest};

    let mut m = Module::new();
    let add_esm_record = |m: &mut Module, desc: &str, esm: EsModule| -> ClassId {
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

    let sym_s = m.sym.intern("S");
    let sym_d = m.sym.intern("D");
    let req_comp_a = m.sym.intern("./compA");
    let secret_sym = m.sym.intern("secret");
    let dead_sym = m.sym.intern("deadProp");

    // Record 0 (`LcompA;`): exports `S` (slot 0).
    let cid_a = add_esm_record(
        &mut m,
        "LcompA;",
        EsModule {
            imports: vec![],
            exports: vec![ExportDecl::Local {
                export_name: sym_s,
                local_name: sym_s,
            }],
            module_requests: vec![],
        },
    );
    // Record 1 (`LcompB;`): imports `{ S } from './compA'` (External slot 0).
    let cid_b = add_esm_record(
        &mut m,
        "LcompB;",
        EsModule {
            imports: vec![ImportDecl::Regular {
                module_request: req_comp_a,
                import_name: sym_s,
                local_name: sym_s,
            }],
            exports: vec![],
            module_requests: vec![ModuleRequest {
                specifier: req_comp_a,
                lazy: false,
            }],
        },
    );
    // Record 2 (`LcompC;`): unrelated module (does NOT import `S` or `D`), has `arr[idx] -> print`.
    let cid_c = add_esm_record(
        &mut m,
        "LcompC;",
        EsModule {
            imports: vec![],
            exports: vec![],
            module_requests: vec![],
        },
    );
    // Record 3 (`LcompD;`): unrelated module exporting `D` (slot 0, not imported by `CompC`).
    let cid_d = add_esm_record(
        &mut m,
        "LcompD;",
        EsModule {
            imports: vec![],
            exports: vec![ExportDecl::Local {
                export_name: sym_d,
                local_name: sym_d,
            }],
            module_requests: vec![],
        },
    );

    // --- Record 0 (`CompA`) ---
    let (ca_ctor, b_ca_ctor, ca_c_this, _) =
        add_static_method(&mut m, cid_a, "CompA", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        b_ca_ctor,
        Op::Return {
            value: Some(ca_c_this),
        },
    );

    let (seed_a_fn, b_seed_a, _, _) =
        add_static_method(&mut m, cid_a, "seedSingletonA", FunctionKind::Function, 0);
    {
        let s_obj = emit(
            &mut m,
            b_seed_a,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::Local,
            },
        );
        let t = try_get_global(&mut m, b_seed_a, "TAINT");
        emit_void(
            &mut m,
            b_seed_a,
            Op::StoreProp {
                object: s_obj,
                name: secret_sym,
                value: t,
            },
        );
        emit_void(
            &mut m,
            b_seed_a,
            Op::StoreProp {
                object: s_obj,
                name: dead_sym,
                value: t,
            },
        );
        emit_void(&mut m, b_seed_a, Op::Return { value: None });
    }

    let after_seed_a_iid: InstId;
    let (ca_appear, b_ca_appear, ca_a_this, _) =
        add_static_method(&mut m, cid_a, "aboutToAppear_a", FunctionKind::Function, 0);
    let appear_sym = intern(&mut m, "aboutToAppear");
    m.func_mut(ca_appear).unwrap().name = appear_sym;
    {
        let seed_ref = load_method_ref(&mut m, b_ca_appear, seed_a_fn);
        let _ = emit(
            &mut m,
            b_ca_appear,
            Op::Call {
                callee: seed_ref,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        let marker = emit(&mut m, b_ca_appear, Op::Mov { src: ca_a_this });
        after_seed_a_iid = match m.value(marker).unwrap().def {
            erek_ir::ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        emit_void(&mut m, b_ca_appear, Op::Return { value: None });
    }

    let (ca_render, b_ca_render, _, _) =
        add_static_method(&mut m, cid_a, "initialRender_a", FunctionKind::Function, 0);
    let render_sym = intern(&mut m, "initialRender");
    m.func_mut(ca_render).unwrap().name = render_sym;
    emit_void(&mut m, b_ca_render, Op::Return { value: None });

    let s_site: InstId;
    let (_, b_main_a, _, _) =
        add_static_method(&mut m, cid_a, "func_main_0", FunctionKind::Function, 0);
    {
        let s_obj = alloc_object(&mut m, b_main_a);
        s_site = match m.value(s_obj).unwrap().def {
            erek_ir::ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        emit_void(
            &mut m,
            b_main_a,
            Op::StoreModuleVar {
                index: 0,
                value: s_obj,
            },
        );
        let view_pu = try_get_global(&mut m, b_main_a, "ViewPU");
        let _ = define_class_in(
            &mut m,
            b_main_a,
            ca_ctor,
            Some(view_pu),
            &[("aboutToAppear", ca_appear), ("initialRender", ca_render)],
        );
        emit_void(&mut m, b_main_a, Op::Return { value: None });
    }

    // --- Record 1 (`CompB`): imports `S` and flows `S.secret -> print` ---
    let (cb_ctor, b_cb_ctor, cb_c_this, _) =
        add_static_method(&mut m, cid_b, "CompB", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        b_cb_ctor,
        Op::Return {
            value: Some(cb_c_this),
        },
    );

    let comp_b_sink_iid: InstId;
    let (cb_render, b_cb_render, _, _) =
        add_static_method(&mut m, cid_b, "initialRender_b", FunctionKind::Function, 0);
    m.func_mut(cb_render).unwrap().name = render_sym;
    {
        let s_imp = emit(
            &mut m,
            b_cb_render,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let sec = emit(
            &mut m,
            b_cb_render,
            Op::LoadProp {
                object: s_imp,
                name: secret_sym,
            },
        );
        let print_fn = try_get_global(&mut m, b_cb_render, "print");
        comp_b_sink_iid = emit_inst(
            &mut m,
            b_cb_render,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![sec],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_cb_render, Op::Return { value: None });
    }

    let (_, b_main_b, _, _) =
        add_static_method(&mut m, cid_b, "func_main_0", FunctionKind::Function, 0);
    {
        let view_pu = try_get_global(&mut m, b_main_b, "ViewPU");
        let _ = define_class_in(
            &mut m,
            b_main_b,
            cb_ctor,
            Some(view_pu),
            &[("initialRender", cb_render)],
        );
        emit_void(&mut m, b_main_b, Op::Return { value: None });
    }

    // --- Record 2 (`CompC`): unrelated module with `arr[idx]` (`LoadPropDyn` on unknown `arr`) ---
    let (cc_ctor, b_cc_ctor, cc_c_this, _) =
        add_static_method(&mut m, cid_c, "CompC", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        b_cc_ctor,
        Op::Return {
            value: Some(cc_c_this),
        },
    );

    let comp_c_sink_iid: InstId;
    let (cc_render, b_cc_render, _, _) =
        add_static_method(&mut m, cid_c, "initialRender_c", FunctionKind::Function, 0);
    m.func_mut(cc_render).unwrap().name = render_sym;
    {
        let arr = try_get_global(&mut m, b_cc_render, "ARR");
        let idx = try_get_global(&mut m, b_cc_render, "IDX");
        let elem = emit(
            &mut m,
            b_cc_render,
            Op::LoadPropDyn {
                object: arr,
                key: idx,
            },
        );
        let print_fn = try_get_global(&mut m, b_cc_render, "print");
        comp_c_sink_iid = emit_inst(
            &mut m,
            b_cc_render,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![elem],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_cc_render, Op::Return { value: None });
    }

    let (_, b_main_c, _, _) =
        add_static_method(&mut m, cid_c, "func_main_0", FunctionKind::Function, 0);
    {
        let view_pu = try_get_global(&mut m, b_main_c, "ViewPU");
        let _ = define_class_in(
            &mut m,
            b_main_c,
            cc_ctor,
            Some(view_pu),
            &[("initialRender", cc_render)],
        );
        emit_void(&mut m, b_main_c, Op::Return { value: None });
    }

    // --- Record 3 (`CompD`): helper chain writing `D.secret = TAINT` + returning `retBox.secret = TAINT`
    //     whose callers only reach `CompD` (which never reads `.secret`), while `CompC` has `arr[idx]`. ---
    let (cd_ctor, b_cd_ctor, cd_c_this, _) =
        add_static_method(&mut m, cid_d, "CompD", FunctionKind::Constructor, 0);
    emit_void(
        &mut m,
        b_cd_ctor,
        Op::Return {
            value: Some(cd_c_this),
        },
    );

    let ret_box_site: InstId;
    let (d_inner, b_d_in, _, _) =
        add_static_method(&mut m, cid_d, "dInnerHelper", FunctionKind::Function, 0);
    {
        let d_obj = emit(
            &mut m,
            b_d_in,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::Local,
            },
        );
        let t = try_get_global(&mut m, b_d_in, "TAINT");
        emit_void(
            &mut m,
            b_d_in,
            Op::StoreProp {
                object: d_obj,
                name: secret_sym,
                value: t,
            },
        );
        let ret_box = alloc_object(&mut m, b_d_in);
        ret_box_site = match m.value(ret_box).unwrap().def {
            erek_ir::ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        emit_void(
            &mut m,
            b_d_in,
            Op::StoreProp {
                object: ret_box,
                name: secret_sym,
                value: t,
            },
        );
        emit_void(
            &mut m,
            b_d_in,
            Op::Return {
                value: Some(ret_box),
            },
        );
    }

    let after_d_inner_iid: InstId;
    let (d_outer, b_d_out, d_out_this, _) =
        add_static_method(&mut m, cid_d, "dOuterHelper", FunctionKind::Function, 0);
    {
        let din_ref = load_method_ref(&mut m, b_d_out, d_inner);
        let box_v = emit(
            &mut m,
            b_d_out,
            Op::Call {
                callee: din_ref,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        let marker = emit(&mut m, b_d_out, Op::Mov { src: d_out_this });
        after_d_inner_iid = match m.value(marker).unwrap().def {
            erek_ir::ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        emit_void(&mut m, b_d_out, Op::Return { value: Some(box_v) });
    }

    let after_d_outer_iid: InstId;
    let cached_box_sym = intern(&mut m, "cachedBox");
    let (cd_appear, b_cd_appear, cd_a_this, _) =
        add_static_method(&mut m, cid_d, "aboutToAppear_d", FunctionKind::Function, 0);
    m.func_mut(cd_appear).unwrap().name = appear_sym;
    {
        let dout_ref = load_method_ref(&mut m, b_cd_appear, d_outer);
        let box_v = emit(
            &mut m,
            b_cd_appear,
            Op::Call {
                callee: dout_ref,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        emit_void(
            &mut m,
            b_cd_appear,
            Op::StoreProp {
                object: cd_a_this,
                name: cached_box_sym,
                value: box_v,
            },
        );
        let marker = emit(&mut m, b_cd_appear, Op::Mov { src: cd_a_this });
        after_d_outer_iid = match m.value(marker).unwrap().def {
            erek_ir::ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        emit_void(&mut m, b_cd_appear, Op::Return { value: None });
    }

    let (cd_render, b_cd_render, _, _) =
        add_static_method(&mut m, cid_d, "initialRender_d", FunctionKind::Function, 0);
    m.func_mut(cd_render).unwrap().name = render_sym;
    emit_void(&mut m, b_cd_render, Op::Return { value: None });

    let d_site: InstId;
    let (_, b_main_d, _, _) =
        add_static_method(&mut m, cid_d, "func_main_0", FunctionKind::Function, 0);
    {
        let d_obj = alloc_object(&mut m, b_main_d);
        d_site = match m.value(d_obj).unwrap().def {
            erek_ir::ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        emit_void(
            &mut m,
            b_main_d,
            Op::StoreModuleVar {
                index: 0,
                value: d_obj,
            },
        );
        let view_pu = try_get_global(&mut m, b_main_d, "ViewPU");
        let _ = define_class_in(
            &mut m,
            b_main_d,
            cd_ctor,
            Some(view_pu),
            &[("aboutToAppear", cd_appear), ("initialRender", cd_render)],
        );
        emit_void(&mut m, b_main_d, Op::Return { value: None });
    }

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
    let vrep = erek_ir::verify_module(&m);
    assert!(vrep.is_ok(), "invalid IR: {:?}", vrep.errors);
    let prepared = PreparedModule::borrowed(&m, &cfg);
    let (report, result) = run_taint_prepared_full(&prepared, &cfg);

    assert_eq!(report.alias_rung_used, 2);
    assert!(
        report.hits.iter().any(|h| h.call == comp_b_sink_iid),
        "CompB importing `S` must still receive `S.secret = TAINT` at its sink: {:?}",
        report.hits
    );
    assert!(
        !report.hits.iter().any(|h| h.call == comp_c_sink_iid),
        "unrelated CompC (`arr[idx]` on unknown `arr`) must NEVER be cross-polluted through `__erek_ohos_harness__`: {:?}",
        report.hits
    );

    // `S.deadProp` on exported singleton `S` is unread in `CompA`/`CompB` and cannot enter `CompC`,
    // so `retain_returned_fact` prunes `Heap(s_site).deadProp` inside `CompA::aboutToAppear`!
    assert!(
        !result
            .facts_at(after_seed_a_iid, &Fact::Zero)
            .iter()
            .any(|f| {
                matches!(
                    f,
                    Fact::Taint(tf)
                        if matches!(&tf.base, TaintBase::Heap(s) if s.contains(s_site))
                            && tf.fields.elements().first() == Some(&FieldKey::Named(dead_sym))
                )
            }),
        "unread `S.deadProp` must be pruned at `seedSingletonA` return despite `CompC` having `arr[idx]`"
    );

    // Both `Heap(d_site).secret` and `Heap(ret_box_site).secret` inside `CompD`'s helper chain must
    // be pruned (`CompD` never reads `.secret` and `CompC` cannot receive `D` or `retBox` across harness).
    for probe_iid in [after_d_inner_iid, after_d_outer_iid] {
        assert!(
            !result.facts_at(probe_iid, &Fact::Zero).iter().any(|f| {
                matches!(
                    f,
                    Fact::Taint(tf)
                        if matches!(
                            &tf.base,
                            TaintBase::Heap(s) if s.contains(d_site) || s.contains(ret_box_site)
                        )
                )
            }),
            "CompD helper heap facts (`D.secret` / `retBox.secret`) must be pruned at `{probe_iid:?}` despite `CompC`'s `arr[idx]`"
        );
    }

    let harness_fid = prepared
        .harness()
        .and_then(|h| h.func)
        .expect("expected synthesized OHOS harness");
    let work_mod = prepared.module();
    let h_fd = work_mod.func(harness_fid).unwrap();
    for &hb in &h_fd.blocks {
        let hbb = work_mod.block(hb).unwrap();
        for &hiid in &hbb.insts {
            assert!(
                !result.facts_at(hiid, &Fact::Zero).iter().any(|f| {
                    matches!(
                        f,
                        Fact::Taint(tf)
                            if matches!(
                                &tf.base,
                                TaintBase::Heap(s)
                                    if s.contains(d_site)
                                        || s.contains(ret_box_site)
                                        || (s.contains(s_site)
                                            && tf.fields.elements().first()
                                                == Some(&FieldKey::Named(dead_sym)))
                            )
                    )
                }),
                "`__erek_ohos_harness__` must not carry pruned `D.secret`, `retBox.secret`, or `S.deadProp` at `{hiid:?}`"
            );
        }
    }
}
