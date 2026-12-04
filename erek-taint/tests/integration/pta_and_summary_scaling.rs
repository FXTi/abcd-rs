//! `#97` & `#99` scaling and precision regression suite:
//! - Non-collapsing context alias channels in the presence of
//!   dynamic `this.addProvidedVar(dynKey, ...)` / `this.initializeConsume(dynKey, ...)`
//!   and multiple `BaseView` classes sharing a single ES module `ClassId`.
//! - Balanced binary `CondBranch` subtree pruning in `__erek_lifecycle_harness__`
//!   (`branch_calls` / `branch_callees`), dead `func_main_0` `ModuleVar`/`Global`
//!   return pruning (`entry_call_pos` / `post_entry_callees`), and suppressed
//!   harness uncaught-exit edges (`has_uncaught_exit_observers`).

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

use crate::common::{
    add_block, add_param, alloc_object, emit, emit_void, intern, load_string, mk_module,
    push_const, try_get_global,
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
fn dynamic_add_provided_var_does_not_collapse_static_provide_consume_aliases() {
    let mut m = mk_module();
    let cid = ClassId::new(0);
    let add_prov_sym = intern(&mut m, "addProvidedVar");
    let init_cons_sym = intern(&mut m, "initializeConsume");
    let data_sym = intern(&mut m, "data");
    let backing_data_sym = intern(&mut m, "__data");

    // 1. `DynProvider` (shares `ClassId(0)` & property name `data`): `this.addProvidedVar(dynKey, cleanVal)`.
    let dp_add_iid: InstId;
    let dp_clean_v: ValueId;
    let (dp_ctor, b_dp_ctor, dp_this, _) =
        add_static_method(&mut m, cid, "DynProvider", FunctionKind::Constructor, 0);
    {
        let dyn_key = try_get_global(&mut m, b_dp_ctor, "RUNTIME_KEY");
        let clean_v = load_string(&mut m, b_dp_ctor, "clean");
        dp_clean_v = clean_v;
        let add_fn = emit(
            &mut m,
            b_dp_ctor,
            Op::LoadProp {
                object: dp_this,
                name: add_prov_sym,
            },
        );
        dp_add_iid = emit_inst(
            &mut m,
            b_dp_ctor,
            Op::Call {
                callee: add_fn,
                this: Some(dp_this),
                args: vec![dyn_key, clean_v],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(
            &mut m,
            b_dp_ctor,
            Op::Return {
                value: Some(dp_this),
            },
        );
    }
    let (dp_render, b_dp_ren, _, _) =
        add_static_method(&mut m, cid, "dp_render", FunctionKind::Function, 0);
    emit_void(&mut m, b_dp_ren, Op::Return { value: None });

    // 2. `SecretProvider` (shares `ClassId(0)` & `this.data`!): `@Provide("secret") data = TAINT`.
    let sp_w_iid: InstId;
    let sp_w_val: ValueId;
    let sp_init_v: ValueId;
    let sp_add_iid: InstId;
    let (sp_ctor, b_sp_ctor, sp_this, _) =
        add_static_method(&mut m, cid, "SecretProvider", FunctionKind::Constructor, 0);
    {
        let obs_cls = try_get_global(&mut m, b_sp_ctor, "StateCell");
        let init_v = load_string(&mut m, b_sp_ctor, "");
        sp_init_v = init_v;
        let w = emit(
            &mut m,
            b_sp_ctor,
            Op::Call {
                callee: obs_cls,
                this: None,
                args: vec![init_v, sp_this],
                kind: CallKind::New,
            },
        );
        sp_w_val = w;
        sp_w_iid = match m.value(w).unwrap().def {
            erek_ir::ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        emit_void(
            &mut m,
            b_sp_ctor,
            Op::StoreProp {
                object: sp_this,
                name: backing_data_sym,
                value: w,
            },
        );
        let alias_s = load_string(&mut m, b_sp_ctor, "secret");
        let add_fn = emit(
            &mut m,
            b_sp_ctor,
            Op::LoadProp {
                object: sp_this,
                name: add_prov_sym,
            },
        );
        sp_add_iid = emit_inst(
            &mut m,
            b_sp_ctor,
            Op::Call {
                callee: add_fn,
                this: Some(sp_this),
                args: vec![alias_s, w],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(
            &mut m,
            b_sp_ctor,
            Op::Return {
                value: Some(sp_this),
            },
        );
    }
    let sp_store_iid: InstId;
    let sp_taint_v: ValueId;
    let (sp_appear, b_sp_app, sp_app_this, _) =
        add_static_method(&mut m, cid, "sp_appear", FunctionKind::Function, 0);
    {
        let taint = try_get_global(&mut m, b_sp_app, "TAINT");
        sp_taint_v = taint;
        sp_store_iid = emit_void(
            &mut m,
            b_sp_app,
            Op::StoreProp {
                object: sp_app_this,
                name: data_sym,
                value: taint,
            },
        );
        emit_void(&mut m, b_sp_app, Op::Return { value: None });
    }
    let (sp_render, b_sp_ren, _, _) =
        add_static_method(&mut m, cid, "sp_render", FunctionKind::Function, 0);
    emit_void(&mut m, b_sp_ren, Op::Return { value: None });

    // Helper to build a `@Consume` BaseView component sharing `ClassId(0)` and `this.data`.
    let mut make_consumer =
        |name: &str, static_alias: Option<&str>| -> (FuncId, FuncId, InstId, InstId, ValueId) {
            let (c_ctor, b_c_ctor, c_this, _) =
                add_static_method(&mut m, cid, name, FunctionKind::Constructor, 0);
            let alias_arg = match static_alias {
                Some(a) => {
                    let alias_s = load_string(&mut m, b_c_ctor, a);
                    let prop_s = load_string(&mut m, b_c_ctor, "data");
                    vec![alias_s, prop_s]
                }
                None => vec![try_get_global(&mut m, b_c_ctor, "DYN_CONSUME_KEY")],
            };
            let init_fn = emit(
                &mut m,
                b_c_ctor,
                Op::LoadProp {
                    object: c_this,
                    name: init_cons_sym,
                },
            );
            let w = emit(
                &mut m,
                b_c_ctor,
                Op::Call {
                    callee: init_fn,
                    this: Some(c_this),
                    args: alias_arg,
                    kind: CallKind::Dynamic,
                },
            );
            let cons_iid = match m.value(w).unwrap().def {
                erek_ir::ValueDef::Inst(iid) => iid,
                _ => unreachable!(),
            };
            emit_void(
                &mut m,
                b_c_ctor,
                Op::StoreProp {
                    object: c_this,
                    name: backing_data_sym,
                    value: w,
                },
            );
            emit_void(
                &mut m,
                b_c_ctor,
                Op::Return {
                    value: Some(c_this),
                },
            );

            let (c_ren, b_c_ren, r_this, _) = add_static_method(
                &mut m,
                cid,
                &format!("{name}_render"),
                FunctionKind::Function,
                0,
            );
            let v = emit(
                &mut m,
                b_c_ren,
                Op::LoadProp {
                    object: r_this,
                    name: data_sym,
                },
            );
            let print_fn = try_get_global(&mut m, b_c_ren, "print");
            let sink_iid = emit_inst(
                &mut m,
                b_c_ren,
                Op::Call {
                    callee: print_fn,
                    this: None,
                    args: vec![v],
                    kind: CallKind::Direct,
                },
            );
            emit_void(&mut m, b_c_ren, Op::Return { value: None });
            (c_ctor, c_ren, sink_iid, cons_iid, w)
        };

    let (pub_ctor, pub_ren, pub_sink, pub_cons_iid, pub_w) =
        make_consumer("PublicConsumer", Some("public"));
    let (sec_ctor, sec_ren, sec_sink, sec_cons_iid, sec_w) =
        make_consumer("SecretConsumer", Some("secret"));
    let (dyn_ctor, dyn_ren, dyn_sink, dyn_cons_iid, dyn_w) = make_consumer("DynConsumer", None);

    // `func_main_0`: defines all 5 BaseView classes inside `ClassId(0)`!
    let sp_cls_iid: InstId;
    let pub_cls_iid: InstId;
    let sec_cls_iid: InstId;
    let dyn_cls_iid: InstId;
    let (_, b_main, _, _) =
        add_static_method(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    {
        let view_pu = try_get_global(&mut m, b_main, "BaseView");
        let _ = define_class_in(
            &mut m,
            b_main,
            dp_ctor,
            Some(view_pu),
            &[("initialRender", dp_render)],
        );
        let sp_cls = define_class_in(
            &mut m,
            b_main,
            sp_ctor,
            Some(view_pu),
            &[("aboutToAppear", sp_appear), ("initialRender", sp_render)],
        );
        sp_cls_iid = match m.value(sp_cls).unwrap().def {
            erek_ir::ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        attach_reactive_bridge(&mut m, cid, b_main, sp_cls, "data", "__data");

        let mut c_sites = Vec::new();
        for (ctor, ren) in [
            (pub_ctor, pub_ren),
            (sec_ctor, sec_ren),
            (dyn_ctor, dyn_ren),
        ] {
            let cls_v = define_class_in(
                &mut m,
                b_main,
                ctor,
                Some(view_pu),
                &[("initialRender", ren)],
            );
            let cs = match m.value(cls_v).unwrap().def {
                erek_ir::ValueDef::Inst(iid) => iid,
                _ => unreachable!(),
            };
            c_sites.push(cs);
            attach_reactive_bridge(&mut m, cid, b_main, cls_v, "data", "__data");
        }
        pub_cls_iid = c_sites[0];
        sec_cls_iid = c_sites[1];
        dyn_cls_iid = c_sites[2];
        emit_void(&mut m, b_main, Op::Return { value: None });
    }

    let pub_alias_sym = intern(&mut m, "public");
    let sec_alias_sym = intern(&mut m, "secret");
    let ctx_pub = erek_taint::reactive::context_sym(pub_alias_sym);
    let ctx_sec = erek_taint::reactive::context_sym(sec_alias_sym);
    let ctx_any = erek_taint::reactive::CONTEXT_ANY_SYM;
    let model = crate::common::TestHostModel::new()
        .with_reactive_model(move |_m, _links, rm| {
            use erek_analysis::callgraph::DYNAMIC_CONTEXT_CHANNEL_SYM;
            use erek_analysis::callgraph::reactive::ContextProvideSite;
            rm.wrapper_calls.insert(
                sp_w_iid,
                crate::common::observed_wrapper_site(sp_ctor, Some(sp_init_v)),
            );
            rm.wrapper_calls.insert(
                pub_cons_iid,
                crate::common::consume_wrapper_site(pub_ctor, pub_alias_sym),
            );
            rm.wrapper_calls.insert(
                sec_cons_iid,
                crate::common::consume_wrapper_site(sec_ctor, sec_alias_sym),
            );
            rm.wrapper_calls.insert(
                dyn_cons_iid,
                crate::common::consume_wrapper_site(dyn_ctor, DYNAMIC_CONTEXT_CHANNEL_SYM),
            );
            let sec_prov = ContextProvideSite {
                call_inst: sp_add_iid,
                func: sp_ctor,
                alias: sec_alias_sym,
                value: sp_w_val,
            };
            rm.provide_calls_by_inst.insert(sp_add_iid, sec_prov);
            rm.providers_by_alias
                .entry(sec_alias_sym)
                .or_default()
                .push(sec_prov);
            let dyn_prov = ContextProvideSite {
                call_inst: dp_add_iid,
                func: dp_ctor,
                alias: DYNAMIC_CONTEXT_CHANNEL_SYM,
                value: dp_clean_v,
            };
            rm.provide_calls_by_inst.insert(dp_add_iid, dyn_prov);
            rm.providers_by_alias
                .entry(DYNAMIC_CONTEXT_CHANNEL_SYM)
                .or_default()
                .push(dyn_prov);
        })
        .with_taint(move |_ctx, idx| {
            idx.wrapper_sites
                .extend([sp_w_iid, pub_cons_iid, sec_cons_iid, dyn_cons_iid]);
            idx.wrapper_val_sites
                .extend([sp_w_val, pub_w, sec_w, dyn_w]);
            idx.wrapper_init_args.insert(sp_w_iid, sp_init_v);
            idx.bookkeeping_noop_calls.insert(sp_add_iid);
            idx.channel_write_calls
                .insert(dp_add_iid, vec![(ctx_any, dp_clean_v)]);
            idx.channel_value_operands
                .push((ctx_any, dp_add_iid, dp_clean_v));
            idx.channel_write_calls
                .insert(sp_add_iid, vec![(ctx_sec, sp_init_v)]);
            idx.channel_value_operands
                .push((ctx_sec, sp_add_iid, sp_init_v));
            idx.channel_value_operands
                .push((ctx_sec, sp_store_iid, sp_taint_v));
            for prop in [data_sym, backing_data_sym] {
                idx.writable_channel_props
                    .insert((cid, Some(sp_cls_iid), prop), vec![ctx_sec]);
                idx.readable_channel_props
                    .insert((cid, Some(pub_cls_iid), prop), vec![ctx_pub]);
                idx.readable_channel_props
                    .insert((cid, Some(sec_cls_iid), prop), vec![ctx_sec]);
                idx.readable_channel_props
                    .insert((cid, Some(dyn_cls_iid), prop), vec![ctx_any]);
            }
            idx.channel_global_readers.push((ctx_pub, pub_ren));
            idx.channel_global_readers.push((ctx_sec, sec_ren));
            idx.channel_global_readers.push((ctx_any, dyn_ren));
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
    let vrep = erek_ir::verify_module(&m);
    assert!(vrep.is_ok(), "invalid IR: {:?}", vrep.errors);
    let prepared = PreparedModule::borrowed(&m, &cfg);
    let (report, _) = run_taint_prepared_full(&prepared, &cfg);

    assert!(
        !report.hits.iter().any(|h| h.call == pub_sink),
        "`@Consume(\"public\")` must stay untainted even when dynamic `addProvidedVar` exists: {:?}",
        report.hits
    );
    assert!(
        report.hits.iter().any(|h| h.call == sec_sink),
        "`@Consume(\"secret\")` must receive taint from `@Provide(\"secret\")`: {:?}",
        report.hits
    );
    assert!(
        report.hits.iter().any(|h| h.call == dyn_sink),
        "dynamic `@Consume(dynKey)` must receive taint from `@Provide(\"secret\")`: {:?}",
        report.hits
    );
}

#[test]
fn harness_binary_dispatch_tree_prunes_unrelated_subtrees_and_dead_main_exports() {
    let mut m = mk_module();
    let cid = ClassId::new(0);
    let state_sym = intern(&mut m, "localSecret");
    let add_prov_sym = intern(&mut m, "addProvidedVar");
    let init_cons_sym = intern(&mut m, "initializeConsume");
    let dead_slot = 0u32;

    // Build 12 BaseView components:
    // - Comp 0 writes `this.localSecret = TAINT` AND `this.addProvidedVar("sharedTheme", taint)`
    //   in `rerender` (steady-state `while (*)`), reads `this.localSecret -> print` in
    //   `updateStateVars`, and throws an uncaught error in `aboutToAppear`.
    // - Comp 1 consumes `this.initializeConsume("sharedTheme", "theme") -> print` in `rerender`.
    // - Comps 2..12 have `rerender` (steady-state) that read neither `localSecret` nor
    //   `sharedTheme` (Comp 11 calls `print("benign")` so the right subtree stays in the sink corridor).
    let mut comp_defs: Vec<(FuncId, Vec<(&'static str, FuncId)>)> = Vec::new();
    let mut comp0_sink = InstId::new(0);
    let mut comp1_consume_sink = InstId::new(0);
    let mut p0_add_iid = InstId::new(0);
    let mut p0_taint_v = ValueId::new(0);
    let mut p0_reren_fid = FuncId::new(0);
    let mut p1_cons_iid = InstId::new(0);
    let mut p1_reren_fid = FuncId::new(0);
    let mut sibling_rerender_fids: Vec<FuncId> = Vec::new();

    for idx in 0..12usize {
        let (ctor, b_ctor, c_this, _) = add_static_method(
            &mut m,
            cid,
            &format!("Page{idx}"),
            FunctionKind::Constructor,
            0,
        );
        emit_void(
            &mut m,
            b_ctor,
            Op::Return {
                value: Some(c_this),
            },
        );

        if idx == 0 {
            let (appear, b_app, _, _) =
                add_static_method(&mut m, cid, "p0_appear", FunctionKind::Function, 0);
            let err_obj = alloc_object(&mut m, b_app);
            emit_void(&mut m, b_app, Op::Throw { value: err_obj });
            emit_void(&mut m, b_app, Op::Unreachable);

            let (reren, b_rer, r_this, _) =
                add_static_method(&mut m, cid, "p0_rerender", FunctionKind::Function, 0);
            p0_reren_fid = reren;
            let taint = try_get_global(&mut m, b_rer, "TAINT");
            p0_taint_v = taint;
            emit_void(
                &mut m,
                b_rer,
                Op::StoreProp {
                    object: r_this,
                    name: state_sym,
                    value: taint,
                },
            );
            let theme_alias = load_string(&mut m, b_rer, "sharedTheme");
            let add_fn = emit(
                &mut m,
                b_rer,
                Op::LoadProp {
                    object: r_this,
                    name: add_prov_sym,
                },
            );
            p0_add_iid = emit_inst(
                &mut m,
                b_rer,
                Op::Call {
                    callee: add_fn,
                    this: Some(r_this),
                    args: vec![theme_alias, taint],
                    kind: CallKind::Dynamic,
                },
            );
            emit_void(&mut m, b_rer, Op::Return { value: None });

            let (upd, b_upd, u_this, _) =
                add_static_method(&mut m, cid, "p0_update", FunctionKind::Function, 0);
            let loaded = emit(
                &mut m,
                b_upd,
                Op::LoadProp {
                    object: u_this,
                    name: state_sym,
                },
            );
            let print_fn = try_get_global(&mut m, b_upd, "print");
            comp0_sink = emit_inst(
                &mut m,
                b_upd,
                Op::Call {
                    callee: print_fn,
                    this: None,
                    args: vec![loaded],
                    kind: CallKind::Direct,
                },
            );
            emit_void(&mut m, b_upd, Op::Return { value: None });

            comp_defs.push((
                ctor,
                vec![
                    ("aboutToAppear", appear),
                    ("rerender", reren),
                    ("updateStateVars", upd),
                ],
            ));
        } else {
            let (reren, b_rer, r_this, _) = add_static_method(
                &mut m,
                cid,
                &format!("p{idx}_rerender"),
                FunctionKind::Function,
                0,
            );
            if idx == 1 {
                p1_reren_fid = reren;
                let theme_alias = load_string(&mut m, b_rer, "sharedTheme");
                let prop_s = load_string(&mut m, b_rer, "theme");
                let init_fn = emit(
                    &mut m,
                    b_rer,
                    Op::LoadProp {
                        object: r_this,
                        name: init_cons_sym,
                    },
                );
                let consumed = emit(
                    &mut m,
                    b_rer,
                    Op::Call {
                        callee: init_fn,
                        this: Some(r_this),
                        args: vec![theme_alias, prop_s],
                        kind: CallKind::Dynamic,
                    },
                );
                p1_cons_iid = match m.value(consumed).unwrap().def {
                    erek_ir::ValueDef::Inst(iid) => iid,
                    _ => unreachable!(),
                };
                let print_fn = try_get_global(&mut m, b_rer, "print");
                comp1_consume_sink = emit_inst(
                    &mut m,
                    b_rer,
                    Op::Call {
                        callee: print_fn,
                        this: None,
                        args: vec![consumed],
                        kind: CallKind::Direct,
                    },
                );
            } else if idx == 11 {
                let benign = load_string(&mut m, b_rer, "benign");
                let print_fn = try_get_global(&mut m, b_rer, "print");
                let _ = emit(
                    &mut m,
                    b_rer,
                    Op::Call {
                        callee: print_fn,
                        this: None,
                        args: vec![benign],
                        kind: CallKind::Direct,
                    },
                );
            }
            emit_void(&mut m, b_rer, Op::Return { value: None });
            sibling_rerender_fids.push(reren);

            comp_defs.push((ctor, vec![("rerender", reren)]));
        }
    }

    // `func_main_0`: stores a tainted value into dead `ModuleVar(0)` (read ONLY inside `func_main_0`
    // itself, never by any component!) and defines all 12 BaseView classes.
    let (_, b_main, _, _) =
        add_static_method(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    {
        let taint = try_get_global(&mut m, b_main, "TAINT");
        emit_void(
            &mut m,
            b_main,
            Op::StoreModuleVar {
                index: dead_slot,
                value: taint,
            },
        );
        let _self_read = emit(
            &mut m,
            b_main,
            Op::LoadModuleVar {
                index: dead_slot,
                kind: ModuleVarKind::Local,
            },
        );
        let view_pu = try_get_global(&mut m, b_main, "BaseView");
        for (ctor, methods) in &comp_defs {
            let _ = define_class_in(&mut m, b_main, *ctor, Some(view_pu), methods);
        }
        emit_void(&mut m, b_main, Op::Return { value: None });
    }

    let theme_sym = intern(&mut m, "sharedTheme");
    let ctx_theme = erek_taint::reactive::context_sym(theme_sym);
    let model = crate::common::TestHostModel::new()
        .with_reactive_model(move |_m, _links, rm| {
            use erek_analysis::callgraph::reactive::ContextProvideSite;
            let prov = ContextProvideSite {
                call_inst: p0_add_iid,
                func: p0_reren_fid,
                alias: theme_sym,
                value: p0_taint_v,
            };
            rm.provide_calls_by_inst.insert(p0_add_iid, prov);
            rm.providers_by_alias
                .entry(theme_sym)
                .or_default()
                .push(prov);
            rm.wrapper_calls.insert(
                p1_cons_iid,
                crate::common::consume_wrapper_site(p1_reren_fid, theme_sym),
            );
        })
        .with_taint(move |_ctx, idx| {
            idx.channel_write_calls
                .insert(p0_add_iid, vec![(ctx_theme, p0_taint_v)]);
            idx.channel_value_operands
                .push((ctx_theme, p0_add_iid, p0_taint_v));
            idx.channel_read_calls.insert(p1_cons_iid, ctx_theme);
            idx.channel_global_readers.push((ctx_theme, p1_reren_fid));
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
    let vrep = erek_ir::verify_module(&m);
    assert!(vrep.is_ok(), "invalid IR: {:?}", vrep.errors);
    let prepared = PreparedModule::borrowed(&m, &cfg);
    let (report, result) = run_taint_prepared_full(&prepared, &cfg);

    assert!(
        report.hits.iter().any(|h| h.call == comp0_sink),
        "steady-state `while (*)` loop must route `Page0.rerender -> Page0.updateStateVars`: {:?}",
        report.hits
    );
    assert!(
        report.hits.iter().any(|h| h.call == comp1_consume_sink),
        "cross-component `@Provide(\"sharedTheme\") -> @Consume(\"sharedTheme\")` must route across steady-state loop: {:?}",
        report.hits
    );

    let work_mod = prepared.module();
    let harness_fid = prepared.harness().and_then(|h| h.func).unwrap();
    let hfd = work_mod.func(harness_fid).unwrap();
    assert!(
        hfd.blocks.len() > 10,
        "expected balanced binary dispatch tree in harness, got {} blocks",
        hfd.blocks.len()
    );

    // 1. Dead `func_main_0` `ModuleVar(0)` must be pruned right at `func_main_0`'s return site
    //    and never reach `b_loop_head` (`hfd.blocks[1]`) or `b_teardown` (`hfd.blocks[2]`).
    let b_loop_first = work_mod.block(hfd.blocks[1]).unwrap().insts[0];
    let loop_facts = result.facts_at(b_loop_first, &Fact::Zero);
    assert!(
        !loop_facts.iter().any(|f| matches!(
            f,
            Fact::Taint(tf) if tf.base == TaintBase::ModuleVar(cid, dead_slot)
        )),
        "dead `func_main_0` ModuleVar(0) must be pruned before `b_loop_head`: {loop_facts:?}"
    );

    // 2. Empty `b_teardown` (`hfd.blocks[2]`) must receive zero non-Zero taint facts (`sub_calls.is_empty()`).
    let b_teardown_first = work_mod.block(hfd.blocks[2]).unwrap().insts[0];
    assert!(
        result.facts_at(b_teardown_first, &Fact::Zero).is_empty(),
        "empty `b_teardown` must prune all incoming taint facts via `branch_calls`"
    );

    // 3. `has_uncaught_exit_observers(harness) == false`: zero `UNCAUGHT_EXCEPTION_VALUE` facts in harness.
    for &hb in &hfd.blocks {
        for &hiid in &work_mod.block(hb).unwrap().insts {
            assert!(
                !result.facts_at(hiid, &Fact::Zero).iter().any(|f| {
                    matches!(
                        f,
                        Fact::Taint(tf) if tf.base == TaintBase::Local(UNCAUGHT_EXCEPTION_VALUE)
                    )
                }),
                "harness must not accumulate `UNCAUGHT_EXCEPTION_VALUE` edges at {hiid:?}"
            );
        }
    }

    // 4. Right-half binary-tree leaf blocks (calling `p6_rerender..p11_rerender`) must not
    //    receive `Page0`'s component-scoped `Heap(page0).localSecret` fact!
    let right_set: std::collections::HashSet<FuncId> =
        sibling_rerender_fids[5..].iter().copied().collect();
    let mut checked_right_leaves = 0usize;
    for &hb in &hfd.blocks[3..] {
        let hbb = work_mod.block(hb).unwrap();
        let is_right_leaf = hbb.insts.iter().any(|&iid| {
            let Some(Op::Call { callee, .. }) = work_mod.inst(iid).map(|i| &i.op) else {
                return false;
            };
            let const_opt = match work_mod.value(*callee).map(|v| v.def) {
                Some(erek_ir::ValueDef::Const(c)) => work_mod.consts.get(c),
                Some(erek_ir::ValueDef::Inst(di)) => match work_mod.inst(di).map(|i| &i.op) {
                    Some(Op::LoadConst(c)) => work_mod.consts.get(*c),
                    _ => None,
                },
                _ => None,
            };
            matches!(const_opt, Some(Const::MethodRef { func, .. }) if right_set.contains(func))
        });
        if is_right_leaf {
            checked_right_leaves += 1;
            let first_iid = hbb.insts[0];
            assert!(
                result.facts_at(first_iid, &Fact::Zero).is_empty(),
                "unrelated binary-tree leaf block {hb:?} must not receive `Page0`'s heap taint"
            );
        }
    }
    assert_eq!(checked_right_leaves, 6);
}

#[test]
fn empty_heap_unknown_receiver_flows_via_closed_escaped_param_while_pruning_known_methods() {
    let mut m = mk_module();
    let cid = ClassId::new(0);
    let val_sym = intern(&mut m, "value");

    // 1. `writeUnknown(unk)`: writes `unk.value = TAINT` on an unknown receiver (`sites.is_empty()`),
    //    generating `TaintBase::Heap(EMPTY).[Named("value")]`.
    let (write_unk_fid, b_wu, _, _) =
        add_static_method(&mut m, cid, "writeUnknown", FunctionKind::Function, 0);
    {
        let unk = try_get_global(&mut m, b_wu, "EXTERNAL_MUTABLE_BOX");
        let taint = try_get_global(&mut m, b_wu, "TAINT");
        emit_void(
            &mut m,
            b_wu,
            Op::StoreProp {
                object: unk,
                name: val_sym,
                value: taint,
            },
        );
        emit_void(&mut m, b_wu, Op::Return { value: None });
    }

    // Also ensure `EXTERNAL_MUTABLE_BOX` is in `global_stores` so `cannot_be_user_heap_site` is false
    // while `site_info_at` still has `has_unknown == true` via dynamic global store!
    let (seed_dyn_fid, b_sd, _, _) =
        add_static_method(&mut m, cid, "seedDynGlobal", FunctionKind::Function, 0);
    {
        let gobj = emit(&mut m, b_sd, Op::LoadGlobalObject);
        let dyn_k = try_get_global(&mut m, b_sd, "DYN_K");
        let dummy = load_string(&mut m, b_sd, "x");
        emit_void(
            &mut m,
            b_sd,
            Op::StorePropDyn {
                object: gobj,
                key: dyn_k,
                value: dummy,
            },
        );
        emit_void(&mut m, b_sd, Op::Return { value: None });
    }

    // 2. `knownOnlyReader()`: allocates a fresh local object `loc = {}` and reads `loc.value`
    //    (ONLY known receiver — never an unknown receiver!). Must NOT receive `Heap(EMPTY)`.
    let (known_fid, b_kn, _, _) =
        add_static_method(&mut m, cid, "knownOnlyReader", FunctionKind::Function, 0);
    let known_ret_iid: InstId;
    {
        let loc = alloc_object(&mut m, b_kn);
        let _ = emit(
            &mut m,
            b_kn,
            Op::LoadProp {
                object: loc,
                name: val_sym,
            },
        );
        known_ret_iid = emit_void(&mut m, b_kn, Op::Return { value: None });
    }

    // 3. `readEscapedParam(p)`: `p` has `closed_param_sites(p) == Some({esc_site})`, where
    //    `esc_site` escaped to unknown (`EXTERNAL_ESCAPE_HOOK(esc_obj)`), and `p` also merged
    //    with `EXTERNAL_MUTABLE_BOX` so `site_info_at(p).has_unknown == true` while callers of
    //    `readEscapedParam` only pass `esc_obj`! Wait: let `escapeAndRead(p)` pass `p` to an
    //    external hook `EXTERNAL_HOOK(p)` (marking `esc_site` as `site_may_reach_unknown == true`)
    //    and read `u.value` from `Phi(p, EXTERNAL_MUTABLE_BOX)` / `p.value`!
    let (esc_reader_fid, b_er, _, er_params) = add_static_method(
        &mut m,
        cid,
        "readClosedEscapedParam",
        FunctionKind::Function,
        1,
    );
    let sink_escaped_param: InstId;
    {
        // Calling unresolved external `EXTERNAL_MUTATOR(p)` causes Rung-2 PTA to merge
        // `Obj::Unknown` or mark `esc_site` escaped while `closed_param_sites(p)` still
        // sees the single caller site `{esc_site}`! Also read via `unk_or_p` (`has_unknown`).
        let ext_fn = try_get_global(&mut m, b_er, "EXTERNAL_MUTATOR");
        let maybe_same = emit(
            &mut m,
            b_er,
            Op::Call {
                callee: ext_fn,
                this: None,
                args: vec![er_params[0]],
                kind: CallKind::Direct,
            },
        );
        // `er_params[0]` is a closed param `{esc_site}` where `esc_site` escaped to `EXTERNAL_MUTATOR`!
        // Also test direct unknown-receiver sibling reader via `maybe_same.value`:
        let v_read = emit(
            &mut m,
            b_er,
            Op::LoadProp {
                object: maybe_same,
                name: val_sym,
            },
        );
        let print_fn = try_get_global(&mut m, b_er, "print");
        sink_escaped_param = emit_inst(
            &mut m,
            b_er,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![v_read],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_er, Op::Return { value: None });
    }

    // 4. `orchestrator()`: calls `seedDynGlobal()`, `writeUnknown()`, `knownOnlyReader()`,
    //    and `readClosedEscapedParam(esc_obj)`.
    let (_, b_orch, _, _) =
        add_static_method(&mut m, cid, "orchestrator", FunctionKind::Function, 0);
    {
        for callee_fid in [seed_dyn_fid, write_unk_fid, known_fid] {
            let fn_ref = load_method_ref(&mut m, b_orch, callee_fid);
            let _ = emit(
                &mut m,
                b_orch,
                Op::Call {
                    callee: fn_ref,
                    this: None,
                    args: vec![],
                    kind: CallKind::Direct,
                },
            );
        }
        let esc_obj = alloc_object(&mut m, b_orch);
        let er_ref = load_method_ref(&mut m, b_orch, esc_reader_fid);
        let _ = emit(
            &mut m,
            b_orch,
            Op::Call {
                callee: er_ref,
                this: None,
                args: vec![esc_obj],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_orch, Op::Return { value: None });
    }

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "print".to_owned(),
        }],
        ..TaintConfig::default()
    };
    let vrep = erek_ir::verify_module(&m);
    assert!(vrep.is_ok(), "invalid IR: {:?}", vrep.errors);
    let prepared = PreparedModule::borrowed(&m, &cfg);
    let (report, result) = run_taint_prepared_full(&prepared, &cfg);

    assert!(
        report.hits.iter().any(|h| h.call == sink_escaped_param),
        "`Heap(EMPTY).[Named(\"value\")]` must survive `writeUnknown` return and reach unknown reader: {:?}",
        report.hits
    );
    assert!(
        !result.facts_at(known_ret_iid, &Fact::Zero).iter().any(|f| {
            matches!(f, Fact::Taint(tf) if matches!(&tf.base, TaintBase::Heap(s) if s.is_empty()))
        }),
        "`knownOnlyReader` (reading `.value` only on a known local allocation) must prune `Heap(EMPTY)`"
    );
}

#[test]
fn dead_scalar_param_pruning_preserves_field_writeback_variadic_and_super_forward() {
    let mut m = mk_module();
    let cid = ClassId::new(0);
    let x_sym = intern(&mut m, "x");

    // 1. `deadScalarParam(p)`: uses `p` at first instruction, then executes unrelated statements
    //    before `Return(None)` -> `Local(p)` (empty fields) MUST be pruned before `Return`!
    let (dead_fid, b_dead, _, dead_params) =
        add_static_method(&mut m, cid, "deadScalarParam", FunctionKind::Function, 1);
    let dead_ret_iid: InstId;
    {
        let _first_use = emit(
            &mut m,
            b_dead,
            Op::Mov {
                src: dead_params[0],
            },
        );
        let _noop1 = load_string(&mut m, b_dead, "step1");
        let _noop2 = load_string(&mut m, b_dead, "step2");
        dead_ret_iid = emit_void(&mut m, b_dead, Op::Return { value: None });
    }

    // 2. `mutateParamField(boxParam)`: writes `boxParam.x = TAINT` (`Local(boxParam).[Named("x")]`
    //    when caller passes an unkeyed/param object) -> must write back to caller at `Return`!
    let (mut_fid, b_mut, _, mut_params) =
        add_static_method(&mut m, cid, "mutateParamField", FunctionKind::Function, 1);
    {
        let taint = try_get_global(&mut m, b_mut, "TAINT");
        emit_void(
            &mut m,
            b_mut,
            Op::StoreProp {
                object: mut_params[0],
                name: x_sym,
                value: taint,
            },
        );
        let _after = load_string(&mut m, b_mut, "after_store");
        emit_void(&mut m, b_mut, Op::Return { value: None });
    }

    // 3. `variadicRest(...rest)`: `CopyRestArgs` reads implicit excess/mapped params even when
    //    formal `params` has no direct SSA operand reference!
    let (rest_fid, b_rest, _, _) =
        add_static_method(&mut m, cid, "variadicRest", FunctionKind::Function, 1);
    let sink_rest: InstId;
    {
        let _pre = load_string(&mut m, b_rest, "before_rest");
        let rest_arr = emit(&mut m, b_rest, Op::CopyRestArgs { start_index: 0 });
        let print_fn = try_get_global(&mut m, b_rest, "print");
        sink_rest = emit_inst(
            &mut m,
            b_rest,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![rest_arr],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_rest, Op::Return { value: None });
    }

    // 4. `BaseCtor(x)` + `SubCtor(x)` using `CallKind::SuperForwardAllArgs` (implicit read of `SubCtor`'s param!).
    let (base_ctor, b_base, b_this, base_params) =
        add_static_method(&mut m, cid, "BaseCtor", FunctionKind::Constructor, 1);
    let sink_super: InstId;
    {
        let print_fn = try_get_global(&mut m, b_base, "print");
        sink_super = emit_inst(
            &mut m,
            b_base,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![base_params[0]],
                kind: CallKind::Direct,
            },
        );
        emit_void(
            &mut m,
            b_base,
            Op::Return {
                value: Some(b_this),
            },
        );
    }
    let (sub_ctor, b_sub, s_this, _) =
        add_static_method(&mut m, cid, "SubCtor", FunctionKind::Constructor, 1);
    {
        let _pre = load_string(&mut m, b_sub, "before_super_forward");
        let base_ref = load_method_ref(&mut m, b_sub, base_ctor);
        let _ = emit(
            &mut m,
            b_sub,
            Op::Call {
                callee: base_ref,
                this: None,
                args: vec![s_this],
                kind: CallKind::SuperForwardAllArgs,
            },
        );
        emit_void(
            &mut m,
            b_sub,
            Op::Return {
                value: Some(s_this),
            },
        );
    }

    // 5. `driver(extBox)`: exercises all 4 paths!
    let (_, b_drv, _, drv_params) =
        add_static_method(&mut m, cid, "driver", FunctionKind::Function, 1);
    let sink_field_wb: InstId;
    {
        let taint = try_get_global(&mut m, b_drv, "TAINT");
        let dead_ref = load_method_ref(&mut m, b_drv, dead_fid);
        let _ = emit(
            &mut m,
            b_drv,
            Op::Call {
                callee: dead_ref,
                this: None,
                args: vec![taint],
                kind: CallKind::Direct,
            },
        );

        let mut_ref = load_method_ref(&mut m, b_drv, mut_fid);
        let _ = emit(
            &mut m,
            b_drv,
            Op::Call {
                callee: mut_ref,
                this: None,
                args: vec![drv_params[0]],
                kind: CallKind::Direct,
            },
        );
        let x_val = emit(
            &mut m,
            b_drv,
            Op::LoadProp {
                object: drv_params[0],
                name: x_sym,
            },
        );
        let print_fn = try_get_global(&mut m, b_drv, "print");
        sink_field_wb = emit_inst(
            &mut m,
            b_drv,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![x_val],
                kind: CallKind::Direct,
            },
        );

        let rest_ref = load_method_ref(&mut m, b_drv, rest_fid);
        let _ = emit(
            &mut m,
            b_drv,
            Op::Call {
                callee: rest_ref,
                this: None,
                args: vec![taint],
                kind: CallKind::Direct,
            },
        );

        let sub_ref = load_method_ref(&mut m, b_drv, sub_ctor);
        let _ = emit(
            &mut m,
            b_drv,
            Op::Call {
                callee: sub_ref,
                this: None,
                args: vec![taint],
                kind: CallKind::New,
            },
        );
        emit_void(&mut m, b_drv, Op::Return { value: None });
    }

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "print".to_owned(),
        }],
        ..TaintConfig::default()
    };
    let vrep = erek_ir::verify_module(&m);
    assert!(vrep.is_ok(), "invalid IR: {:?}", vrep.errors);
    let prepared = PreparedModule::borrowed(&m, &cfg);
    let (report, result) = run_taint_prepared_full(&prepared, &cfg);

    assert!(
        result
            .facts_at(dead_ret_iid, &Fact::Zero)
            .iter()
            .all(|f| !matches!(f, Fact::Taint(tf) if tf.base == TaintBase::Local(dead_params[0]))),
        "dead scalar `Local(param)` must be pruned before `Op::Return` in `deadScalarParam`"
    );
    assert!(
        report.hits.iter().any(|h| h.call == sink_field_wb),
        "parameter-field writeback `boxParam.x = TAINT` must survive to `Op::Return`: {:?}",
        report.hits
    );
    assert!(
        report.hits.iter().any(|h| h.call == sink_rest),
        "`CopyRestArgs` must retain tainted formal parameter: {:?}",
        report.hits
    );
    assert!(
        report.hits.iter().any(|h| h.call == sink_super),
        "`SuperForwardAllArgs` must retain tainted formal parameter: {:?}",
        report.hits
    );
}

#[test]
fn local_any_index_does_not_cut_non_numeric_named_prop_while_matching_numeric_indices() {
    let mut m = mk_module();
    let cid = ClassId::new(0);
    let album_sym = intern(&mut m, "isScreenShotAlbum");
    let zero_sym = intern(&mut m, "0");

    let (_, b_main, _, _) =
        add_static_method(&mut m, cid, "func_main_0", FunctionKind::Function, 0);
    // `arr` is an unresolved external array so `arr[0] = TAINT` keeps `Local` via `Array.prototype.push` /
    // or `v = copyRestArgs`? Even simpler: `Array.prototype.concat` / `split` or `HOST_INTENT`?
    // Wait: `arr = [TAINT]` via `Summary` (`String.prototype.split` produces `Local(v)` whole-value,
    // or `arr.map` / `for (x of ...)` — let's build `Local(v).[AnyIndex]` directly via `ArraySpread`
    // or `CopyRestArgs` or a summary `Param(0) -> ReturnField([AnyIndex])`, OR `StorePropIdx` on an
    // unknown local parameter `v`!).
    // Yes! In `testFn(v)`: `v[dynIdx] = TAINT` on an unkeyed `Param` `v` emits `Local(v).[AnyIndex]`!
    emit_void(&mut m, b_main, Op::Return { value: None });

    let (_, b_fn, _, params) =
        add_static_method(&mut m, cid, "albumLoop", FunctionKind::Function, 1);
    let v = params[0];
    let taint = try_get_global(&mut m, b_fn, "TAINT");
    let dyn_idx = try_get_global(&mut m, b_fn, "IDX");
    emit_void(
        &mut m,
        b_fn,
        Op::StorePropIdx {
            object: v,
            index: dyn_idx,
            value: taint,
        },
    );

    let non_numeric = emit(
        &mut m,
        b_fn,
        Op::LoadProp {
            object: v,
            name: album_sym,
        },
    );
    let numeric_named = emit(
        &mut m,
        b_fn,
        Op::LoadProp {
            object: v,
            name: zero_sym,
        },
    );
    let numeric_idx = emit(
        &mut m,
        b_fn,
        Op::LoadPropIdx {
            object: v,
            index: dyn_idx,
        },
    );

    let print_fn = try_get_global(&mut m, b_fn, "print");
    let sink_non_numeric = emit_inst(
        &mut m,
        b_fn,
        Op::Call {
            callee: print_fn,
            this: None,
            args: vec![non_numeric],
            kind: CallKind::Direct,
        },
    );
    let sink_numeric_named = emit_inst(
        &mut m,
        b_fn,
        Op::Call {
            callee: print_fn,
            this: None,
            args: vec![numeric_named],
            kind: CallKind::Direct,
        },
    );
    let sink_numeric_idx = emit_inst(
        &mut m,
        b_fn,
        Op::Call {
            callee: print_fn,
            this: None,
            args: vec![numeric_idx],
            kind: CallKind::Direct,
        },
    );
    emit_void(&mut m, b_fn, Op::Return { value: None });

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "print".to_owned(),
        }],
        ..TaintConfig::default()
    };
    let vrep = erek_ir::verify_module(&m);
    assert!(vrep.is_ok(), "invalid IR: {:?}", vrep.errors);
    let prepared = PreparedModule::borrowed(&m, &cfg);
    let (report, _) = run_taint_prepared_full(&prepared, &cfg);

    assert!(
        !report.hits.iter().any(|h| h.call == sink_non_numeric),
        "`Local(v).[AnyIndex]` must NOT cut non-numeric `v.isScreenShotAlbum`: {:?}",
        report.hits
    );
    assert!(
        report.hits.iter().any(|h| h.call == sink_numeric_named),
        "`Local(v).[AnyIndex]` must still cut numeric property `v[\"0\"]`: {:?}",
        report.hits
    );
    assert!(
        report.hits.iter().any(|h| h.call == sink_numeric_idx),
        "`Local(v).[AnyIndex]` must still cut `v[idx]`: {:?}",
        report.hits
    );
}

#[test]
fn new_lex_env_internal_closure_pruned_on_return_while_returned_closure_propagates() {
    let mut m = mk_module();
    let cid = ClassId::new(0);

    // 1. Uncalled sibling closure in the SAME ES module with `GetLexVar { level: 0, slot: 0 }`
    //    inside its own enclosing `NewLexEnv` (`static_lex_env` resolves its explicit site, so Rung-2
    //    must NOT treat it as an imprecise record-wide reader!).
    let (uncalled_inner, b_ui, _, _) =
        add_static_method(&mut m, cid, "uncalledInner", FunctionKind::Arrow, 0);
    {
        let v = emit(
            &mut m,
            b_ui,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        emit_void(&mut m, b_ui, Op::Return { value: Some(v) });
    }
    let (_, b_uo, _, _) =
        add_static_method(&mut m, cid, "uncalledOuter", FunctionKind::Function, 0);
    {
        let _ = emit(
            &mut m,
            b_uo,
            Op::NewLexEnv {
                parent: erek_ir::EnvBase::Current,
                num_vars: 1,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        let _ = emit(
            &mut m,
            b_uo,
            Op::DefineFunc {
                body: uncalled_inner,
                env: erek_ir::EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
        );
        emit_void(&mut m, b_uo, Op::Return { value: None });
    }

    // 2. `calleeWithInternalEnv()`: allocates `internal_env`, stores `TAINT` in `slot 0`,
    //    invokes `internalCb` locally (never returning `internalCb`), and returns `undefined`.
    let (internal_cb, b_icb, _, _) =
        add_static_method(&mut m, cid, "internalCb", FunctionKind::Arrow, 0);
    {
        let _read = emit(
            &mut m,
            b_icb,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        emit_void(&mut m, b_icb, Op::Return { value: None });
    }
    let (internal_owner, b_io, _, _) = add_static_method(
        &mut m,
        cid,
        "calleeWithInternalEnv",
        FunctionKind::Function,
        0,
    );
    let internal_env_site: InstId;
    {
        internal_env_site = emit_inst(
            &mut m,
            b_io,
            Op::NewLexEnv {
                parent: erek_ir::EnvBase::Current,
                num_vars: 1,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        let taint = try_get_global(&mut m, b_io, "TAINT");
        emit_void(
            &mut m,
            b_io,
            Op::PutLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                value: taint,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        let cb_val = emit(
            &mut m,
            b_io,
            Op::DefineFunc {
                body: internal_cb,
                env: erek_ir::EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
        );
        let _ = emit(
            &mut m,
            b_io,
            Op::Call {
                callee: cb_val,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_io, Op::Return { value: None });
    }

    // 3. `makeReturnedClosure()`: allocates `escaped_env`, stores `TAINT` in `slot 0`,
    //    and returns `escapedCb` which reads `GetLexVar { level: 0, slot: 0 }`.
    let (escaped_cb, b_ecb, _, _) =
        add_static_method(&mut m, cid, "escapedCb", FunctionKind::Arrow, 0);
    {
        let v = emit(
            &mut m,
            b_ecb,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        emit_void(&mut m, b_ecb, Op::Return { value: Some(v) });
    }
    let (make_closure, b_mc, _, _) = add_static_method(
        &mut m,
        cid,
        "makeReturnedClosure",
        FunctionKind::Function,
        0,
    );
    {
        let _ = emit(
            &mut m,
            b_mc,
            Op::NewLexEnv {
                parent: erek_ir::EnvBase::Current,
                num_vars: 1,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        let taint = try_get_global(&mut m, b_mc, "TAINT");
        emit_void(
            &mut m,
            b_mc,
            Op::PutLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                value: taint,
                kind: erek_ir::LexEnvKind::Plain,
            },
        );
        let cb_val = emit(
            &mut m,
            b_mc,
            Op::DefineFunc {
                body: escaped_cb,
                env: erek_ir::EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
        );
        emit_void(
            &mut m,
            b_mc,
            Op::Return {
                value: Some(cb_val),
            },
        );
    }

    // 4. `outerCaller()`: calls `calleeWithInternalEnv()`, then `fn = makeReturnedClosure()`, then `print(fn())`.
    let (_, b_out, _, _) = add_static_method(&mut m, cid, "outerCaller", FunctionKind::Function, 0);
    let after_internal_iid: InstId;
    let sink_returned_closure: InstId;
    {
        let io_ref = load_method_ref(&mut m, b_out, internal_owner);
        let _ = emit(
            &mut m,
            b_out,
            Op::Call {
                callee: io_ref,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        let mc_ref = load_method_ref(&mut m, b_out, make_closure);
        let mc_mov = emit(&mut m, b_out, Op::Mov { src: mc_ref });
        after_internal_iid = match m.value(mc_mov).unwrap().def {
            erek_ir::ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        };
        let res_v = emit(
            &mut m,
            b_out,
            Op::Call {
                callee: mc_mov,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        let out_v = emit(
            &mut m,
            b_out,
            Op::Call {
                callee: res_v,
                this: None,
                args: vec![],
                kind: CallKind::Dynamic,
            },
        );
        let print_fn = try_get_global(&mut m, b_out, "print");
        sink_returned_closure = emit_inst(
            &mut m,
            b_out,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![out_v],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_out, Op::Return { value: None });
    }

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "print".to_owned(),
        }],
        ..TaintConfig::default()
    };
    let vrep = erek_ir::verify_module(&m);
    assert!(vrep.is_ok(), "invalid IR: {:?}", vrep.errors);
    let prepared = PreparedModule::borrowed(&m, &cfg);
    let (report, result) = run_taint_prepared_full(&prepared, &cfg);

    assert!(
        report.hits.iter().any(|h| h.call == sink_returned_closure),
        "returned closure reading `NewLexEnv` in caller continuation must propagate taint to sink: {:?}",
        report.hits
    );
    assert!(
        !result
            .facts_at(after_internal_iid, &Fact::Zero)
            .iter()
            .any(|f| {
                matches!(
                    f,
                    Fact::Taint(tf) if matches!(&tf.base, TaintBase::Heap(s) if s.contains(internal_env_site))
                )
            }),
        "internal-only `NewLexEnv` (`{internal_env_site:?}`) must be pruned on return to `outerCaller`"
    );
}

/// `#99`: Multi-record ESM singleton exported from `CompA` to `CompB` (`S.secret = TAINT`)
/// reaches `CompB`'s sink, never cross-pollutes unrelated `CompC` (`arr[idx]` on unknown `arr`),
/// and prunes unread exported-singleton / unrelated-component helper heap facts despite `CompC`'s
/// `LoadPropDyn` populating `prop_unknown_cone` and `unknown_deref_cone`.
#[test]
fn multi_record_exported_singleton_scopes_harness_and_upward_observability() {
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
        let view_pu = try_get_global(&mut m, b_main_a, "BaseView");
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
        let view_pu = try_get_global(&mut m, b_main_b, "BaseView");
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
        let view_pu = try_get_global(&mut m, b_main_c, "BaseView");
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
        let view_pu = try_get_global(&mut m, b_main_d, "BaseView");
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
        platform_model: Some(crate::common::TestHostModel::arc()),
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
        "unrelated CompC (`arr[idx]` on unknown `arr`) must NEVER be cross-polluted through `__erek_lifecycle_harness__`: {:?}",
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
        .expect("expected synthesized lifecycle harness");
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
                "`__erek_lifecycle_harness__` must not carry pruned `D.secret`, `retBox.secret`, or `S.deadProp` at `{hiid:?}`"
            );
        }
    }
}

#[test]
fn closed_caller_numeric_dyn_key_and_define_class_static_singleton_precision_and_soundness() {
    use crate::common::{alloc_array, link};
    use erek_ir::function::{Edge, EdgeKind};
    use erek_ir::module::{ClassData, EsModule};
    use erek_ir::{CmpOp, Sym, UnOp};

    // `caller_mode`: `0` = all callers pass `Int32(0)`, `1` = second caller omits `start`,
    // `2` = second caller passes `"entryFromHap"`.
    let run_case = |caller_mode: u8| {
        let mut m = Module::new();
        for desc in ["LrecA;", "LrecB;"] {
            let cid = ClassId::new(m.classes.len() as u32);
            let dsym = m.sym.intern(desc);
            let mut cls = ClassData::new(dsym, dsym);
            cls.role = erek_ir::ClassRole::ModuleRecord;
            m.classes.push(cls);
            m.add_module_record(erek_ir::ModuleRecord {
                name: dsym,
                owner_class: Some(cid),
                entry_func: None,
                kind: erek_ir::ModuleRecordKind::Esm(EsModule {
                    imports: vec![],
                    exports: vec![],
                    module_requests: vec![],
                }),
            });
        }
        let (cid_a, cid_b) = (ClassId::new(0), ClassId::new(1));
        let entry_sym = intern(&mut m, "entryFromHap");
        let inst_sym = intern(&mut m, "instance");
        let secret_sym = intern(&mut m, "secret");
        let load_i32 = |m: &mut Module, b: BlockId, n: u32| {
            let c = push_const(m, Const::Int32(n));
            emit(m, b, Op::LoadConst(c))
        };
        let load_prop = |m: &mut Module, b: BlockId, object: ValueId, name: Sym| {
            emit(m, b, Op::LoadProp { object, name })
        };
        let store_prop =
            |m: &mut Module, b: BlockId, object: ValueId, name: Sym, value: ValueId| {
                emit_void(
                    m,
                    b,
                    Op::StoreProp {
                        object,
                        name,
                        value,
                    },
                );
            };
        let call_direct = |m: &mut Module, b: BlockId, callee: ValueId, args: Vec<ValueId>| {
            emit(
                m,
                b,
                Op::Call {
                    callee,
                    this: None,
                    args,
                    kind: CallKind::Direct,
                },
            )
        };
        let call_sink = |m: &mut Module, b: BlockId, callee: ValueId, arg: ValueId| {
            emit_inst(
                m,
                b,
                Op::Call {
                    callee,
                    this: None,
                    args: vec![arg],
                    kind: CallKind::Direct,
                },
            )
        };

        // Closed internal helper `updateItems(start, arr)`:
        // `i = Phi(start, Inc(ToNumeric(i)))`, `v = arr[i]` (`LoadPropDyn`).
        let (upd_fid, b_entry, _, upd_params) =
            add_static_method(&mut m, cid_a, "updateItems", FunctionKind::Function, 2);
        let b_loop = add_block(&mut m, upd_fid);
        let b_body = add_block(&mut m, upd_fid);
        let b_exit = add_block(&mut m, upd_fid);
        emit_void(&mut m, b_entry, Op::Branch { dest: b_loop });
        link(&mut m, b_entry, b_loop);

        let phi_i = emit(
            &mut m,
            b_loop,
            Op::Phi {
                entries: Vec::new(),
            },
        );
        let erek_ir::ValueDef::Inst(phi_iid) = m.value(phi_i).unwrap().def else {
            unreachable!()
        };
        let loaded_v = emit(
            &mut m,
            b_loop,
            Op::LoadPropDyn {
                object: upd_params[1],
                key: phi_i,
            },
        );
        let one_v = load_i32(&mut m, b_loop, 1);
        let cond = emit(
            &mut m,
            b_loop,
            Op::Compare {
                op: CmpOp::StrictEq,
                lhs: phi_i,
                rhs: one_v,
            },
        );
        emit_void(
            &mut m,
            b_loop,
            Op::CondBranch {
                cond,
                true_dest: b_exit,
                false_dest: b_body,
            },
        );
        link(&mut m, b_loop, b_exit);
        link(&mut m, b_loop, b_body);

        let num_i = emit(
            &mut m,
            b_body,
            Op::UnaryOp {
                op: UnOp::ToNumeric,
                operand: phi_i,
            },
        );
        let next_i = emit(
            &mut m,
            b_body,
            Op::UnaryOp {
                op: UnOp::Inc,
                operand: num_i,
            },
        );
        emit_void(&mut m, b_body, Op::Branch { dest: b_loop });
        link(&mut m, b_body, b_loop);
        let edge = |from| Edge {
            from,
            kind: EdgeKind::Normal,
        };
        m.insts[phi_iid.index()].op = Op::Phi {
            entries: vec![(edge(b_entry), upd_params[0]), (edge(b_body), next_i)],
        };
        emit_void(
            &mut m,
            b_exit,
            Op::Return {
                value: Some(loaded_v),
            },
        );

        let (cls_ctor, b_cctor, c_this, _) =
            add_static_method(&mut m, cid_a, "Cls", FunctionKind::Constructor, 0);
        emit_void(
            &mut m,
            b_cctor,
            Op::Return {
                value: Some(c_this),
            },
        );

        let (probe_b_fid, b_main_b, _, _) =
            add_static_method(&mut m, cid_b, "probeUnknownB", FunctionKind::Function, 0);
        let sink_unk_secret = {
            let get_unk = try_get_global(&mut m, b_main_b, "getUnknownRecv");
            let unk_recv = call_direct(&mut m, b_main_b, get_unk, vec![]);
            let unk_sec = load_prop(&mut m, b_main_b, unk_recv, secret_sym);
            let print_fn = try_get_global(&mut m, b_main_b, "print");
            let s = call_sink(&mut m, b_main_b, print_fn, unk_sec);
            emit_void(&mut m, b_main_b, Op::Return { value: None });
            s
        };

        let (sink_unk, sink_elem, sink_cls_own);
        let (_, b_main_a, _, _) =
            add_static_method(&mut m, cid_a, "func_main_0", FunctionKind::Function, 0);
        {
            let escaped = alloc_object(&mut m, b_main_a);
            let taint = try_get_global(&mut m, b_main_a, "TAINT");
            store_prop(&mut m, b_main_a, escaped, entry_sym, taint);
            let ext_esc = try_get_global(&mut m, b_main_a, "extEscape");
            let _ = call_direct(&mut m, b_main_a, ext_esc, vec![escaped]);

            let zero_v = load_i32(&mut m, b_main_a, 0);
            let get_unk_arr = try_get_global(&mut m, b_main_a, "getUnknownArr");
            let unk_arr = call_direct(&mut m, b_main_a, get_unk_arr, vec![]);
            let upd_ref = load_method_ref(&mut m, b_main_a, upd_fid);
            let r_unk = call_direct(&mut m, b_main_a, upd_ref, vec![zero_v, unk_arr]);
            let print_fn = try_get_global(&mut m, b_main_a, "print");
            sink_unk = call_sink(&mut m, b_main_a, print_fn, r_unk);

            let elem_arr = alloc_array(&mut m, b_main_a);
            emit_void(
                &mut m,
                b_main_a,
                Op::StorePropIdx {
                    object: elem_arr,
                    index: zero_v,
                    value: taint,
                },
            );
            let second_args = match caller_mode {
                0 => vec![zero_v, elem_arr],
                1 => vec![],
                _ => vec![load_string(&mut m, b_main_a, "entryFromHap"), elem_arr],
            };
            let r_elem = call_direct(&mut m, b_main_a, upd_ref, second_args);
            sink_elem = call_sink(&mut m, b_main_a, print_fn, r_elem);

            let cls_val = define_class_in(&mut m, b_main_a, cls_ctor, None, &[]);
            let new_cls = emit(
                &mut m,
                b_main_a,
                Op::Call {
                    callee: cls_val,
                    this: None,
                    args: vec![],
                    kind: CallKind::New,
                },
            );
            store_prop(&mut m, b_main_a, cls_val, inst_sym, new_cls);
            let loaded_inst = load_prop(&mut m, b_main_a, cls_val, inst_sym);
            store_prop(&mut m, b_main_a, loaded_inst, secret_sym, taint);
            let own_sec = load_prop(&mut m, b_main_a, loaded_inst, secret_sym);
            sink_cls_own = call_sink(&mut m, b_main_a, print_fn, own_sec);
            let probe_ref = load_method_ref(&mut m, b_main_a, probe_b_fid);
            let _ = call_direct(&mut m, b_main_a, probe_ref, vec![]);
            emit_void(&mut m, b_main_a, Op::Return { value: None });
        }

        let vrep = erek_ir::verify_module(&m);
        assert!(vrep.is_ok(), "invalid IR: {:?}", vrep.errors);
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
        let (report, _) = run_taint_prepared_full(&prepared, &cfg);
        assert_eq!(report.alias_rung_used, 2);
        (report, sink_unk, sink_elem, sink_cls_own, sink_unk_secret)
    };

    let (rep0, sink_unk0, sink_elem0, sink_cls0, sink_unk_sec0) = run_case(0);
    assert!(
        !rep0.hits.iter().any(|h| h.call == sink_unk0),
        "{:?}",
        rep0.hits
    );
    let elem_hit = rep0
        .hits
        .iter()
        .find(|h| h.call == sink_elem0)
        .expect("elem taint");
    assert!(!elem_hit.path.is_empty());
    let cls_hit = rep0
        .hits
        .iter()
        .find(|h| h.call == sink_cls0)
        .expect("cls.instance.secret");
    assert!(!cls_hit.path.is_empty());
    assert!(
        !rep0.hits.iter().any(|h| h.call == sink_unk_sec0),
        "{:?}",
        rep0.hits
    );

    for mode in [1u8, 2u8] {
        let (rep_fb, sink_unk_fb, _, _, _) = run_case(mode);
        let fb_hit = rep_fb
            .hits
            .iter()
            .find(|h| h.call == sink_unk_fb)
            .expect("fallback hit");
        assert!(!fb_hit.path.is_empty());
    }
}
