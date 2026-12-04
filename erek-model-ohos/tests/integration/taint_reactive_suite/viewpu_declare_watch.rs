//! `ViewPU.declareWatch` propagation & user-overridden `declareWatch` safety.

use super::*;

pub(crate) fn add_fn_in(
    m: &mut Module,
    cid: ClassId,
    name: &str,
    kind: FunctionKind,
    n_params: usize,
) -> (FuncId, BlockId) {
    let sym = m.sym.intern(name);
    let fid = FuncId::new(m.functions.len() as u32);
    let mut fd = FunctionData::new(cid, sym, kind);
    fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    if name == "func_main_0" {
        fd.role = FuncRole::ModuleInit;
        if let Some(mrid) = m.classes[cid.index()].module_record
            && let Some(rec) = m.module_record_mut(mrid)
        {
            rec.entry_func = Some(fid);
        }
    } else if name == "<cctor>" {
        fd.role = FuncRole::ClassStaticInit;
    } else if name == "__erek_ohos_harness__" {
        fd.role = FuncRole::SyntheticHarness;
    }
    for i in 0..n_params {
        let pv = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Param(i as u16),
            ty: Ty::Any,
        });
        fd.params.push(pv);
    }
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    fd.blocks.push(bid);
    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);
    (fid, bid)
}

pub(crate) fn push_op(m: &mut Module, bid: BlockId, op: Op, with_res: bool) -> (InstId, ValueId) {
    let iid = InstId::new(m.insts.len() as u32);
    let rv = if with_res {
        let v = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Inst(iid),
            ty: Ty::Any,
        });
        Some(v)
    } else {
        None
    };
    m.insts.push(Inst {
        op,
        result: rv,
        block: bid,
        loc: None,
    });
    m.blocks[bid.index()].insts.push(iid);
    (iid, rv.unwrap_or(ValueId::new(0)))
}

#[test]
fn viewpu_declare_watch_propagates_this_and_prop_without_escaping_or_misbinding_cb() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lwatch_view;");
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    c0.role = ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: Vec::new(),
            imports: Vec::new(),
            exports: Vec::new(),
        }),
    });
    let d_peer = m.sym.intern("Lwatch_peer;");
    let cid1 = ClassId::new(1);
    let mut c1 = ClassData::new(d_peer, d_peer);
    c1.role = ClassRole::ModuleRecord;
    m.classes.push(c1);
    m.add_module_record(ModuleRecord {
        name: d_peer,
        owner_class: Some(cid1),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: Vec::new(),
            imports: Vec::new(),
            exports: Vec::new(),
        }),
    });

    let s_secret = m.sym.intern("SECRET_SRC");
    let s_prop_src = m.sym.intern("TAINTED_PROP_NAME");
    let s_view_pu = m.sym.intern("ViewPU");
    let s_create = m.sym.intern("create");
    let s_secret_f = m.sym.intern("secret");
    let s_ds_f = m.sym.intern("dataSource");
    let s_decl_watch = m.sym.intern("declareWatch");
    let s_on_changed = m.sym.intern("onPropChanged");
    let s_initial_render = m.sym.intern("initialRender");
    let s_sink_secret = m.sym.intern("sink_watch_secret");
    let s_sink_prop = m.sym.intern("sink_watch_prop0");
    let s_sink_bad_p1 = m.sym.intern("sink_watch_bad_p1");
    let s_sink_bad_ret = m.sym.intern("sink_watch_bad_ret");
    let c_prop_lit = {
        let sp = m.sym.intern("prop");
        m.consts.push(Const::String(sp))
    };

    // Sealed `AlbumDataSource` owned by the `ViewPU` component.
    let (ds_ctor, b_dsc) = add_fn_in(&mut m, cid, "AlbumDataSource", FunctionKind::Constructor, 3);
    let _ = push_op(&mut m, b_dsc, Op::Return { value: None }, false);

    // `onPropChanged(propName, extraUnused)`:
    // - `params[2]` = `this` (`this.secret` -> `sink_watch_secret`)
    // - `params[3]` = `propName` (formal 0 -> `sink_watch_prop0`)
    // - `params[4]` = formal 1 (`watchCb` MUST NOT be mapped here -> `sink_watch_bad_p1`)
    let (f_watch, b_w) = add_fn_in(&mut m, cid, "onPropChanged", FunctionKind::Function, 5);
    let p_w_this = m.functions[f_watch.index()].params[2];
    let p_w_p0 = m.functions[f_watch.index()].params[3];
    let p_w_p1 = m.functions[f_watch.index()].params[4];
    let (_, v_w_sec) = push_op(
        &mut m,
        b_w,
        Op::LoadProp {
            object: p_w_this,
            name: s_secret_f,
        },
        true,
    );
    let (_, v_s1) = push_op(
        &mut m,
        b_w,
        Op::TryGetGlobal {
            name: s_sink_secret,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_w,
        Op::Call {
            callee: v_s1,
            this: None,
            args: vec![v_w_sec],
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, v_s2) = push_op(
        &mut m,
        b_w,
        Op::TryGetGlobal {
            name: s_sink_prop,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_w,
        Op::Call {
            callee: v_s2,
            this: None,
            args: vec![p_w_p0],
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, v_s3) = push_op(
        &mut m,
        b_w,
        Op::TryGetGlobal {
            name: s_sink_bad_p1,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_w,
        Op::Call {
            callee: v_s3,
            this: None,
            args: vec![p_w_p1],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_w,
        Op::Return {
            value: Some(v_w_sec),
        },
        false,
    );

    // Closure `@Watch` callback capturing a tainted value so `DefineFunc` itself is tainted,
    // testing that `args[1]` (`watchCb`) is NOT mapped into formal 1 and return is NOT bled.
    let (f_watch_cls, b_wc) = add_fn_in(&mut m, cid, "watchClosure", FunctionKind::Arrow, 5);
    let p_wc_p1 = m.functions[f_watch_cls.index()].params[4];
    let (_, v_s3b) = push_op(
        &mut m,
        b_wc,
        Op::TryGetGlobal {
            name: s_sink_bad_p1,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_wc,
        Op::Call {
            callee: v_s3b,
            this: None,
            args: vec![p_wc_p1],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_op(&mut m, b_wc, Op::Return { value: None }, false);

    // `WatchPage` constructor: sets `this.secret = SECRET_SRC`, `this.dataSource = new AlbumDataSource()`,
    // calls `this.declareWatch(TAINTED_PROP_NAME, this.onPropChanged)` and `this.declareWatch("prop", taintedClosure)`.
    let (v_ctor, b_vc) = add_fn_in(&mut m, cid, "WatchPage", FunctionKind::Constructor, 3);
    let p_vc_this = m.functions[v_ctor.index()].params[2];
    let (_, v_sec) = push_op(
        &mut m,
        b_vc,
        Op::TryGetGlobal {
            name: s_secret,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_vc,
        Op::StoreProp {
            object: p_vc_this,
            name: s_secret_f,
            value: v_sec,
        },
        false,
    );
    let (_, v_ds_cls_lex) = push_op(
        &mut m,
        b_vc,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let (s_ds_inst, v_ds_inst) = push_op(
        &mut m,
        b_vc,
        Op::Call {
            callee: v_ds_cls_lex,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_vc,
        Op::StoreProp {
            object: p_vc_this,
            name: s_ds_f,
            value: v_ds_inst,
        },
        false,
    );

    let (_, v_prop_tainted) = push_op(
        &mut m,
        b_vc,
        Op::TryGetGlobal {
            name: s_prop_src,
            default: None,
        },
        true,
    );
    let (_, v_on_ch) = push_op(
        &mut m,
        b_vc,
        Op::LoadProp {
            object: p_vc_this,
            name: s_on_changed,
        },
        true,
    );
    let (_, v_dw1) = push_op(
        &mut m,
        b_vc,
        Op::LoadProp {
            object: p_vc_this,
            name: s_decl_watch,
        },
        true,
    );
    let (_, v_dw1_ret) = push_op(
        &mut m,
        b_vc,
        Op::Call {
            callee: v_dw1,
            this: Some(p_vc_this),
            args: vec![v_prop_tainted, v_on_ch],
            kind: CallKind::Dynamic,
        },
        true,
    );

    let (_, v_tainted_cb) = push_op(
        &mut m,
        b_vc,
        Op::DefineFunc {
            body: f_watch_cls,
            env: EnvBase::Current,
            captures: vec![(s_secret_f, v_sec)],
            length: 2,
        },
        true,
    );
    let (_, v_prop_const) = push_op(&mut m, b_vc, Op::LoadConst(c_prop_lit), true);
    let (_, v_dw2) = push_op(
        &mut m,
        b_vc,
        Op::LoadProp {
            object: p_vc_this,
            name: s_decl_watch,
        },
        true,
    );
    let (_, v_dw2_ret) = push_op(
        &mut m,
        b_vc,
        Op::Call {
            callee: v_dw2,
            this: Some(p_vc_this),
            args: vec![v_prop_const, v_tainted_cb],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (_, v_s_ret) = push_op(
        &mut m,
        b_vc,
        Op::TryGetGlobal {
            name: s_sink_bad_ret,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_vc,
        Op::Call {
            callee: v_s_ret,
            this: None,
            args: vec![v_dw1_ret, v_dw2_ret],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_op(&mut m, b_vc, Op::Return { value: None }, false);

    let (v_render, b_vr) = add_fn_in(&mut m, cid, "initialRender", FunctionKind::Function, 3);
    let _ = push_op(&mut m, b_vr, Op::Return { value: None }, false);

    let (_f_main, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let _ = push_op(
        &mut m,
        b_main,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let c0 = m.consts.push(Const::Int32(0));
    let empty_members = m.consts.push_array(vec![c0]);
    let (_, v_ds_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ds_ctor,
            heritage: None,
            members: empty_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: v_ds_cls,
            kind: LexEnvKind::Plain,
        },
        false,
    );

    let (_, v_vpu_g) = push_op(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: s_view_pu,
            default: None,
        },
        true,
    );
    let c_oc_n = m.consts.push(Const::String(s_on_changed));
    let c_oc_r = m.consts.push(Const::method_ref(f_watch));
    let c_ir_n = m.consts.push(Const::String(s_initial_render));
    let c_ir_r = m.consts.push(Const::method_ref(v_render));
    let c_aff = m.consts.push(Const::Int32(2));
    let c_cnt2 = m.consts.push(Const::Int32(2));
    let v_members = m
        .consts
        .push_array(vec![c_oc_n, c_oc_r, c_aff, c_ir_n, c_ir_r, c_aff, c_cnt2]);
    let (_, v_view_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: v_ctor,
            heritage: Some(v_vpu_g),
            members: v_members,
            member_attrs: Vec::new(),
            count: 2,
        })),
        true,
    );
    let (s_view_inst, v_view_inst) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_view_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let (_, v_vpu_cr) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_vpu_g,
            name: s_create,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_vpu_cr,
            this: Some(v_vpu_g),
            args: vec![v_view_inst],
            kind: CallKind::Dynamic,
        },
        false,
    );
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let cfg = TaintConfig {
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "SECRET_SRC".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINTED_PROP_NAME".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_watch_secret".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_watch_prop0".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_watch_bad_p1".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_watch_bad_ret".to_owned(),
            },
        ],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };
    let rep = erek_taint::run_taint(&m, &cfg);
    assert!(
        rep.hits.iter().any(|h| h.sink == "sink_watch_secret"),
        "this.declareWatch must propagate this.secret into watchCb this: {:?}",
        rep.hits
    );
    assert!(
        rep.hits.iter().any(|h| h.sink == "sink_watch_prop0"),
        "this.declareWatch must propagate tainted propName (args[0]) into watchCb formal 0: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.sink == "sink_watch_bad_p1"),
        "this.declareWatch must NOT map watchCb (args[1]) into watchCb formal 1: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.sink == "sink_watch_bad_ret"),
        "this.declareWatch void return must suppress native_identity and watchCb return bleed: {:?}",
        rep.hits
    );

    let (aug, harness_fid) =
        crate::taint_reactive::synth_cloned(&m, None).expect("ViewPU harness must synthesize");
    let prob = crate::taint_reactive::TestTaintInspector::build(&aug, Some(harness_fid));
    assert!(
        !prob.site_may_reach_unknown(s_view_inst),
        "ViewPU instance must not host-escape across this.declareWatch"
    );
    assert!(
        !prob.site_may_reach_unknown(s_ds_inst),
        "AlbumDataSource owned by ViewPU must not host-escape"
    );
}

#[test]
fn viewpu_user_overridden_declare_watch_is_not_hijacked_as_sdk_method() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Loverride_view;");
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    c0.role = ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: Vec::new(),
            imports: Vec::new(),
            exports: Vec::new(),
        }),
    });

    let s_secret = m.sym.intern("SECRET_SECOND_ARG");
    let s_view_pu = m.sym.intern("ViewPU");
    let s_decl_watch = m.sym.intern("declareWatch");
    let s_sink = m.sym.intern("sink_custom_declare_watch");
    let c_prop = {
        let sp = m.sym.intern("prop");
        m.consts.push(Const::String(sp))
    };

    // User-defined `declareWatch(a, b)` on `CustomView extends ViewPU` forwards `b` (`args[1]`) to sink.
    let (f_user_dw, b_dw) = add_fn_in(&mut m, cid, "declareWatch", FunctionKind::Function, 5);
    let p_dw_b = m.functions[f_user_dw.index()].params[4];
    let (_, v_sink) = push_op(
        &mut m,
        b_dw,
        Op::TryGetGlobal {
            name: s_sink,
            default: None,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_dw,
        Op::Call {
            callee: v_sink,
            this: None,
            args: vec![p_dw_b],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_op(&mut m, b_dw, Op::Return { value: None }, false);

    let (v_ctor, b_ctor) = add_fn_in(&mut m, cid, "CustomView", FunctionKind::Function, 3);
    let p_ctor_fn = m.functions[v_ctor.index()].params[0];
    let (_, v_this) = push_op(
        &mut m,
        b_ctor,
        Op::Call {
            callee: p_ctor_fn,
            this: None,
            args: Vec::new(),
            kind: CallKind::Super,
        },
        true,
    );
    let (_, v_prop) = push_op(&mut m, b_ctor, Op::LoadConst(c_prop), true);
    let (_, v_sec) = push_op(
        &mut m,
        b_ctor,
        Op::TryGetGlobal {
            name: s_secret,
            default: None,
        },
        true,
    );
    let (_, v_dw_m) = push_op(
        &mut m,
        b_ctor,
        Op::LoadProp {
            object: v_this,
            name: s_decl_watch,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::Call {
            callee: v_dw_m,
            this: Some(v_this),
            args: vec![v_prop, v_sec],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::Return {
            value: Some(v_this),
        },
        false,
    );

    let (_f_main, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_vpu) = push_op(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: s_view_pu,
            default: None,
        },
        true,
    );
    let c_dw_n = m.consts.push(Const::String(s_decl_watch));
    let c_dw_r = m.consts.push(Const::method_ref(f_user_dw));
    let c_cnt1 = m.consts.push(Const::Int32(1));
    let members = m.consts.push_array(vec![c_dw_n, c_dw_r, c_cnt1]);
    let (_, v_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: v_ctor,
            heritage: Some(v_vpu),
            members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "SECRET_SECOND_ARG".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink_custom_declare_watch".to_owned(),
        }],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };
    let rep = erek_taint::run_taint(&m, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_custom_declare_watch"),
        "user-overridden declareWatch(a, b) on ViewPU subclass must receive args[1] normally: {:?}",
        rep.hits
    );
}
