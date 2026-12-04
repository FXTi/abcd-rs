//! `UIAbility` arrow listener `this` sealing vs escaping closure & harness `LexEnv`.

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

pub(crate) fn get_global(m: &mut Module, bid: BlockId, name: Sym) -> ValueId {
    push_op(
        m,
        bid,
        Op::TryGetGlobal {
            name,
            default: None,
        },
        true,
    )
    .1
}

pub(crate) fn load_const(m: &mut Module, bid: BlockId, cid: ConstId) -> ValueId {
    push_op(m, bid, Op::LoadConst(cid), true).1
}

pub(crate) fn load_prop(m: &mut Module, bid: BlockId, object: ValueId, name: Sym) -> ValueId {
    push_op(m, bid, Op::LoadProp { object, name }, true).1
}

pub(crate) fn store_prop(m: &mut Module, bid: BlockId, object: ValueId, name: Sym, value: ValueId) {
    let _ = push_op(
        m,
        bid,
        Op::StoreProp {
            object,
            name,
            value,
        },
        false,
    );
}

pub(crate) fn call_method(
    m: &mut Module,
    bid: BlockId,
    recv: ValueId,
    method: Sym,
    args: Vec<ValueId>,
    with_res: bool,
) -> ValueId {
    let callee = load_prop(m, bid, recv, method);
    push_op(
        m,
        bid,
        Op::Call {
            callee,
            this: Some(recv),
            args,
            kind: CallKind::Dynamic,
        },
        with_res,
    )
    .1
}

pub(crate) fn call_sink(m: &mut Module, bid: BlockId, sink_sym: Sym, arg: ValueId) {
    let callee = get_global(m, bid, sink_sym);
    let _ = push_op(
        m,
        bid,
        Op::Call {
            callee,
            this: None,
            args: vec![arg],
            kind: CallKind::Direct,
        },
        false,
    );
}

pub(crate) fn ret_none(m: &mut Module, bid: BlockId) {
    let _ = push_op(m, bid, Op::Return { value: None }, false);
}

#[test]
fn uiability_arrow_listener_preserves_sealed_this_while_returning_closure_escapes_and_harness_tracks_lex_env()
 {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lentry/src/main/ets/CommonAbility;");
    let s_ohos_uiab = m.sym.intern("@ohos.app.ability.UIAbility");
    let s_default = m.sym.intern("default");
    let s_uiab = m.sym.intern("UIAbility");
    let s_common_ab = m.sym.intern("CommonAbility");
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    c0.role = ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: vec![ModuleRequest {
                specifier: s_ohos_uiab,
                lazy: false,
            }],
            imports: vec![ImportDecl::Regular {
                local_name: s_uiab,
                import_name: s_default,
                module_request: s_ohos_uiab,
            }],
            exports: vec![ExportDecl::Local {
                local_name: s_common_ab,
                export_name: s_default,
            }],
        }),
    });
    let d_peer = m.sym.intern("Lentry/src/main/ets/PeerModule;");
    let cid_peer = ClassId::new(1);
    let mut c_peer = ClassData::new(d_peer, d_peer);
    c_peer.role = ClassRole::ModuleRecord;
    m.classes.push(c_peer);
    m.add_module_record(ModuleRecord {
        name: d_peer,
        owner_class: Some(cid_peer),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule::default()),
    });

    let s_on_create = m.sym.intern("onCreate");
    let s_on_wsc = m.sym.intern("onWindowStageCreate");
    let s_on_fg = m.sym.intern("onForeground");
    let s_on_wse = m.sym.intern("onWindowStageEvent");
    let s_wse_fn_prop = m.sym.intern("onWindowStageEventFunc");
    let s_read_cap_prop = m.sym.intern("readCapturedSecret");
    let s_on = m.sym.intern("on");
    let s_params = m.sym.intern("parameters");
    let s_is_picker = m.sym.intern("isFromPicker");
    let s_ext_albums = m.sym.intern("extGetAlbums");
    let s_sink_picker_ok = m.sym.intern("sink_ability_picker_ok");
    let s_sink_lex_phase_ok = m.sym.intern("sink_lex_cross_phase_ok");
    let s_sink_bad_album = m.sym.intern("sink_bad_album_picker");

    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let s_ev_name = m.sym.intern("windowStageEvent");
    let c_ev_name = m.consts.push(Const::String(s_ev_name));
    let s_leak_name = m.sym.intern("leakEvent");
    let c_leak_name = m.consts.push(Const::String(s_leak_name));
    let c_zero = m.consts.push(Const::Int32(0));

    let (ab_ctor, b_ctor) = add_fn_in(&mut m, cid, "CommonAbility", FunctionKind::Constructor, 4);
    let p_ctor_fn = m.functions[ab_ctor.index()].params[0];
    let p_ctor_this = m.functions[ab_ctor.index()].params[2];
    let p_ctor_arg0 = m.functions[ab_ctor.index()].params[3];
    let (_, v_super_this) = push_op(
        &mut m,
        b_ctor,
        Op::Call {
            callee: p_ctor_fn,
            this: Some(p_ctor_this),
            args: vec![p_ctor_arg0],
            kind: CallKind::Super,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::Return {
            value: Some(v_super_this),
        },
        false,
    );

    // Helper method `onWindowStageEvent(event)` invoked by the arrow callback.
    let (f_on_wse, b_wse) = add_fn_in(&mut m, cid, "onWindowStageEvent", FunctionKind::Function, 4);
    ret_none(&mut m, b_wse);

    // Closure stored on `this.readCapturedSecret` in `onCreate` and invoked in `onForeground`.
    let (f_read_cap, b_rcap) = add_fn_in(&mut m, cid, "readCapClosure", FunctionKind::Function, 3);
    let (_, v_cap_val) = push_op(
        &mut m,
        b_rcap,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    call_sink(&mut m, b_rcap, s_sink_lex_phase_ok, v_cap_val);
    ret_none(&mut m, b_rcap);

    // `onCreate(want)`: stores `want.parameters.isFromPicker` onto `this.isFromPicker`, AND
    // captures it in `NewLexEnv` slot 0 on `this.readCapturedSecret = () => ...`.
    let (f_on_create, b_oc) = add_fn_in(&mut m, cid, "onCreate", FunctionKind::Function, 5);
    let p_oc_this = m.functions[f_on_create.index()].params[2];
    let p_oc_want = m.functions[f_on_create.index()].params[3];
    let v_w_params = load_prop(&mut m, b_oc, p_oc_want, s_params);
    let v_w_picker = load_prop(&mut m, b_oc, v_w_params, s_is_picker);
    store_prop(&mut m, b_oc, p_oc_this, s_is_picker, v_w_picker);
    let _ = push_op(
        &mut m,
        b_oc,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_oc,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: v_w_picker,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let (_, v_rc_df) = push_op(
        &mut m,
        b_oc,
        Op::DefineFunc {
            body: f_read_cap,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (_, v_rc_cl) = push_op(&mut m, b_oc, Op::AllocClosure { func: v_rc_df }, true);
    store_prop(&mut m, b_oc, p_oc_this, s_read_cap_prop, v_rc_cl);
    ret_none(&mut m, b_oc);

    // Void arrow callback `(e) => { this.onWindowStageEvent(e); }` capturing `this` via `NewLexEnv`.
    let (f_arrow_wse, b_awse) = add_fn_in(&mut m, cid, "wse_arrow", FunctionKind::Function, 4);
    let p_awse_ev = m.functions[f_arrow_wse.index()].params[3];
    let (_, v_lex_this) = push_op(
        &mut m,
        b_awse,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let _ = call_method(&mut m, b_awse, v_lex_this, s_on_wse, vec![p_awse_ev], false);
    ret_none(&mut m, b_awse);

    // Escaped callback `() => localSecretObj` that DOES return a heap object to host!
    let (f_leak_cb, b_lcb) = add_fn_in(&mut m, cid, "leak_cb", FunctionKind::Function, 3);
    let (s_local_secret_obj, v_secret_obj) =
        push_op(&mut m, b_lcb, Op::AllocObject { shape: empty_shape }, true);
    let _ = push_op(
        &mut m,
        b_lcb,
        Op::Return {
            value: Some(v_secret_obj),
        },
        false,
    );

    // `onWindowStageCreate(windowStage)`: creates `NewLexEnv` with `slot 0 = this`,
    // registers `this.onWindowStageEventFunc = (e) => ...` on `windowStage.on(...)`,
    // and also registers `leak_cb` on `windowStage.on(...)`.
    let (f_on_wsc, b_wsc) = add_fn_in(
        &mut m,
        cid,
        "onWindowStageCreate",
        FunctionKind::Function,
        4,
    );
    let p_wsc_this = m.functions[f_on_wsc.index()].params[2];
    let p_wsc_stage = m.functions[f_on_wsc.index()].params[3];
    let _ = push_op(
        &mut m,
        b_wsc,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_wsc,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: p_wsc_this,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let (_, v_awse_df) = push_op(
        &mut m,
        b_wsc,
        Op::DefineFunc {
            body: f_arrow_wse,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_awse_cl) = push_op(&mut m, b_wsc, Op::AllocClosure { func: v_awse_df }, true);
    store_prop(&mut m, b_wsc, p_wsc_this, s_wse_fn_prop, v_awse_cl);
    let v_loaded_cb = load_prop(&mut m, b_wsc, p_wsc_this, s_wse_fn_prop);
    let v_ev_str = load_const(&mut m, b_wsc, c_ev_name);
    let _ = call_method(
        &mut m,
        b_wsc,
        p_wsc_stage,
        s_on,
        vec![v_ev_str, v_loaded_cb],
        false,
    );

    let (_, v_leak_df) = push_op(
        &mut m,
        b_wsc,
        Op::DefineFunc {
            body: f_leak_cb,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (_, v_leak_cl) = push_op(&mut m, b_wsc, Op::AllocClosure { func: v_leak_df }, true);
    let v_leak_str = load_const(&mut m, b_wsc, c_leak_name);
    let _ = call_method(
        &mut m,
        b_wsc,
        p_wsc_stage,
        s_on,
        vec![v_leak_str, v_leak_cl],
        false,
    );
    ret_none(&mut m, b_wsc);

    // `onForeground`: reads `this.isFromPicker`, invokes `this.readCapturedSecret()`,
    // and checks that unrelated `extGetAlbums()[0].isFromPicker` stays clean!
    let (f_on_fg, b_fg) = add_fn_in(&mut m, cid, "onForeground", FunctionKind::Function, 3);
    let p_fg_this = m.functions[f_on_fg.index()].params[2];
    let v_own_picker = load_prop(&mut m, b_fg, p_fg_this, s_is_picker);
    call_sink(&mut m, b_fg, s_sink_picker_ok, v_own_picker);
    let _ = call_method(&mut m, b_fg, p_fg_this, s_read_cap_prop, Vec::new(), false);

    let v_pah = get_global(&mut m, b_fg, s_ext_albums);
    let (_, v_albums) = push_op(
        &mut m,
        b_fg,
        Op::Call {
            callee: v_pah,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let v_idx0 = load_const(&mut m, b_fg, c_zero);
    let (_, v_album0) = push_op(
        &mut m,
        b_fg,
        Op::LoadPropIdx {
            object: v_albums,
            index: v_idx0,
        },
        true,
    );
    let v_album_picker = load_prop(&mut m, b_fg, v_album0, s_is_picker);
    call_sink(&mut m, b_fg, s_sink_bad_album, v_album_picker);
    ret_none(&mut m, b_fg);

    // `func_main_0`: defines `CommonAbility` with `[onCreate, onWindowStageCreate, onWindowStageEvent, onForeground]`.
    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_uiab_imp) = push_op(
        &mut m,
        b_main,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let mut mem_items = Vec::new();
    for (msym, mfid) in [
        (s_on_create, f_on_create),
        (s_on_wsc, f_on_wsc),
        (s_on_wse, f_on_wse),
        (s_on_fg, f_on_fg),
    ] {
        mem_items.push(m.consts.push(Const::String(msym)));
        mem_items.push(m.consts.push(Const::method_ref(mfid)));
    }
    mem_items.push(m.consts.push(Const::Int32(4)));
    let ab_members = m.consts.push_array(mem_items);
    let (_, v_ab_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ab_ctor,
            heritage: Some(v_uiab_imp),
            members: ab_members,
            member_attrs: Vec::new(),
            count: 4,
        })),
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::StoreModuleVar {
            index: 0,
            value: v_ab_cls,
        },
        false,
    );
    ret_none(&mut m, b_main);

    let mut cfg = erek_model_ohos::ohos_preset();
    cfg.sinks.extend([
        SinkSpec::Call {
            name: "sink_ability_picker_ok".to_owned(),
        },
        SinkSpec::Call {
            name: "sink_lex_cross_phase_ok".to_owned(),
        },
        SinkSpec::Call {
            name: "sink_bad_album_picker".to_owned(),
        },
    ]);

    let rep = erek_taint::run_taint(&m, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_ability_picker_ok" && !h.path.is_empty()),
        "expected CommonAbility.isFromPicker hit: {:?}",
        rep.hits
    );
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_lex_cross_phase_ok" && !h.path.is_empty()),
        "HarnessHeapEscape must preserve closure-captured NewLexEnv across phases: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.sink == "sink_bad_album_picker"),
        "arrow listener on windowStage.on must NOT leak CommonAbility.isFromPicker to unknown albums: {:?}",
        rep.hits
    );

    let (aug, harness_fid) =
        crate::taint_reactive::synth_cloned(&m, None).expect("UIAbility harness must synthesize");
    let prob = crate::taint_reactive::TestTaintInspector::build(&aug, Some(harness_fid));
    let h_fd = aug.func(harness_fid).expect("harness func");
    let mut found_ab_inst = false;
    for &hb in &h_fd.blocks {
        let Some(hbb) = aug.block(hb) else { continue };
        for &hiid in &hbb.insts {
            if matches!(
                aug.inst(hiid).map(|i| &i.op),
                Some(Op::Call {
                    kind: CallKind::New,
                    ..
                })
            ) && prob.cg.callees_of_call_at(hiid).contains(&ab_ctor)
            {
                found_ab_inst = true;
                assert!(
                    !prob.site_may_reach_unknown(hiid),
                    "CommonAbility instance {hiid:?} must NOT be in escaped_sites"
                );
            }
        }
    }
    assert!(found_ab_inst, "harness must construct CommonAbility");
    assert!(
        prob.site_may_reach_unknown(s_local_secret_obj),
        "heap object returned from externally-invocable leak_cb MUST be in escaped_sites"
    );
}
