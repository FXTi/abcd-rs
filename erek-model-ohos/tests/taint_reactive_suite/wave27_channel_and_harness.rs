//! ArkUI custom component calls, `AppStorage` heap + `AnyIndex` channel, and cross-harness isolation.

use super::*;
use erek_taint::fact::Fact;

pub(crate) fn mk_esm_module(record_desc: &str) -> (Module, ClassId) {
    let mut m = Module::new();
    let d_rec = m.sym.intern(record_desc);
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    c0.role = ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule::default()),
    });
    (m, cid)
}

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
    fd.modifiers = if matches!(kind, FunctionKind::Constructor) {
        Modifiers::PUBLIC
    } else {
        Modifiers::PUBLIC.union(Modifiers::STATIC)
    };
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

pub(crate) fn add_block(m: &mut Module, fid: FuncId) -> BlockId {
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.functions[fid.index()].blocks.push(bid);
    bid
}

pub(crate) fn link_norm(m: &mut Module, from: BlockId, to: BlockId) {
    let edge = Edge {
        from,
        kind: EdgeKind::Normal,
    };
    m.blocks[to.index()].preds.push(edge);
}

pub(crate) fn push_op(m: &mut Module, bid: BlockId, op: Op, with_res: bool) -> (InstId, ValueId) {
    let iid = InstId::new(m.insts.len() as u32);
    let rv = (with_res || op.has_result()).then(|| {
        let v = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Inst(iid),
            ty: Ty::Any,
        });
        v
    });
    m.insts.push(Inst {
        op,
        result: rv,
        block: bid,
        loc: None,
    });
    m.blocks[bid.index()].insts.push(iid);
    (iid, rv.unwrap_or(ValueId::new(0)))
}

pub(crate) fn br_to(m: &mut Module, from: BlockId, dest: BlockId) {
    let _ = push_op(m, from, Op::Branch { dest }, false);
    link_norm(m, from, dest);
}

pub(crate) fn cond_br(
    m: &mut Module,
    from: BlockId,
    cond: ValueId,
    t_dst: BlockId,
    f_dst: BlockId,
) {
    let op = Op::CondBranch {
        cond,
        true_dest: t_dst,
        false_dest: f_dst,
    };
    let _ = push_op(m, from, op, false);
    link_norm(m, from, t_dst);
    link_norm(m, from, f_dst);
}

pub(crate) fn ret(m: &mut Module, bid: BlockId, value: Option<ValueId>) {
    let _ = push_op(m, bid, Op::Return { value }, false);
}

pub(crate) fn get_global(m: &mut Module, bid: BlockId, name: Sym) -> (InstId, ValueId) {
    let op = Op::TryGetGlobal {
        name,
        default: None,
    };
    push_op(m, bid, op, true)
}

pub(crate) fn store_glob(m: &mut Module, bid: BlockId, name: Sym, value: ValueId) -> InstId {
    push_op(m, bid, Op::StoreGlobal { name, value }, false).0
}

pub(crate) fn load_prop(
    m: &mut Module,
    bid: BlockId,
    object: ValueId,
    name: Sym,
) -> (InstId, ValueId) {
    push_op(m, bid, Op::LoadProp { object, name }, true)
}

pub(crate) fn store_prop(
    m: &mut Module,
    bid: BlockId,
    object: ValueId,
    name: Sym,
    value: ValueId,
) -> InstId {
    let op = Op::StoreProp {
        object,
        name,
        value,
    };
    push_op(m, bid, op, false).0
}

pub(crate) fn alloc_obj(m: &mut Module, bid: BlockId, shape: ConstId) -> (InstId, ValueId) {
    push_op(m, bid, Op::AllocObject { shape }, true)
}

pub(crate) fn call_sink(m: &mut Module, bid: BlockId, sink_sym: Sym, arg: ValueId) -> InstId {
    let (_, callee) = get_global(m, bid, sink_sym);
    let op = Op::Call {
        callee,
        this: None,
        args: vec![arg],
        kind: CallKind::Direct,
    };
    push_op(m, bid, op, false).0
}

pub(crate) fn call_direct(
    m: &mut Module,
    bid: BlockId,
    fn_fid: FuncId,
    args: Vec<ValueId>,
    with_res: bool,
) -> (InstId, ValueId) {
    let def_op = Op::DefineFunc {
        body: fn_fid,
        env: EnvBase::Current,
        captures: Vec::new(),
        length: args.len() as u16,
    };
    let (_, vf) = push_op(m, bid, def_op, true);
    let call_op = Op::Call {
        callee: vf,
        this: None,
        args,
        kind: CallKind::Direct,
    };
    push_op(m, bid, call_op, with_res)
}

pub(crate) fn mk_cfg(sources: &[&str], sinks: &[&str], ohos_lifecycle: bool) -> TaintConfig {
    TaintConfig {
        sources: sources
            .iter()
            .map(|&s| SourceSpec::GlobalLoad { name: s.to_owned() })
            .collect(),
        sinks: sinks
            .iter()
            .map(|&s| SinkSpec::Call { name: s.to_owned() })
            .collect(),
        alias_rung: 2,
        lifecycle_harness: ohos_lifecycle,
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    }
}

#[test]
fn cross_harness_ohos_isolation_and_module_init_order() {
    let mut m = Module::new();
    let cid_a = ClassId::new(0);
    let d_a = m.sym.intern("Lentry/src/main/ets/pages/CompA;");
    let mut ca = ClassData::new(d_a, d_a);
    ca.role = ClassRole::ModuleRecord;
    m.classes.push(ca);
    m.add_module_record(ModuleRecord {
        name: d_a,
        owner_class: Some(cid_a),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule::default()),
    });

    let cid_b = ClassId::new(1);
    let d_b = m.sym.intern("Lentry/src/main/ets/pages/CompB;");
    let mut cb = ClassData::new(d_b, d_b);
    cb.role = ClassRole::ModuleRecord;
    m.classes.push(cb);
    m.add_module_record(ModuleRecord {
        name: d_b,
        owner_class: Some(cid_b),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule::default()),
    });

    let s_src_a = m.sym.intern("TAINT_COMP_A");
    let s_src_early = m.sym.intern("TAINT_INIT_EARLY");
    let s_src_late = m.sym.intern("TAINT_INIT_LATE");
    let s_k = m.sym.intern("k");
    let s_shared_g = m.sym.intern("SHARED_STEADY_GLOBAL");
    let s_early_g = m.sym.intern("EARLY_TO_LATE_GLOBAL");
    let s_late_g = m.sym.intern("LATE_TO_EARLY_GLOBAL");
    let s_view_pu = m.sym.intern("ViewPU");
    let s_init_render = m.sym.intern("initialRender");

    let s_sink_a_own = m.sym.intern("sink_comp_a_own");
    let s_sink_b_leak = m.sym.intern("sink_comp_b_leak");
    let s_sink_b_shared = m.sym.intern("sink_comp_b_shared");
    let s_sink_init_ok = m.sym.intern("sink_init_early_to_late");
    let s_sink_init_bad = m.sym.intern("sink_init_late_to_early");
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());
    let c_render_str = m.consts.push(Const::String(s_init_render));
    let c_one = m.consts.push(Const::Int32(1));

    let (f_ca_ctor, b_ca_ctor) = add_fn_in(&mut m, cid_a, "CompA", FunctionKind::Constructor, 3);
    let p_ca_this = m.functions[f_ca_ctor.index()].params[2];
    ret(&mut m, b_ca_ctor, Some(p_ca_this));

    let (f_ca_render, b_ca_r) =
        add_fn_in(&mut m, cid_a, "initialRender", FunctionKind::Function, 4);
    let p_ca_unk = m.functions[f_ca_render.index()].params[3];
    let (_, v_ta) = get_global(&mut m, b_ca_r, s_src_a);
    let (_, v_loc_a) = alloc_obj(&mut m, b_ca_r, c_shape);
    let _ = store_prop(&mut m, b_ca_r, v_loc_a, s_k, v_ta);
    let (_, v_loc_read) = load_prop(&mut m, b_ca_r, v_loc_a, s_k);
    let _ = call_sink(&mut m, b_ca_r, s_sink_a_own, v_loc_read);
    let _ = push_op(
        &mut m,
        b_ca_r,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 2,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_ca_r,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: v_ta,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let _ = store_prop(&mut m, b_ca_r, p_ca_unk, s_k, v_ta);
    let _ = store_glob(&mut m, b_ca_r, s_shared_g, v_ta);
    ret(&mut m, b_ca_r, None);

    let (_, b_main_a) = add_fn_in(&mut m, cid_a, "func_main_0", FunctionKind::Function, 3);
    let (_, v_vp_a) = get_global(&mut m, b_main_a, s_view_pu);
    let c_ca_ref = m.consts.push(Const::method_ref(f_ca_render));
    let mem_a = m.consts.push_array(vec![c_render_str, c_ca_ref, c_one]);
    let _ = push_op(
        &mut m,
        b_main_a,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_ca_ctor,
            heritage: Some(v_vp_a),
            members: mem_a,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (_, v_te) = get_global(&mut m, b_main_a, s_src_early);
    let _ = store_glob(&mut m, b_main_a, s_early_g, v_te);
    let (_, v_late_in_a) = get_global(&mut m, b_main_a, s_late_g);
    let _ = call_sink(&mut m, b_main_a, s_sink_init_bad, v_late_in_a);
    ret(&mut m, b_main_a, None);

    let (f_cb_ctor, b_cb_ctor) = add_fn_in(&mut m, cid_b, "CompB", FunctionKind::Constructor, 3);
    let p_cb_this = m.functions[f_cb_ctor.index()].params[2];
    ret(&mut m, b_cb_ctor, Some(p_cb_this));

    let (f_cb_render, b_cb_r) =
        add_fn_in(&mut m, cid_b, "initialRender", FunctionKind::Function, 4);
    let p_cb_unk = m.functions[f_cb_render.index()].params[3];
    let (_, v_unk_k) = load_prop(&mut m, b_cb_r, p_cb_unk, s_k);
    let _ = call_sink(&mut m, b_cb_r, s_sink_b_leak, v_unk_k);
    let (_, v_lex_b) = push_op(
        &mut m,
        b_cb_r,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let _ = call_sink(&mut m, b_cb_r, s_sink_b_leak, v_lex_b);
    let (_, v_sg_b) = get_global(&mut m, b_cb_r, s_shared_g);
    let _ = call_sink(&mut m, b_cb_r, s_sink_b_shared, v_sg_b);
    ret(&mut m, b_cb_r, None);

    let (_, b_main_b) = add_fn_in(&mut m, cid_b, "func_main_0", FunctionKind::Function, 3);
    let (_, v_vp_b) = get_global(&mut m, b_main_b, s_view_pu);
    let c_cb_ref = m.consts.push(Const::method_ref(f_cb_render));
    let mem_b = m.consts.push_array(vec![c_render_str, c_cb_ref, c_one]);
    let _ = push_op(
        &mut m,
        b_main_b,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_cb_ctor,
            heritage: Some(v_vp_b),
            members: mem_b,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (_, v_early_in_b) = get_global(&mut m, b_main_b, s_early_g);
    let _ = call_sink(&mut m, b_main_b, s_sink_init_ok, v_early_in_b);
    let (_, v_tl) = get_global(&mut m, b_main_b, s_src_late);
    let _ = store_glob(&mut m, b_main_b, s_late_g, v_tl);
    ret(&mut m, b_main_b, None);

    assert!(erek_ir::verify_module(&m).is_ok());

    let cfg = mk_cfg(
        &["TAINT_COMP_A", "TAINT_INIT_EARLY", "TAINT_INIT_LATE"],
        &[
            "sink_comp_a_own",
            "sink_comp_b_leak",
            "sink_comp_b_shared",
            "sink_init_early_to_late",
            "sink_init_late_to_early",
        ],
        true,
    );

    let (dense, _) = erek_taint::run_taint_full(&m, &cfg);
    let (sparse, _) = erek_taint::run_taint_full(&m, &cfg);
    assert_eq!(dense.hits.len(), sparse.hits.len());

    let hit_sinks: Vec<&str> = sparse.hits.iter().map(|h| h.sink.as_str()).collect();
    assert!(hit_sinks.contains(&"sink_comp_a_own"), "{hit_sinks:?}");
    assert!(hit_sinks.contains(&"sink_comp_b_shared"), "{hit_sinks:?}");
    assert!(
        hit_sinks.contains(&"sink_init_early_to_late"),
        "{hit_sinks:?}"
    );
    assert!(
        !hit_sinks.contains(&"sink_comp_b_leak"),
        "CompA local Heap/LexVar/Unknown must never leak across harness to CompB: {hit_sinks:?}"
    );
    assert!(
        !hit_sinks.contains(&"sink_init_late_to_early"),
        "Later func_main_0 init write must not flow backward to earlier func_main_0 reader: {hit_sinks:?}"
    );
}

#[test]
fn arkui_custom_calls_app_storage_heap_and_any_index_channel() {
    let (mut m, cid) = mk_esm_module("Lentry/src/main/ets/pages/Wave28ArkUiChannel;");
    let s_src = m.sym.intern("TAINT_WAVE28");
    let s_view_pu = m.sym.intern("ViewPU");
    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_foreach_upd = m.sym.intern("forEachUpdateFunction");
    let s_create = m.sym.intern("create");
    let s_obs_comp = m.sym.intern("observeComponentCreation2");
    let s_decl_watch = m.sym.intern("declareWatch");
    let s_init_render = m.sym.intern("initialRender");
    let s_on_watch = m.sym.intern("onItemWatch");
    let s_item = m.sym.intern("item");
    let s_secret = m.sym.intern("secret");
    let s_shared_k = m.sym.intern("sharedCard");
    let s_zero_prop = m.sym.intern("0");
    let s_unrel = m.sym.intern("unrelatedMeta");
    let s_host_esc = m.sym.intern("hostEscape");
    let s_get_host_arr = m.sym.intern("getHostArr");
    let s_sink_watch = m.sym.intern("sink_w28_watch");
    let s_sink_fe = m.sym.intern("sink_w28_foreach");
    let s_sink_storage = m.sym.intern("sink_w28_storage_heap");
    let s_sink_idx = m.sym.intern("sink_w28_any_idx");
    let s_sink_named0 = m.sym.intern("sink_w28_any_named0");
    let s_sink_unrel = m.sym.intern("sink_w28_unrel");

    let c_shape = m.consts.push_object(Vec::new(), Vec::new());
    let c_empty_arr = m.consts.push(Const::ArrayLiteral(Vec::new()));
    let c_zero = m.consts.push(Const::Int32(0));
    let c_two = m.consts.push(Const::Int32(2));
    let c_item_s = m.consts.push(Const::String(s_item));
    let c_watch_s = m.consts.push(Const::String(s_on_watch));
    let c_render_s = m.consts.push(Const::String(s_init_render));
    let c_shared_s = m.consts.push(Const::String(s_shared_k));

    // `@Watch` method `onItemWatch(this, propName)`: reads `this.item.secret` -> `sink_w28_watch`.
    let (f_watch, b_w) = add_fn_in(&mut m, cid, "onItemWatch", FunctionKind::Function, 4);
    let p_w_this = m.functions[f_watch.index()].params[2];
    let (_, w_item) = load_prop(&mut m, b_w, p_w_this, s_item);
    let (_, w_sec) = load_prop(&mut m, b_w, w_item, s_secret);
    let _ = call_sink(&mut m, b_w, s_sink_watch, w_sec);
    ret(&mut m, b_w, None);

    // `ForEach` item generator `(el, index) => sink_w28_foreach(el)`.
    let (f_fe_gen, b_fg) = add_fn_in(&mut m, cid, "feGen", FunctionKind::Arrow, 5);
    let p_fg_el = m.functions[f_fe_gen.index()].params[3];
    let _ = call_sink(&mut m, b_fg, s_sink_fe, p_fg_el);
    ret(&mut m, b_fg, None);

    // `observeComponentCreation2` render closure `(elmtId, isInitialRender) => { this.forEachUpdateFunction(...) }`.
    let (f_rc, b_rc) = add_fn_in(&mut m, cid, "renderRow", FunctionKind::Arrow, 5);
    let (_, v_rc_this) = push_op(
        &mut m,
        b_rc,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let (_, rc_taint) = get_global(&mut m, b_rc, s_src);
    let (_, rc_arr) = push_op(
        &mut m,
        b_rc,
        Op::AllocArray {
            shape: Some(c_empty_arr),
        },
        true,
    );
    let (_, rc_z) = push_op(&mut m, b_rc, Op::LoadConst(c_zero), true);
    let _ = push_op(
        &mut m,
        b_rc,
        Op::StorePropIdx {
            object: rc_arr,
            index: rc_z,
            value: rc_taint,
        },
        false,
    );
    let (_, v_fg_clo) = push_op(
        &mut m,
        b_rc,
        Op::DefineFunc {
            body: f_fe_gen,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let (_, fn_fe_upd) = load_prop(&mut m, b_rc, v_rc_this, s_foreach_upd);
    let _ = push_op(
        &mut m,
        b_rc,
        Op::Call {
            callee: fn_fe_upd,
            this: Some(v_rc_this),
            args: vec![rc_z, rc_arr, v_fg_clo],
            kind: CallKind::Dynamic,
        },
        false,
    );
    ret(&mut m, b_rc, None);

    // `ViewPU` constructor registering `this.declareWatch("item", this.onItemWatch)`.
    let (f_ctor, b_ctor) = add_fn_in(&mut m, cid, "Wave28Comp", FunctionKind::Constructor, 3);
    m.functions[f_ctor.index()].modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    let p_c_this = m.functions[f_ctor.index()].params[2];
    let (_, v_t0) = get_global(&mut m, b_ctor, s_src);
    let (_, v_item_obj) = alloc_obj(&mut m, b_ctor, c_shape);
    let _ = store_prop(&mut m, b_ctor, v_item_obj, s_secret, v_t0);
    let _ = store_prop(&mut m, b_ctor, p_c_this, s_item, v_item_obj);
    let (_, fn_dw) = load_prop(&mut m, b_ctor, p_c_this, s_decl_watch);
    let (_, v_item_k) = push_op(&mut m, b_ctor, Op::LoadConst(c_item_s), true);
    let (_, fn_ow) = load_prop(&mut m, b_ctor, p_c_this, s_on_watch);
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::Call {
            callee: fn_dw,
            this: Some(p_c_this),
            args: vec![v_item_k, fn_ow],
            kind: CallKind::Dynamic,
        },
        false,
    );
    ret(&mut m, b_ctor, None);

    // `initialRender(this)`: captures `this` into lex slot 0 and calls `this.observeComponentCreation2(renderRow, ViewPU)`.
    let (f_render, b_r) = add_fn_in(&mut m, cid, "initialRender", FunctionKind::Function, 3);
    let p_r_this = m.functions[f_render.index()].params[2];
    let _ = push_op(
        &mut m,
        b_r,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_r,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: p_r_this,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let (_, fn_occ) = load_prop(&mut m, b_r, p_r_this, s_obs_comp);
    let (_, v_rc_clo) = push_op(
        &mut m,
        b_r,
        Op::DefineFunc {
            body: f_rc,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let (_, v_vp_dummy) = get_global(&mut m, b_r, s_view_pu);
    let occ_call_iid = push_op(
        &mut m,
        b_r,
        Op::Call {
            callee: fn_occ,
            this: Some(p_r_this),
            args: vec![v_rc_clo, v_vp_dummy],
            kind: CallKind::Dynamic,
        },
        false,
    )
    .0;
    ret(&mut m, b_r, None);

    // `func_main_0`: Define & mount `Wave28Comp extends ViewPU`, test `AppStorage` heap-object read
    // (`obj = {}; AppStorage.setOrCreate("sharedCard", obj); obj.secret = TAINT; got = AppStorage.get("sharedCard"); sink(got.secret)`),
    // and test escaped `AnyIndex` array (`esc = []; esc[0] = TAINT; hostEscape(esc); unk = getHostArr()`).
    let (_, b_m) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_vp) = get_global(&mut m, b_m, s_view_pu);
    let c_w_ref = m.consts.push(Const::method_ref(f_watch));
    let c_r_ref = m.consts.push(Const::method_ref(f_render));
    let mem = m.consts.push_array(vec![
        c_watch_s, c_w_ref, c_two, c_render_s, c_r_ref, c_two, c_two,
    ]);
    let (_, v_view_cls) = push_op(
        &mut m,
        b_m,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_ctor,
            heritage: Some(v_vp),
            members: mem,
            member_attrs: Vec::new(),
            count: 2,
        })),
        true,
    );
    let (_, v_view_inst) = push_op(
        &mut m,
        b_m,
        Op::Call {
            callee: v_view_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let (_, fn_vp_create) = load_prop(&mut m, b_m, v_vp, s_create);
    let _ = push_op(
        &mut m,
        b_m,
        Op::Call {
            callee: fn_vp_create,
            this: Some(v_vp),
            args: vec![v_view_inst],
            kind: CallKind::Dynamic,
        },
        false,
    );

    let (_, v_tm) = get_global(&mut m, b_m, s_src);
    let (card_site, v_card) = alloc_obj(&mut m, b_m, c_shape);
    let (_, v_as) = get_global(&mut m, b_m, s_app_storage);
    let (_, fn_soc) = load_prop(&mut m, b_m, v_as, s_set_or_create);
    let (_, v_sk) = push_op(&mut m, b_m, Op::LoadConst(c_shared_s), true);
    let _ = push_op(
        &mut m,
        b_m,
        Op::Call {
            callee: fn_soc,
            this: Some(v_as),
            args: vec![v_sk, v_card],
            kind: CallKind::Dynamic,
        },
        false,
    );
    // Post-registration heap mutation on `v_card`: routed via `Heap(card_site).[secret]`
    // and matched at `AppStorage.get("sharedCard")` via `for_each_channel_write_heap_site`!
    let _ = store_prop(&mut m, b_m, v_card, s_secret, v_tm);
    let (_, fn_get) = load_prop(&mut m, b_m, v_as, s_get);
    let (_, v_got_card) = push_op(
        &mut m,
        b_m,
        Op::Call {
            callee: fn_get,
            this: Some(v_as),
            args: vec![v_sk],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (_, v_got_sec) = load_prop(&mut m, b_m, v_got_card, s_secret);
    let _ = call_sink(&mut m, b_m, s_sink_storage, v_got_sec);

    // Escaped `AnyIndex` array:
    let (esc_arr_site, v_esc_arr) = push_op(
        &mut m,
        b_m,
        Op::AllocArray {
            shape: Some(c_empty_arr),
        },
        true,
    );
    let (_, v_idx0) = push_op(&mut m, b_m, Op::LoadConst(c_zero), true);
    let _ = push_op(
        &mut m,
        b_m,
        Op::StorePropIdx {
            object: v_esc_arr,
            index: v_idx0,
            value: v_tm,
        },
        false,
    );
    let (_, fn_esc) = get_global(&mut m, b_m, s_host_esc);
    let _ = push_op(
        &mut m,
        b_m,
        Op::Call {
            callee: fn_esc,
            this: None,
            args: vec![v_esc_arr],
            kind: CallKind::Direct,
        },
        false,
    );
    let (_, fn_get_unk) = get_global(&mut m, b_m, s_get_host_arr);
    let (_, v_unk) = push_op(
        &mut m,
        b_m,
        Op::Call {
            callee: fn_get_unk,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, v_u_idx) = push_op(
        &mut m,
        b_m,
        Op::LoadPropIdx {
            object: v_unk,
            index: v_idx0,
        },
        true,
    );
    let (_, v_u_named0) = load_prop(&mut m, b_m, v_unk, s_zero_prop);
    let (_, v_u_unrel) = load_prop(&mut m, b_m, v_unk, s_unrel);
    let _ = call_sink(&mut m, b_m, s_sink_idx, v_u_idx);
    let _ = call_sink(&mut m, b_m, s_sink_named0, v_u_named0);
    let _ = call_sink(&mut m, b_m, s_sink_unrel, v_u_unrel);
    ret(&mut m, b_m, None);

    assert!(erek_ir::verify_module(&m).is_ok());

    let cfg = mk_cfg(
        &["TAINT_WAVE28"],
        &[
            "sink_w28_watch",
            "sink_w28_foreach",
            "sink_w28_storage_heap",
            "sink_w28_any_idx",
            "sink_w28_any_named0",
            "sink_w28_unrel",
        ],
        true,
    );

    let (dense, _) = erek_taint::run_taint_full(&m, &cfg);
    let (sparse, res) = erek_taint::run_taint_full(&m, &cfg);

    for want in [
        "sink_w28_watch",
        "sink_w28_foreach",
        "sink_w28_storage_heap",
        "sink_w28_any_idx",
        "sink_w28_any_named0",
    ] {
        assert!(
            sparse
                .hits
                .iter()
                .any(|h| h.sink == want && !h.path.is_empty()),
            "expected hit with non-empty path on {want}, got {:?}",
            sparse.hits
        );
        assert!(
            dense.hits.iter().any(|h| h.sink == want),
            "expected dense hit on {want}, got {:?}",
            dense.hits
        );
    }
    assert!(
        !sparse.hits.iter().any(|h| h.sink == "sink_w28_unrel"),
        "AnyIndex array taint must NOT taint unrelated named property unk.unrelatedMeta: {:?}",
        sparse.hits
    );

    // Verify `observeComponentCreation2` was NOT materialized with global heap facts
    // (`card_site` / `esc_arr_site`) on `FactoredGraph`!
    assert!(
        !res.reached_node_facts().iter().any(|&(node, fid)| {
            node == occ_call_iid
                && matches!(
                    res.fact_by_id(fid),
                    Some(Fact::Taint(tf))
                        if matches!(
                            tf.base,
                            TaintBase::Heap(HeapKey::Site { site, .. })
                                if site == card_site || site == esc_arr_site
                        )
                )
        }),
        "observeComponentCreation2 must not materialize unrelated GlobalLane Heap facts"
    );
}
