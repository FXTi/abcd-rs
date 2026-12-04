//! OHOS `UIAbility` `super(...)` & `super.<hook>(...)` sealing and prototype shadowing.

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
        fd.role = erek_ir::FuncRole::ModuleInit;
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

pub(crate) fn ret_none(m: &mut Module, bid: BlockId) {
    let _ = push_op(m, bid, Op::Return { value: None }, false);
}

#[test]
fn ohos_uiability_super_ctor_and_super_hook_stay_sealed_without_albums_explosion() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lentry/src/main/ets/CommonAbility;");
    let s_ohos_uiab = m.sym.intern("@ohos.app.ability.UIAbility");
    let s_default = m.sym.intern("default");
    let s_uiab = m.sym.intern("UIAbility");
    let s_common_ab = m.sym.intern("CommonAbility");
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    c0.role = erek_ir::ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(erek_ir::ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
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
    let mut c_peer = ClassData::new(d_peer, d_peer);
    c_peer.role = erek_ir::ClassRole::ModuleRecord;
    m.classes.push(c_peer);
    m.add_module_record(erek_ir::ModuleRecord {
        name: d_peer,
        owner_class: Some(ClassId::new(1)),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule::default()),
    });

    let s_on_create = m.sym.intern("onCreate");
    let s_on_fg = m.sym.intern("onForeground");
    let s_params = m.sym.intern("parameters");
    let s_is_picker = m.sym.intern("isFromPicker");
    let s_clean_prop = m.sym.intern("cleanProp");
    let s_ext_pah = m.sym.intern("extGetAlbums");
    let s_sink_own = m.sym.intern("sink_ability_own_field");
    let s_sink_bad_whole = m.sym.intern("sink_bad_whole_this");
    let s_sink_bad_album = m.sym.intern("sink_bad_album_picker");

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
    let v_ctor_clean = load_prop(&mut m, b_ctor, v_super_this, s_clean_prop);
    call_sink(&mut m, b_ctor, s_sink_bad_whole, v_ctor_clean);
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::Return {
            value: Some(v_super_this),
        },
        false,
    );

    let (f_on_create, b_oc) = add_fn_in(&mut m, cid, "onCreate", FunctionKind::Function, 5);
    let p_oc_this = m.functions[f_on_create.index()].params[2];
    let p_oc_want = m.functions[f_on_create.index()].params[3];
    let p_oc_lp = m.functions[f_on_create.index()].params[4];
    let (_, v_sup_oc) = push_op(
        &mut m,
        b_oc,
        Op::LoadSuper {
            key: SuperKey::Name(s_on_create),
            this_value: p_oc_this,
        },
        true,
    );
    let (_, v_sup_ret) = push_op(
        &mut m,
        b_oc,
        Op::Call {
            callee: v_sup_oc,
            this: Some(p_oc_this),
            args: vec![p_oc_want, p_oc_lp],
            kind: CallKind::Dynamic,
        },
        true,
    );
    call_sink(&mut m, b_oc, s_sink_bad_whole, v_sup_ret);
    let v_w_params = load_prop(&mut m, b_oc, p_oc_want, s_params);
    let v_w_picker = load_prop(&mut m, b_oc, v_w_params, s_is_picker);
    store_prop(&mut m, b_oc, p_oc_this, s_is_picker, v_w_picker);
    ret_none(&mut m, b_oc);

    let (f_on_fg, b_fg) = add_fn_in(&mut m, cid, "onForeground", FunctionKind::Function, 3);
    let p_fg_this = m.functions[f_on_fg.index()].params[2];
    let v_own_picker = load_prop(&mut m, b_fg, p_fg_this, s_is_picker);
    call_sink(&mut m, b_fg, s_sink_own, v_own_picker);

    let v_pah = get_global(&mut m, b_fg, s_ext_pah);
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
    let c_zero = m.consts.push(Const::Int32(0));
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
    let c_oc_n = m.consts.push(Const::String(s_on_create));
    let c_oc_r = m.consts.push(Const::method_ref(f_on_create));
    let c_fg_n = m.consts.push(Const::String(s_on_fg));
    let c_fg_r = m.consts.push(Const::method_ref(f_on_fg));
    let c_cnt2 = m.consts.push(Const::Int32(2));
    let ab_members = m
        .consts
        .push_array(vec![c_oc_n, c_oc_r, c_fg_n, c_fg_r, c_cnt2]);
    let (_, v_ab_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ab_ctor,
            heritage: Some(v_uiab_imp),
            members: ab_members,
            member_attrs: Vec::new(),
            count: 2,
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

    let cfg = TaintConfig {
        lifecycle_harness: true,
        sources: vec![SourceSpec::GlobalLoad {
            name: erek_model_ohos::OHOS_WANT_GLOBAL.to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_ability_own_field".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_whole_this".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_album_picker".to_owned(),
            },
        ],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };

    let rep = erek_taint::run_taint(&m, &cfg);
    let own_hit = rep
        .hits
        .iter()
        .find(|h| h.sink == "sink_ability_own_field")
        .expect("CommonAbility.onForeground reading this.isFromPicker must hit sink");
    assert!(!own_hit.path.is_empty(), "witness path must survive replay");
    assert!(!rep.hits.iter().any(|h| h.sink == "sink_bad_whole_this"));
    assert!(!rep.hits.iter().any(|h| h.sink == "sink_bad_album_picker"));

    let (aug, harness_fid) =
        crate::taint_reactive::synth_cloned(&m, None).expect("UIAbility harness must synthesize");
    let prob = crate::taint_reactive::TestTaintInspector::build(&aug, Some(harness_fid));
    let mut found_harness_new = false;
    for &b in &aug.functions[harness_fid.index()].blocks {
        for &iid in &aug.blocks[b.index()].insts {
            if matches!(
                aug.inst(iid).map(|i| &i.op),
                Some(Op::Call {
                    kind: CallKind::New,
                    ..
                })
            ) {
                found_harness_new = true;
                assert!(
                    !prob.site_may_reach_unknown(iid),
                    "UIAbility subclass instance {iid:?} must NOT be marked in escaped_sites"
                );
            }
        }
    }
    assert!(found_harness_new);
}

#[test]
fn ohos_super_hook_steps_into_internal_base_ability_and_respects_prototype_shadowing() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lbase_ability_test;");
    let cid = ClassId::new(0);
    m.classes.push(ClassData::new(d_rec, d_rec));

    let s_uiab = m.sym.intern("UIAbility");
    let s_on_create = m.sym.intern("onCreate");
    let s_taint = m.sym.intern("WANT_SRC");
    let s_sink_int = m.sym.intern("sink_internal_super");

    let (base_ctor, b_bc) = add_fn_in(&mut m, cid, "BaseAbility", FunctionKind::Constructor, 3);
    let p_bc_fn = m.functions[base_ctor.index()].params[0];
    let p_bc_this = m.functions[base_ctor.index()].params[2];
    let (_, v_bc_sup) = push_op(
        &mut m,
        b_bc,
        Op::Call {
            callee: p_bc_fn,
            this: None,
            args: vec![p_bc_this],
            kind: CallKind::SuperForwardAllArgs,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_bc,
        Op::Return {
            value: Some(v_bc_sup),
        },
        false,
    );

    let (base_oc, b_boc) = add_fn_in(&mut m, cid, "baseOnCreate", FunctionKind::Function, 4);
    let p_boc_want = m.functions[base_oc.index()].params[3];
    call_sink(&mut m, b_boc, s_sink_int, p_boc_want);
    ret_none(&mut m, b_boc);

    let (sub_ctor, b_sc) = add_fn_in(&mut m, cid, "SubAbility", FunctionKind::Constructor, 3);
    let p_sc_fn = m.functions[sub_ctor.index()].params[0];
    let p_sc_this = m.functions[sub_ctor.index()].params[2];
    let (_, v_sc_sup) = push_op(
        &mut m,
        b_sc,
        Op::Call {
            callee: p_sc_fn,
            this: None,
            args: vec![p_sc_this],
            kind: CallKind::SuperForwardAllArgs,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_sc,
        Op::Return {
            value: Some(v_sc_sup),
        },
        false,
    );

    let (sub_oc, b_soc) = add_fn_in(&mut m, cid, "subOnCreate", FunctionKind::Function, 4);
    let p_soc_this = m.functions[sub_oc.index()].params[2];
    let p_soc_want = m.functions[sub_oc.index()].params[3];
    let (_, v_sup_m) = push_op(
        &mut m,
        b_soc,
        Op::LoadSuper {
            key: SuperKey::Name(s_on_create),
            this_value: p_soc_this,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_soc,
        Op::Call {
            callee: v_sup_m,
            this: Some(p_soc_this),
            args: vec![p_soc_want],
            kind: CallKind::Dynamic,
        },
        false,
    );
    ret_none(&mut m, b_soc);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let v_uiab = get_global(&mut m, b_main, s_uiab);
    let c_oc_n = m.consts.push(Const::String(s_on_create));
    let c_boc_r = m.consts.push(Const::method_ref(base_oc));
    let c_soc_r = m.consts.push(Const::method_ref(sub_oc));
    let c_cnt1 = m.consts.push(Const::Int32(1));
    let base_members = m.consts.push_array(vec![c_oc_n, c_boc_r, c_cnt1]);
    let sub_members = m.consts.push_array(vec![c_oc_n, c_soc_r, c_cnt1]);
    let (_, v_base_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: base_ctor,
            heritage: Some(v_uiab),
            members: base_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (_, v_sub_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: sub_ctor,
            heritage: Some(v_base_cls),
            members: sub_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (_, v_sub_inst) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_sub_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let v_want = get_global(&mut m, b_main, s_taint);
    let _ = call_method(&mut m, b_main, v_sub_inst, s_on_create, vec![v_want], false);
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "WANT_SRC".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink_internal_super".to_owned(),
        }],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };
    let rep = erek_taint::run_taint(&m, &cfg);
    assert!(
        rep.hits.iter().any(|h| h.sink == "sink_internal_super"),
        "super.onCreate in SubAbility extends BaseAbility MUST step into BaseAbility.onCreate"
    );

    // Part 2: Shadowing `UIAbility.prototype.onCreate = evil` disables benign SDK suppression.
    let mut m2 = Module::new();
    let d_rec2 = m2.sym.intern("Lproto_shadow_ability;");
    m2.classes.push(ClassData::new(d_rec2, d_rec2));
    let s2_uiab = m2.sym.intern("UIAbility");
    let s2_proto = m2.sym.intern("prototype");
    let s2_oc = m2.sym.intern("onCreate");
    let s2_ext = m2.sym.intern("EXTERNAL_HOOK");
    let (sh_ctor, b2_c) = add_fn_in(&mut m2, cid, "ShAbility", FunctionKind::Constructor, 3);
    let p2_fn = m2.functions[sh_ctor.index()].params[0];
    let p2_this = m2.functions[sh_ctor.index()].params[2];
    let (_, v2_sup) = push_op(
        &mut m2,
        b2_c,
        Op::Call {
            callee: p2_fn,
            this: None,
            args: vec![p2_this],
            kind: CallKind::SuperForwardAllArgs,
        },
        true,
    );
    let _ = push_op(
        &mut m2,
        b2_c,
        Op::Return {
            value: Some(v2_sup),
        },
        false,
    );
    let (sh_oc, b2_oc) = add_fn_in(&mut m2, cid, "onCreate", FunctionKind::Function, 4);
    let p2_oc_this = m2.functions[sh_oc.index()].params[2];
    let p2_oc_w = m2.functions[sh_oc.index()].params[3];
    let (_, v2_sup_m) = push_op(
        &mut m2,
        b2_oc,
        Op::LoadSuper {
            key: SuperKey::Name(s2_oc),
            this_value: p2_oc_this,
        },
        true,
    );
    let _ = push_op(
        &mut m2,
        b2_oc,
        Op::Call {
            callee: v2_sup_m,
            this: Some(p2_oc_this),
            args: vec![p2_oc_w],
            kind: CallKind::Dynamic,
        },
        false,
    );
    ret_none(&mut m2, b2_oc);

    let (_, b2_m) = add_fn_in(&mut m2, cid, "func_main_0", FunctionKind::Function, 3);
    let v2_uiab = get_global(&mut m2, b2_m, s2_uiab);
    let v2_proto = load_prop(&mut m2, b2_m, v2_uiab, s2_proto);
    let v2_hook = get_global(&mut m2, b2_m, s2_ext);
    store_prop(&mut m2, b2_m, v2_proto, s2_oc, v2_hook);
    let c2_oc_n = m2.consts.push(Const::String(s2_oc));
    let c2_oc_r = m2.consts.push(Const::method_ref(sh_oc));
    let c2_cnt1 = m2.consts.push(Const::Int32(1));
    let sh_members = m2.consts.push_array(vec![c2_oc_n, c2_oc_r, c2_cnt1]);
    let (_, v2_cls) = push_op(
        &mut m2,
        b2_m,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: sh_ctor,
            heritage: Some(v2_uiab),
            members: sh_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (s2_inst, v2_inst) = push_op(
        &mut m2,
        b2_m,
        Op::Call {
            callee: v2_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let _ = call_method(&mut m2, b2_m, v2_inst, s2_oc, vec![v2_hook], false);
    ret_none(&mut m2, b2_m);

    let prob2 = crate::taint_reactive::TestTaintInspector::build(&m2, None);
    assert!(
        prob2.site_may_reach_unknown(s2_inst),
        "monkey-patching UIAbility.prototype.onCreate must disable super.onCreate suppression"
    );
}
