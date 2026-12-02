//! Wave 11 precision & soundness unit tests (`#96`, `#97`, `#98`, `#99`):
//! 1. OHOS `UIAbility` / `*ExtensionAbility` (`DataShareExtAbility`, `MediaControlExtensionAbility`)
//!    `super()` and `super.<lifecycle>(...)` non-host-escaping modeling (with closure-arg guard).
//! 2. `PickerUIExtensionAbility` `this.storage = undefined` + `new LocalStorage()` under
//!    `has_dyn_global_store = true`, `Constants` `#static_initializer` + `export enum Constants`
//!    IIFE key resolution, and disjoint `AppStorage` vs `LocalStorage` dynamic-key channels.
//! 3. Rung-2 `unk_named_wild_funcs` refinement for non-escaping shallow spread helpers
//!    (`CopyDataProps` & `CreateObjectWithExcludedKeys`): 100% sound taint flow on read
//!    properties / dynamic readers / direct sinks while pruning unread fields.

use std::borrow::Cow;

use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::Rung2AliasOracle;
use erek_analysis::dataflow::pta::{PtaConfig, analyze_with_links_and_roots};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::module::{
    ClassData, ClassRole, EsModule, ExportDecl, FuncRole, ImportDecl, ModuleRecord,
    ModuleRecordKind, ModuleRequest,
};
use erek_ir::op::{BinOp, DefineClassData, EnvBase, ModuleVarKind, OwnStoreKind, SuperKey, UnOp};
use erek_ir::ty::Ty;
use erek_ir::{
    Block, BlockId, CallKind, ClassId, Const, ConstId, Edge, EdgeKind, FuncId, FunctionData,
    FunctionKind, Inst, InstId, LexEnvKind, Modifiers, Module, Op, Sym, Value, ValueDef, ValueId,
};

use crate::driver::{SinkSpec, SourceSpec, TaintConfig};
use crate::names::ClassPropStores;
use crate::ohos_preset;
use crate::oracle::Oracle;
use crate::problem::TaintProblem;
use crate::summary::SummaryRegistry;

fn add_fn_in(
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

fn add_block(m: &mut Module, fid: FuncId) -> BlockId {
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.functions[fid.index()].blocks.push(bid);
    bid
}

fn link_normal(m: &mut Module, from: BlockId, to: BlockId) {
    m.blocks[to.index()].preds.push(Edge {
        from,
        kind: EdgeKind::Normal,
    });
}

fn push_op(m: &mut Module, bid: BlockId, op: Op, has_res: bool) -> (InstId, ValueId) {
    let iid = InstId::new(m.insts.len() as u32);
    let res = if has_res {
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
        result: res,
        block: bid,
        loc: None,
    });
    m.blocks[bid.index()].insts.push(iid);
    (iid, res.unwrap_or(ValueId::new(0)))
}

fn load_const(m: &mut Module, bid: BlockId, cid: ConstId) -> ValueId {
    push_op(m, bid, Op::LoadConst(cid), true).1
}

fn get_global(m: &mut Module, bid: BlockId, name: Sym) -> ValueId {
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

fn load_prop(m: &mut Module, bid: BlockId, object: ValueId, name: Sym) -> ValueId {
    push_op(m, bid, Op::LoadProp { object, name }, true).1
}

fn store_prop(m: &mut Module, bid: BlockId, object: ValueId, name: Sym, value: ValueId) -> InstId {
    push_op(
        m,
        bid,
        Op::StoreProp {
            object,
            name,
            value,
        },
        false,
    )
    .0
}

fn call_method(
    m: &mut Module,
    bid: BlockId,
    recv: ValueId,
    method: Sym,
    args: Vec<ValueId>,
    has_res: bool,
) -> (InstId, ValueId) {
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
        has_res,
    )
}

fn call_sink(m: &mut Module, bid: BlockId, sink_sym: Sym, arg: ValueId) {
    let f = get_global(m, bid, sink_sym);
    let _ = push_op(
        m,
        bid,
        Op::Call {
            callee: f,
            this: None,
            args: vec![arg],
            kind: CallKind::Direct,
        },
        false,
    );
}

fn ret_none(m: &mut Module, bid: BlockId) {
    let _ = push_op(m, bid, Op::Return { value: None }, false);
}

fn build_rung2_parts<'m>(
    aug: &'m Module,
    harness_fid: Option<FuncId>,
) -> (CallGraph, ModuleLinkTable, ClassPropStores, Oracle<'m>) {
    let links = ModuleLinkTable::build_with_harness(aug, harness_fid);
    let prop_stores = ClassPropStores::build(aug);
    let base_cg = CallGraph::build_with_links(aug, &links);
    let pta_cfg = PtaConfig {
        harness_func: harness_fid,
        ..PtaConfig::default()
    };
    let (cg, tables, stats) =
        analyze_with_links_and_roots(aug, &links, &base_cg, &pta_cfg, None).into_parts();
    assert!(!stats.capped, "PTA must converge without budget cap");
    let oracle = Oracle::rung2(Rung2AliasOracle::new(aug, tables, stats));
    (cg, links, prop_stores, oracle)
}

/// Fix 1: OHOS `UIAbility` / `DataShareExtAbility` / `MediaControlExtensionAbility`
/// subclasses calling `super()` in constructor, `super.onCreate(want, launchParam)` /
/// `super.onSessionCreate(want, session)`, and `this.context.getApplicationContext()`
/// do NOT host-escape `this`, while `want.parameters` taint still flows to sinks — and
/// passing a closure callback to an unknown `super.customHook(cb)` is NOT suppressed.
#[test]
fn ohos_ability_and_extension_super_lifecycle_calls_do_not_host_escape_this() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lohos_abilities;");
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    let req_uiab = m.sym.intern("@ohos.app.ability.UIAbility");
    let req_dse = m.sym.intern("@ohos.application.DataShareExtensionAbility");
    let req_mce = m.sym.intern("@hms.multimedia.MediaControlExtensionAbility");
    let s_uiab = m.sym.intern("UIAbility");
    let s_dse = m.sym.intern("DataShareExtAbility");
    let s_mce = m.sym.intern("MediaControlExtensionAbility");
    let s_default = m.sym.intern("default");
    c0.role = ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: vec![
                ModuleRequest {
                    specifier: req_uiab,
                    lazy: false,
                },
                ModuleRequest {
                    specifier: req_dse,
                    lazy: false,
                },
                ModuleRequest {
                    specifier: req_mce,
                    lazy: false,
                },
            ],
            imports: vec![
                ImportDecl::Regular {
                    local_name: s_uiab,
                    import_name: s_default,
                    module_request: req_uiab,
                },
                ImportDecl::Regular {
                    local_name: s_dse,
                    import_name: s_default,
                    module_request: req_dse,
                },
                ImportDecl::Regular {
                    local_name: s_mce,
                    import_name: s_mce,
                    module_request: req_mce,
                },
            ],
            ..EsModule::default()
        }),
    });

    let s_on_create = m.sym.intern("onCreate");
    let s_on_win = m.sym.intern("onWindowStageCreate");
    let s_on_fg = m.sym.intern("onForeground");
    let s_on_sess = m.sym.intern("onSessionCreate");
    let s_custom_sup = m.sym.intern("notALifecycleHook");
    let s_context = m.sym.intern("context");
    let s_req_perm = m.sym.intern("requestPermissions");
    let s_params = m.sym.intern("parameters");
    let s_priv = m.sym.intern("internalField");
    let s_sink_want = m.sym.intern("sink_want_params");
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let c_cnt1 = m.consts.push(Const::Int32(1));
    let c_cnt3 = m.consts.push(Const::Int32(3));

    // 1) `CommonAbility extends UIAbility`: `super()` in ctor + `super.onCreate(want, lp)` +
    //    `super.onWindowStageCreate(ws)` + `super.onForeground()` + `this.context.requestPermissions()`.
    let (ca_ctor, b_cac) = add_fn_in(&mut m, cid, "CommonAbility", FunctionKind::Constructor, 3);
    let p_ca_fn = m.functions[ca_ctor.index()].params[0];
    let p_ca_this = m.functions[ca_ctor.index()].params[2];
    let (_, v_ca_sup) = push_op(
        &mut m,
        b_cac,
        Op::Call {
            callee: p_ca_fn,
            this: Some(p_ca_this),
            args: Vec::new(),
            kind: CallKind::Super,
        },
        true,
    );
    let (_, v_priv_obj) = push_op(&mut m, b_cac, Op::AllocObject { shape: empty_shape }, true);
    store_prop(&mut m, b_cac, v_ca_sup, s_priv, v_priv_obj);
    let _ = push_op(
        &mut m,
        b_cac,
        Op::Return {
            value: Some(v_ca_sup),
        },
        false,
    );

    let (ca_oc, b_caoc) = add_fn_in(&mut m, cid, "onCreate", FunctionKind::Function, 5);
    let p_oc_this = m.functions[ca_oc.index()].params[2];
    let p_oc_want = m.functions[ca_oc.index()].params[3];
    let p_oc_lp = m.functions[ca_oc.index()].params[4];
    let (_, v_sup_oc) = push_op(
        &mut m,
        b_caoc,
        Op::LoadSuper {
            key: SuperKey::Name(s_on_create),
            this_value: p_oc_this,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_caoc,
        Op::Call {
            callee: v_sup_oc,
            this: Some(p_oc_this),
            args: vec![p_oc_want, p_oc_lp],
            kind: CallKind::Dynamic,
        },
        false,
    );
    // `this.context.requestPermissions()` reads `this.context` without passing `this` itself.
    let v_ctx = load_prop(&mut m, b_caoc, p_oc_this, s_context);
    let _ = call_method(&mut m, b_caoc, v_ctx, s_req_perm, Vec::new(), false);
    let v_wparams = load_prop(&mut m, b_caoc, p_oc_want, s_params);
    call_sink(&mut m, b_caoc, s_sink_want, v_wparams);
    ret_none(&mut m, b_caoc);

    let (ca_ws, b_caws) = add_fn_in(
        &mut m,
        cid,
        "onWindowStageCreate",
        FunctionKind::Function,
        4,
    );
    let p_ws_this = m.functions[ca_ws.index()].params[2];
    let p_ws_arg = m.functions[ca_ws.index()].params[3];
    let (_, v_sup_ws) = push_op(
        &mut m,
        b_caws,
        Op::LoadSuper {
            key: SuperKey::Name(s_on_win),
            this_value: p_ws_this,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_caws,
        Op::Call {
            callee: v_sup_ws,
            this: Some(p_ws_this),
            args: vec![p_ws_arg],
            kind: CallKind::Dynamic,
        },
        false,
    );
    ret_none(&mut m, b_caws);

    let (ca_fg, b_cafg) = add_fn_in(&mut m, cid, "onForeground", FunctionKind::Function, 3);
    let p_fg_this = m.functions[ca_fg.index()].params[2];
    let (_, v_sup_fg) = push_op(
        &mut m,
        b_cafg,
        Op::LoadSuper {
            key: SuperKey::Name(s_on_fg),
            this_value: p_fg_this,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_cafg,
        Op::Call {
            callee: v_sup_fg,
            this: Some(p_fg_this),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        false,
    );
    ret_none(&mut m, b_cafg);

    // 2) `CustomDataShare extends DataShareExtAbility` & `CustomMedia extends MediaControlExtensionAbility`.
    let (ds_ctor, b_dsc) = add_fn_in(&mut m, cid, "CustomDataShare", FunctionKind::Constructor, 3);
    let p_ds_fn = m.functions[ds_ctor.index()].params[0];
    let p_ds_this = m.functions[ds_ctor.index()].params[2];
    let (_, v_ds_sup) = push_op(
        &mut m,
        b_dsc,
        Op::Call {
            callee: p_ds_fn,
            this: None,
            args: vec![p_ds_this],
            kind: CallKind::SuperForwardAllArgs,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_dsc,
        Op::Return {
            value: Some(v_ds_sup),
        },
        false,
    );

    let (mc_ctor, b_mcc) = add_fn_in(&mut m, cid, "CustomMedia", FunctionKind::Constructor, 3);
    let p_mc_fn = m.functions[mc_ctor.index()].params[0];
    let p_mc_this = m.functions[mc_ctor.index()].params[2];
    let (_, v_mc_sup) = push_op(
        &mut m,
        b_mcc,
        Op::Call {
            callee: p_mc_fn,
            this: Some(p_mc_this),
            args: Vec::new(),
            kind: CallKind::Super,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_mcc,
        Op::Return {
            value: Some(v_mc_sup),
        },
        false,
    );
    let (mc_sess, b_mcs) = add_fn_in(&mut m, cid, "onSessionCreate", FunctionKind::Function, 4);
    let p_mcs_this = m.functions[mc_sess.index()].params[2];
    let p_mcs_w = m.functions[mc_sess.index()].params[3];
    let (_, v_sup_mcs) = push_op(
        &mut m,
        b_mcs,
        Op::LoadSuper {
            key: SuperKey::Name(s_on_sess),
            this_value: p_mcs_this,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_mcs,
        Op::Call {
            callee: v_sup_mcs,
            this: Some(p_mcs_this),
            args: vec![p_mcs_w],
            kind: CallKind::Dynamic,
        },
        false,
    );
    ret_none(&mut m, b_mcs);

    // 3) Negative soundness check: `BadAbility` calling `super.notALifecycleHook(cb)` MUST still escape `this`.
    let (bad_cb, b_bcb) = add_fn_in(&mut m, cid, "cb", FunctionKind::Arrow, 3);
    ret_none(&mut m, b_bcb);
    let (bad_ctor, b_bc) = add_fn_in(&mut m, cid, "BadAbility", FunctionKind::Constructor, 3);
    let p_b_fn = m.functions[bad_ctor.index()].params[0];
    let p_b_this = m.functions[bad_ctor.index()].params[2];
    let (_, v_b_sup) = push_op(
        &mut m,
        b_bc,
        Op::Call {
            callee: p_b_fn,
            this: Some(p_b_this),
            args: Vec::new(),
            kind: CallKind::Super,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_bc,
        Op::Return {
            value: Some(v_b_sup),
        },
        false,
    );
    let (bad_oc, b_boc) = add_fn_in(&mut m, cid, "badOnCreate", FunctionKind::Function, 3);
    let p_boc_this = m.functions[bad_oc.index()].params[2];
    let (_, v_sup_bad) = push_op(
        &mut m,
        b_boc,
        Op::LoadSuper {
            key: SuperKey::Name(s_custom_sup),
            this_value: p_boc_this,
        },
        true,
    );
    let (_, v_cb_fn) = push_op(
        &mut m,
        b_boc,
        Op::DefineFunc {
            body: bad_cb,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_boc,
        Op::Call {
            callee: v_sup_bad,
            this: Some(p_boc_this),
            args: vec![v_cb_fn],
            kind: CallKind::Dynamic,
        },
        false,
    );
    ret_none(&mut m, b_boc);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_imp_uiab) = push_op(
        &mut m,
        b_main,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let (_, v_imp_dse) = push_op(
        &mut m,
        b_main,
        Op::LoadModuleVar {
            index: 1,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let (_, v_imp_mce) = push_op(
        &mut m,
        b_main,
        Op::LoadModuleVar {
            index: 2,
            kind: ModuleVarKind::External,
        },
        true,
    );

    let c_oc_n = m.consts.push(Const::String(s_on_create));
    let c_ws_n = m.consts.push(Const::String(s_on_win));
    let c_fg_n = m.consts.push(Const::String(s_on_fg));
    let c_ss_n = m.consts.push(Const::String(s_on_sess));
    let c_caoc_r = m.consts.push(Const::method_ref(ca_oc));
    let c_caws_r = m.consts.push(Const::method_ref(ca_ws));
    let c_cafg_r = m.consts.push(Const::method_ref(ca_fg));
    let c_mcs_r = m.consts.push(Const::method_ref(mc_sess));
    let c_boc_r = m.consts.push(Const::method_ref(bad_oc));
    let ca_members = m.consts.push_array(vec![
        c_oc_n, c_caoc_r, c_ws_n, c_caws_r, c_fg_n, c_cafg_r, c_cnt3,
    ]);
    let ds_members = m.consts.push_array(vec![c_cnt1]);
    let mc_members = m.consts.push_array(vec![c_ss_n, c_mcs_r, c_cnt1]);
    let bad_members = m.consts.push_array(vec![c_oc_n, c_boc_r, c_cnt1]);

    let (_, v_ca_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ca_ctor,
            heritage: Some(v_imp_uiab),
            members: ca_members,
            member_attrs: Vec::new(),
            count: 3,
        })),
        true,
    );
    let (_, v_ds_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ds_ctor,
            heritage: Some(v_imp_dse),
            members: ds_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );
    let (_, v_mc_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: mc_ctor,
            heritage: Some(v_imp_mce),
            members: mc_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (_, v_bad_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: bad_ctor,
            heritage: Some(v_imp_uiab),
            members: bad_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (s_ca_inst, v_ca_inst) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_ca_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let (s_ds_inst, _) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_ds_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let (s_mc_inst, v_mc_inst) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_mc_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let (s_bad_inst, v_bad_inst) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_bad_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let s_want_src = m.sym.intern("TAINT_WANT");
    let v_want = get_global(&mut m, b_main, s_want_src);
    let c_undef = m.consts.push(Const::Undefined);
    let v_undef = load_const(&mut m, b_main, c_undef);
    let _ = call_method(
        &mut m,
        b_main,
        v_ca_inst,
        s_on_create,
        vec![v_want, v_undef],
        false,
    );
    let _ = call_method(&mut m, b_main, v_ca_inst, s_on_win, vec![v_undef], false);
    let _ = call_method(&mut m, b_main, v_ca_inst, s_on_fg, Vec::new(), false);
    let _ = call_method(&mut m, b_main, v_mc_inst, s_on_sess, vec![v_want], false);
    let _ = call_method(&mut m, b_main, v_bad_inst, s_on_create, Vec::new(), false);
    ret_none(&mut m, b_main);

    let mut cfg = ohos_preset();
    cfg.sources.push(SourceSpec::GlobalLoad {
        name: "TAINT_WANT".to_owned(),
    });
    cfg.sinks.push(SinkSpec::Call {
        name: "sink_want_params".to_owned(),
    });

    let prepared = crate::PreparedModule::borrowed(&m, &cfg);
    let harness_fid = prepared.harness().and_then(|h| h.func);
    let reg = SummaryRegistry::with_builtins();
    let (cg, links, ps, oracle) = build_rung2_parts(prepared.module(), harness_fid);
    let prob = TaintProblem::new_with_indexed(
        prepared.module(),
        Cow::Owned(links),
        ps,
        &cg,
        oracle,
        &reg,
        &cfg,
        harness_fid,
    );
    assert!(
        !prob.site_may_reach_unknown(s_ca_inst),
        "CommonAbility instance must NOT host-escape through super() / super.onCreate / this.context"
    );
    assert!(
        !prob.site_may_reach_unknown(s_ds_inst),
        "DataShareExtAbility subclass instance must NOT host-escape through super()"
    );
    assert!(
        !prob.site_may_reach_unknown(s_mc_inst),
        "MediaControlExtensionAbility subclass instance must NOT host-escape through super.onSessionCreate"
    );
    assert!(
        prob.site_may_reach_unknown(s_bad_inst),
        "non-lifecycle super.notALifecycleHook(cb) MUST still mark BadAbility escaped"
    );

    let rep = crate::run_taint_prepared(&prepared, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_want_params" && !h.path.is_empty()),
        "want.parameters taint must still flow to sink_want_params: {:?}",
        rep.hits
    );
}

/// Fix 2 + Fix 3: `PickerUIExtensionAbility` with:
/// - `has_dyn_global_store == true` (dynamic write on `globalThis`),
/// - `this.storage = undefined` in constructor + `this.storage = new LocalStorage()`,
/// - `export enum Constants { PHOTO_PICKER_PARAMS_KEY = 'photo_picker_params_key' }`
///   compiled as `StoreModuleVar(undefined)` + `Phi(v_cur, v_obj)` + `DefineFunc` IIFE, AND
/// - `export class ClassConsts` compiled with `LoadProp("prototype")` + `DefineMethod("#static_initializer")`.
///
/// Verifies `selectParam.uri` flows to `@LocalStorageProp` / `storage.get(Constants.PHOTO_PICKER_PARAMS_KEY)`
/// WITHOUT host-escaping `selectParam` and WITHOUT cross-polluting `AppStorage.get(dynKey)`.
#[test]
fn picker_ui_extension_local_storage_nullish_init_enum_iife_and_app_storage_isolation() {
    let mut m = Module::new();
    let d_consts = m.sym.intern("LConstants;");
    let d_picker = m.sym.intern("LPickerExt;");
    let s_const_req = m.sym.intern("./Constants");
    let s_enum_export = m.sym.intern("Constants");
    let s_cls_export = m.sym.intern("ZClassConsts");
    let req_uiext = m.sym.intern("@ohos.app.ability.UIExtensionAbility");
    let s_uiext = m.sym.intern("UIExtensionAbility");
    let s_default = m.sym.intern("default");

    let cid_consts = ClassId::new(0);
    let mut c0 = ClassData::new(d_consts, d_consts);
    c0.role = ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(ModuleRecord {
        name: d_consts,
        owner_class: Some(cid_consts),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            exports: vec![
                ExportDecl::Local {
                    local_name: s_enum_export,
                    export_name: s_enum_export,
                },
                ExportDecl::Local {
                    local_name: s_cls_export,
                    export_name: s_cls_export,
                },
            ],
            ..EsModule::default()
        }),
    });

    let s_picker_cls = m.sym.intern("PickerUIExtensionAbility");
    let cid_picker = ClassId::new(1);
    let mut c1 = ClassData::new(d_picker, d_picker);
    c1.role = ClassRole::ModuleRecord;
    m.classes.push(c1);
    m.add_module_record(ModuleRecord {
        name: d_picker,
        owner_class: Some(cid_picker),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: vec![
                ModuleRequest {
                    specifier: s_const_req,
                    lazy: false,
                },
                ModuleRequest {
                    specifier: req_uiext,
                    lazy: false,
                },
            ],
            imports: vec![
                ImportDecl::Regular {
                    local_name: s_enum_export,
                    import_name: s_enum_export,
                    module_request: s_const_req,
                },
                ImportDecl::Regular {
                    local_name: s_cls_export,
                    import_name: s_cls_export,
                    module_request: s_const_req,
                },
                ImportDecl::Regular {
                    local_name: s_uiext,
                    import_name: s_default,
                    module_request: req_uiext,
                },
            ],
            exports: vec![ExportDecl::Local {
                local_name: s_picker_cls,
                export_name: s_default,
            }],
        }),
    });

    let s_picker_prop = m.sym.intern("PHOTO_PICKER_PARAMS_KEY");
    let s_picker_val = m.sym.intern("photo_picker_params_key");
    let s_cls_prop = m.sym.intern("CLS_KEY");
    let s_cls_val = m.sym.intern("cls_storage_key");
    let s_other_key = m.sym.intern("unrelated_key");
    let s_proto = m.sym.intern("prototype");
    let s_static_init = m.sym.intern("#static_initializer");
    let c_picker_val = m.consts.push(Const::String(s_picker_val));
    let c_cls_val = m.consts.push(Const::String(s_cls_val));
    let c_other_key = m.consts.push(Const::String(s_other_key));
    let c_undef = m.consts.push(Const::Undefined);
    let c_hole = m.consts.push(Const::Hole);
    let c_cnt0 = m.consts.push(Const::Int32(0));
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let empty_members = m.consts.push_array(vec![c_cnt0]);

    // Record 0 (`LConstants;`):
    // 1) `export enum Constants { PHOTO_PICKER_PARAMS_KEY = 'photo_picker_params_key' }`
    //    lowered as `StoreModuleVar(0, undefined)` -> `if (!IsTrue(v_cur)) { v_obj = {}; StoreModuleVar(0, v_obj); }`
    //    -> `v_phi = Phi(v_cur, v_obj)` -> `Call(enum_iife, [v_phi])`.
    let (enum_iife, b_iife) = add_fn_in(&mut m, cid_consts, "enum_iife", FunctionKind::Function, 4);
    let p_iife_enum = m.functions[enum_iife.index()].params[3];
    let v_pval = load_const(&mut m, b_iife, c_picker_val);
    store_prop(&mut m, b_iife, p_iife_enum, s_picker_prop, v_pval);
    ret_none(&mut m, b_iife);

    // 2) `export class ClassConsts` lowered with `LoadProp(cls, "prototype")` +
    //    `DefineMethod("#static_initializer")` + `Call(m, this=cls)`.
    let (cc_ctor, b_ccc) = add_fn_in(
        &mut m,
        cid_consts,
        "ClassConsts",
        FunctionKind::Constructor,
        3,
    );
    let p_cc_this = m.functions[cc_ctor.index()].params[2];
    let _ = push_op(
        &mut m,
        b_ccc,
        Op::Return {
            value: Some(p_cc_this),
        },
        false,
    );
    let (cc_sinit, b_ccs) = add_fn_in(
        &mut m,
        cid_consts,
        "static_initializer",
        FunctionKind::Function,
        3,
    );
    let p_ccs_this = m.functions[cc_sinit.index()].params[2];
    let v_cval = load_const(&mut m, b_ccs, c_cls_val);
    let _ = push_op(
        &mut m,
        b_ccs,
        Op::StoreOwnPropName {
            object: p_ccs_this,
            name: s_cls_prop,
            value: v_cval,
            kind: OwnStoreKind::DefineProperty,
        },
        false,
    );
    ret_none(&mut m, b_ccs);

    let (f_cmain, b_cm_entry) =
        add_fn_in(&mut m, cid_consts, "func_main_0", FunctionKind::Function, 3);
    let b_cm_alloc = add_block(&mut m, f_cmain);
    let b_cm_merge = add_block(&mut m, f_cmain);
    let v_u0 = load_const(&mut m, b_cm_entry, c_undef);
    let _ = push_op(
        &mut m,
        b_cm_entry,
        Op::StoreModuleVar {
            index: 0,
            value: v_u0,
        },
        false,
    );
    let (_, v_cur) = push_op(
        &mut m,
        b_cm_entry,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::Local,
        },
        true,
    );
    let (_, v_is_true) = push_op(
        &mut m,
        b_cm_entry,
        Op::UnaryOp {
            op: UnOp::IsTrue,
            operand: v_cur,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_cm_entry,
        Op::CondBranch {
            cond: v_is_true,
            true_dest: b_cm_merge,
            false_dest: b_cm_alloc,
        },
        false,
    );
    link_normal(&mut m, b_cm_entry, b_cm_merge);
    link_normal(&mut m, b_cm_entry, b_cm_alloc);

    let (_, v_enum_obj) = push_op(
        &mut m,
        b_cm_alloc,
        Op::AllocObject { shape: empty_shape },
        true,
    );
    let _ = push_op(
        &mut m,
        b_cm_alloc,
        Op::StoreModuleVar {
            index: 0,
            value: v_enum_obj,
        },
        false,
    );
    let _ = push_op(&mut m, b_cm_alloc, Op::Branch { dest: b_cm_merge }, false);
    link_normal(&mut m, b_cm_alloc, b_cm_merge);

    let (_, v_enum_phi) = push_op(
        &mut m,
        b_cm_merge,
        Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: b_cm_entry,
                        kind: EdgeKind::Normal,
                    },
                    v_cur,
                ),
                (
                    Edge {
                        from: b_cm_alloc,
                        kind: EdgeKind::Normal,
                    },
                    v_enum_obj,
                ),
            ],
        },
        true,
    );
    let (_, v_iife_fn) = push_op(
        &mut m,
        b_cm_merge,
        Op::DefineFunc {
            body: enum_iife,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_cm_merge,
        Op::Call {
            callee: v_iife_fn,
            this: None,
            args: vec![v_enum_phi],
            kind: CallKind::Direct,
        },
        false,
    );

    let v_hole = load_const(&mut m, b_cm_merge, c_hole);
    let (_, v_cc_cls) = push_op(
        &mut m,
        b_cm_merge,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: cc_ctor,
            heritage: Some(v_hole),
            members: empty_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );
    // Mandatory `es2abc` `LoadProp(cls, "prototype")` + `#static_initializer` `DefineMethod` + `Call`!
    let _ = load_prop(&mut m, b_cm_merge, v_cc_cls, s_proto);
    let (_, v_ccs_df) = push_op(
        &mut m,
        b_cm_merge,
        Op::DefineFunc {
            body: cc_sinit,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (_, v_ccs_clos) = push_op(
        &mut m,
        b_cm_merge,
        Op::AllocClosure { func: v_ccs_df },
        true,
    );
    let (_, v_ccs_dm) = push_op(
        &mut m,
        b_cm_merge,
        Op::DefineMethod {
            object: v_cc_cls,
            name: s_static_init,
            func: v_ccs_clos,
            length: 0,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_cm_merge,
        Op::Call {
            callee: v_ccs_dm,
            this: Some(v_cc_cls),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_cm_merge,
        Op::StoreModuleVar {
            index: 1,
            value: v_cc_cls,
        },
        false,
    );
    ret_none(&mut m, b_cm_merge);

    // Record 1 (`LPickerExt;`):
    let s_ls = m.sym.intern("LocalStorage");
    let s_as = m.sym.intern("AppStorage");
    let s_vpu = m.sym.intern("ViewPU");
    let s_storage = m.sym.intern("storage");
    let s_soc = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_create_ls_prop = m.sym.intern("createLocalStorageProp");
    let s_uri = m.sym.intern("uri");
    let s_on_sess = m.sym.intern("onSessionCreate");
    let s_init_render = m.sym.intern("initialRender");
    let s_taint_uri = m.sym.intern("TAINT_PICKER_URI");
    let s_taint_cls = m.sym.intern("TAINT_CLS_VAL");
    let s_dyn_key = m.sym.intern("DYN_KEY");
    let s_sink_ls_enum = m.sym.intern("sink_ls_enum_ok");
    let s_sink_ls_view = m.sym.intern("sink_ls_view_prop_ok");
    let s_sink_cls_key = m.sym.intern("sink_cls_key_ok");
    let s_sink_bad_app_dyn = m.sym.intern("sink_bad_app_storage_dyn");
    let s_sink_bad_other_ls = m.sym.intern("sink_bad_other_ls_key");

    // `PickerUIExtensionAbility`: ctor sets `this.storage = undefined`, `onSessionCreate` sets
    // `this.storage = new LocalStorage()` and calls `this.storage.setOrCreate(Constants.PHOTO_PICKER_PARAMS_KEY, selectParam)`.
    let (pk_ctor, b_pkc) = add_fn_in(
        &mut m,
        cid_picker,
        "PickerUIExtensionAbility",
        FunctionKind::Constructor,
        3,
    );
    let p_pk_fn = m.functions[pk_ctor.index()].params[0];
    let p_pk_this = m.functions[pk_ctor.index()].params[2];
    let (_, v_pk_sup) = push_op(
        &mut m,
        b_pkc,
        Op::Call {
            callee: p_pk_fn,
            this: Some(p_pk_this),
            args: Vec::new(),
            kind: CallKind::Super,
        },
        true,
    );
    let v_pk_undef = load_const(&mut m, b_pkc, c_undef);
    store_prop(&mut m, b_pkc, v_pk_sup, s_storage, v_pk_undef);
    let _ = push_op(
        &mut m,
        b_pkc,
        Op::Return {
            value: Some(v_pk_sup),
        },
        false,
    );

    let (pk_sess, b_pks) = add_fn_in(
        &mut m,
        cid_picker,
        "onSessionCreate",
        FunctionKind::Function,
        4,
    );
    let p_pks_this = m.functions[pk_sess.index()].params[2];
    let _ = push_op(
        &mut m,
        b_pks,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_pks,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: p_pks_this,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let v_ls_cls = get_global(&mut m, b_pks, s_ls);
    let (new_ls_iid, v_new_ls) = push_op(
        &mut m,
        b_pks,
        Op::Call {
            callee: v_ls_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    store_prop(&mut m, b_pks, p_pks_this, s_storage, v_new_ls);

    let (s_select_param, v_select_param) =
        push_op(&mut m, b_pks, Op::AllocObject { shape: empty_shape }, true);
    let v_taint_u = get_global(&mut m, b_pks, s_taint_uri);
    store_prop(&mut m, b_pks, v_select_param, s_uri, v_taint_u);

    let (_, v_lex_this) = push_op(
        &mut m,
        b_pks,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let v_this_st = load_prop(&mut m, b_pks, v_lex_this, s_storage);
    let (_, v_imp_enum) = push_op(
        &mut m,
        b_pks,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let v_k_picker = load_prop(&mut m, b_pks, v_imp_enum, s_picker_prop);
    let (soc_iid, _) = call_method(
        &mut m,
        b_pks,
        v_this_st,
        s_soc,
        vec![v_k_picker, v_select_param],
        false,
    );

    // Also test `ClassConsts.CLS_KEY` on `this.storage`:
    let (_, v_imp_cc) = push_op(
        &mut m,
        b_pks,
        Op::LoadModuleVar {
            index: 1,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let v_k_cc = load_prop(&mut m, b_pks, v_imp_cc, s_cls_prop);
    let v_taint_c = get_global(&mut m, b_pks, s_taint_cls);
    let _ = call_method(
        &mut m,
        b_pks,
        v_this_st,
        s_soc,
        vec![v_k_cc, v_taint_c],
        false,
    );

    // Read back via `this.storage.get(Constants.PHOTO_PICKER_PARAMS_KEY).uri`,
    // `this.storage.get(ClassConsts.CLS_KEY)`, and negative `this.storage.get('unrelated_key')`
    // + `AppStorage.get(DYN_KEY)`!
    let (_, v_imp_enum_r) = push_op(
        &mut m,
        b_pks,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let v_k_picker_r = load_prop(&mut m, b_pks, v_imp_enum_r, s_picker_prop);
    let (_, v_got_sp) = call_method(&mut m, b_pks, v_this_st, s_get, vec![v_k_picker_r], true);
    let v_got_uri = load_prop(&mut m, b_pks, v_got_sp, s_uri);
    call_sink(&mut m, b_pks, s_sink_ls_enum, v_got_uri);

    let s_empty = m.sym.intern("");
    let c_empty = m.consts.push(Const::String(s_empty));
    let v_empty = load_const(&mut m, b_pks, c_empty);

    let v_k_cc_r = load_prop(&mut m, b_pks, v_imp_cc, s_cls_prop);
    let (_, v_got_cc) = call_method(&mut m, b_pks, v_this_st, s_get, vec![v_k_cc_r], true);
    let (_, v_cc_str) = push_op(
        &mut m,
        b_pks,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: v_got_cc,
            rhs: v_empty,
        },
        true,
    );
    call_sink(&mut m, b_pks, s_sink_cls_key, v_cc_str);

    let v_k_unrel = load_const(&mut m, b_pks, c_other_key);
    let (_, v_got_unrel) = call_method(&mut m, b_pks, v_this_st, s_get, vec![v_k_unrel], true);
    let (_, v_unrel_str) = push_op(
        &mut m,
        b_pks,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: v_got_unrel,
            rhs: v_empty,
        },
        true,
    );
    call_sink(&mut m, b_pks, s_sink_bad_other_ls, v_unrel_str);

    let v_as = get_global(&mut m, b_pks, s_as);
    let v_dk = get_global(&mut m, b_pks, s_dyn_key);
    let (_, v_app_dyn) = call_method(&mut m, b_pks, v_as, s_get, vec![v_dk], true);
    call_sink(&mut m, b_pks, s_sink_bad_app_dyn, v_app_dyn);
    ret_none(&mut m, b_pks);

    // `PickerPage extends ViewPU`: `@LocalStorageProp(Constants.PHOTO_PICKER_PARAMS_KEY) params`!
    let s_backing_params = m.sym.intern("__params");
    let (vp_ctor, b_vpc) = add_fn_in(
        &mut m,
        cid_picker,
        "PickerPage",
        FunctionKind::Constructor,
        3,
    );
    let p_vp_fn = m.functions[vp_ctor.index()].params[0];
    let p_vp_this = m.functions[vp_ctor.index()].params[2];
    let (_, v_vp_sup) = push_op(
        &mut m,
        b_vpc,
        Op::Call {
            callee: p_vp_fn,
            this: None,
            args: vec![p_vp_this],
            kind: CallKind::SuperForwardAllArgs,
        },
        true,
    );
    let (_, v_vp_enum) = push_op(
        &mut m,
        b_vpc,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let v_vp_key = load_prop(&mut m, b_vpc, v_vp_enum, s_picker_prop);
    let v_vp_def = load_const(&mut m, b_vpc, c_undef);
    let (_, v_ls_prop_w) = call_method(
        &mut m,
        b_vpc,
        v_vp_sup,
        s_create_ls_prop,
        vec![v_vp_key, v_vp_def],
        true,
    );
    store_prop(&mut m, b_vpc, v_vp_sup, s_backing_params, v_ls_prop_w);
    let _ = push_op(
        &mut m,
        b_vpc,
        Op::Return {
            value: Some(v_vp_sup),
        },
        false,
    );

    let (vp_render, b_vpr) = add_fn_in(
        &mut m,
        cid_picker,
        "initialRender",
        FunctionKind::Function,
        3,
    );
    let p_vpr_this = m.functions[vp_render.index()].params[2];
    let v_w = load_prop(&mut m, b_vpr, p_vpr_this, s_backing_params);
    let (_, v_w_val) = call_method(&mut m, b_vpr, v_w, s_get, Vec::new(), true);
    let v_w_uri = load_prop(&mut m, b_vpr, v_w_val, s_uri);
    call_sink(&mut m, b_vpr, s_sink_ls_view, v_w_uri);
    ret_none(&mut m, b_vpr);

    let (_, b_pmain) = add_fn_in(&mut m, cid_picker, "func_main_0", FunctionKind::Function, 3);
    // Dynamic property write on `globalThis` (`has_dyn_global_store = true`, matching `modules.abc`)!
    let (_, v_gobj) = push_op(&mut m, b_pmain, Op::LoadGlobalObject, true);
    let v_dyn_gkey = get_global(&mut m, b_pmain, s_dyn_key);
    let v_u_gval = load_const(&mut m, b_pmain, c_undef);
    let _ = push_op(
        &mut m,
        b_pmain,
        Op::StorePropDyn {
            object: v_gobj,
            key: v_dyn_gkey,
            value: v_u_gval,
        },
        false,
    );

    let (_, v_imp_uiext) = push_op(
        &mut m,
        b_pmain,
        Op::LoadModuleVar {
            index: 2,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let c_ss_n = m.consts.push(Const::String(s_on_sess));
    let c_pks_r = m.consts.push(Const::method_ref(pk_sess));
    let c_ir_n = m.consts.push(Const::String(s_init_render));
    let c_vpr_r = m.consts.push(Const::method_ref(vp_render));
    let c_cnt1 = m.consts.push(Const::Int32(1));
    let pk_members = m.consts.push_array(vec![c_ss_n, c_pks_r, c_cnt1]);
    let vp_members = m.consts.push_array(vec![c_ir_n, c_vpr_r, c_cnt1]);
    let (_, v_pk_cls) = push_op(
        &mut m,
        b_pmain,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: pk_ctor,
            heritage: Some(v_imp_uiext),
            members: pk_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let v_vpu = get_global(&mut m, b_pmain, s_vpu);
    let (_, v_vp_cls) = push_op(
        &mut m,
        b_pmain,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: vp_ctor,
            heritage: Some(v_vpu),
            members: vp_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (s_pk_inst, v_pk_inst) = push_op(
        &mut m,
        b_pmain,
        Op::Call {
            callee: v_pk_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let (_, v_vp_inst) = push_op(
        &mut m,
        b_pmain,
        Op::Call {
            callee: v_vp_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_pmain,
        Op::StoreModuleVar {
            index: 0,
            value: v_pk_cls,
        },
        false,
    );
    let _ = call_method(&mut m, b_pmain, v_pk_inst, s_on_sess, vec![v_u_gval], false);
    let _ = call_method(&mut m, b_pmain, v_vp_inst, s_init_render, Vec::new(), false);
    ret_none(&mut m, b_pmain);

    let cfg = TaintConfig {
        ohos_lifecycle: true,
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "TAINT_PICKER_URI".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_CLS_VAL".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_ls_enum_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_ls_view_prop_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_cls_key_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_app_storage_dyn".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_other_ls_key".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };

    let prepared = crate::PreparedModule::borrowed(&m, &cfg);
    let harness_fid = prepared.harness().and_then(|h| h.func);
    let reg = SummaryRegistry::with_builtins();
    let (cg, links, ps, oracle) = build_rung2_parts(prepared.module(), harness_fid);
    let prob = TaintProblem::new_with_indexed(
        prepared.module(),
        Cow::Owned(links),
        ps,
        &cg,
        oracle,
        &reg,
        &cfg,
        harness_fid,
    );
    assert!(
        prob.has_dyn_global_store,
        "fixture must exercise has_dyn_global_store == true"
    );
    assert!(
        !prob.site_may_reach_unknown(s_pk_inst),
        "PickerUIExtensionAbility instance must NOT host-escape"
    );
    assert!(
        prob.arkui.is_modeled_arkui_call(soc_iid)
            && prob.arkui.is_local_storage_new_call(new_ls_iid),
        "new LocalStorage() and this.storage.setOrCreate must be modeled as LocalStorage calls"
    );
    let prop_idx_tmp =
        erek_analysis::callgraph::ArkUiPropertyIndex::build(prepared.module(), prepared.links());
    assert_eq!(
        prop_idx_tmp.resolve_const_string_sym(prepared.module(), v_k_picker),
        Some(s_picker_val),
        "Constants.PHOTO_PICKER_PARAMS_KEY must resolve to exact string Sym"
    );
    assert_eq!(
        prop_idx_tmp.resolve_const_string_sym(prepared.module(), v_k_cc),
        Some(s_cls_val),
        "ZClassConsts.CLS_KEY must resolve to exact string Sym"
    );
    assert!(
        !prob.site_may_reach_unknown(s_select_param),
        "selectParam stored into this.storage.setOrCreate must NOT host-escape"
    );

    let rep = crate::run_taint_prepared(&prepared, &cfg);
    for expected in ["sink_ls_enum_ok", "sink_ls_view_prop_ok", "sink_cls_key_ok"] {
        assert!(
            rep.hits
                .iter()
                .any(|h| h.sink == expected && !h.path.is_empty()),
            "expected LocalStorage hit on {expected}, got {:?}",
            rep.hits
        );
    }
    for forbidden in ["sink_bad_app_storage_dyn", "sink_bad_other_ls_key"] {
        assert!(
            !rep.hits.iter().any(|h| h.sink == forbidden),
            "unexpected cross-channel / cross-key leak into {forbidden}: {:?}",
            rep.hits
        );
    }
}

/// Fix 4: Non-escaping shallow spread helpers (`CopyDataProps` & `CreateObjectWithExcludedKeys`)
/// called on an escaped/unknown-reaching object:
/// - `clone(escapedObj).secret -> sink_clone_secret` flows 100% soundly (`clone` is in
///   `unk_readers_by_prop[secret]`),
/// - `cloneDyn(escapedObj)[dynKey] -> sink_clone_dyn` flows 100% soundly (`cloneDyn` stays in
///   `unk_named_wild_funcs`),
/// - `sink_whole_clone(cloneWhole(escapedObj))` flows 100% soundly (`cloneWhole` stays in
///   `unk_named_wild_funcs`),
/// - `clone` and `restClean` are NOT in `unk_named_wild_funcs` and are pruned from
///   `can_callee_unknown_read_named_prop(neverReadField, ...)`, while excluded keys on
///   `CreateObjectWithExcludedKeys` do not leak!
#[test]
fn non_escaping_shallow_spread_refines_unk_named_wild_funcs_soundly() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lspread_refine;");
    let cid = ClassId::new(0);
    m.classes.push(ClassData::new(d_rec, d_rec));

    let s_secret = m.sym.intern("secret");
    let s_excluded = m.sym.intern("excludedKey");
    let s_never_read = m.sym.intern("neverReadInternalProp");
    let s_taint = m.sym.intern("TAINT_SPREAD");
    let s_esc_hook = m.sym.intern("externalEscape");
    let s_dyn_k = m.sym.intern("DYN_PROP");
    let s_sink_secret = m.sym.intern("sink_clone_secret");
    let s_sink_excl_secret = m.sym.intern("sink_rest_secret");
    let s_sink_bad_excluded = m.sym.intern("sink_bad_excluded");
    let s_sink_dyn = m.sym.intern("sink_clone_dyn");
    let c_excluded = m.consts.push(Const::String(s_excluded));
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    // `cloneCopy(x)`: `const d = {}; CopyDataProps(d, x); return d;` (only `.secret` read by caller!)
    let (f_clone_copy, b_cc) = add_fn_in(&mut m, cid, "cloneCopy", FunctionKind::Function, 4);
    let p_cc_x = m.functions[f_clone_copy.index()].params[3];
    let (_, v_cc_dst) = push_op(&mut m, b_cc, Op::AllocObject { shape: empty_shape }, true);
    let _ = push_op(
        &mut m,
        b_cc,
        Op::CopyDataProps {
            dst: v_cc_dst,
            src: p_cc_x,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_cc,
        Op::Return {
            value: Some(v_cc_dst),
        },
        false,
    );

    // `cloneRest(x)`: `const { excludedKey, ...r } = x; return r;`
    let (f_clone_rest, b_cr) = add_fn_in(&mut m, cid, "cloneRest", FunctionKind::Function, 4);
    let p_cr_x = m.functions[f_clone_rest.index()].params[3];
    let v_excl_k = load_const(&mut m, b_cr, c_excluded);
    let (_, v_cr_res) = push_op(
        &mut m,
        b_cr,
        Op::CreateObjectWithExcludedKeys {
            obj: p_cr_x,
            keys: vec![v_excl_k],
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_cr,
        Op::Return {
            value: Some(v_cr_res),
        },
        false,
    );

    // `cloneDyn(x)`: caller reads `cloneDyn(x)[dynKey]` -> must stay in `unk_named_wild_funcs`!
    let (f_clone_dyn, b_cd) = add_fn_in(&mut m, cid, "cloneDyn", FunctionKind::Function, 4);
    let p_cd_x = m.functions[f_clone_dyn.index()].params[3];
    let (_, v_cd_dst) = push_op(&mut m, b_cd, Op::AllocObject { shape: empty_shape }, true);
    let _ = push_op(
        &mut m,
        b_cd,
        Op::CopyDataProps {
            dst: v_cd_dst,
            src: p_cd_x,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_cd,
        Op::Return {
            value: Some(v_cd_dst),
        },
        false,
    );

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_obj) = push_op(&mut m, b_main, Op::AllocObject { shape: empty_shape }, true);
    let v_t = get_global(&mut m, b_main, s_taint);
    store_prop(&mut m, b_main, v_obj, s_secret, v_t);
    store_prop(&mut m, b_main, v_obj, s_excluded, v_t);
    store_prop(&mut m, b_main, v_obj, s_never_read, v_t);
    // Escape `v_obj` to unknown via external call `externalEscape(v_obj)` AND obtain `v_unk` (`has_unknown = true`).
    let v_esc_fn = get_global(&mut m, b_main, s_esc_hook);
    let (_, v_unk) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_esc_fn,
            this: None,
            args: vec![v_obj],
            kind: CallKind::Direct,
        },
        true,
    );

    let (_, vf_cc) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_clone_copy,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_copied) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_cc,
            this: None,
            args: vec![v_unk],
            kind: CallKind::Direct,
        },
        true,
    );
    let v_copied_sec = load_prop(&mut m, b_main, v_copied, s_secret);
    call_sink(&mut m, b_main, s_sink_secret, v_copied_sec);

    let (_, vf_cr) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_clone_rest,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_rest) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_cr,
            this: None,
            args: vec![v_unk],
            kind: CallKind::Direct,
        },
        true,
    );
    let v_rest_sec = load_prop(&mut m, b_main, v_rest, s_secret);
    call_sink(&mut m, b_main, s_sink_excl_secret, v_rest_sec);
    let v_rest_excl = load_prop(&mut m, b_main, v_rest, s_excluded);
    call_sink(&mut m, b_main, s_sink_bad_excluded, v_rest_excl);

    let (_, vf_cd) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_clone_dyn,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_dyn_cl) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_cd,
            this: None,
            args: vec![v_unk],
            kind: CallKind::Direct,
        },
        true,
    );
    let v_dk = get_global(&mut m, b_main, s_dyn_k);
    let (_, v_dyn_val) = push_op(
        &mut m,
        b_main,
        Op::LoadPropDyn {
            object: v_dyn_cl,
            key: v_dk,
        },
        true,
    );
    call_sink(&mut m, b_main, s_sink_dyn, v_dyn_val);
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_SPREAD".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_clone_secret".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_rest_secret".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_excluded".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_clone_dyn".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };

    let reg = SummaryRegistry::with_builtins();
    let (cg, links, ps, oracle) = build_rung2_parts(&m, None);
    let prob =
        TaintProblem::new_with_indexed(&m, Cow::Owned(links), ps, &cg, oracle, &reg, &cfg, None);
    assert!(
        prob.can_callee_unknown_read_named_prop(s_secret, f_clone_copy),
        "cloneCopy MUST be in prop_unknown_cone[secret]"
    );
    assert!(
        prob.can_callee_unknown_read_named_prop(s_secret, f_clone_rest),
        "cloneRest MUST be in prop_unknown_cone[secret]"
    );
    assert!(
        !prob.can_callee_unknown_read_named_prop(s_never_read, f_clone_copy),
        "cloneCopy must NOT be in prop_unknown_cone[neverReadInternalProp]"
    );
    assert!(
        !prob.can_callee_unknown_read_named_prop(s_never_read, f_clone_rest),
        "cloneRest must NOT be in prop_unknown_cone[neverReadInternalProp]"
    );
    assert!(
        !prob.can_callee_unknown_read_named_prop(s_excluded, f_clone_rest),
        "cloneRest must NOT be in prop_unknown_cone[excludedKey]"
    );
    assert!(
        prob.can_callee_unknown_read_named_prop(s_never_read, f_clone_dyn),
        "cloneDyn (with LoadPropDyn reader on dst) MUST stay in unk_named_wild_funcs"
    );

    let rep = crate::run_taint(&m, &cfg);
    for ok_sink in ["sink_clone_secret", "sink_rest_secret", "sink_clone_dyn"] {
        assert!(
            rep.hits
                .iter()
                .any(|h| h.sink == ok_sink && !h.path.is_empty()),
            "expected spread taint hit on {ok_sink}, got {:?}",
            rep.hits
        );
    }
    assert!(
        !rep.hits.iter().any(|h| h.sink == "sink_bad_excluded"),
        "CreateObjectWithExcludedKeys excluded key must not leak: {:?}",
        rep.hits
    );
}
