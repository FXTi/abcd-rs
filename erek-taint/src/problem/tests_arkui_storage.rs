//! Unit tests for Wave 8 (`#97`, `#99`):
//! 1. OHOS lifecycle SDK base classes (`UIAbility`, `*ExtensionAbility`, `AbilityStage`)
//!    modeling `super(...)` and `super.<method>(...)` without host-escaping `this`.
//! 2. Imperative `AppStorage` & `LocalStorage` (`setOrCreate`, `set`, `get`, `prop`,
//!    `link`, `ref`, `setAndProp`, `setAndLink`, `GetShared`, `new LocalStorage`,
//!    `this.__localStorage_`, bookkeeping no-ops, dynamic keys, post-read field writes,
//!    and witness-path replay).
//! 3. Closed-caller walk cap `64 -> 256` in `classify_dyn_prop_key_precise` and
//!    `closed_param_sites`.

use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::Rung2AliasOracle;
use erek_analysis::dataflow::heap::FieldKey;
use erek_analysis::dataflow::pta::{PtaConfig, analyze_with_links_and_roots};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::module::{ClassData, EsModule, ExportDecl, ImportDecl, ModuleRequest};
use erek_ir::op::{DefineClassData, ModuleVarKind, SuperKey};
use erek_ir::ty::Ty;
use erek_ir::{
    Block, BlockId, CallKind, ClassId, Const, ConstId, FuncId, FunctionData, FunctionKind, Inst,
    InstId, Modifiers, Module, Op, Sym, Value, ValueDef, ValueId,
};

use crate::driver::{SinkSpec, SourceSpec, TaintConfig};
use crate::names::ClassPropStores;
use crate::oracle::Oracle;
use crate::summary::SummaryRegistry;

use super::TaintProblem;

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

fn push_op(m: &mut Module, bid: BlockId, op: Op, with_res: bool) -> (InstId, ValueId) {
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

fn load_const(m: &mut Module, bid: BlockId, cid: ConstId) -> ValueId {
    push_op(m, bid, Op::LoadConst(cid), true).1
}

fn load_prop(m: &mut Module, bid: BlockId, object: ValueId, name: Sym) -> ValueId {
    push_op(m, bid, Op::LoadProp { object, name }, true).1
}

fn store_prop(m: &mut Module, bid: BlockId, object: ValueId, name: Sym, value: ValueId) {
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

fn call_sink(m: &mut Module, bid: BlockId, sink_sym: Sym, arg: ValueId) {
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

fn call_method(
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
    let oracle = Oracle::rung2(Rung2AliasOracle::new(aug, tables, stats));
    (cg, links, prop_stores, oracle)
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
        ohos_lifecycle: true,
        sources: vec![SourceSpec::GlobalLoad {
            name: erek_analysis::ohos_lifecycle::OHOS_WANT_GLOBAL.to_owned(),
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
        ..TaintConfig::default()
    };

    let rep = crate::run_taint(&m, &cfg);
    let own_hit = rep
        .hits
        .iter()
        .find(|h| h.sink == "sink_ability_own_field")
        .expect("CommonAbility.onForeground reading this.isFromPicker must hit sink");
    assert!(!own_hit.path.is_empty(), "witness path must survive replay");
    assert!(!rep.hits.iter().any(|h| h.sink == "sink_bad_whole_this"));
    assert!(!rep.hits.iter().any(|h| h.sink == "sink_bad_album_picker"));

    let (aug, harness_fid) = erek_analysis::ohos_lifecycle::synthesize_ohos_harness(&m, None)
        .expect("UIAbility harness must synthesize");
    let reg = SummaryRegistry::with_builtins();
    let (cg, links, prop_stores, oracle) = build_rung2_parts(&aug, Some(harness_fid));
    let prob = TaintProblem::new_with_indexed(
        &aug,
        std::borrow::Cow::Owned(links),
        prop_stores,
        &cg,
        oracle,
        &reg,
        &cfg,
        Some(harness_fid),
    );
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
        ..TaintConfig::default()
    };
    let rep = crate::run_taint(&m, &cfg);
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

    let reg2 = SummaryRegistry::with_builtins();
    let (cg2, links2, ps2, oracle2) = build_rung2_parts(&m2, None);
    let prob2 = TaintProblem::new_with_indexed(
        &m2,
        std::borrow::Cow::Owned(links2),
        ps2,
        &cg2,
        oracle2,
        &reg2,
        &cfg,
        None,
    );
    assert!(
        prob2.site_may_reach_unknown(s2_inst),
        "monkey-patching UIAbility.prototype.onCreate must disable super.onCreate suppression"
    );
}

#[test]
fn imperative_app_storage_set_or_create_and_get_preserve_field_chains_without_host_escape() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lselect_params_storage;");
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    c0.role = erek_ir::ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(erek_ir::ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule::default()),
    });
    let d_peer = m.sym.intern("Lselect_params_peer;");
    let mut c1 = ClassData::new(d_peer, d_peer);
    c1.role = erek_ir::ClassRole::ModuleRecord;
    m.classes.push(c1);
    m.add_module_record(erek_ir::ModuleRecord {
        name: d_peer,
        owner_class: Some(ClassId::new(1)),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule::default()),
    });

    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_has = m.sym.intern("has");
    let s_delete = m.sym.intern("delete");
    let s_keys = m.sym.intern("keys");
    let s_size = m.sym.intern("size");
    let s_bundle = m.sym.intern("bundleName");
    let s_clean = m.sym.intern("cleanFlag");
    let s_taint_src = m.sym.intern("TAINT_BUNDLE");
    let s_taint_key = m.sym.intern("TAINT_KEY");
    let s_ext_albums = m.sym.intern("extGetAlbums");
    let s_sink_ok = m.sym.intern("sink_bundle_ok");
    let s_sink_bad_clean = m.sym.intern("sink_bad_clean_field");
    let s_sink_bad_other = m.sym.intern("sink_bad_other_key");
    let s_sink_bad_tkey = m.sym.intern("sink_bad_tainted_key");
    let s_sink_bad_album = m.sym.intern("sink_bad_album_bundle");
    let s_sink_bad_bk = m.sym.intern("sink_bad_bookkeeping");

    let c_key_sel = {
        let sk = m.sym.intern("selectParams");
        m.consts.push(Const::String(sk))
    };
    let c_key_other = {
        let sk = m.sym.intern("otherKey");
        m.consts.push(Const::String(sk))
    };
    let c_zero = m.consts.push(Const::Int32(0));
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    let (f_writer, b_wr) = add_fn_in(&mut m, cid, "writer", FunctionKind::Function, 3);
    let (s_select_params, v_p) =
        push_op(&mut m, b_wr, Op::AllocObject { shape: empty_shape }, true);
    let v_taint = get_global(&mut m, b_wr, s_taint_src);
    store_prop(&mut m, b_wr, v_p, s_bundle, v_taint);
    let v_c0 = load_const(&mut m, b_wr, c_zero);
    store_prop(&mut m, b_wr, v_p, s_clean, v_c0);
    let v_as_w = get_global(&mut m, b_wr, s_app_storage);
    let v_ksel_w = load_const(&mut m, b_wr, c_key_sel);
    let v_soc_ret = call_method(
        &mut m,
        b_wr,
        v_as_w,
        s_set_or_create,
        vec![v_ksel_w, v_p],
        true,
    );
    call_sink(&mut m, b_wr, s_sink_bad_bk, v_soc_ret);
    ret_none(&mut m, b_wr);

    let (f_reader, b_rd) = add_fn_in(&mut m, cid, "reader", FunctionKind::Function, 3);
    let v_as_r = get_global(&mut m, b_rd, s_app_storage);
    let v_ksel_r = load_const(&mut m, b_rd, c_key_sel);
    let v_got_sel = call_method(&mut m, b_rd, v_as_r, s_get, vec![v_ksel_r], true);
    let v_got_bundle = load_prop(&mut m, b_rd, v_got_sel, s_bundle);
    call_sink(&mut m, b_rd, s_sink_ok, v_got_bundle);

    let v_got_clean = load_prop(&mut m, b_rd, v_got_sel, s_clean);
    call_sink(&mut m, b_rd, s_sink_bad_clean, v_got_clean);

    let v_koth = load_const(&mut m, b_rd, c_key_other);
    let v_got_oth = call_method(&mut m, b_rd, v_as_r, s_get, vec![v_koth], true);
    let v_oth_bundle = load_prop(&mut m, b_rd, v_got_oth, s_bundle);
    call_sink(&mut m, b_rd, s_sink_bad_other, v_oth_bundle);

    let v_tkey = get_global(&mut m, b_rd, s_taint_key);
    let v_got_by_tkey = call_method(&mut m, b_rd, v_as_r, s_get, vec![v_tkey], true);
    let v_tkey_clean = load_prop(&mut m, b_rd, v_got_by_tkey, s_clean);
    call_sink(&mut m, b_rd, s_sink_bad_tkey, v_tkey_clean);

    for bk_sym in [s_has, s_delete, s_keys, s_size] {
        let v_bk_res = call_method(&mut m, b_rd, v_as_r, bk_sym, vec![v_tkey], true);
        call_sink(&mut m, b_rd, s_sink_bad_bk, v_bk_res);
    }

    let v_pah = get_global(&mut m, b_rd, s_ext_albums);
    let (_, v_albums) = push_op(
        &mut m,
        b_rd,
        Op::Call {
            callee: v_pah,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let v_idx0 = load_const(&mut m, b_rd, c_zero);
    let (_, v_alb0) = push_op(
        &mut m,
        b_rd,
        Op::LoadPropIdx {
            object: v_albums,
            index: v_idx0,
        },
        true,
    );
    let v_alb_bundle = load_prop(&mut m, b_rd, v_alb0, s_bundle);
    call_sink(&mut m, b_rd, s_sink_bad_album, v_alb_bundle);
    ret_none(&mut m, b_rd);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    for f in [f_writer, f_reader] {
        let (_, vf) = push_op(
            &mut m,
            b_main,
            Op::DefineFunc {
                body: f,
                env: erek_ir::EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
            true,
        );
        let _ = push_op(
            &mut m,
            b_main,
            Op::Call {
                callee: vf,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
            false,
        );
    }
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "TAINT_BUNDLE".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_KEY".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_bundle_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_clean_field".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_other_key".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_tainted_key".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_album_bundle".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_bookkeeping".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };

    let rep = crate::run_taint(&m, &cfg);
    let ok_hit = rep
        .hits
        .iter()
        .find(|h| h.sink == "sink_bundle_ok")
        .expect("AppStorage.setOrCreate -> AppStorage.get('selectParams').bundleName must hit");
    assert!(!ok_hit.path.is_empty());
    for bad in [
        "sink_bad_clean_field",
        "sink_bad_other_key",
        "sink_bad_tainted_key",
        "sink_bad_album_bundle",
        "sink_bad_bookkeeping",
    ] {
        assert!(
            !rep.hits.iter().any(|h| h.sink == bad),
            "unexpected false-positive hit on {bad}: {:?}",
            rep.hits
        );
    }

    let reg = SummaryRegistry::with_builtins();
    let (cg, links, prop_stores, oracle) = build_rung2_parts(&m, None);
    let prob = TaintProblem::new_with_indexed(
        &m,
        std::borrow::Cow::Owned(links),
        prop_stores,
        &cg,
        oracle,
        &reg,
        &cfg,
        None,
    );
    assert!(!prob.site_may_reach_unknown(s_select_params));
    assert!(prob.site_escapes_upward_from_owner(s_select_params));
}

#[test]
fn imperative_app_storage_dynamic_keys_and_post_read_field_mutation_are_sound() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Ldyn_and_post_mut_storage;");
    let cid = ClassId::new(0);
    m.classes.push(ClassData::new(d_rec, d_rec));

    let s_as = m.sym.intern("AppStorage");
    let s_soc = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_bundle = m.sym.intern("bundleName");
    let s_dyn_k = m.sym.intern("DYN_KEY");
    let s_taint_a = m.sym.intern("TAINT_DYN_WRITE");
    let s_taint_b = m.sym.intern("TAINT_POST_MUT");
    let s_sink_dyn = m.sym.intern("sink_dyn_write_to_const_read");
    let s_sink_mut = m.sym.intern("sink_post_read_mutation");

    let c_k_exact = {
        let sk = m.sym.intern("exactKey");
        m.consts.push(Const::String(sk))
    };
    let c_k_mut = {
        let sk = m.sym.intern("mutKey");
        m.consts.push(Const::String(sk))
    };
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    let (f_init, b_in) = add_fn_in(&mut m, cid, "f_init", FunctionKind::Function, 3);
    let v_as1 = get_global(&mut m, b_in, s_as);
    let v_dk = get_global(&mut m, b_in, s_dyn_k);
    let v_ta = get_global(&mut m, b_in, s_taint_a);
    let _ = call_method(&mut m, b_in, v_as1, s_soc, vec![v_dk, v_ta], false);
    let (_, v_clean_obj) = push_op(&mut m, b_in, Op::AllocObject { shape: empty_shape }, true);
    let v_kmut1 = load_const(&mut m, b_in, c_k_mut);
    let _ = call_method(
        &mut m,
        b_in,
        v_as1,
        s_soc,
        vec![v_kmut1, v_clean_obj],
        false,
    );
    ret_none(&mut m, b_in);

    let (f_mut, b_mu) = add_fn_in(&mut m, cid, "f_mutate", FunctionKind::Function, 3);
    let v_as2 = get_global(&mut m, b_mu, s_as);
    let v_kmut2 = load_const(&mut m, b_mu, c_k_mut);
    let v_got_p = call_method(&mut m, b_mu, v_as2, s_get, vec![v_kmut2], true);
    let v_tb = get_global(&mut m, b_mu, s_taint_b);
    store_prop(&mut m, b_mu, v_got_p, s_bundle, v_tb);
    ret_none(&mut m, b_mu);

    let (f_con, b_co) = add_fn_in(&mut m, cid, "f_consume", FunctionKind::Function, 3);
    let v_as3 = get_global(&mut m, b_co, s_as);
    let v_kex = load_const(&mut m, b_co, c_k_exact);
    let v_got_ex = call_method(&mut m, b_co, v_as3, s_get, vec![v_kex], true);
    call_sink(&mut m, b_co, s_sink_dyn, v_got_ex);
    let v_kmut3 = load_const(&mut m, b_co, c_k_mut);
    let v_got_m = call_method(&mut m, b_co, v_as3, s_get, vec![v_kmut3], true);
    let v_got_mb = load_prop(&mut m, b_co, v_got_m, s_bundle);
    call_sink(&mut m, b_co, s_sink_mut, v_got_mb);
    ret_none(&mut m, b_co);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    for f in [f_init, f_mut, f_con] {
        let (_, vf) = push_op(
            &mut m,
            b_main,
            Op::DefineFunc {
                body: f,
                env: erek_ir::EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
            true,
        );
        let _ = push_op(
            &mut m,
            b_main,
            Op::Call {
                callee: vf,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
            false,
        );
    }
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "TAINT_DYN_WRITE".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_POST_MUT".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_dyn_write_to_const_read".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_post_read_mutation".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };
    let rep = crate::run_taint(&m, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_dyn_write_to_const_read" && !h.path.is_empty())
    );
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_post_read_mutation" && !h.path.is_empty())
    );
}

#[test]
fn reactive_storage_handles_prop_one_way_vs_link_two_way_and_local_storage() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lhandles_and_local_storage;");
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    c0.role = erek_ir::ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(erek_ir::ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule::default()),
    });
    let d_peer = m.sym.intern("Lhandles_peer;");
    let mut c1 = ClassData::new(d_peer, d_peer);
    c1.role = erek_ir::ClassRole::ModuleRecord;
    m.classes.push(c1);
    m.add_module_record(erek_ir::ModuleRecord {
        name: d_peer,
        owner_class: Some(ClassId::new(1)),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule::default()),
    });

    let s_as = m.sym.intern("AppStorage");
    let s_ls = m.sym.intern("LocalStorage");
    let s_vpu = m.sym.intern("ViewPU");
    let s_create = m.sym.intern("create");
    let s_prop = m.sym.intern("prop");
    let s_link = m.sym.intern("link");
    let s_get = m.sym.intern("get");
    let s_set = m.sym.intern("set");
    let s_soc = m.sym.intern("setOrCreate");
    let s_get_shared = m.sym.intern("getShared");
    let s_about_del = m.sym.intern("aboutToBeDeleted");
    let s_dunder_ls = m.sym.intern("__localStorage_");
    let s_token = m.sym.intern("token");
    let s_init_render = m.sym.intern("initialRender");
    let s_rerender = m.sym.intern("rerender");

    let s_taint_one = m.sym.intern("TAINT_ONE_WAY");
    let s_taint_two = m.sym.intern("TAINT_TWO_WAY");
    let s_taint_ls = m.sym.intern("TAINT_LS_INIT");
    let s_taint_vls = m.sym.intern("TAINT_VIEW_LS");

    let s_sink_prop_local = m.sym.intern("sink_prop_local_ok");
    let s_sink_bad_prop_global = m.sym.intern("sink_bad_prop_global_bleed");
    let s_sink_link_global = m.sym.intern("sink_link_global_ok");
    let s_sink_ls_init = m.sym.intern("sink_ls_init_ok");
    let s_sink_bad_ls_other = m.sym.intern("sink_bad_ls_other");
    let s_sink_view_ls = m.sym.intern("sink_view_ls_ok");

    let c_k_one = {
        let s = m.sym.intern("oneWay");
        m.consts.push(Const::String(s))
    };
    let c_k_two = {
        let s = m.sym.intern("twoWay");
        m.consts.push(Const::String(s))
    };
    let c_k_tok = m.consts.push(Const::String(s_token));
    let c_k_unrel = {
        let s = m.sym.intern("unrelated");
        m.consts.push(Const::String(s))
    };
    let c_k_vls = {
        let s = m.sym.intern("viewLsKey");
        m.consts.push(Const::String(s))
    };
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    let (v_ctor, b_vc) = add_fn_in(&mut m, cid, "LsPage", FunctionKind::Constructor, 3);
    let p_vc_fn = m.functions[v_ctor.index()].params[0];
    let p_vc_this = m.functions[v_ctor.index()].params[2];
    let (_, v_vc_sup) = push_op(
        &mut m,
        b_vc,
        Op::Call {
            callee: p_vc_fn,
            this: None,
            args: vec![p_vc_this],
            kind: CallKind::SuperForwardAllArgs,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_vc,
        Op::Return {
            value: Some(v_vc_sup),
        },
        false,
    );

    let (v_render, b_vr) = add_fn_in(&mut m, cid, "initialRender", FunctionKind::Function, 3);
    let p_vr_this = m.functions[v_render.index()].params[2];
    let v_this_ls = load_prop(&mut m, b_vr, p_vr_this, s_dunder_ls);
    let v_kvls_w = load_const(&mut m, b_vr, c_k_vls);
    let v_tvls = get_global(&mut m, b_vr, s_taint_vls);
    let _ = call_method(
        &mut m,
        b_vr,
        v_this_ls,
        s_soc,
        vec![v_kvls_w, v_tvls],
        false,
    );
    ret_none(&mut m, b_vr);

    let (v_rerender, b_rr) = add_fn_in(&mut m, cid, "rerender", FunctionKind::Function, 3);
    let v_ls_cls_rr = get_global(&mut m, b_rr, s_ls);
    let v_shared_ls = call_method(&mut m, b_rr, v_ls_cls_rr, s_get_shared, Vec::new(), true);
    let v_kvls_r = load_const(&mut m, b_rr, c_k_vls);
    let v_got_vls = call_method(&mut m, b_rr, v_shared_ls, s_get, vec![v_kvls_r], true);
    call_sink(&mut m, b_rr, s_sink_view_ls, v_got_vls);
    ret_none(&mut m, b_rr);

    let (_, b_m) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let v_as = get_global(&mut m, b_m, s_as);
    let v_k1 = load_const(&mut m, b_m, c_k_one);
    let v_hprop = call_method(&mut m, b_m, v_as, s_prop, vec![v_k1], true);
    let v_t1 = get_global(&mut m, b_m, s_taint_one);
    let _ = call_method(&mut m, b_m, v_hprop, s_set, vec![v_t1], false);
    let v_hp_val = call_method(&mut m, b_m, v_hprop, s_get, Vec::new(), true);
    call_sink(&mut m, b_m, s_sink_prop_local, v_hp_val);
    let v_as_one = call_method(&mut m, b_m, v_as, s_get, vec![v_k1], true);
    call_sink(&mut m, b_m, s_sink_bad_prop_global, v_as_one);
    let _ = call_method(&mut m, b_m, v_hprop, s_about_del, Vec::new(), false);

    let v_k2 = load_const(&mut m, b_m, c_k_two);
    let v_hlink = call_method(&mut m, b_m, v_as, s_link, vec![v_k2], true);
    let v_t2 = get_global(&mut m, b_m, s_taint_two);
    let _ = call_method(&mut m, b_m, v_hlink, s_set, vec![v_t2], false);
    let v_as_two = call_method(&mut m, b_m, v_as, s_get, vec![v_k2], true);
    call_sink(&mut m, b_m, s_sink_link_global, v_as_two);

    let (s_init_obj, v_init_obj) =
        push_op(&mut m, b_m, Op::AllocObject { shape: empty_shape }, true);
    let v_tls = get_global(&mut m, b_m, s_taint_ls);
    store_prop(&mut m, b_m, v_init_obj, s_token, v_tls);
    let v_ls_cls = get_global(&mut m, b_m, s_ls);
    let (_, v_ls_inst) = push_op(
        &mut m,
        b_m,
        Op::Call {
            callee: v_ls_cls,
            this: None,
            args: vec![v_init_obj],
            kind: CallKind::New,
        },
        true,
    );
    let v_ktok = load_const(&mut m, b_m, c_k_tok);
    let v_got_tok = call_method(&mut m, b_m, v_ls_inst, s_get, vec![v_ktok], true);
    call_sink(&mut m, b_m, s_sink_ls_init, v_got_tok);
    let v_kunrel = load_const(&mut m, b_m, c_k_unrel);
    let v_got_unrel = call_method(&mut m, b_m, v_ls_inst, s_get, vec![v_kunrel], true);
    call_sink(&mut m, b_m, s_sink_bad_ls_other, v_got_unrel);

    let v_vpu = get_global(&mut m, b_m, s_vpu);
    let c_ir_n = m.consts.push(Const::String(s_init_render));
    let c_ir_r = m.consts.push(Const::method_ref(v_render));
    let c_rr_n = m.consts.push(Const::String(s_rerender));
    let c_rr_r = m.consts.push(Const::method_ref(v_rerender));
    let c_cnt2 = m.consts.push(Const::Int32(2));
    let v_members = m
        .consts
        .push_array(vec![c_ir_n, c_ir_r, c_rr_n, c_rr_r, c_cnt2]);
    let (_, v_page_cls) = push_op(
        &mut m,
        b_m,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: v_ctor,
            heritage: Some(v_vpu),
            members: v_members,
            member_attrs: Vec::new(),
            count: 2,
        })),
        true,
    );
    let (_, v_page_inst) = push_op(
        &mut m,
        b_m,
        Op::Call {
            callee: v_page_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let _ = call_method(&mut m, b_m, v_vpu, s_create, vec![v_page_inst], false);
    ret_none(&mut m, b_m);

    let cfg = TaintConfig {
        ohos_lifecycle: true,
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "TAINT_ONE_WAY".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_TWO_WAY".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_LS_INIT".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_VIEW_LS".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_prop_local_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_prop_global_bleed".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_link_global_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_ls_init_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_ls_other".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_view_ls_ok".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };

    let rep = crate::run_taint(&m, &cfg);
    for expected in [
        "sink_prop_local_ok",
        "sink_link_global_ok",
        "sink_ls_init_ok",
        "sink_view_ls_ok",
    ] {
        assert!(
            rep.hits
                .iter()
                .any(|h| h.sink == expected && !h.path.is_empty()),
            "expected hit with non-empty path on {expected}: {:?}",
            rep.hits
        );
    }
    assert!(
        !rep.hits
            .iter()
            .any(|h| h.sink == "sink_bad_prop_global_bleed")
    );
    assert!(!rep.hits.iter().any(|h| h.sink == "sink_bad_ls_other"));

    let (aug, harness_fid) = erek_analysis::ohos_lifecycle::synthesize_ohos_harness(&m, None)
        .expect("ViewPU harness must synthesize");
    let reg = SummaryRegistry::with_builtins();
    let (cg, links, prop_stores, oracle) = build_rung2_parts(&aug, Some(harness_fid));
    let prob = TaintProblem::new_with_indexed(
        &aug,
        std::borrow::Cow::Owned(links),
        prop_stores,
        &cg,
        oracle,
        &reg,
        &cfg,
        Some(harness_fid),
    );
    assert!(!prob.site_may_reach_unknown(s_init_obj));
}

#[test]
fn closed_caller_walk_cap_256_preserves_numeric_dyn_key_and_closed_param_sites() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lcaller_cap_256;");
    let cid = ClassId::new(0);
    m.classes.push(ClassData::new(d_rec, d_rec));

    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    let (f_helper, b_h) = add_fn_in(&mut m, cid, "helper", FunctionKind::Function, 5);
    let p_obj = m.functions[f_helper.index()].params[3];
    let p_idx = m.functions[f_helper.index()].params[4];
    let (_, v_elem) = push_op(
        &mut m,
        b_h,
        Op::LoadPropDyn {
            object: p_obj,
            key: p_idx,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_h,
        Op::Return {
            value: Some(v_elem),
        },
        false,
    );

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_hfn) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_helper,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    for i in 0..100u32 {
        let (_, v_o) = push_op(&mut m, b_main, Op::AllocObject { shape: empty_shape }, true);
        let ci = m.consts.push(Const::Int32(i));
        let v_i = load_const(&mut m, b_main, ci);
        let _ = push_op(
            &mut m,
            b_main,
            Op::Call {
                callee: v_hfn,
                this: None,
                args: vec![v_o, v_i],
                kind: CallKind::Direct,
            },
            true,
        );
    }
    ret_none(&mut m, b_main);

    let cfg = TaintConfig::default();
    let reg = SummaryRegistry::with_builtins();
    let (cg, links, prop_stores, oracle) = build_rung2_parts(&m, None);
    let prob = TaintProblem::new_with_indexed(
        &m,
        std::borrow::Cow::Owned(links),
        prop_stores,
        &cg,
        oracle,
        &reg,
        &cfg,
        None,
    );

    assert_eq!(
        prob.classify_dyn_prop_key_precise(p_idx),
        FieldKey::AnyIndex
    );
    let closed_sites = prob
        .closed_param_sites(p_obj)
        .expect("100 closed callers (<= 256 cap) must resolve closed_param_sites");
    assert_eq!(closed_sites.iter().count(), 100);
}

#[test]
fn constants_class_and_enum_object_carriers_isolate_app_storage_across_esm() {
    let mut m = Module::new();
    let d_const = m.sym.intern("LConstants;");
    let d_feat = m.sym.intern("LFeature;");
    let cid_const = ClassId::new(0);
    let cid_feat = ClassId::new(1);
    m.classes.push(ClassData::new(d_const, d_const));
    m.classes.push(ClassData::new(d_feat, d_feat));

    let s_constants = m.sym.intern("Constants");
    let s_enum_keys = m.sym.intern("EnumKeys");
    let s_obj_keys = m.sym.intern("ObjKeys");
    let s_taint_prop = m.sym.intern("TAINT_KEY");
    let s_clean_prop = m.sym.intern("CLEAN_KEY");
    let s_enum_taint_prop = m.sym.intern("ENUM_TAINT");
    let s_enum_clean_prop = m.sym.intern("ENUM_CLEAN");
    let s_obj_taint_prop = m.sym.intern("OBJ_TAINT");
    let s_obj_clean_prop = m.sym.intern("OBJ_CLEAN");
    let s_taint_val = m.sym.intern("selectParamsTaint");
    let s_clean_val = m.sym.intern("selectParamsClean");
    let s_enum_taint_val = m.sym.intern("enumKeyTaint");
    let s_enum_clean_val = m.sym.intern("enumKeyClean");
    let s_obj_taint_val = m.sym.intern("objKeyTaint");
    let s_obj_clean_val = m.sym.intern("objKeyClean");

    let s_const_req = m.sym.intern("./Constants");
    m.classes[cid_const.index()].role = erek_ir::ClassRole::ModuleRecord;
    m.classes[cid_feat.index()].role = erek_ir::ClassRole::ModuleRecord;
    m.add_module_record(erek_ir::ModuleRecord {
        name: d_const,
        owner_class: Some(cid_const),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            module_requests: Vec::new(),
            imports: Vec::new(),
            exports: vec![
                ExportDecl::Local {
                    export_name: s_constants,
                    local_name: s_constants,
                },
                ExportDecl::Local {
                    export_name: s_enum_keys,
                    local_name: s_enum_keys,
                },
                ExportDecl::Local {
                    export_name: s_obj_keys,
                    local_name: s_obj_keys,
                },
            ],
        }),
    });
    m.add_module_record(erek_ir::ModuleRecord {
        name: d_feat,
        owner_class: Some(cid_feat),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            module_requests: vec![ModuleRequest {
                specifier: s_const_req,
                lazy: false,
            }],
            imports: vec![
                ImportDecl::Regular {
                    local_name: s_constants,
                    import_name: s_constants,
                    module_request: s_const_req,
                },
                ImportDecl::Regular {
                    local_name: s_enum_keys,
                    import_name: s_enum_keys,
                    module_request: s_const_req,
                },
                ImportDecl::Regular {
                    local_name: s_obj_keys,
                    import_name: s_obj_keys,
                    module_request: s_const_req,
                },
            ],
            exports: Vec::new(),
        }),
    });

    let c_taint_val = m.consts.push(Const::String(s_taint_val));
    let c_clean_val = m.consts.push(Const::String(s_clean_val));
    let c_enum_taint_prop = m.consts.push(Const::String(s_enum_taint_prop));
    let c_enum_clean_prop = m.consts.push(Const::String(s_enum_clean_prop));
    let c_enum_taint_val = m.consts.push(Const::String(s_enum_taint_val));
    let c_enum_clean_val = m.consts.push(Const::String(s_enum_clean_val));
    let c_obj_tp = m.consts.push(Const::String(s_obj_taint_prop));
    let c_obj_cp = m.consts.push(Const::String(s_obj_clean_prop));
    let c_obj_tv = m.consts.push(Const::String(s_obj_taint_val));
    let c_obj_cv = m.consts.push(Const::String(s_obj_clean_val));
    let empty_members = m.consts.push(Const::ArrayLiteral(Vec::new()));
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let lit_obj_shape = m.consts.push(Const::ObjectLiteral {
        keys: vec![c_obj_tp, c_obj_cp],
        values: vec![c_obj_tv, c_obj_cv],
    });

    let (f_const_ctor, b_cctor) =
        add_fn_in(&mut m, cid_const, "Constants", FunctionKind::Constructor, 3);
    let p_cthis = m.functions[f_const_ctor.index()].params[2];
    let _ = push_op(
        &mut m,
        b_cctor,
        Op::Return {
            value: Some(p_cthis),
        },
        false,
    );

    // Record 0 (`LConstants;`): `func_main_0` defines `Constants` class, `EnumKeys` (`StorePropDyn`),
    // and `ObjKeys` (`Const::ObjectLiteral`).
    let (_, b_cmain) = add_fn_in(&mut m, cid_const, "func_main_0", FunctionKind::Function, 3);
    let (_, v_cls) = push_op(
        &mut m,
        b_cmain,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_const_ctor,
            heritage: None,
            members: empty_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );
    let v_tv = load_const(&mut m, b_cmain, c_taint_val);
    let v_cv = load_const(&mut m, b_cmain, c_clean_val);
    store_prop(&mut m, b_cmain, v_cls, s_taint_prop, v_tv);
    store_prop(&mut m, b_cmain, v_cls, s_clean_prop, v_cv);
    let _ = push_op(
        &mut m,
        b_cmain,
        Op::StoreModuleVar {
            index: 0,
            value: v_cls,
        },
        false,
    );

    let (_, v_enum) = push_op(
        &mut m,
        b_cmain,
        Op::AllocObject { shape: empty_shape },
        true,
    );
    let v_etp = load_const(&mut m, b_cmain, c_enum_taint_prop);
    let v_ecp = load_const(&mut m, b_cmain, c_enum_clean_prop);
    let v_etv = load_const(&mut m, b_cmain, c_enum_taint_val);
    let v_ecv = load_const(&mut m, b_cmain, c_enum_clean_val);
    let _ = push_op(
        &mut m,
        b_cmain,
        Op::StorePropDyn {
            object: v_enum,
            key: v_etp,
            value: v_etv,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_cmain,
        Op::StorePropDyn {
            object: v_enum,
            key: v_ecp,
            value: v_ecv,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_cmain,
        Op::StoreModuleVar {
            index: 1,
            value: v_enum,
        },
        false,
    );

    let (_, v_obj_lit) = push_op(
        &mut m,
        b_cmain,
        Op::AllocObject {
            shape: lit_obj_shape,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_cmain,
        Op::StoreModuleVar {
            index: 2,
            value: v_obj_lit,
        },
        false,
    );
    ret_none(&mut m, b_cmain);

    // Record 1 (`LFeature;`): imports `Constants`, `EnumKeys`, and `ObjKeys` across ESM.
    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_src_cls = m.sym.intern("TAINT_CLS");
    let s_src_enum = m.sym.intern("TAINT_ENUM");
    let s_src_obj = m.sym.intern("TAINT_OBJ");
    let s_sink_cls_ok = m.sym.intern("sink_const_cls_ok");
    let s_sink_bad_cls = m.sym.intern("sink_bad_const_cls_clean");
    let s_sink_enum_ok = m.sym.intern("sink_enum_ok");
    let s_sink_bad_enum = m.sym.intern("sink_bad_enum_clean");
    let s_sink_obj_ok = m.sym.intern("sink_obj_ok");
    let s_sink_bad_obj = m.sym.intern("sink_bad_obj_clean");

    let (f_writer, b_w) = add_fn_in(&mut m, cid_feat, "writer", FunctionKind::Function, 3);
    let v_as_w = get_global(&mut m, b_w, s_app_storage);
    let load_imported = |m: &mut Module, bid: BlockId, idx: u32, sym: Sym| -> ValueId {
        let (_, vm) = push_op(
            m,
            bid,
            Op::LoadModuleVar {
                index: idx,
                kind: ModuleVarKind::External,
            },
            true,
        );
        let _ = push_op(
            m,
            bid,
            Op::ThrowUndefinedIfHoleWithName {
                name: sym,
                value: vm,
            },
            false,
        );
        vm
    };
    let v_imp_cls_w = load_imported(&mut m, b_w, 0, s_constants);
    let v_imp_enum_w = load_imported(&mut m, b_w, 1, s_enum_keys);
    let v_imp_obj_w = load_imported(&mut m, b_w, 2, s_obj_keys);
    let v_k_cls_t = load_prop(&mut m, b_w, v_imp_cls_w, s_taint_prop);
    let v_k_enum_t = load_prop(&mut m, b_w, v_imp_enum_w, s_enum_taint_prop);
    let v_k_obj_t = load_prop(&mut m, b_w, v_imp_obj_w, s_obj_taint_prop);
    let v_t1 = get_global(&mut m, b_w, s_src_cls);
    let v_t2 = get_global(&mut m, b_w, s_src_enum);
    let v_t3 = get_global(&mut m, b_w, s_src_obj);
    let _ = call_method(
        &mut m,
        b_w,
        v_as_w,
        s_set_or_create,
        vec![v_k_cls_t, v_t1],
        false,
    );
    let _ = call_method(
        &mut m,
        b_w,
        v_as_w,
        s_set_or_create,
        vec![v_k_enum_t, v_t2],
        false,
    );
    let _ = call_method(
        &mut m,
        b_w,
        v_as_w,
        s_set_or_create,
        vec![v_k_obj_t, v_t3],
        false,
    );
    ret_none(&mut m, b_w);

    let (f_reader, b_r) = add_fn_in(&mut m, cid_feat, "reader", FunctionKind::Function, 3);
    let v_as_r = get_global(&mut m, b_r, s_app_storage);
    let v_imp_cls_r = load_imported(&mut m, b_r, 0, s_constants);
    let v_imp_enum_r = load_imported(&mut m, b_r, 1, s_enum_keys);
    let v_imp_obj_r = load_imported(&mut m, b_r, 2, s_obj_keys);
    for (carrier, prop, sink) in [
        (v_imp_cls_r, s_taint_prop, s_sink_cls_ok),
        (v_imp_cls_r, s_clean_prop, s_sink_bad_cls),
        (v_imp_enum_r, s_enum_taint_prop, s_sink_enum_ok),
        (v_imp_enum_r, s_enum_clean_prop, s_sink_bad_enum),
        (v_imp_obj_r, s_obj_taint_prop, s_sink_obj_ok),
        (v_imp_obj_r, s_obj_clean_prop, s_sink_bad_obj),
    ] {
        let vk = load_prop(&mut m, b_r, carrier, prop);
        let vr = call_method(&mut m, b_r, v_as_r, s_get, vec![vk], true);
        call_sink(&mut m, b_r, sink, vr);
    }
    ret_none(&mut m, b_r);

    let (_, b_fmain) = add_fn_in(&mut m, cid_feat, "func_main_0", FunctionKind::Function, 3);
    for f in [f_writer, f_reader] {
        let (_, vf) = push_op(
            &mut m,
            b_fmain,
            Op::DefineFunc {
                body: f,
                env: erek_ir::EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
            true,
        );
        let _ = push_op(
            &mut m,
            b_fmain,
            Op::Call {
                callee: vf,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
            false,
        );
    }
    ret_none(&mut m, b_fmain);

    let cfg = TaintConfig {
        ohos_lifecycle: true,
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "TAINT_CLS".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_ENUM".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_OBJ".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_const_cls_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_const_cls_clean".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_enum_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_enum_clean".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_obj_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_obj_clean".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };

    let rep = crate::run_taint(&m, &cfg);
    for ok_sink in ["sink_const_cls_ok", "sink_enum_ok", "sink_obj_ok"] {
        assert!(
            rep.hits
                .iter()
                .any(|h| h.sink == ok_sink && !h.path.is_empty()),
            "expected hit on {ok_sink}, got {:?}",
            rep.hits
        );
    }
    for bad_sink in [
        "sink_bad_const_cls_clean",
        "sink_bad_enum_clean",
        "sink_bad_obj_clean",
    ] {
        assert!(
            !rep.hits.iter().any(|h| h.sink == bad_sink),
            "unexpected cross-key bleed into {bad_sink}: {:?}",
            rep.hits
        );
    }
}

#[test]
fn lex_var_closure_keys_phi_undefined_guard_and_mutated_constants_fallback() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("LLexAndSoundness;");
    let cid = ClassId::new(0);
    m.classes.push(ClassData::new(d_rec, d_rec));

    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_lex_key = m.sym.intern("ScreenManagerKey");
    let s_other_key = m.sym.intern("UnrelatedScreenKey");
    let s_mut_prop = m.sym.intern("MUT_KEY");
    let s_init_key = m.sym.intern("initialKey");
    let s_reassigned_key = m.sym.intern("reassignedKey");
    let s_phi_key = m.sym.intern("phiKey");
    let s_phi_probe = m.sym.intern("phiFallbackProbe");

    let c_lex_key = m.consts.push(Const::String(s_lex_key));
    let c_other_key = m.consts.push(Const::String(s_other_key));
    let c_init_key = m.consts.push(Const::String(s_init_key));
    let c_reassigned_key = m.consts.push(Const::String(s_reassigned_key));
    let c_phi_key = m.consts.push(Const::String(s_phi_key));
    let c_phi_probe = m.consts.push(Const::String(s_phi_probe));
    let c_undef = m.consts.push(Const::Undefined);
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    // Part A: `GetLexVar(slot 0)` isolates `ScreenManagerKey` from `UnrelatedScreenKey`.
    let (f_lex_rw, b_lrw) = add_fn_in(&mut m, cid, "lex_rw", FunctionKind::Function, 3);
    let v_as_l = get_global(&mut m, b_lrw, s_app_storage);
    let (_, v_k_lex_w) = push_op(
        &mut m,
        b_lrw,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: erek_ir::LexEnvKind::Plain,
        },
        true,
    );
    let s_taint_lex = m.sym.intern("TAINT_LEX");
    let v_t_lex = get_global(&mut m, b_lrw, s_taint_lex);
    let _ = call_method(
        &mut m,
        b_lrw,
        v_as_l,
        s_set_or_create,
        vec![v_k_lex_w, v_t_lex],
        false,
    );
    let (_, v_k_lex_r) = push_op(
        &mut m,
        b_lrw,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: erek_ir::LexEnvKind::Plain,
        },
        true,
    );
    let v_got_lex = call_method(&mut m, b_lrw, v_as_l, s_get, vec![v_k_lex_r], true);
    let s_sink_lex_ok = m.sym.intern("sink_lex_ok");
    call_sink(&mut m, b_lrw, s_sink_lex_ok, v_got_lex);
    let v_k_other = load_const(&mut m, b_lrw, c_other_key);
    let v_got_other = call_method(&mut m, b_lrw, v_as_l, s_get, vec![v_k_other], true);
    let s_sink_bad_lex = m.sym.intern("sink_bad_lex_other");
    call_sink(&mut m, b_lrw, s_sink_bad_lex, v_got_other);
    ret_none(&mut m, b_lrw);

    // Part B: Mutated `MutConstants.MUT_KEY` (`slot 1`) must NOT resolve to `initialKey` —
    // must degrade to `STORAGE_ANY_SYM` so reading `reassignedKey` observes taint!
    let (f_mut_rw, b_mrw) = add_fn_in(&mut m, cid, "mut_rw", FunctionKind::Function, 3);
    let v_as_m = get_global(&mut m, b_mrw, s_app_storage);
    let (_, v_mut_obj) = push_op(
        &mut m,
        b_mrw,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 1,
            kind: erek_ir::LexEnvKind::Plain,
        },
        true,
    );
    let v_reassigned = load_const(&mut m, b_mrw, c_reassigned_key);
    store_prop(&mut m, b_mrw, v_mut_obj, s_mut_prop, v_reassigned);
    let v_mut_k = load_prop(&mut m, b_mrw, v_mut_obj, s_mut_prop);
    let s_taint_mut = m.sym.intern("TAINT_MUT");
    let v_t_mut = get_global(&mut m, b_mrw, s_taint_mut);
    let _ = call_method(
        &mut m,
        b_mrw,
        v_as_m,
        s_set_or_create,
        vec![v_mut_k, v_t_mut],
        false,
    );
    let v_rk = load_const(&mut m, b_mrw, c_reassigned_key);
    let v_got_mut = call_method(&mut m, b_mrw, v_as_m, s_get, vec![v_rk], true);
    let s_sink_mut_ok = m.sym.intern("sink_mut_fallback_ok");
    call_sink(&mut m, b_mrw, s_sink_mut_ok, v_got_mut);
    ret_none(&mut m, b_mrw);

    // Part C: `Phi("phiKey", undefined)` must NOT ignore `undefined` arm — must degrade to
    // `STORAGE_ANY_SYM`!
    let (f_phi, b_p_entry) = add_fn_in(&mut m, cid, "phi_undef_check", FunctionKind::Function, 4);
    let p_cond = m.functions[f_phi.index()].params[3];
    let b_then = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let b_else = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let b_join = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.functions[f_phi.index()]
        .blocks
        .extend([b_then, b_else, b_join]);
    let _ = push_op(
        &mut m,
        b_p_entry,
        Op::CondBranch {
            cond: p_cond,
            true_dest: b_then,
            false_dest: b_else,
        },
        false,
    );
    m.blocks[b_then.index()].preds = vec![erek_ir::Edge {
        from: b_p_entry,
        kind: erek_ir::EdgeKind::Normal,
    }];
    m.blocks[b_else.index()].preds = vec![erek_ir::Edge {
        from: b_p_entry,
        kind: erek_ir::EdgeKind::Normal,
    }];
    m.blocks[b_join.index()].preds = vec![
        erek_ir::Edge {
            from: b_then,
            kind: erek_ir::EdgeKind::Normal,
        },
        erek_ir::Edge {
            from: b_else,
            kind: erek_ir::EdgeKind::Normal,
        },
    ];

    let v_pk = load_const(&mut m, b_then, c_phi_key);
    let _ = push_op(&mut m, b_then, Op::Branch { dest: b_join }, false);
    let v_pu = load_const(&mut m, b_else, c_undef);
    let _ = push_op(&mut m, b_else, Op::Branch { dest: b_join }, false);

    let (_, v_phi_k) = push_op(
        &mut m,
        b_join,
        Op::Phi {
            entries: vec![
                (
                    erek_ir::Edge {
                        from: b_then,
                        kind: erek_ir::EdgeKind::Normal,
                    },
                    v_pk,
                ),
                (
                    erek_ir::Edge {
                        from: b_else,
                        kind: erek_ir::EdgeKind::Normal,
                    },
                    v_pu,
                ),
            ],
        },
        true,
    );
    let v_as_p = get_global(&mut m, b_join, s_app_storage);
    let s_taint_phi = m.sym.intern("TAINT_PHI");
    let v_t_phi = get_global(&mut m, b_join, s_taint_phi);
    let _ = call_method(
        &mut m,
        b_join,
        v_as_p,
        s_set_or_create,
        vec![v_phi_k, v_t_phi],
        false,
    );
    let v_probe = load_const(&mut m, b_join, c_phi_probe);
    let v_got_phi = call_method(&mut m, b_join, v_as_p, s_get, vec![v_probe], true);
    let s_sink_phi_ok = m.sym.intern("sink_phi_fallback_ok");
    call_sink(&mut m, b_join, s_sink_phi_ok, v_got_phi);
    ret_none(&mut m, b_join);

    // `func_main_0`: sets up `NewLexEnv(2)`, runs Part A strictly first in an isolated module,
    // and we run two sub-runs (Part A clean vs Part B/C dynamic fallback) so `STORAGE_ANY_SYM`
    // from Part B/C doesn't mask Part A's channel isolation!
    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let _ = push_op(
        &mut m,
        b_main,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 2,
            kind: erek_ir::LexEnvKind::Plain,
        },
        true,
    );
    let v_lk = load_const(&mut m, b_main, c_lex_key);
    let _ = push_op(
        &mut m,
        b_main,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: v_lk,
            kind: erek_ir::LexEnvKind::Plain,
        },
        false,
    );
    let (_, v_mc) = push_op(&mut m, b_main, Op::AllocObject { shape: empty_shape }, true);
    let v_ik = load_const(&mut m, b_main, c_init_key);
    store_prop(&mut m, b_main, v_mc, s_mut_prop, v_ik);
    let _ = push_op(
        &mut m,
        b_main,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 1,
            value: v_mc,
            kind: erek_ir::LexEnvKind::Plain,
        },
        false,
    );
    let s_flag = m.sym.intern("COND_FLAG");
    let v_flag = get_global(&mut m, b_main, s_flag);
    for (f, args) in [
        (f_lex_rw, vec![]),
        (f_mut_rw, vec![]),
        (f_phi, vec![v_flag]),
    ] {
        let (_, vf) = push_op(
            &mut m,
            b_main,
            Op::DefineFunc {
                body: f,
                env: erek_ir::EnvBase::Current,
                captures: Vec::new(),
                length: args.len() as u16,
            },
            true,
        );
        let _ = push_op(
            &mut m,
            b_main,
            Op::Call {
                callee: vf,
                this: None,
                args,
                kind: CallKind::Direct,
            },
            false,
        );
    }
    ret_none(&mut m, b_main);

    // Sub-run 1: Only `TAINT_LEX` active -> `sink_lex_ok` MUST hit, `sink_bad_lex_other` MUST NOT hit!
    let cfg_lex = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_LEX".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_lex_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_lex_other".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };
    let rep_lex = crate::run_taint(&m, &cfg_lex);
    assert!(
        rep_lex
            .hits
            .iter()
            .any(|h| h.sink == "sink_lex_ok" && !h.path.is_empty()),
        "expected hit on sink_lex_ok: {:?}",
        rep_lex.hits
    );
    assert!(
        !rep_lex.hits.iter().any(|h| h.sink == "sink_bad_lex_other"),
        "GetLexVar key must isolate ScreenManagerKey from UnrelatedScreenKey: {:?}",
        rep_lex.hits
    );

    // Sub-run 2: `TAINT_MUT` and `TAINT_PHI` active -> both must degrade to `STORAGE_ANY_SYM`!
    let cfg_sound = TaintConfig {
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "TAINT_MUT".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_PHI".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_mut_fallback_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_phi_fallback_ok".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };
    let rep_sound = crate::run_taint(&m, &cfg_sound);
    assert!(
        rep_sound
            .hits
            .iter()
            .any(|h| h.sink == "sink_mut_fallback_ok" && !h.path.is_empty()),
        "mutated Constants.MUT_KEY must fall back to STORAGE_ANY_SYM: {:?}",
        rep_sound.hits
    );
    assert!(
        rep_sound
            .hits
            .iter()
            .any(|h| h.sink == "sink_phi_fallback_ok" && !h.path.is_empty()),
        "Phi(str, undefined) must fall back to STORAGE_ANY_SYM: {:?}",
        rep_sound.hits
    );
}
