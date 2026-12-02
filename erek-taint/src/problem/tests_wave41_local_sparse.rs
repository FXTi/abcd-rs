//! Wave 41 L1 regression tests:
//! 1. Dense-vs-sparse exactness (`disable_sparse_for_test = true` vs `false`) and
//!    non-operand `Local(v)` sparse irrelevance across reactive component methods
//!    (`BaseView.create`, `observeComponentCreation2`, `addProvidedVar`,
//!    `new ScopedStore({ k: src })`, and `wrapper.get()`).
//! 2. Dead `Local(v)` pruning across subsequent non-aliasing `Op::Call` instructions
//!    even when `v` shares a Rung-2 PTA site with `this`, while preserving true
//!    `local_alias_evidence` through `LoadProp`, `forEachUpdateFunction`, and
//!    `declareWatch` (including multi-word `ValueAliasLoads` bitmasks).

use std::borrow::Cow;

use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::Rung2AliasOracle;
use erek_analysis::dataflow::heap::FieldKey;
use erek_analysis::dataflow::ifds::{FactId, IfdsProblem};
use erek_analysis::dataflow::pta::{PtaConfig, analyze_with_links_and_roots};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::module::{ClassData, ClassRole, EsModule, FuncRole, ModuleRecord, ModuleRecordKind};
use erek_ir::op::{DefineClassData, EnvBase};
use erek_ir::ty::Ty;
use erek_ir::{
    BinOp, Block, BlockId, CallKind, ClassId, Const, ConstId, Edge, EdgeKind, FuncId, FunctionData,
    FunctionKind, Inst, InstId, Modifiers, Module, Op, Sym, Value, ValueDef, ValueId,
};

use crate::driver::{SinkSpec, SourceSpec, TaintConfig, run_taint_with_sparse_for_test};
use crate::fact::{Fact, TaintFact};
use crate::names::ClassPropStores;
use crate::oracle::Oracle;
use crate::summary::SummaryRegistry;

use super::TaintProblem;

fn mk_esm_module(record_desc: &str) -> (Module, ClassId) {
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
    } else if name == "__erek_lifecycle_harness__" {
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

fn link_edge(m: &mut Module, from: BlockId, to: BlockId, kind: EdgeKind) {
    m.blocks[to.index()].preds.push(Edge { from, kind });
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

fn call_method(
    m: &mut Module,
    bid: BlockId,
    recv: ValueId,
    method: Sym,
    args: Vec<ValueId>,
    with_res: bool,
) -> (InstId, ValueId) {
    let (_, callee) = push_op(
        m,
        bid,
        Op::LoadProp {
            object: recv,
            name: method,
        },
        true,
    );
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
}

fn call_sink(m: &mut Module, bid: BlockId, sink_sym: Sym, arg: ValueId) -> InstId {
    let callee = get_global(m, bid, sink_sym);
    push_op(
        m,
        bid,
        Op::Call {
            callee,
            this: None,
            args: vec![arg],
            kind: CallKind::Direct,
        },
        false,
    )
    .0
}

fn build_rung2_parts<'m>(
    m: &'m Module,
    cfg: &TaintConfig,
) -> (
    CallGraph,
    ModuleLinkTable,
    ClassPropStores,
    Oracle<'m>,
    Option<std::sync::Arc<erek_analysis::callgraph::ReactiveModelIndex>>,
) {
    let links = ModuleLinkTable::build(m);
    let prop_stores = ClassPropStores::build(m);
    let rm = cfg
        .platform_model
        .as_ref()
        .map(|pm| std::sync::Arc::new(pm.build_reactive_model(m, &links)));
    let base_cg = match &rm {
        Some(r) => CallGraph::build_with_reactive(m, &links, r),
        None => CallGraph::build_with_links(m, &links),
    };
    let pta_cfg = PtaConfig {
        reactive_model: rm.clone(),
        ..PtaConfig::default()
    };
    let (cg, tables, stats) =
        analyze_with_links_and_roots(m, &links, &base_cg, &pta_cfg, None).into_parts();
    let oracle = Oracle::rung2(Rung2AliasOracle::new(m, tables, stats));
    (cg, links, prop_stores, oracle, rm)
}

#[test]
fn reactive_dense_vs_sparse_exact_and_non_operand_local_skips_view_calls() {
    let (mut m, cid) = mk_esm_module("Lwave41/ReactiveRenderSparse;");
    let s_vpu = m.sym.intern("BaseView");
    let s_obs_prop = m.sym.intern("StateCell");
    let s_ls = m.sym.intern("ScopedStore");
    let s_create = m.sym.intern("create");
    let s_obs2 = m.sym.intern("observeComponentCreation2");
    let s_add_prov = m.sym.intern("addProvidedVar");
    let s_init_cons = m.sym.intern("initializeConsume");
    let s_get = m.sym.intern("get");
    let s_init_render = m.sym.intern("initialRender");
    let s_dunder_tok = m.sym.intern("__tok");
    let s_tok = m.sym.intern("tok");
    let s_ls_key = m.sym.intern("lsKey");
    let s_noop = m.sym.intern("extNoop");

    let s_src_prov = m.sym.intern("SRC_PROV");
    let s_src_ls = m.sym.intern("SRC_LS");
    let s_src_live = m.sym.intern("SRC_LIVE");
    let s_src_dead = m.sym.intern("SRC_DEAD");

    let s_sink_cons = m.sym.intern("sink_consume");
    let s_sink_ls = m.sym.intern("sink_local_storage");
    let s_sink_live = m.sym.intern("sink_live_local");
    let s_sink_dead_chk = m.sym.intern("sink_dead_unused");

    let c_tok = m.consts.push(Const::String(s_tok));
    let c_ls_key = m.consts.push(Const::String(s_ls_key));
    let c_one = m.consts.push(Const::Int32(1));
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    // Child component consuming `@Consume("tok")` -> `sink_consume`.
    let (child_ctor, b_cc) = add_fn_in(&mut m, cid, "ChildComp", FunctionKind::Constructor, 3);
    let p_cc_this = m.functions[child_ctor.index()].params[2];
    let v_ctok_c = load_const(&mut m, b_cc, c_tok);
    let (init_cons_iid, v_cons_w) = call_method(
        &mut m,
        b_cc,
        p_cc_this,
        s_init_cons,
        vec![v_ctok_c, v_ctok_c],
        true,
    );
    let _ = push_op(
        &mut m,
        b_cc,
        Op::StoreProp {
            object: p_cc_this,
            name: s_dunder_tok,
            value: v_cons_w,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_cc,
        Op::Return {
            value: Some(p_cc_this),
        },
        false,
    );

    let (child_render, b_cr) = add_fn_in(&mut m, cid, "initialRender", FunctionKind::Function, 3);
    let p_cr_this = m.functions[child_render.index()].params[2];
    let (_, v_cw) = push_op(
        &mut m,
        b_cr,
        Op::LoadProp {
            object: p_cr_this,
            name: s_dunder_tok,
        },
        true,
    );
    let (c_wget_iid, v_cval) = call_method(&mut m, b_cr, v_cw, s_get, Vec::new(), true);
    let _ = call_sink(&mut m, b_cr, s_sink_cons, v_cval);
    let _ = push_op(&mut m, b_cr, Op::Return { value: None }, false);

    // Render closure passed to `this.observeComponentCreation2(cb, BaseView)`.
    let (obs_cb, b_ocb) = add_fn_in(&mut m, cid, "obsCb", FunctionKind::Arrow, 5);
    let v_noop_cb = get_global(&mut m, b_ocb, s_noop);
    let v_one_cb = load_const(&mut m, b_ocb, c_one);
    let _ = push_op(
        &mut m,
        b_ocb,
        Op::Call {
            callee: v_noop_cb,
            this: None,
            args: vec![v_one_cb],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(&mut m, b_ocb, Op::Return { value: None }, false);

    // Parent component constructor: off-operand `v_prov_init` wrapped in `StateCell`,
    // followed by non-aliasing calls before `this.addProvidedVar("tok", w)`.
    let (parent_ctor, b_pc) = add_fn_in(&mut m, cid, "ParentComp", FunctionKind::Constructor, 3);
    let p_pc_this = m.functions[parent_ctor.index()].params[2];
    let v_prov_init = get_global(&mut m, b_pc, s_src_prov);
    let v_obs_cls = get_global(&mut m, b_pc, s_obs_prop);
    let v_ptok = load_const(&mut m, b_pc, c_tok);
    let (pw_iid, v_pw) = push_op(
        &mut m,
        b_pc,
        Op::Call {
            callee: v_obs_cls,
            this: None,
            args: vec![v_prov_init, p_pc_this, v_ptok],
            kind: CallKind::New,
        },
        true,
    );
    let (p_store_iid, _) = push_op(
        &mut m,
        b_pc,
        Op::StoreProp {
            object: p_pc_this,
            name: s_dunder_tok,
            value: v_pw,
        },
        false,
    );
    let v_noop_pc = get_global(&mut m, b_pc, s_noop);
    let _ = push_op(
        &mut m,
        b_pc,
        Op::Call {
            callee: v_noop_pc,
            this: None,
            args: vec![v_ptok],
            kind: CallKind::Direct,
        },
        false,
    );
    let (add_prov_iid, _) = call_method(
        &mut m,
        b_pc,
        p_pc_this,
        s_add_prov,
        vec![v_ptok, v_pw],
        false,
    );
    let (after_prov_iid, _) = push_op(
        &mut m,
        b_pc,
        Op::Call {
            callee: v_noop_pc,
            this: None,
            args: vec![v_ptok],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_pc,
        Op::Return {
            value: Some(p_pc_this),
        },
        false,
    );

    // Parent `initialRender`: holds `v_live` and `v_dead` across `observeComponentCreation2`,
    // `BaseView.create`, `wrapper.get()`, and `new ScopedStore({ lsKey: SRC_LS })`.
    let (parent_render, b_pr) = add_fn_in(&mut m, cid, "initialRender", FunctionKind::Function, 3);
    let p_pr_this = m.functions[parent_render.index()].params[2];
    let v_live = get_global(&mut m, b_pr, s_src_live);
    let v_dead = get_global(&mut m, b_pr, s_src_dead);
    let v_one_pr = load_const(&mut m, b_pr, c_one);
    // Single early dead use of `v_dead` whose result is unused.
    let _ = push_op(
        &mut m,
        b_pr,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: v_dead,
            rhs: v_one_pr,
        },
        true,
    );

    let (_, v_ocb_fn) = push_op(
        &mut m,
        b_pr,
        Op::DefineFunc {
            body: obs_cb,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let v_vpu_pr = get_global(&mut m, b_pr, s_vpu);
    let (obs2_iid, _) = call_method(
        &mut m,
        b_pr,
        p_pr_this,
        s_obs2,
        vec![v_ocb_fn, v_vpu_pr],
        false,
    );

    let (_, v_pr_w) = push_op(
        &mut m,
        b_pr,
        Op::LoadProp {
            object: p_pr_this,
            name: s_dunder_tok,
        },
        true,
    );
    let (wget_iid, _) = call_method(&mut m, b_pr, v_pr_w, s_get, Vec::new(), true);

    let c_cr_n = m.consts.push(Const::String(s_init_render));
    let c_cr_m = m.consts.push(Const::method_ref(child_render));
    let c_cnt1 = m.consts.push(Const::Int32(1));
    let child_members = m.consts.push_array(vec![c_cr_n, c_cr_m, c_cnt1]);
    let (child_cls_iid, v_child_cls) = push_op(
        &mut m,
        b_pr,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: child_ctor,
            heritage: Some(v_vpu_pr),
            members: child_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (_, v_child_inst) = push_op(
        &mut m,
        b_pr,
        Op::Call {
            callee: v_child_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let (view_create_iid, _) =
        call_method(&mut m, b_pr, v_vpu_pr, s_create, vec![v_child_inst], false);

    let (_, v_ls_obj) = push_op(&mut m, b_pr, Op::AllocObject { shape: empty_shape }, true);
    let v_ls_taint = get_global(&mut m, b_pr, s_src_ls);
    let _ = push_op(
        &mut m,
        b_pr,
        Op::StoreProp {
            object: v_ls_obj,
            name: s_ls_key,
            value: v_ls_taint,
        },
        false,
    );
    let v_ls_cls = get_global(&mut m, b_pr, s_ls);
    let (ls_new_iid, v_ls_inst) = push_op(
        &mut m,
        b_pr,
        Op::Call {
            callee: v_ls_cls,
            this: None,
            args: vec![v_ls_obj],
            kind: CallKind::New,
        },
        true,
    );
    let v_k_ls = load_const(&mut m, b_pr, c_ls_key);
    let (ls_get_iid, v_ls_got) = call_method(&mut m, b_pr, v_ls_inst, s_get, vec![v_k_ls], true);
    let _ = call_sink(&mut m, b_pr, s_sink_ls, v_ls_got);
    let _ = call_sink(&mut m, b_pr, s_sink_live, v_live);
    let _ = call_sink(&mut m, b_pr, s_sink_dead_chk, v_one_pr);
    let _ = push_op(&mut m, b_pr, Op::Return { value: None }, false);

    // Module `func_main_0` instantiates `ParentComp` and calls `BaseView.create`.
    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let v_vpu_m = get_global(&mut m, b_main, s_vpu);
    let c_pr_n = m.consts.push(Const::String(s_init_render));
    let c_pr_m = m.consts.push(Const::method_ref(parent_render));
    let parent_members = m.consts.push_array(vec![c_pr_n, c_pr_m, c_cnt1]);
    let (parent_cls_iid, v_parent_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: parent_ctor,
            heritage: Some(v_vpu_m),
            members: parent_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (_, v_parent_inst) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_parent_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let _ = call_method(
        &mut m,
        b_main,
        v_vpu_m,
        s_create,
        vec![v_parent_inst],
        false,
    );
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let ctx_tok = crate::reactive::context_sym(s_tok);
    let ls_chan = crate::reactive::channel_sym(crate::reactive::ChannelDomain::DOMAIN_1, s_ls_key);
    let model1 = crate::platform::test_support::TestHostModel::new()
        .with_reactive_model(move |_m, _links, rm| {
            use crate::platform::test_support::{consume_wrapper_site, observed_wrapper_site};
            use erek_analysis::callgraph::reactive::{
                ChannelApiCall, ContextProvideSite, ViewRenderCall,
            };
            rm.wrapper_calls.insert(
                pw_iid,
                observed_wrapper_site(parent_ctor, Some(v_prov_init)),
            );
            rm.wrapper_calls
                .insert(init_cons_iid, consume_wrapper_site(child_ctor, s_tok));
            let prov_site = ContextProvideSite {
                func: parent_ctor,
                call_inst: add_prov_iid,
                alias: s_tok,
                value: v_pw,
            };
            rm.provide_calls_by_inst.insert(add_prov_iid, prov_site);
            rm.providers_by_alias
                .entry(s_tok)
                .or_default()
                .push(prov_site);
            rm.view_render_calls.insert(
                obs2_iid,
                ViewRenderCall::ObserveComponent {
                    cb: v_ocb_fn,
                    view_class: Some(v_vpu_pr),
                },
            );
            rm.channel_api_calls.insert(
                ls_new_iid,
                ChannelApiCall::NewHandle {
                    domain: crate::reactive::ChannelDomain::DOMAIN_1,
                    init_obj: Some(v_ls_obj),
                },
            );
            rm.channel_api_calls.insert(
                ls_get_iid,
                ChannelApiCall::Read {
                    domain: crate::reactive::ChannelDomain::DOMAIN_1,
                    key: Some(s_ls_key),
                },
            );
            rm.all_channel_writer_funcs[1] = Box::new([parent_render]);
            rm.dyn_channel_writer_funcs[1] = Box::new([parent_render]);
            rm.channel_write_site_count[1] = 1;
            rm.dyn_channel_write_site_count[1] = 1;
        })
        .with_taint(move |_ctx, idx| {
            idx.wrapper_sites.extend([pw_iid, init_cons_iid]);
            idx.wrapper_val_sites.extend([v_pw, v_cons_w, v_cw, v_pr_w]);
            idx.wrapper_init_args.insert(pw_iid, v_prov_init);
            idx.wrapper_owner_props
                .insert(pw_iid, vec![(p_store_iid, p_pc_this, s_dunder_tok)]);
            idx.wrapper_get_calls.insert(c_wget_iid, v_cw);
            idx.wrapper_get_calls.insert(wget_iid, v_pr_w);
            idx.bookkeeping_noop_calls.insert(add_prov_iid);
            idx.writable_channel_props
                .insert((cid, Some(parent_cls_iid), s_dunder_tok), vec![ctx_tok]);
            idx.readable_channel_props
                .insert((cid, Some(child_cls_iid), s_dunder_tok), vec![ctx_tok]);
            idx.readable_wrapper_vals.insert(v_cw, vec![ctx_tok]);
            idx.channel_write_calls
                .insert(add_prov_iid, vec![(ctx_tok, v_prov_init)]);
            idx.channel_value_operands
                .push((ctx_tok, add_prov_iid, v_prov_init));
            idx.channel_global_readers.push((ctx_tok, child_render));
            idx.domain_1_handle_new_calls.insert(ls_new_iid);
            idx.handle_new_inits.insert(
                ls_new_iid,
                (crate::reactive::ChannelDomain::DOMAIN_1, v_ls_obj),
            );
            idx.channel_read_calls.insert(ls_get_iid, ls_chan);
            idx.channel_global_readers.push((ls_chan, parent_render));
        })
        .with_view_edges(move |_ctx, idx, gap_edges| {
            idx.render_closure_calls.insert(
                obs2_iid,
                crate::reactive::RenderClosureInfo {
                    kind: crate::reactive::RenderClosureKind::ObserveComponent,
                    cb_funcs: vec![obs_cb],
                },
            );
            gap_edges.entry(obs2_iid).or_default().push(obs_cb);
        })
        .into_arc();

    let cfg = TaintConfig {
        lifecycle_harness: true,
        platform_model: Some(model1),
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "SRC_PROV".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "SRC_LS".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "SRC_LIVE".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "SRC_DEAD".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_consume".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_local_storage".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_live_local".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_dead_unused".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };

    let (dense, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
    let (sparse, _) = run_taint_with_sparse_for_test(&m, &cfg, true);
    assert_eq!(sparse.hits.len(), 3);
    assert_eq!(sparse.hits.len(), dense.hits.len());
    for (sh, dh) in sparse.hits.iter().zip(dense.hits.iter()) {
        assert_eq!(sh.sink, dh.sink);
        assert_eq!(sh.call, dh.call);
        assert_eq!(sh.position, dh.position);
        assert_eq!(sh.fact, dh.fact);
        assert!(!sh.path.is_empty());
    }
    assert_eq!(sparse.summaries_applied, dense.summaries_applied);
    assert_eq!(sparse.summary_hits, dense.summary_hits);
    for (k, &sv) in &sparse.summary_misses {
        let dv = dense.summary_misses.get(k).copied().unwrap_or(0);
        assert!(sv <= dv, "summary_misses[{k}]: sparse {sv} > dense {dv}");
    }
    assert!(sparse.stats.sites_body_step <= dense.stats.sites_body_step);
    assert!(sparse.stats.sites_native_keep <= dense.stats.sites_native_keep);

    // Without synthetic `__erek_lifecycle_harness__`, user-function reconciliation makes
    // `summary_misses` and fallback `stats` 100% identical between sparse and dense.
    let mut no_harness_cfg = cfg.clone();
    no_harness_cfg.lifecycle_harness = false;
    let (dense_nh, _) = run_taint_with_sparse_for_test(&m, &no_harness_cfg, false);
    let (sparse_nh, _) = run_taint_with_sparse_for_test(&m, &no_harness_cfg, true);
    assert_eq!(sparse_nh.hits.len(), dense_nh.hits.len());
    assert_eq!(sparse_nh.summaries_applied, dense_nh.summaries_applied);
    assert_eq!(sparse_nh.summary_hits, dense_nh.summary_hits);
    assert_eq!(sparse_nh.summary_misses, dense_nh.summary_misses);
    assert_eq!(
        format!("{:?}", sparse_nh.stats),
        format!("{:?}", dense_nh.stats)
    );

    // Direct white-box verification of `modeled_call_bits`, `lazy_pop_uses`, and
    // non-operand `Local(v)` sparse irrelevance.
    let reg = SummaryRegistry::with_builtins();
    let (cg, links, prop_stores, oracle, rm) = build_rung2_parts(&m, &cfg);
    let prob = TaintProblem::new_with_indexed_and_reactive(
        &m,
        Cow::Owned(links),
        prop_stores,
        &cg,
        oracle,
        &reg,
        &cfg,
        None,
        rm,
    );

    for modeled in [
        add_prov_iid,
        obs2_iid,
        wget_iid,
        view_create_iid,
        ls_new_iid,
    ] {
        assert!(prob.reactive.is_modeled_reactive_call(modeled));
    }
    assert!(!prob.reactive.is_modeled_reactive_call(after_prov_iid));

    // Off-operand `v_prov_init` stays live at `addProvidedVar` via `finalize_tables`
    // and is pruned immediately after `addProvidedVar`.
    assert!(prob.should_retain_local_at(v_prov_init, add_prov_iid));
    assert!(!prob.should_retain_local_at(v_prov_init, after_prov_iid));
    let prov_fact = Fact::of(TaintFact::local(v_prov_init));
    let _ = prob.sparse_fact_class(&m, parent_ctor, FactId(1), &prov_fact);
    assert!(prob.is_sparse_relevant(&m, parent_ctor, add_prov_iid, FactId(1), &prov_fact));

    // Non-operand `Local(v_live)` is NOT sparse-relevant at `observeComponentCreation2`,
    // `wrapper.get()`, `BaseView.create`, or `new ScopedStore(...)`!
    let live_fact = Fact::of(TaintFact::local(v_live));
    let _ = prob.sparse_fact_class(&m, parent_render, FactId(2), &live_fact);
    for irrel_reactive_call in [obs2_iid, wget_iid, view_create_iid, ls_new_iid] {
        assert!(
            !prob.is_sparse_relevant(
                &m,
                parent_render,
                irrel_reactive_call,
                FactId(2),
                &live_fact
            ),
            "non-operand Local(v_live) must skip modeled reactive call {irrel_reactive_call:?}"
        );
    }
    // Dead `Local(v_dead)` is pruned before reaching `observeComponentCreation2`.
    assert!(!prob.should_retain_local_at(v_dead, obs2_iid));
}

#[test]
fn dead_local_pruned_across_pta_shared_calls_while_preserving_load_foreach_and_watch_aliases() {
    let (mut m, cid) = mk_esm_module("Lwave41/DeadLocalAliasPruning;");
    let s_vpu = m.sym.intern("BaseView");
    let s_create = m.sym.intern("create");
    let s_decl_watch = m.sym.intern("declareWatch");
    let s_foreach = m.sym.intern("forEachUpdateFunction");
    let s_init_render = m.sym.intern("initialRender");
    let s_secret_f = m.sym.intern("secret");
    let s_prop_f = m.sym.intern("prop");
    let s_noop = m.sym.intern("extNoop");

    let s_src_alias = m.sym.intern("SRC_LOAD_ALIAS");
    let s_src_watch = m.sym.intern("SRC_WATCH_ALIAS");
    let s_src_fe = m.sym.intern("SRC_FOREACH_ALIAS");

    let s_sink_load = m.sym.intern("sink_load_alias");
    let s_sink_watch = m.sym.intern("sink_watch_alias");
    let s_sink_fe = m.sym.intern("sink_foreach_alias");

    let c_zero = m.consts.push(Const::Int32(0));
    let c_prop_str = m.consts.push(Const::String(s_prop_f));
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    // Identity helper `idSelf(x) { return x; }` so two distinct SSA locals (`v_dead_this`
    // and `p_this` / `v_alias_a` and `v_alias_b`) share concrete Rung-2 PTA sites without
    // sharing a `peel_movs` root.
    let (f_id, b_id) = add_fn_in(&mut m, cid, "idSelf", FunctionKind::Function, 4);
    let p_id_x = m.functions[f_id.index()].params[3];
    let _ = push_op(
        &mut m,
        b_id,
        Op::Return {
            value: Some(p_id_x),
        },
        false,
    );

    // Non-aliasing method `touchOnly(self) { extNoop(0); }` with zero property loads on `self`.
    let (f_touch, b_tc) = add_fn_in(&mut m, cid, "touchOnly", FunctionKind::Function, 4);
    let v_np = get_global(&mut m, b_tc, s_noop);
    let v_z0 = load_const(&mut m, b_tc, c_zero);
    let _ = push_op(
        &mut m,
        b_tc,
        Op::Call {
            callee: v_np,
            this: None,
            args: vec![v_z0],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(&mut m, b_tc, Op::Return { value: None }, false);

    // Function 1 (`checkDeadCallPruning`): `v_dead` shares PTA site `s_shared` with `v_live`,
    // has no `LoadProp` on `s_shared`, and is followed by 8 calls passing `v_live`.
    let (f_prune, b_pr0) = add_fn_in(
        &mut m,
        cid,
        "checkDeadCallPruning",
        FunctionKind::Function,
        3,
    );
    let (_, v_shared) = push_op(&mut m, b_pr0, Op::AllocObject { shape: empty_shape }, true);
    let (_, v_id_fn1) = push_op(
        &mut m,
        b_pr0,
        Op::DefineFunc {
            body: f_id,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_dead) = push_op(
        &mut m,
        b_pr0,
        Op::Call {
            callee: v_id_fn1,
            this: None,
            args: vec![v_shared],
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, v_live_peer) = push_op(
        &mut m,
        b_pr0,
        Op::Call {
            callee: v_id_fn1,
            this: None,
            args: vec![v_shared],
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, v_touch_fn) = push_op(
        &mut m,
        b_pr0,
        Op::DefineFunc {
            body: f_touch,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let mut non_aliasing_calls = Vec::new();
    for _ in 0..8 {
        let (ciid, _) = push_op(
            &mut m,
            b_pr0,
            Op::Call {
                callee: v_touch_fn,
                this: None,
                args: vec![v_live_peer],
                kind: CallKind::Direct,
            },
            false,
        );
        non_aliasing_calls.push(ciid);
    }
    let _ = push_op(&mut m, b_pr0, Op::Return { value: None }, false);

    // Function 2 (`checkMultiWordLoadReachability`): >70 `LoadProp`s across 2 blocks to
    // exercise multi-word `ValueAliasLoads::word_masks` + `block_max_pos`.
    let (f_loads, b_ld0) = add_fn_in(
        &mut m,
        cid,
        "checkMultiWordLoadReachability",
        FunctionKind::Function,
        3,
    );
    let b_ld1 = add_block(&mut m, f_loads);
    link_edge(&mut m, b_ld0, b_ld1, EdgeKind::Normal);
    let (_, v_box_a) = push_op(&mut m, b_ld0, Op::AllocObject { shape: empty_shape }, true);
    let (_, v_box_other) = push_op(&mut m, b_ld0, Op::AllocObject { shape: empty_shape }, true);
    let (_, v_id_fn2) = push_op(
        &mut m,
        b_ld0,
        Op::DefineFunc {
            body: f_id,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_alias_dead) = push_op(
        &mut m,
        b_ld0,
        Op::Call {
            callee: v_id_fn2,
            this: None,
            args: vec![v_box_a],
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, v_alias_reader) = push_op(
        &mut m,
        b_ld0,
        Op::Call {
            callee: v_id_fn2,
            this: None,
            args: vec![v_box_a],
            kind: CallKind::Direct,
        },
        true,
    );
    let v_t_alias = get_global(&mut m, b_ld0, s_src_alias);
    let _ = push_op(
        &mut m,
        b_ld0,
        Op::StoreProp {
            object: v_alias_dead,
            name: s_secret_f,
            value: v_t_alias,
        },
        false,
    );
    // 70 unrelated object loads so `loads.len() > 64` (2 `u64` words per block).
    let mut first_pad_iid = InstId::new(0);
    for idx in 0..70 {
        let (liid, _) = push_op(
            &mut m,
            b_ld0,
            Op::LoadProp {
                object: v_box_other,
                name: s_prop_f,
            },
            true,
        );
        if idx == 0 {
            first_pad_iid = liid;
        }
    }
    let _ = push_op(&mut m, b_ld0, Op::Branch { dest: b_ld1 }, false);
    let (true_load_iid, v_read_sec) = push_op(
        &mut m,
        b_ld1,
        Op::LoadProp {
            object: v_alias_reader,
            name: s_secret_f,
        },
        true,
    );
    let post_load_sink_iid = call_sink(&mut m, b_ld1, s_sink_load, v_read_sec);
    let _ = push_op(&mut m, b_ld1, Op::Return { value: None }, false);

    // Reactive component exercising `declareWatch` + `forEachUpdateFunction` alias evidence.
    let (f_watch_cb, b_wcb) = add_fn_in(&mut m, cid, "onWatch", FunctionKind::Function, 4);
    let p_w_this = m.functions[f_watch_cb.index()].params[2];
    let (_, v_w_sec) = push_op(
        &mut m,
        b_wcb,
        Op::LoadProp {
            object: p_w_this,
            name: s_secret_f,
        },
        true,
    );
    let _ = call_sink(&mut m, b_wcb, s_sink_watch, v_w_sec);
    let _ = push_op(&mut m, b_wcb, Op::Return { value: None }, false);

    let (f_fe_item, b_fei) = add_fn_in(&mut m, cid, "feItem", FunctionKind::Arrow, 4);
    let p_fe_item = m.functions[f_fe_item.index()].params[3];
    let _ = call_sink(&mut m, b_fei, s_sink_fe, p_fe_item);
    let _ = push_op(&mut m, b_fei, Op::Return { value: None }, false);

    let (comp_ctor, b_cpc) = add_fn_in(&mut m, cid, "AliasComp", FunctionKind::Constructor, 3);
    let p_cpc_this = m.functions[comp_ctor.index()].params[2];
    let (_, v_id_fn3) = push_op(
        &mut m,
        b_cpc,
        Op::DefineFunc {
            body: f_id,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_this_peer) = push_op(
        &mut m,
        b_cpc,
        Op::Call {
            callee: v_id_fn3,
            this: None,
            args: vec![p_cpc_this],
            kind: CallKind::Direct,
        },
        true,
    );
    let v_tw = get_global(&mut m, b_cpc, s_src_watch);
    let _ = push_op(
        &mut m,
        b_cpc,
        Op::StoreProp {
            object: v_this_peer,
            name: s_secret_f,
            value: v_tw,
        },
        false,
    );
    let v_cprop = load_const(&mut m, b_cpc, c_prop_str);
    let (_, v_wfn) = push_op(
        &mut m,
        b_cpc,
        Op::DefineFunc {
            body: f_watch_cb,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (dw_call_iid, _) = call_method(
        &mut m,
        b_cpc,
        p_cpc_this,
        s_decl_watch,
        vec![v_cprop, v_wfn],
        false,
    );
    let _ = push_op(
        &mut m,
        b_cpc,
        Op::Return {
            value: Some(p_cpc_this),
        },
        false,
    );

    let (comp_render, b_cpr) = add_fn_in(&mut m, cid, "initialRender", FunctionKind::Function, 3);
    let p_cpr_this = m.functions[comp_render.index()].params[2];
    let (_, v_arr_orig) = push_op(&mut m, b_cpr, Op::AllocArray { shape: None }, true);
    let (_, v_id_fn4) = push_op(
        &mut m,
        b_cpr,
        Op::DefineFunc {
            body: f_id,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_arr_alias) = push_op(
        &mut m,
        b_cpr,
        Op::Call {
            callee: v_id_fn4,
            this: None,
            args: vec![v_arr_orig],
            kind: CallKind::Direct,
        },
        true,
    );
    let v_tfe = get_global(&mut m, b_cpr, s_src_fe);
    let v_idx0 = load_const(&mut m, b_cpr, c_zero);
    let _ = push_op(
        &mut m,
        b_cpr,
        Op::StorePropIdx {
            object: v_arr_alias,
            index: v_idx0,
            value: v_tfe,
        },
        false,
    );
    let (_, v_fe_fn) = push_op(
        &mut m,
        b_cpr,
        Op::DefineFunc {
            body: f_fe_item,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (fe_call_iid, _) = call_method(
        &mut m,
        b_cpr,
        p_cpr_this,
        s_foreach,
        vec![v_idx0, v_arr_orig, v_fe_fn],
        false,
    );
    let _ = push_op(&mut m, b_cpr, Op::Return { value: None }, false);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    for f in [f_prune, f_loads] {
        let (_, vf) = push_op(
            &mut m,
            b_main,
            Op::DefineFunc {
                body: f,
                env: EnvBase::Current,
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
    let v_vpu_m = get_global(&mut m, b_main, s_vpu);
    let c_ir_n = m.consts.push(Const::String(s_init_render));
    let c_ir_m = m.consts.push(Const::method_ref(comp_render));
    let c_cnt1 = m.consts.push(Const::Int32(1));
    let comp_members = m.consts.push_array(vec![c_ir_n, c_ir_m, c_cnt1]);
    let (_, v_comp_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: comp_ctor,
            heritage: Some(v_vpu_m),
            members: comp_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (_, v_comp_inst) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_comp_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let _ = call_method(&mut m, b_main, v_vpu_m, s_create, vec![v_comp_inst], false);
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let model2 = crate::platform::test_support::TestHostModel::new()
        .with_reactive_model(move |_m, _links, rm| {
            use erek_analysis::callgraph::reactive::{DeclareWatchCall, ViewRenderCall};
            rm.declare_watch_calls.insert(
                dw_call_iid,
                DeclareWatchCall {
                    recv: p_cpc_this,
                    cb: v_wfn,
                },
            );
            rm.view_render_calls.insert(
                fe_call_iid,
                ViewRenderCall::ForEachUpdate {
                    arr: v_arr_orig,
                    generators: Box::new([v_fe_fn]),
                },
            );
        })
        .with_view_edges(move |_ctx, idx, gap_edges| {
            idx.declare_watch_calls.insert(
                dw_call_iid,
                crate::reactive::DeclareWatchInfo {
                    recv_this: p_cpc_this,
                    prop_arg: v_cprop,
                    watch_funcs: vec![f_watch_cb],
                },
            );
            idx.foreach_update_calls.insert(
                fe_call_iid,
                crate::reactive::ForEachUpdateInfo {
                    arr: v_arr_orig,
                    gen_funcs: vec![f_fe_item],
                },
            );
            gap_edges.entry(dw_call_iid).or_default().push(f_watch_cb);
            gap_edges.entry(fe_call_iid).or_default().push(f_fe_item);
        })
        .into_arc();

    let cfg = TaintConfig {
        lifecycle_harness: true,
        platform_model: Some(model2),
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "SRC_LOAD_ALIAS".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "SRC_WATCH_ALIAS".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "SRC_FOREACH_ALIAS".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_load_alias".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_watch_alias".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_foreach_alias".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };

    let (dense, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
    let (sparse, _) = run_taint_with_sparse_for_test(&m, &cfg, true);
    assert_eq!(sparse.hits.len(), 3);
    assert_eq!(sparse.hits.len(), dense.hits.len());
    for want in ["sink_load_alias", "sink_watch_alias", "sink_foreach_alias"] {
        assert!(
            sparse
                .hits
                .iter()
                .any(|h| h.sink == want && !h.path.is_empty())
        );
    }

    let reg = SummaryRegistry::with_builtins();
    let (cg, links, prop_stores, oracle, rm) = build_rung2_parts(&m, &cfg);
    let prob = TaintProblem::new_with_indexed_and_reactive(
        &m,
        Cow::Owned(links),
        prop_stores,
        &cg,
        oracle,
        &reg,
        &cfg,
        None,
        rm,
    );

    // 1. Dead `v_dead` sharing PTA site with `v_live_peer` is pruned at ALL 8 non-aliasing calls!
    for &ciid in &non_aliasing_calls {
        assert!(
            !prob.should_retain_local_at(v_dead, ciid),
            "dead local sharing PTA site must be pruned across non-aliasing Op::Call {ciid:?}"
        );
    }

    // 2. Multi-word `ValueAliasLoads` keeps `v_alias_dead` alive across block 0 -> `true_load_iid`
    //    (index > 64 -> word 1) and prunes it immediately after `true_load_iid`!
    assert!(prob.should_retain_local_at(v_alias_dead, first_pad_iid));
    assert!(prob.should_retain_local_at(v_alias_dead, true_load_iid));
    assert!(!prob.should_retain_local_at(v_alias_dead, post_load_sink_iid));

    // 3. `forEachUpdateFunction` retains and marks relevant `Local(v_arr_alias).[AnyIndex]`!
    assert!(prob.should_retain_local_at(v_arr_alias, fe_call_iid));
    let arr_fact = Fact::of(TaintFact::local(v_arr_alias).pushed(FieldKey::AnyIndex, 4));
    let _ = prob.sparse_fact_class(&m, comp_render, FactId(3), &arr_fact);
    assert!(prob.is_sparse_relevant(&m, comp_render, fe_call_iid, FactId(3), &arr_fact));
}
