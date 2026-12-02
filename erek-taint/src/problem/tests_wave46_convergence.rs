//! Wave 46 (`#99`, `N20`) unit tests:
//! 1. Entry-order-exact `StickyPrefixDelivery::obs_pid_funcs` + `ProjRootBatch`
//!    sticky-prefix scope subsumption (`[AnyDynamic]` at `POST_ENTRY_POS` followed
//!    by `[prop]` at `pub_min_pos < POST_ENTRY_POS` lowering `min_seeded_pos`,
//!    reopening unbalanced returns, and suppressing redundant `ProjRootBatch`es);
//! 2. `HeapConeKey` & `StateMemoKey` sharing across distinct tail `FactId`s in
//!    `CorridorState` (`heap_fact_reader_cone`, `comp_accepted_calls`,
//!    `harness_obs_memo`, `retain_memo`, `upward_obs_memo`, `harness_branch_memo`);
//! 3. Exact `Local` taint-use liveness (`ThrowIfSuperNotCalled`, `StoreProp.object`,
//!    pure reactive render/bookkeeping calls), monotone `GetLexVar` alias dedup, and
//!    pre-emission `allowed_props` filtering with `SetObjectWithProto` / `Param` /
//!    `@Watch` / closure-mutation soundness;
//! 4. `ChannelObserverIndex::pid_pub_scope_memo` epoch invalidation and
//!    `ReactiveTaintIndex::ctr_call_bits` exactness.

use std::borrow::Cow;
use std::rc::Rc;

use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::Rung2AliasOracle;
use erek_analysis::dataflow::heap::{FieldChain, FieldKey};
use erek_analysis::dataflow::ifds::{FactId, IfdsConfig, IfdsProblem, IfdsSolver};
use erek_analysis::dataflow::pta::{PtaConfig, analyze_with_links_and_roots};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::module::{ClassData, ClassRole, EsModule, FuncRole, ModuleRecord, ModuleRecordKind};
use erek_ir::op::{DefineClassData, EnvBase, SuperCheck};
use erek_ir::ty::Ty;
use erek_ir::{
    Block, BlockId, CallKind, ClassId, Const, Edge, EdgeKind, FuncId, FunctionData, FunctionKind,
    Inst, InstId, LexEnvKind, Modifiers, Module, Op, Sym, Value, ValueDef, ValueId,
};

use crate::driver::{
    SinkSpec, SourceSpec, TaintConfig, TaintReport, run_taint_with_sparse_for_test,
};
use crate::fact::{Fact, HeapKey, TaintBase, TaintFact};
use crate::gap::GapCallGraph;
use crate::names::ClassPropStores;
use crate::oracle::Oracle;
use crate::summary::SummaryRegistry;

use super::TaintProblem;
use super::channel::{ESCAPED_SITE_WILDCARD_ID, POST_ENTRY_POS, PROJ_ROOT_BATCH_TAG};
use super::channel_subsumption::ChannelBaseKey;
use super::lex_env::lex_slot_sym;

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

fn push_op(m: &mut Module, bid: BlockId, op: Op, with_res: bool) -> (InstId, ValueId) {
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

fn chain_of(keys: &[FieldKey]) -> FieldChain {
    let mut fc = FieldChain::new();
    for &k in keys {
        fc = fc.pushed(k, usize::MAX);
    }
    fc
}

fn assert_dense_vs_sparse_equiv(m: &Module, cfg: &TaintConfig) -> (TaintReport, TaintReport) {
    let (dense, _) = run_taint_with_sparse_for_test(m, cfg, false);
    let (sparse, _) = run_taint_with_sparse_for_test(m, cfg, true);
    assert_eq!(
        sparse.hits.len(),
        dense.hits.len(),
        "hit count mismatch:\n  sparse={:?}\n  dense={:?}",
        sparse.hits,
        dense.hits
    );
    for (sh, dh) in sparse.hits.iter().zip(dense.hits.iter()) {
        assert_eq!(sh.sink, dh.sink);
        assert_eq!(sh.call, dh.call);
        assert_eq!(sh.position, dh.position);
        assert_eq!(sh.fact, dh.fact);
        assert!(!sh.path.is_empty());
    }
    (dense, sparse)
}

/// Suite 1: `StickyPrefixDelivery::obs_pid_funcs` + `is_proj_scope_subsumed` when
/// `[AnyDynamic]` is published at `POST_ENTRY_POS` and `[prop]` arrives later via
/// an earlier-entry-order `ProjRootBatch` (`pub_min_pos < POST_ENTRY_POS`).
#[test]
fn sticky_obs_pid_funcs_subsumes_post_entry_and_lowers_min_seeded_pos_for_earlier_batch() {
    let (mut m, cid) = mk_esm_module("Lwave46/StickyEntryOrder;");
    let s_src = m.sym.intern("SRC_W46_STICKY");
    let s_dyn_k = m.sym.intern("DYN_KEY_W46");
    let s_ext_host = m.sym.intern("extEscapeHostW46");
    let s_unk_src = m.sym.intern("extUnknownObjW46");
    let s_g_bridge = m.sym.intern("G_W46_ESC_BRIDGE");
    let s_fold = m.sym.intern("__foldDisplayMode");
    let s_prog = m.sym.intern("__downloadProgress");
    let s_sink_early = m.sym.intern("sink_w46_early");
    let s_sink_post = m.sym.intern("sink_w46_post");
    let shape = m.consts.push_object(Vec::new(), Vec::new());

    // `f_shared_reader`: reads `extUnknownObjW46()[dynKey]` and returns it to callers!
    let (f_shared, b_sh) = add_fn_in(&mut m, cid, "shared_reader", FunctionKind::Function, 3);
    let _ = get_global(&mut m, b_sh, s_g_bridge);
    let v_ufn = get_global(&mut m, b_sh, s_unk_src);
    let (_, v_uobj) = push_op(
        &mut m,
        b_sh,
        Op::Call {
            callee: v_ufn,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let v_rk = get_global(&mut m, b_sh, s_dyn_k);
    let (_, v_rval) = push_op(
        &mut m,
        b_sh,
        Op::LoadPropDyn {
            object: v_uobj,
            key: v_rk,
        },
        true,
    );
    let (sh_ret_iid, _) = push_op(
        &mut m,
        b_sh,
        Op::Return {
            value: Some(v_rval),
        },
        false,
    );

    // `f_e0` (entry pos 0): publishes escaped `[__foldDisplayMode]`.
    let (f_e0, b_e0) = add_fn_in(&mut m, cid, "entry0_early_pub", FunctionKind::Function, 3);
    let v_src0 = get_global(&mut m, b_e0, s_src);
    let (s_esc0, v_esc0) = push_op(&mut m, b_e0, Op::AllocObject { shape }, true);
    let _ = push_op(
        &mut m,
        b_e0,
        Op::StoreGlobal {
            name: s_g_bridge,
            value: v_esc0,
        },
        false,
    );
    let v_host0 = get_global(&mut m, b_e0, s_ext_host);
    let _ = push_op(
        &mut m,
        b_e0,
        Op::Call {
            callee: v_host0,
            this: None,
            args: vec![v_esc0],
            kind: CallKind::Direct,
        },
        false,
    );
    let (pub_e0_iid, _) = push_op(
        &mut m,
        b_e0,
        Op::StoreProp {
            object: v_esc0,
            name: s_fold,
            value: v_src0,
        },
        false,
    );
    let _ = push_op(&mut m, b_e0, Op::Return { value: None }, false);

    // `f_e1` (entry pos 1): calls `shared_reader()` -> `sink_w46_early(ret)`.
    let (f_e1, b_e1) = add_fn_in(&mut m, cid, "entry1_caller", FunctionKind::Function, 3);
    let (_, fn_sh1) = push_op(
        &mut m,
        b_e1,
        Op::DefineFunc {
            body: f_shared,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (call_e1_sh, v_ret1) = push_op(
        &mut m,
        b_e1,
        Op::Call {
            callee: fn_sh1,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let sink_e1_iid = call_sink(&mut m, b_e1, s_sink_early, v_ret1);
    let _ = push_op(&mut m, b_e1, Op::Return { value: None }, false);

    // `f_e2` (entry pos 2): publishes escaped `[__downloadProgress]` at pos 2 (between `f_e1` pos 1 and `f_post_obs` pos 3).
    let (f_e2, b_e2) = add_fn_in(&mut m, cid, "entry2_mid_pub", FunctionKind::Function, 3);
    let v_src2 = get_global(&mut m, b_e2, s_src);
    let (_, v_e2_obj) = push_op(&mut m, b_e2, Op::AllocObject { shape }, true);
    let _ = push_op(
        &mut m,
        b_e2,
        Op::StoreGlobal {
            name: s_g_bridge,
            value: v_e2_obj,
        },
        false,
    );
    let v_host2 = get_global(&mut m, b_e2, s_ext_host);
    let _ = push_op(
        &mut m,
        b_e2,
        Op::Call {
            callee: v_host2,
            this: None,
            args: vec![v_e2_obj],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_e2,
        Op::StoreProp {
            object: v_e2_obj,
            name: s_prog,
            value: v_src2,
        },
        false,
    );
    let _ = push_op(&mut m, b_e2, Op::Return { value: None }, false);

    // `f_post_pub` (`POST_ENTRY_POS`): publishes escaped `[AnyDynamic]`.
    let (f_post_pub, b_pp) = add_fn_in(&mut m, cid, "post_dyn_pub", FunctionKind::Function, 3);
    let v_srcp = get_global(&mut m, b_pp, s_src);
    let v_dkp = get_global(&mut m, b_pp, s_dyn_k);
    let (s_escp, v_escp) = push_op(&mut m, b_pp, Op::AllocObject { shape }, true);
    let _ = push_op(
        &mut m,
        b_pp,
        Op::StoreGlobal {
            name: s_g_bridge,
            value: v_escp,
        },
        false,
    );
    let v_hostp = get_global(&mut m, b_pp, s_ext_host);
    let _ = push_op(
        &mut m,
        b_pp,
        Op::Call {
            callee: v_hostp,
            this: None,
            args: vec![v_escp],
            kind: CallKind::Direct,
        },
        false,
    );
    let (pub_post_iid, _) = push_op(
        &mut m,
        b_pp,
        Op::StorePropDyn {
            object: v_escp,
            key: v_dkp,
            value: v_srcp,
        },
        false,
    );
    let _ = push_op(&mut m, b_pp, Op::Return { value: None }, false);

    // `f_post_obs` (`POST_ENTRY_POS`): also calls `shared_reader()` -> `sink_w46_post(ret)`.
    let (f_post_obs, b_po) = add_fn_in(&mut m, cid, "post_caller", FunctionKind::Function, 3);
    let (_, fn_shp) = push_op(
        &mut m,
        b_po,
        Op::DefineFunc {
            body: f_shared,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (_, v_retp) = push_op(
        &mut m,
        b_po,
        Op::Call {
            callee: fn_shp,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let sink_post_iid = call_sink(&mut m, b_po, s_sink_post, v_retp);
    let _ = push_op(&mut m, b_po, Op::Return { value: None }, false);

    // Synthetic `__erek_lifecycle_harness__`: `h_entry` (`f_e0` pos 0, `f_e1` pos 1, `f_e2` pos 2)
    // followed by loop `h_loop` (`f_post_pub`, `f_post_obs` at `POST_ENTRY_POS`).
    let (h_fid, h_entry) = add_fn_in(
        &mut m,
        cid,
        "__erek_lifecycle_harness__",
        FunctionKind::Function,
        3,
    );
    let h_loop = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.functions[h_fid.index()].blocks.push(h_loop);

    for &efn in &[f_e0, f_e1, f_e2, f_post_obs] {
        let (_, vf) = push_op(
            &mut m,
            h_entry,
            Op::DefineFunc {
                body: efn,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
            true,
        );
        let _ = push_op(
            &mut m,
            h_entry,
            Op::Call {
                callee: vf,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
            false,
        );
    }
    let _ = push_op(&mut m, h_entry, Op::Branch { dest: h_loop }, false);
    m.blocks[h_loop.index()].preds.push(Edge {
        from: h_entry,
        kind: EdgeKind::Normal,
    });

    for &pfn in &[f_post_pub, f_post_obs] {
        let (_, vf) = push_op(
            &mut m,
            h_loop,
            Op::DefineFunc {
                body: pfn,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
            true,
        );
        let _ = push_op(
            &mut m,
            h_loop,
            Op::Call {
                callee: vf,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
            false,
        );
    }
    let _ = push_op(&mut m, h_loop, Op::Branch { dest: h_loop }, false);
    m.blocks[h_loop.index()].preds.push(Edge {
        from: h_loop,
        kind: EdgeKind::Normal,
    });

    let cfg = TaintConfig {
        lifecycle_harness: false,
        sources: vec![SourceSpec::GlobalLoad {
            name: "SRC_W46_STICKY".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_w46_early".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_w46_post".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };

    let links = ModuleLinkTable::build(&m);
    let prop_stores = ClassPropStores::build(&m);
    let base_cg = CallGraph::build_with_links(&m, &links);
    let pta_cfg = PtaConfig {
        harness_func: Some(h_fid),
        ..PtaConfig::default()
    };
    let (cg, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base_cg, &pta_cfg, None).into_parts();
    let reg = SummaryRegistry::with_builtins();

    // Part A: Direct white-box verification on `TaintProblem`.
    let prob = TaintProblem::new_with_indexed(
        &m,
        Cow::Borrowed(&links),
        prop_stores.clone(),
        &cg,
        Oracle::rung2(Rung2AliasOracle::new(&m, tables.clone(), stats)),
        &reg,
        &cfg,
        Some(h_fid),
    );
    assert!(prob.harness.has_entry_order);

    let wild_hk = HeapKey::weak(ESCAPED_SITE_WILDCARD_ID);
    let f_wild_dyn = Fact::of(TaintFact {
        base: TaintBase::Heap(wild_hk),
        fields: chain_of(&[FieldKey::AnyDynamic]),
    });
    let f_wild_fold = Fact::of(TaintFact {
        base: TaintBase::Heap(wild_hk),
        fields: chain_of(&[FieldKey::Named(s_fold)]),
    });
    let f_local_ret = Fact::of(TaintFact::local(v_rval));

    // Step 1: Project concrete `Heap(s_escp).[AnyDynamic]` from `f_post_pub` (`POST_ENTRY_POS`)
    // into `ESCAPED_SITE_WILDCARD_ID.[AnyDynamic]` with its 3c `ProjRootBatch` scope.
    let f_escp_dyn = Fact::of(TaintFact {
        base: TaintBase::Heap(HeapKey::weak(s_escp)),
        fields: chain_of(&[FieldKey::AnyDynamic]),
    });
    let concrete_post_scope = prob
        .classify_global_publication(&m, pub_post_iid, FactId(9), &f_escp_dyn)
        .expect("concrete post scope");
    let mut post_projs = Vec::new();
    prob.collect_global_channel_projections(
        &m,
        pub_post_iid,
        concrete_post_scope,
        FactId(9),
        &f_escp_dyn,
        &mut post_projs,
    );
    let post_scope = post_projs
        .into_iter()
        .find_map(|(pf, sc)| {
            (pf == f_wild_dyn && (sc & 0xF000_0000) == PROJ_ROOT_BATCH_TAG).then_some(sc)
        })
        .expect("post 3c ProjRootBatch scope");
    let mut readers_post = Vec::new();
    prob.collect_global_fact_readers(
        &m,
        pub_post_iid,
        post_scope,
        FactId(10),
        &f_wild_dyn,
        &mut readers_post,
    );
    assert!(
        !readers_post.is_empty(),
        "post-entry [AnyDynamic] must reach shared_reader"
    );
    {
        let idx_ref = prob.channel_observer_index.borrow();
        let idx = idx_ref.as_ref().expect("index built");
        assert_eq!(
            idx.min_seeded_pos.borrow()[f_shared.index()],
            POST_ENTRY_POS
        );
        let key = (
            ChannelBaseKey::HeapSite(ESCAPED_SITE_WILDCARD_ID),
            chain_of(&[FieldKey::AnyDynamic]),
        );
        let sub_map = idx.sticky_delivery.borrow();
        let sub = sub_map.get(&key).expect("sticky entry recorded");
        assert_eq!(sub.max_obs_pos, POST_ENTRY_POS);
        assert!(!sub.obs_pid_funcs.is_empty());
    }
    assert!(
        !prob.allow_unbalanced_return(
            &m,
            Some(call_e1_sh),
            f_shared,
            sh_ret_iid,
            FactId(11),
            &f_local_ret,
        ),
        "before early batch arrives, unbalanced return into entry pos 1 must be gated"
    );

    // Step 2: Compute the `ProjRootBatch` emitted by `f_e0` (`pos = 0`, reaching `f_e1` at `pos = 1`).
    let f_esc0_fold = TaintFact {
        base: TaintBase::Heap(HeapKey::weak(s_esc0)),
        fields: chain_of(&[FieldKey::Named(s_fold)]),
    };
    let early_batch_scope = {
        let idx_ref = prob.channel_observer_index.borrow();
        let idx = idx_ref.as_ref().expect("index");
        let hcfg = idx.harness_cfg.as_ref().expect("hcfg");
        let pub_e0_pid = idx.profile_of_func[f_e0.index()];
        let aid = prob.fact_allowed_enter_roots_id(idx, &f_esc0_fold);
        let bid = prob
            .resolve_3c_proj_batch(idx, hcfg, aid, pub_e0_pid, None, m.functions.len())
            .expect("3c batch from entry 0");
        assert_eq!(idx.batch_min_pos(bid as usize), 1);
        PROJ_ROOT_BATCH_TAG | bid
    };

    // Before lowering `max_obs_pos` (`1 < POST_ENTRY_POS`), `is_proj_scope_subsumed` must
    // allow the FIRST early batch through so `min_seeded_pos` gets lowered!
    {
        let idx_ref = prob.channel_observer_index.borrow();
        let idx = idx_ref.as_ref().expect("index");
        assert!(
            !idx.is_proj_scope_subsumed(
                ESCAPED_SITE_WILDCARD_ID,
                &chain_of(&[FieldKey::Named(s_fold)]),
                early_batch_scope,
            ),
            "first early batch must run apply_sticky_subsumption to lower min_seeded_pos"
        );
    }

    let mut readers_early = Vec::new();
    prob.collect_global_fact_readers(
        &m,
        pub_e0_iid,
        early_batch_scope,
        FactId(12),
        &f_wild_fold,
        &mut readers_early,
    );
    assert!(
        readers_early.is_empty(),
        "sticky subsumption must suppress duplicate observer emission even at pub_min_pos < POST_ENTRY_POS"
    );

    // Verify `min_seeded_pos` dropped to `1`, `f_shared` was marked reopened,
    // `max_obs_pos` dropped to `1`, and subsequent batches `[__downloadProgress]`
    // are short-circuited in `is_proj_scope_subsumed`!
    let mut reopened = Vec::new();
    prob.take_reopened_unbalanced_funcs(&mut reopened);
    assert!(
        reopened.contains(&f_shared),
        "lowering min_seeded_pos via StickyPrefixDelivery::obs_pid_funcs must reopen f_shared: {reopened:?}"
    );
    assert!(
        prob.allow_unbalanced_return(
            &m,
            Some(call_e1_sh),
            f_shared,
            sh_ret_iid,
            FactId(11),
            &f_local_ret,
        ),
        "after early batch lowers min_seeded_pos to 1, unbalanced return into entry 1 must be allowed"
    );
    {
        let mid_batch_scope = {
            let idx_ref = prob.channel_observer_index.borrow();
            let idx = idx_ref.as_ref().expect("index");
            let hcfg = idx.harness_cfg.as_ref().expect("hcfg");
            let pub_e2_pid = idx.profile_of_func[f_e2.index()];
            let aid = prob.fact_allowed_enter_roots_id(idx, &f_esc0_fold);
            let bid = prob
                .resolve_3c_proj_batch(idx, hcfg, aid, pub_e2_pid, None, m.functions.len())
                .expect("3c batch from entry 2");
            assert_eq!(idx.batch_min_pos(bid as usize), 3);
            PROJ_ROOT_BATCH_TAG | bid
        };
        let idx_ref = prob.channel_observer_index.borrow();
        let idx = idx_ref.as_ref().expect("index");
        assert_eq!(idx.min_seeded_pos.borrow()[f_shared.index()], 1);
        assert!(
            idx.is_proj_scope_subsumed(
                ESCAPED_SITE_WILDCARD_ID,
                &chain_of(&[FieldKey::Named(s_prog)]),
                post_scope,
            ),
            "POST_ENTRY_POS ProjRootBatch variants must be subsumed pre-interning"
        );
        assert!(
            idx.is_proj_scope_subsumed(
                ESCAPED_SITE_WILDCARD_ID,
                &chain_of(&[FieldKey::Named(s_prog)]),
                mid_batch_scope,
            ),
            "subsequent ProjRootBatch variants at batch.min_pos >= sub.max_obs_pos must be subsumed pre-interning"
        );
    }

    // Part B: Full end-to-end solver verification (both `sink_e1_iid` and `sink_post_iid` reached!).
    let prob_full = TaintProblem::new_with_indexed(
        &m,
        Cow::Borrowed(&links),
        prop_stores,
        &cg,
        Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats)),
        &reg,
        &cfg,
        Some(h_fid),
    );
    let gap_cg = GapCallGraph::new(&cg, prob_full.gap_edges());
    let res = IfdsSolver::new(
        &m,
        &prob_full,
        &gap_cg,
        IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: None,
        },
    )
    .with_block_func(links.block_func_slice())
    .solve();
    let zero = Fact::Zero;
    assert!(
        res.has_non_zero_fact_at(sink_e1_iid, &zero),
        "early entry 1 sink must receive taint via unbalanced return from shared_reader"
    );
    assert!(
        res.has_non_zero_fact_at(sink_post_iid, &zero),
        "post-entry sink must receive taint from shared_reader"
    );
}

/// Suite 2: `HeapConeKey` & `StateMemoKey` share `CorridorState` memos across
/// distinct `FactId` tails while preserving exact per-callee & per-return semantics.
#[test]
fn heap_cone_key_shares_corridor_memos_across_distinct_tail_chains_with_exact_parity() {
    let (mut m, cid) = mk_esm_module("Lwave46/HeapConeKey;");
    let s_src = m.sym.intern("SRC_W46_CONE");
    let s_ext = m.sym.intern("extEscapeW46");
    let s_sink = m.sym.intern("sink_w46_cone");
    let s_tok = m.sym.intern("token");
    let s_unused = m.sym.intern("unusedProp");
    let shape = m.consts.push_object(Vec::new(), Vec::new());

    let mut tail_syms: Vec<Sym> = Vec::with_capacity(20);
    for i in 0..20 {
        tail_syms.push(m.sym.intern(&format!("tail_{i}")));
    }

    // `f_tok_reader(obj)`: reads `obj.token` -> `sink_w46_cone`.
    let (f_tok_reader, b_tr) = add_fn_in(&mut m, cid, "tok_reader", FunctionKind::Function, 4);
    let p_obj = m.functions[f_tok_reader.index()].params[3];
    let (_, v_tok) = push_op(
        &mut m,
        b_tr,
        Op::LoadProp {
            object: p_obj,
            name: s_tok,
        },
        true,
    );
    let _ = call_sink(&mut m, b_tr, s_sink, v_tok);
    let _ = push_op(&mut m, b_tr, Op::Return { value: None }, false);

    // `f_env_cb`: reads captured `$lex0` -> `sink_w46_cone`.
    let (f_env_cb, b_ec) = add_fn_in(&mut m, cid, "env_cb", FunctionKind::Function, 3);
    let (_, v_cap) = push_op(
        &mut m,
        b_ec,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let _ = call_sink(&mut m, b_ec, s_sink, v_cap);
    let _ = push_op(&mut m, b_ec, Op::Return { value: None }, false);

    // `func_main_0`: allocates `s_obj` and `s_env`, escapes both, calls `f_tok_reader`.
    let (f_main, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (s_env, _) = push_op(
        &mut m,
        b_main,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 2,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let v_src = get_global(&mut m, b_main, s_src);
    let _ = push_op(
        &mut m,
        b_main,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: v_src,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let (s_obj, v_obj) = push_op(&mut m, b_main, Op::AllocObject { shape }, true);
    let _ = push_op(
        &mut m,
        b_main,
        Op::StoreProp {
            object: v_obj,
            name: s_tok,
            value: v_src,
        },
        false,
    );
    let (_, v_cb) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_env_cb,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (call_cb, _) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_cb,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        false,
    );
    let v_ext = get_global(&mut m, b_main, s_ext);
    let (call_ext, _) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_ext,
            this: None,
            args: vec![v_obj, v_cb],
            kind: CallKind::Direct,
        },
        false,
    );
    let (_, fn_tr) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_tok_reader,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (call_tr, _) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: fn_tr,
            this: None,
            args: vec![v_obj],
            kind: CallKind::Direct,
        },
        false,
    );
    let (ret_main, _) = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let cfg = TaintConfig {
        lifecycle_harness: false,
        sources: vec![SourceSpec::GlobalLoad {
            name: "SRC_W46_CONE".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink_w46_cone".to_owned(),
        }],
        ..TaintConfig::default()
    };
    let links = ModuleLinkTable::build(&m);
    let prop_stores = ClassPropStores::build(&m);
    let base_cg = CallGraph::build_with_links(&m, &links);
    let (cg, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base_cg, &PtaConfig::default(), None)
            .into_parts();
    let reg = SummaryRegistry::with_builtins();
    let prob = TaintProblem::new_with_indexed(
        &m,
        Cow::Borrowed(&links),
        prop_stores,
        &cg,
        Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats)),
        &reg,
        &cfg,
        None,
    );

    let hk_obj_weak = HeapKey::weak(s_obj);
    let hk_obj_strong = HeapKey::strong(s_obj);
    let hk_env = HeapKey::weak(s_env);

    let mut first_cone = None;
    for (i, &ts) in tail_syms.iter().enumerate() {
        let fid_id = FactId(100 + i as u32);
        let hk = if i.is_multiple_of(2) {
            hk_obj_weak
        } else {
            hk_obj_strong
        };
        let tf_tok = TaintFact {
            base: TaintBase::Heap(hk),
            fields: chain_of(&[FieldKey::Named(s_tok), FieldKey::Named(ts)]),
        };
        let rc = prob.heap_fact_reader_cone(fid_id, &tf_tok, hk);
        if let Some(prev) = &first_cone {
            assert!(
                Rc::ptr_eq(prev, &rc),
                "all Heap(s_obj).[token, tail_i] must share one Rc<FuncBitSet>"
            );
        } else {
            first_cone = Some(Rc::clone(&rc));
        }
        assert!(prob.allow_state_into_callee_id(call_tr, f_tok_reader, fid_id, &tf_tok));
        let f_wrap = Fact::of(tf_tok);
        assert!(prob.retain_returned_fact(&m, call_ext, f_main, call_tr, fid_id, &f_wrap));
        assert!(!prob.retain_returned_fact(&m, call_tr, f_tok_reader, ret_main, fid_id, &f_wrap));
    }

    // All 20 `tail_i` variants produced exactly ONE `heap_fact_reader_cone` entry!
    assert_eq!(
        prob.corridor_state.heap_fact_reader_cone.borrow().len(),
        1,
        "20 distinct FactId tails on (s_obj, token) must occupy 1 HeapConeKey slot"
    );

    // Distinct leading prop `s_unused` and env slots `$lex0` vs `$lex1` stay separated.
    let tf_unused = TaintFact {
        base: TaintBase::Heap(hk_obj_weak),
        fields: chain_of(&[FieldKey::Named(s_unused), FieldKey::Named(tail_syms[0])]),
    };
    assert!(!prob.allow_state_into_callee_id(call_tr, f_tok_reader, FactId(300), &tf_unused));

    let tf_lex0_a = TaintFact {
        base: TaintBase::Heap(hk_env),
        fields: chain_of(&[
            FieldKey::Named(lex_slot_sym(0)),
            FieldKey::Named(tail_syms[0]),
        ]),
    };
    let tf_lex0_b = TaintFact {
        base: TaintBase::Heap(hk_env),
        fields: chain_of(&[
            FieldKey::Named(lex_slot_sym(0)),
            FieldKey::Named(tail_syms[1]),
        ]),
    };
    let tf_lex1 = TaintFact {
        base: TaintBase::Heap(hk_env),
        fields: chain_of(&[
            FieldKey::Named(lex_slot_sym(1)),
            FieldKey::Named(tail_syms[0]),
        ]),
    };
    assert_eq!(
        prob.heap_cone_key(&tf_lex0_a, hk_env),
        prob.heap_cone_key(&tf_lex0_b, hk_env)
    );
    assert_ne!(
        prob.heap_cone_key(&tf_lex0_a, hk_env),
        prob.heap_cone_key(&tf_lex1, hk_env)
    );
    assert!(prob.allow_state_into_callee_id(call_cb, f_env_cb, FactId(301), &tf_lex0_a));
    assert!(!prob.allow_state_into_callee_id(call_cb, f_env_cb, FactId(302), &tf_lex1));
}

/// Suite 3: `BaseView` `GetLexVar(0, 1)` + `ThrowIfSuperNotCalled` + `StoreProp` +
/// `observeComponentCreation2` emits `0` dead `Local` facts, filters unrelated `Named`
/// chains on single-`LoadProp` temporaries, and preserves `SetObjectWithProto`,
/// `Param` / closure-mutation, and `@Watch` soundness.
#[test]
fn baseview_get_lex_var_this_prunes_dead_locals_and_filters_named_chains_soundly() {
    let (mut m, cid) = mk_esm_module("Lwave46/BaseViewGetLexVar;");
    let s_src = m.sym.intern("SRC_W46_LEX");
    let s_clean = m.sym.intern("CLEAN_CONST");
    let s_view_pu = m.sym.intern("BaseView");
    let s_obs2 = m.sym.intern("observeComponentCreation2");
    let s_decl_watch = m.sym.intern("declareWatch");
    let s_on_watch = m.sym.intern("onWatchedChanged");
    let s_initial_render = m.sym.intern("initialRender");
    let s_only_prop = m.sym.intern("onlyProp");
    let s_watched_prop = m.sym.intern("watchedProp");
    let s_proto_prop = m.sym.intern("protoProp");
    let s_mut_prop = m.sym.intern("mutProp");
    let s_sink_only = m.sym.intern("sink_w46_only");
    let s_sink_proto = m.sym.intern("sink_w46_proto");
    let s_sink_mut = m.sym.intern("sink_w46_mut");
    let s_sink_watch = m.sym.intern("sink_w46_watch");
    let shape = m.consts.push_object(Vec::new(), Vec::new());

    let mut unrelated_props: Vec<Sym> = Vec::with_capacity(12);
    for i in 0..12 {
        unrelated_props.push(m.sym.intern(&format!("unrel_{i}")));
    }

    // Render closure passed to `this.observeComponentCreation2(cb, BaseView)`.
    let (f_render_cb, b_rcb) = add_fn_in(&mut m, cid, "render_elmt_cb", FunctionKind::Function, 5);
    let _ = push_op(&mut m, b_rcb, Op::Return { value: None }, false);

    // `@Watch` callback `onWatchedChanged(propName)`: reads `this.watchedProp` -> `sink_w46_watch`.
    let (f_watch_cb, b_wcb) = add_fn_in(&mut m, cid, "onWatchedChanged", FunctionKind::Function, 4);
    let p_w_this = m.functions[f_watch_cb.index()].params[2];
    let (_, v_wval) = push_op(
        &mut m,
        b_wcb,
        Op::LoadProp {
            object: p_w_this,
            name: s_watched_prop,
        },
        true,
    );
    let _ = call_sink(&mut m, b_wcb, s_sink_watch, v_wval);
    let _ = push_op(&mut m, b_wcb, Op::Return { value: None }, false);

    // `PhotoItem` (`BaseView` subclass) constructor:
    // - `NewLexEnv` + `PutLexVar(0, 1, tainted_env_obj)` with 12 `unrel_i` + `onlyProp`
    // - 12 `v_i = GetLexVar(0, 1); ThrowIfSuperNotCalled(v_i); StoreProp(v_i, unrel_i, clean)`
    // - `v_r = GetLexVar(0, 1); ThrowIfSuperNotCalled(v_r); v_m = LoadProp(v_r, "observeComponentCreation2"); Call(v_m, v_r, ...)`
    // - `v_only = GetLexVar(0, 1); ThrowIfSuperNotCalled(v_only); val = LoadProp(v_only, "onlyProp"); sink_w46_only(val)`
    // - `this.watchedProp = src; this.declareWatch("watchedProp", onWatchedChanged)`
    let (f_ctor, b_ctor) = add_fn_in(&mut m, cid, "PhotoItem", FunctionKind::Constructor, 3);
    let p_ctor_this = m.functions[f_ctor.index()].params[2];
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 2,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let v_src_ctor = get_global(&mut m, b_ctor, s_src);
    let v_clean_ctor = get_global(&mut m, b_ctor, s_clean);
    let (_, v_carrier) = push_op(&mut m, b_ctor, Op::AllocObject { shape }, true);
    for &up in &unrelated_props {
        let _ = push_op(
            &mut m,
            b_ctor,
            Op::StoreProp {
                object: v_carrier,
                name: up,
                value: v_src_ctor,
            },
            false,
        );
    }
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::StoreProp {
            object: v_carrier,
            name: s_only_prop,
            value: v_src_ctor,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 1,
            value: v_carrier,
            kind: LexEnvKind::Plain,
        },
        false,
    );

    let mut dead_lex_vals: Vec<(ValueId, InstId)> = Vec::new();
    for &up in &unrelated_props {
        let (_, vi) = push_op(
            &mut m,
            b_ctor,
            Op::GetLexVar {
                env: EnvBase::Current,
                level: 0,
                slot: 1,
                kind: LexEnvKind::Plain,
            },
            true,
        );
        let (tiid, _) = push_op(
            &mut m,
            b_ctor,
            Op::ThrowIfSuperNotCalled {
                value: vi,
                kind: SuperCheck::NotCalled,
            },
            false,
        );
        let _ = push_op(
            &mut m,
            b_ctor,
            Op::StoreProp {
                object: vi,
                name: up,
                value: v_clean_ctor,
            },
            false,
        );
        dead_lex_vals.push((vi, tiid));
    }

    // `this.watchedProp = v_src_ctor; this.declareWatch("watchedProp", this.onWatchedChanged)`
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::StoreProp {
            object: p_ctor_this,
            name: s_watched_prop,
            value: v_src_ctor,
        },
        false,
    );
    let c_wstr = m.consts.push(Const::String(s_watched_prop));
    let (_, v_wstr) = push_op(&mut m, b_ctor, Op::LoadConst(c_wstr), true);
    let (_, v_dw_fn) = push_op(
        &mut m,
        b_ctor,
        Op::LoadProp {
            object: p_ctor_this,
            name: s_decl_watch,
        },
        true,
    );
    let (_, v_wcb_ref) = push_op(
        &mut m,
        b_ctor,
        Op::LoadProp {
            object: p_ctor_this,
            name: s_on_watch,
        },
        true,
    );
    let (dw_call_iid, _) = push_op(
        &mut m,
        b_ctor,
        Op::Call {
            callee: v_dw_fn,
            this: Some(p_ctor_this),
            args: vec![v_wstr, v_wcb_ref],
            kind: CallKind::Direct,
        },
        false,
    );

    // Single-property reader `v_only = GetLexVar(0, 1); ThrowIfSuperNotCalled(v_only); LoadProp(v_only, "onlyProp")`.
    let (_, v_only) = push_op(
        &mut m,
        b_ctor,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 1,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let (only_succ_iid, _) = push_op(
        &mut m,
        b_ctor,
        Op::ThrowIfSuperNotCalled {
            value: v_only,
            kind: SuperCheck::NotCalled,
        },
        false,
    );
    let (_, v_only_loaded) = push_op(
        &mut m,
        b_ctor,
        Op::LoadProp {
            object: v_only,
            name: s_only_prop,
        },
        true,
    );
    let _ = call_sink(&mut m, b_ctor, s_sink_only, v_only_loaded);
    let _ = push_op(&mut m, b_ctor, Op::Return { value: None }, false);

    // `initialRender()`: `v_r = GetLexVar(0, 1); ThrowIfSuperNotCalled(v_r); v_m = LoadProp(v_r, "observeComponentCreation2"); Call(v_m, v_r, [cb, BaseView])`
    let (f_ir, b_ir) = add_fn_in(&mut m, cid, "initialRender", FunctionKind::Function, 3);
    let _ = push_op(
        &mut m,
        b_ir,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 2,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let p_ir_this = m.functions[f_ir.index()].params[2];
    let _ = push_op(
        &mut m,
        b_ir,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 1,
            value: p_ir_this,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let (_, v_r) = push_op(
        &mut m,
        b_ir,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 1,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let (ir_throw_iid, _) = push_op(
        &mut m,
        b_ir,
        Op::ThrowIfSuperNotCalled {
            value: v_r,
            kind: SuperCheck::NotCalled,
        },
        false,
    );
    let (_, v_m) = push_op(
        &mut m,
        b_ir,
        Op::LoadProp {
            object: v_r,
            name: s_obs2,
        },
        true,
    );
    let (_, v_rcb_val) = push_op(
        &mut m,
        b_ir,
        Op::DefineFunc {
            body: f_render_cb,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let v_vpu_ir = get_global(&mut m, b_ir, s_view_pu);
    let (obs2_call_iid, _) = push_op(
        &mut m,
        b_ir,
        Op::Call {
            callee: v_m,
            this: Some(v_r),
            args: vec![v_rcb_val, v_vpu_ir],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(&mut m, b_ir, Op::Return { value: None }, false);

    // Soundness control A: `SetObjectWithProto` mutating `v_p1 = GetLexVar(0, 0)` -> `LoadProp(v_p1, "protoProp")`.
    let (f_proto_fn, b_pf) = add_fn_in(&mut m, cid, "proto_mutation_fn", FunctionKind::Function, 3);
    let _ = push_op(
        &mut m,
        b_pf,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let (_, v_base_obj) = push_op(&mut m, b_pf, Op::AllocObject { shape }, true);
    let _ = push_op(
        &mut m,
        b_pf,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: v_base_obj,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let (_, v_p1) = push_op(
        &mut m,
        b_pf,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let v_tp = get_global(&mut m, b_pf, s_src);
    let _ = push_op(
        &mut m,
        b_pf,
        Op::SetObjectWithProto {
            proto: v_tp,
            obj: v_p1,
        },
        false,
    );
    let (_, v_p2) = push_op(
        &mut m,
        b_pf,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let (_, v_pread) = push_op(
        &mut m,
        b_pf,
        Op::LoadProp {
            object: v_p2,
            name: s_proto_prop,
        },
        true,
    );
    let _ = call_sink(&mut m, b_pf, s_sink_proto, v_pread);
    let _ = push_op(&mut m, b_pf, Op::Return { value: None }, false);

    // Soundness control B: Callee parameter side-effect writeback (`mutate_param(v_m1)`) -> `LoadProp(v_m2, "mutProp")`.
    let (f_mut_helper, b_mh) = add_fn_in(&mut m, cid, "mutate_param", FunctionKind::Function, 4);
    let p_target = m.functions[f_mut_helper.index()].params[3];
    let v_msrc = get_global(&mut m, b_mh, s_src);
    let _ = push_op(
        &mut m,
        b_mh,
        Op::StoreProp {
            object: p_target,
            name: s_mut_prop,
            value: v_msrc,
        },
        false,
    );
    let _ = push_op(&mut m, b_mh, Op::Return { value: None }, false);

    let (f_mut_caller, b_mc) =
        add_fn_in(&mut m, cid, "param_mut_caller", FunctionKind::Function, 3);
    let _ = push_op(
        &mut m,
        b_mc,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let v_unk_o = get_global(&mut m, b_mc, s_clean);
    let _ = push_op(
        &mut m,
        b_mc,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: v_unk_o,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let (_, v_m1) = push_op(
        &mut m,
        b_mc,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let (_, fn_mh) = push_op(
        &mut m,
        b_mc,
        Op::DefineFunc {
            body: f_mut_helper,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_mc,
        Op::Call {
            callee: fn_mh,
            this: None,
            args: vec![v_m1],
            kind: CallKind::Direct,
        },
        false,
    );
    let (_, v_m2) = push_op(
        &mut m,
        b_mc,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let (_, v_mread) = push_op(
        &mut m,
        b_mc,
        Op::LoadProp {
            object: v_m2,
            name: s_mut_prop,
        },
        true,
    );
    let _ = call_sink(&mut m, b_mc, s_sink_mut, v_mread);
    let _ = push_op(&mut m, b_mc, Op::Return { value: None }, false);

    // `func_main_0`: defines `PhotoItem extends BaseView`, instantiates it, and runs controls A & B.
    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let v_vpu_base = get_global(&mut m, b_main, s_view_pu);
    let c_ir_n = m.consts.push(Const::String(s_initial_render));
    let c_ir_m = m.consts.push(Const::method_ref(f_ir));
    let c_ow_n = m.consts.push(Const::String(s_on_watch));
    let c_ow_m = m.consts.push(Const::method_ref(f_watch_cb));
    let c_aff = m.consts.push(Const::Int32(2));
    let c_num2 = m.consts.push(Const::Int32(2));
    let members = m
        .consts
        .push_array(vec![c_ir_n, c_ir_m, c_aff, c_ow_n, c_ow_m, c_aff, c_num2]);
    let (_, v_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_ctor,
            heritage: Some(v_vpu_base),
            members,
            member_attrs: Vec::new(),
            count: 2,
        })),
        true,
    );
    let (_, v_inst) = push_op(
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
    let (_, v_ir_m) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_inst,
            name: s_initial_render,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_ir_m,
            this: Some(v_inst),
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        false,
    );
    for &ctrl_fn in &[f_proto_fn, f_mut_caller] {
        let (_, vf) = push_op(
            &mut m,
            b_main,
            Op::DefineFunc {
                body: ctrl_fn,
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
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let model3 = crate::platform::test_support::TestHostModel::new()
        .with_reactive_model(move |_m, _links, rm| {
            use erek_analysis::callgraph::reactive::{DeclareWatchCall, ViewRenderCall};
            rm.declare_watch_calls.insert(
                dw_call_iid,
                DeclareWatchCall {
                    recv: p_ctor_this,
                    cb: v_wcb_ref,
                },
            );
            rm.view_render_calls.insert(
                obs2_call_iid,
                ViewRenderCall::ObserveComponent {
                    cb: v_rcb_val,
                    view_class: Some(v_vpu_ir),
                },
            );
        })
        .with_view_edges(move |_ctx, idx, gap_edges| {
            idx.declare_watch_calls.insert(
                dw_call_iid,
                crate::reactive::DeclareWatchInfo {
                    recv_this: p_ctor_this,
                    prop_arg: v_wstr,
                    watch_funcs: vec![f_watch_cb],
                },
            );
            idx.render_closure_calls.insert(
                obs2_call_iid,
                crate::reactive::RenderClosureInfo {
                    kind: crate::reactive::RenderClosureKind::ObserveComponent,
                    cb_funcs: vec![f_render_cb],
                },
            );
            gap_edges.entry(dw_call_iid).or_default().push(f_watch_cb);
            gap_edges
                .entry(obs2_call_iid)
                .or_default()
                .push(f_render_cb);
        })
        .into_arc();

    let cfg = TaintConfig {
        lifecycle_harness: false,
        platform_model: Some(model3),
        sources: vec![SourceSpec::GlobalLoad {
            name: "SRC_W46_LEX".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_w46_only".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_w46_proto".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_w46_mut".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_w46_watch".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };

    // White-box checks on `TaintProblem`.
    let links = ModuleLinkTable::build(&m);
    let prop_stores = ClassPropStores::build(&m);
    let rm = std::sync::Arc::new(
        cfg.platform_model
            .as_ref()
            .unwrap()
            .build_reactive_model(&m, &links),
    );
    let base_cg = CallGraph::build_with_reactive(&m, &links, &rm);
    let pta_cfg = PtaConfig {
        reactive_model: Some(std::sync::Arc::clone(&rm)),
        ..PtaConfig::default()
    };
    let (cg, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base_cg, &pta_cfg, None).into_parts();
    let reg = SummaryRegistry::with_builtins();
    let prob = TaintProblem::new_with_indexed_and_reactive(
        &m,
        Cow::Borrowed(&links),
        prop_stores,
        &cg,
        Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats)),
        &reg,
        &cfg,
        None,
        Some(rm),
    );

    assert!(!prob.reactive.is_modeled_reactive_ctr_call(obs2_call_iid));
    assert!(!prob.reactive.is_modeled_reactive_ctr_call(dw_call_iid));
    assert!(prob.can_skip_call_callee_this(obs2_call_iid));

    for &(vi, succ_iid) in &dead_lex_vals {
        assert!(
            !prob.can_emit_any_local_at(vi, Some(succ_iid)),
            "dead GetLexVar {vi:?} feeding only ThrowIfSuperNotCalled + StoreProp.object must not emit"
        );
    }
    assert!(
        !prob.can_emit_any_local_at(v_r, Some(ir_throw_iid)),
        "GetLexVar {v_r:?} feeding only observeComponentCreation2 receiver/callee must not emit"
    );
    assert!(
        !prob.can_emit_any_local_at(v_m, Some(obs2_call_iid)),
        "LoadProp {v_m:?} for observeComponentCreation2 callee must not emit"
    );

    // `v_only` accepts `[onlyProp]` and `[AnyDynamic]` while rejecting all 12 `unrel_i`!
    assert!(prob.can_emit_local_result(
        v_only,
        &chain_of(&[FieldKey::Named(s_only_prop)]),
        Some(only_succ_iid),
    ));
    assert!(prob.can_emit_local_result(
        v_only,
        &chain_of(&[FieldKey::AnyDynamic]),
        Some(only_succ_iid),
    ));
    for &up in &unrelated_props {
        assert!(
            !prob.can_emit_local_result(
                v_only,
                &chain_of(&[FieldKey::Named(up)]),
                Some(only_succ_iid),
            ),
            "v_only must filter unrelated property chain {up:?} pre-emission"
        );
    }

    // End-to-end dense vs sparse parity + verify all 4 sinks hit AND zero dead locals interned!
    let (dense_rep, sparse_rep) = assert_dense_vs_sparse_equiv(&m, &cfg);
    for sink_name in [
        "sink_w46_only",
        "sink_w46_proto",
        "sink_w46_mut",
        "sink_w46_watch",
    ] {
        assert!(
            sparse_rep.hits.iter().any(|h| h.sink == sink_name),
            "expected hit at {sink_name}, got {:?}",
            sparse_rep.hits
        );
    }
    assert_eq!(dense_rep.hits.len(), sparse_rep.hits.len());

    let (_, res) = run_taint_with_sparse_for_test(&m, &cfg, true);
    let dead_set: std::collections::HashSet<ValueId> =
        dead_lex_vals.iter().map(|&(v, _)| v).collect();
    for &(_, fid_id) in res.reached_node_facts() {
        if let Some(Fact::Taint(tf)) = res.fact_by_id(fid_id)
            && let TaintBase::Local(lv) = tf.base
        {
            assert!(
                !dead_set.contains(&lv) && lv != v_r && lv != v_m,
                "dead GetLexVar/LoadProp temporary {lv:?} must never be interned in reached_node_facts"
            );
            if lv == v_only
                && let Some(&FieldKey::Named(fp)) = tf.fields.elements().first()
            {
                assert_eq!(
                    fp, s_only_prop,
                    "v_only must never materialize unrelated Named property {fp:?}"
                );
            }
        }
    }
}

/// Suite 4: `pid_pub_scope_memo` epoch invalidation (including `u32::MAX` wraparound)
/// and `ReactiveTaintIndex::ctr_call_bits` separation from non-CTR reactive calls.
#[test]
fn pid_pub_scope_memo_and_reactive_ctr_call_bits_preserve_epoch_and_ctr_exactness() {
    let (mut m, cid) = mk_esm_module("Lwave46/PubScopeMemoAndCtr;");
    let s_src = m.sym.intern("SRC_W46_MEMO");
    let s_app_storage = m.sym.intern("GlobalStore");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_tok = m.sym.intern("tok");
    let s_sink = m.sym.intern("sink_w46_memo");

    // `f_pub`: writes `GlobalStore.setOrCreate("tok", src)`.
    let (f_pub, b_pub) = add_fn_in(&mut m, cid, "pub_helper", FunctionKind::Function, 3);
    let v_as1 = get_global(&mut m, b_pub, s_app_storage);
    let (_, v_soc) = push_op(
        &mut m,
        b_pub,
        Op::LoadProp {
            object: v_as1,
            name: s_set_or_create,
        },
        true,
    );
    let c_tok = m.consts.push(Const::String(s_tok));
    let (_, v_ktok) = push_op(&mut m, b_pub, Op::LoadConst(c_tok), true);
    let v_src = get_global(&mut m, b_pub, s_src);
    let (soc_call_iid, _) = push_op(
        &mut m,
        b_pub,
        Op::Call {
            callee: v_soc,
            this: Some(v_as1),
            args: vec![v_ktok, v_src],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(&mut m, b_pub, Op::Return { value: None }, false);

    // `f_read`: reads `GlobalStore.get("tok")` -> `sink_w46_memo`.
    let (f_read, b_read) = add_fn_in(&mut m, cid, "read_helper", FunctionKind::Function, 3);
    let v_as2 = get_global(&mut m, b_read, s_app_storage);
    let (_, v_get_m) = push_op(
        &mut m,
        b_read,
        Op::LoadProp {
            object: v_as2,
            name: s_get,
        },
        true,
    );
    let (_, v_ktok2) = push_op(&mut m, b_read, Op::LoadConst(c_tok), true);
    let (get_call_iid, v_got) = push_op(
        &mut m,
        b_read,
        Op::Call {
            callee: v_get_m,
            this: Some(v_as2),
            args: vec![v_ktok2],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = call_sink(&mut m, b_read, s_sink, v_got);
    let _ = push_op(&mut m, b_read, Op::Return { value: None }, false);

    // `user_root` (`UserRoot` with 2 `UserCall` sites into `f_pub`, plus 1 into `f_read`):
    // `f_pub` is only tainted on one `UserCall` initially, then we activate the second!
    let (_, b_root) = add_fn_in(&mut m, cid, "top_user_root", FunctionKind::Function, 3);
    let (_, fn_pub) = push_op(
        &mut m,
        b_root,
        Op::DefineFunc {
            body: f_pub,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (_uc1, _) = push_op(
        &mut m,
        b_root,
        Op::Call {
            callee: fn_pub,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        false,
    );
    let (uc2, _) = push_op(
        &mut m,
        b_root,
        Op::Call {
            callee: fn_pub,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        false,
    );
    let (_, fn_read) = push_op(
        &mut m,
        b_root,
        Op::DefineFunc {
            body: f_read,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (uc3, _) = push_op(
        &mut m,
        b_root,
        Op::Call {
            callee: fn_read,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(&mut m, b_root, Op::Return { value: None }, false);

    let tok_chan = crate::reactive::channel_sym(crate::reactive::ChannelDomain::DOMAIN_0, s_tok);
    let model4 = crate::platform::test_support::TestHostModel::new()
        .with_reactive_model(move |_m, _links, rm| {
            use erek_analysis::callgraph::reactive::ChannelApiCall;
            rm.channel_api_calls.insert(
                soc_call_iid,
                ChannelApiCall::Write {
                    domain: crate::reactive::ChannelDomain::DOMAIN_0,
                    key: Some(s_tok),
                    value: v_src,
                },
            );
            rm.channel_api_calls.insert(
                get_call_iid,
                ChannelApiCall::Read {
                    domain: crate::reactive::ChannelDomain::DOMAIN_0,
                    key: Some(s_tok),
                },
            );
            rm.all_channel_writer_funcs[0] = Box::new([f_pub]);
            rm.channel_writer_funcs_by_key[0].insert(s_tok, Box::new([f_pub]));
            rm.channel_write_site_count[0] = 1;
        })
        .with_taint(move |_ctx, idx| {
            idx.channel_write_calls
                .insert(soc_call_iid, vec![(tok_chan, v_src)]);
            idx.channel_value_operands
                .push((tok_chan, soc_call_iid, v_src));
            idx.channel_read_calls.insert(get_call_iid, tok_chan);
            idx.channel_global_readers.push((tok_chan, f_read));
        })
        .into_arc();

    let cfg = TaintConfig {
        lifecycle_harness: false,
        platform_model: Some(model4),
        sources: vec![SourceSpec::GlobalLoad {
            name: "SRC_W46_MEMO".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink_w46_memo".to_owned(),
        }],
        ..TaintConfig::default()
    };
    let links = ModuleLinkTable::build(&m);
    let prop_stores = ClassPropStores::build(&m);
    let rm = std::sync::Arc::new(
        cfg.platform_model
            .as_ref()
            .unwrap()
            .build_reactive_model(&m, &links),
    );
    let base_cg = CallGraph::build_with_reactive(&m, &links, &rm);
    let pta_cfg = PtaConfig {
        reactive_model: Some(std::sync::Arc::clone(&rm)),
        ..PtaConfig::default()
    };
    let (cg, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base_cg, &pta_cfg, None).into_parts();
    let reg = SummaryRegistry::with_builtins();
    let prob = TaintProblem::new_with_indexed_and_reactive(
        &m,
        Cow::Borrowed(&links),
        prop_stores,
        &cg,
        Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats)),
        &reg,
        &cfg,
        None,
        Some(rm),
    );

    assert!(prob.reactive.is_modeled_reactive_ctr_call(soc_call_iid));
    assert!(prob.reactive.is_modeled_reactive_ctr_call(get_call_iid));
    assert!(!prob.reactive.is_modeled_reactive_ctr_call(uc3));

    let dummy_fact = Fact::of(TaintFact {
        base: TaintBase::Global(s_tok),
        fields: FieldChain::new(),
    });
    let sk_initial = prob
        .classify_global_publication(&m, get_call_iid, FactId(1), &dummy_fact)
        .expect("read_helper scope");
    let sk_cached = prob
        .classify_global_publication(&m, get_call_iid, FactId(1), &dummy_fact)
        .expect("cached read_helper scope");
    assert_eq!(sk_initial, sk_cached);

    // Activate `uc3` via `note_tainted_call_entry`: epoch bumps and `pid_pub_scope_memo` updates!
    prob.note_tainted_call_entry(uc3);
    let sk_after = prob
        .classify_global_publication(&m, get_call_iid, FactId(1), &dummy_fact)
        .expect("updated read_helper scope");
    assert_ne!(
        sk_initial, sk_after,
        "activating untainted UserCall root must bump epoch and refresh pid_pub_scope_memo"
    );

    // Test `u32::MAX` wraparound reset on `tainted_uc_epoch`.
    {
        let idx_ref = prob.channel_observer_index.borrow();
        let idx = idx_ref.as_ref().expect("index");
        idx.tainted_uc_epoch.set(u32::MAX - 1);
        idx.bump_tainted_uc_epoch();
        assert_eq!(idx.tainted_uc_epoch.get(), 0);
        assert!(
            idx.pid_pub_scope_memo
                .borrow()
                .iter()
                .all(|&(ep, _)| ep == u32::MAX)
        );
    }
    let _ = uc2;

    let (_, sparse_rep) = assert_dense_vs_sparse_equiv(&m, &cfg);
    assert_eq!(sparse_rep.hits.len(), 1);
}
