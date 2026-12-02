//! Wave 42B (`#97`–`#100`, `N20`) regression tests:
//! 1. `match_flow_endpoint` sticky-wildcard prefix matching (`[f, AnyDynamic]` against
//!    3-field `Endpoint::Field([f, g, h])`) while rejecting synthetic slots and keeping
//!    `summary.clears` must-kill-only;
//! 2. `GlobalLane` high-nibble `scope_key` isolation (`LEX_CLASS_PUB_TAG` at `pid < 16_384`
//!    and `pid >= 16_384` overflow interning, `PROJ_ROOT_BATCH_TAG` vs `USER_ROOT_PUB_TAG`)
//!    and `uc_roots.len() > 255` non-saturation across the `255 -> 256` root boundary;
//! 3. Late `min_seeded_pos` lowering + `take_reopened_unbalanced_funcs` re-delivering
//!    already-settled unbalanced exits to earlier callers, plus per-reader `batch_eff_pos_for_pid`;
//! 4. Dense-vs-sparse exactness (`assert_dense_vs_sparse_equiv`) for:
//!    - (a) `CallReturn` / user-returned local bypassing skipped `arr.push(1)` summary calls,
//!    - (b) Multi-successor dead-branch stop (`CondBranch` where `v` is dead on `b1` containing
//!      `arr.push(1); return 0`, plus single-successor last-use `LoadProp` kill),
//!    - (c) First-field-aware `Local(this/param).[Named(secret)]` jumping across 50 irrelevant
//!      `this.otherProp` loads/stores (`sparse.path_edges << dense.path_edges`), positional
//!      parameter entry gating, and `0-CFA` `has_unknown` depth-2 cycle widening.

use std::borrow::Cow;

use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::Rung2AliasOracle;
use erek_analysis::dataflow::heap::{FieldChain, FieldKey};
use erek_analysis::dataflow::ifds::{FactId, IfdsProblem};
use erek_analysis::dataflow::pta::{PtaConfig, analyze_with_links_and_roots};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::module::{ClassData, ClassRole, EsModule, FuncRole, ModuleRecord, ModuleRecordKind};
use erek_ir::op::{DefineClassData, EnvBase};
use erek_ir::ty::Ty;
use erek_ir::{
    Block, BlockId, CallKind, ClassId, Const, ConstId, Edge, EdgeKind, FuncId, FunctionData,
    FunctionKind, Inst, InstId, Modifiers, Module, Op, Sym, Value, ValueDef, ValueId,
};

use crate::driver::{
    PreparedModule, SinkSpec, SourceSpec, TaintConfig, TaintReport, run_taint_with_sparse_for_test,
};
use crate::fact::{Fact, HeapKey, TaintBase, TaintFact};
use crate::names::ClassPropStores;
use crate::oracle::Oracle;
use crate::summary::{Endpoint, Summary, SummaryRegistry};

use super::TaintProblem;
use super::channel::{
    DYNAMIC_USER_CALL_PUB_TAG, DecodedScopeKey, LEX_CLASS_PUB_TAG, OVERFLOW_CASE3_PUB_TAG,
    PROJ_ROOT_BATCH_TAG, USER_ROOT_PUB_TAG,
};
use super::lex_env::lex_slot_sym;

fn chain_of(keys: &[FieldKey]) -> FieldChain {
    keys.iter().fold(FieldChain::new(), |c, &k| c.pushed(k, 8))
}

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

fn add_esm_class(m: &mut Module, record_desc: &str) -> ClassId {
    let d_rec = m.sym.intern(record_desc);
    let cid = ClassId::new(m.classes.len() as u32);
    let mut c = ClassData::new(d_rec, d_rec);
    c.role = ClassRole::ModuleRecord;
    m.classes.push(c);
    m.add_module_record(ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule::default()),
    });
    cid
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

fn link_norm(m: &mut Module, from: BlockId, to: BlockId) {
    m.blocks[to.index()].preds.push(Edge {
        from,
        kind: EdgeKind::Normal,
    });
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

fn build_rung2_problem<'m>(
    m: &'m Module,
    reg: &'m SummaryRegistry,
    cfg: &'m TaintConfig,
    pta_cfg: PtaConfig,
) -> (CallGraph, ModuleLinkTable, TaintProblem<'m>) {
    let links = ModuleLinkTable::build(m);
    let prop_stores = ClassPropStores::build(m);
    let base_cg = CallGraph::build_with_links(m, &links);
    let (cg, tables, stats) =
        analyze_with_links_and_roots(m, &links, &base_cg, &pta_cfg, None).into_parts();
    let oracle = Oracle::rung2(Rung2AliasOracle::new(m, tables, stats));
    let cg_box = Box::leak(Box::new(cg));
    let links_clone = links.clone();
    let prob = TaintProblem::new_with_indexed(
        m,
        Cow::Owned(links_clone),
        prop_stores,
        cg_box,
        oracle,
        reg,
        cfg,
        None,
    );
    (cg_box.clone(), links, prob)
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
    for entry in &sparse.summaries_applied {
        assert!(
            dense.summaries_applied.contains(entry),
            "unexpected summary in sparse: {entry:?}, dense={:?}",
            dense.summaries_applied
        );
    }
    for (k, &sv) in &sparse.summary_hits {
        assert!(sv <= dense.summary_hits.get(k).copied().unwrap_or(0));
    }
    for (k, &sv) in &sparse.summary_misses {
        assert!(sv <= dense.summary_misses.get(k).copied().unwrap_or(0));
    }
    (dense, sparse)
}

/// Case 1: `match_flow_endpoint` matches sticky-wildcard `[f, AnyDynamic]` against a 3-field
/// summary `Endpoint::Field([f, g, h])` (both `Heap` and `Local`), rejects synthetic
/// slots in the suffix, rejects non-wildcard short prefixes, and leaves `summary.clears`
/// must-kill-only.
#[test]
fn match_flow_endpoint_sticky_wildcard_prefix_matches_3_field_summary_and_rejects_synth() {
    let (mut m, cid) = mk_esm_module("Lwave42/StickyEndpoint;");
    let sf = m.sym.intern("f");
    let sg = m.sym.intern("g");
    let sh = m.sym.intern("h");
    let s_read3 = m.sym.intern("readDeep3");
    let s_src = m.sym.intern("SRC_STICKY");
    let s_sink = m.sym.intern("sink_sticky");
    let shape = m.consts.push_object(Vec::new(), Vec::new());

    let (_, b0) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (alloc_iid, v_obj) = push_op(&mut m, b0, Op::AllocObject { shape }, true);
    let v_src = get_global(&mut m, b0, s_src);
    let _ = push_op(
        &mut m,
        b0,
        Op::StoreProp {
            object: v_obj,
            name: sh,
            value: v_src,
        },
        false,
    );
    let (call_iid, v_res) = call_method(&mut m, b0, v_obj, s_read3, Vec::new(), true);
    let _ = call_sink(&mut m, b0, s_sink, v_res);
    let _ = push_op(&mut m, b0, Op::Return { value: None }, false);

    let want3 = chain_of(&[
        FieldKey::Named(sf),
        FieldKey::Named(sg),
        FieldKey::Named(sh),
    ]);
    let want_synth = chain_of(&[
        FieldKey::Named(sf),
        FieldKey::Named(sg),
        FieldKey::Named(lex_slot_sym(0)),
    ]);

    let sum3 = Summary::new("readDeep3")
        .flow(Endpoint::Field(want3.clone()), Endpoint::Return)
        .clear(Endpoint::Field(want3.clone()));
    let mut reg = SummaryRegistry::with_builtins();
    reg.register("readDeep3", Some(0), sum3.clone());
    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "SRC_STICKY".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink_sticky".to_owned(),
        }],
        extra_summaries: vec![("readDeep3".to_owned(), Some(0), sum3)],
        lifecycle_harness: false,
        ..TaintConfig::default()
    };
    let (_, _, prob) = build_rung2_problem(&m, &reg, &cfg, PtaConfig::default());

    let sticky_chain = chain_of(&[FieldKey::Named(sf), FieldKey::AnyDynamic]);
    let heap_sticky = TaintFact {
        base: TaintBase::Heap(HeapKey::weak(alloc_iid)),
        fields: sticky_chain.clone(),
    };
    let local_sticky = TaintFact {
        base: TaintBase::Local(v_obj),
        fields: sticky_chain,
    };
    let heap_short_exact = TaintFact {
        base: TaintBase::Heap(HeapKey::weak(alloc_iid)),
        fields: chain_of(&[FieldKey::Named(sf), FieldKey::Named(sg)]),
    };
    let heap_empty = TaintFact {
        base: TaintBase::Heap(HeapKey::weak(alloc_iid)),
        fields: FieldChain::new(),
    };

    // Positive sticky-wildcard matches on both Heap and Local:
    assert_eq!(
        prob.match_flow_endpoint(
            &Endpoint::Field(want3.clone()),
            &heap_sticky,
            &[],
            Some(v_obj),
            call_iid,
            false,
        ),
        Some((FieldChain::new(), true))
    );
    assert_eq!(
        prob.match_flow_endpoint(
            &Endpoint::Field(want3.clone()),
            &local_sticky,
            &[],
            Some(v_obj),
            call_iid,
            false,
        ),
        Some((FieldChain::new(), false))
    );

    // Must-kill `match_endpoint` (used by `summary.clears`) never clears sticky wildcards:
    assert_eq!(
        prob.match_endpoint(
            &Endpoint::Field(want3.clone()),
            &local_sticky,
            &[],
            Some(v_obj)
        ),
        None
    );

    // Synthetic slot in unmatched suffix `[lex_slot_0]`, non-wildcard short `[f, g]`, and empty `[]` all reject:
    assert_eq!(
        prob.match_flow_endpoint(
            &Endpoint::Field(want_synth),
            &heap_sticky,
            &[],
            Some(v_obj),
            call_iid,
            false,
        ),
        None
    );
    assert_eq!(
        prob.match_flow_endpoint(
            &Endpoint::Field(want3.clone()),
            &heap_short_exact,
            &[],
            Some(v_obj),
            call_iid,
            false,
        ),
        None
    );
    assert_eq!(
        prob.match_flow_endpoint(
            &Endpoint::Field(want3),
            &heap_empty,
            &[],
            Some(v_obj),
            call_iid,
            false,
        ),
        None
    );
}

/// Case 2: `GlobalLane` high-nibble tag isolation (`LEX_CLASS_PUB_TAG` at `pid = 16_383` and
/// overflow `pid = 20_000 >= 16_384`, `PROJ_ROOT_BATCH_TAG` vs `USER_ROOT_PUB_TAG`) and
/// `uc_roots.len() = 260 > 255` non-saturation across the `255 -> 256` root boundary.
#[test]
fn global_lane_scope_key_tag_isolation_and_260_user_call_roots_non_saturation() {
    let (mut m, cid0) = mk_esm_module("Lwave42/ScopeTagModA;");
    let cid1 = add_esm_class(&mut m, "Lwave42/ScopeTagModB;");
    let s_src = m.sym.intern("SRC_260");
    let s_glob = m.sym.intern("G_260");
    let s_sink = m.sym.intern("sink_260");

    // Shared publisher helper in `cid0` reached from all 260 `UserCall` roots in `func_main_0`.
    let (f_pub, b_pub) = add_fn_in(&mut m, cid0, "shared_pub_260", FunctionKind::Function, 4);
    let p_pub_val = m.functions[f_pub.index()].params[3];
    let pub_store_iid = push_op(
        &mut m,
        b_pub,
        Op::StoreGlobal {
            name: s_glob,
            value: p_pub_val,
        },
        false,
    )
    .0;
    let _ = push_op(&mut m, b_pub, Op::Return { value: None }, false);

    // Reader helper only under the 260th root (`idx = 259`), reading `G_260` into `sink_260`.
    let (f_reader, b_rd) = add_fn_in(&mut m, cid1, "reader_259", FunctionKind::Function, 3);
    let v_g = get_global(&mut m, b_rd, s_glob);
    let _ = call_sink(&mut m, b_rd, s_sink, v_g);
    let _ = push_op(&mut m, b_rd, Op::Return { value: None }, false);

    // Create 260 distinct wrapper functions called sequentially from `func_main_0` so
    // `shared_pub_260` has `uc_roots.len() == 260 > 255`.
    let mut wrappers = Vec::with_capacity(260);
    for i in 0..260 {
        let (fw, bw) = add_fn_in(
            &mut m,
            cid0,
            &format!("uc_wrap_{i}"),
            FunctionKind::Function,
            4,
        );
        let pw = m.functions[fw.index()].params[3];
        let (_, vf_pub) = push_op(
            &mut m,
            bw,
            Op::DefineFunc {
                body: f_pub,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 1,
            },
            true,
        );
        let _ = push_op(
            &mut m,
            bw,
            Op::Call {
                callee: vf_pub,
                this: None,
                args: vec![pw],
                kind: CallKind::Direct,
            },
            false,
        );
        if i == 259 {
            let (_, vf_rd) = push_op(
                &mut m,
                bw,
                Op::DefineFunc {
                    body: f_reader,
                    env: EnvBase::Current,
                    captures: Vec::new(),
                    length: 0,
                },
                true,
            );
            let _ = push_op(
                &mut m,
                bw,
                Op::Call {
                    callee: vf_rd,
                    this: None,
                    args: Vec::new(),
                    kind: CallKind::Direct,
                },
                false,
            );
        }
        let _ = push_op(&mut m, bw, Op::Return { value: None }, false);
        wrappers.push(fw);
    }

    let (_, b_main) = add_fn_in(&mut m, cid0, "func_main_0", FunctionKind::Function, 3);
    let c_zero = m.consts.push(Const::Int32(0));
    let v_clean = load_const(&mut m, b_main, c_zero);
    let v_taint = get_global(&mut m, b_main, s_src);
    let mut root_calls = Vec::with_capacity(260);
    for (i, &fw) in wrappers.iter().enumerate() {
        let (_, vfw) = push_op(
            &mut m,
            b_main,
            Op::DefineFunc {
                body: fw,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 1,
            },
            true,
        );
        let arg = if i == 259 { v_taint } else { v_clean };
        let (rc_iid, _) = push_op(
            &mut m,
            b_main,
            Op::Call {
                callee: vfw,
                this: None,
                args: vec![arg],
                kind: CallKind::Direct,
            },
            false,
        );
        root_calls.push(rc_iid);
    }
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "SRC_260".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink_260".to_owned(),
        }],
        lifecycle_harness: false,
        ..TaintConfig::default()
    };

    // White-box verification of high-nibble tag disjointness and 255 -> 256 non-saturation:
    let reg = SummaryRegistry::with_builtins();
    let (_, _, prob) = build_rung2_problem(&m, &reg, &cfg, PtaConfig::default());
    let g_fact = Fact::of(TaintFact {
        base: TaintBase::Global(s_glob),
        fields: FieldChain::new(),
    });
    // Trigger ChannelObserverIndex build and activate 255 UserCall roots, then the 256th:
    let sk_0 = prob
        .classify_global_publication(&m, pub_store_iid, FactId(1), &g_fact)
        .expect("overflow uc_roots must return valid non-saturating scope_key");
    {
        let idx_ref = prob.channel_observer_index.borrow();
        let idx = idx_ref.as_ref().expect("channel observer index built");
        let pub_pid = idx.profile_of_func[f_pub.index()];
        assert_eq!(idx.pid_user_call_roots[&pub_pid].len(), 260);

        // Verify `LEX_CLASS_PUB_TAG` at `pid = 16_383` stays strictly in `0x4000_0000` (never setting `0x1000_0000`),
        // `pid = 20_000 >= 16_384` interns cleanly under `0x9000_0000`, and `PROJ_ROOT_BATCH_TAG` never decodes as `USER_ROOT_PUB_TAG`:
        let lex_inline = LEX_CLASS_PUB_TAG | (16_383u32 << 14) | cid1.raw();
        assert_eq!(lex_inline & 0xF000_0000, LEX_CLASS_PUB_TAG);
        assert_eq!(lex_inline & DYNAMIC_USER_CALL_PUB_TAG, 0);
        assert_eq!(
            idx.decode_scope_key(lex_inline),
            Some(DecodedScopeKey::Case3Profile {
                pub_pid: 16_383,
                req_cid: Some(cid1),
            })
        );
        let lex_high = idx
            .intern_overflow_case3_pub(20_000, Some(cid1), 0, false)
            .expect("overflow lex_class scope");
        assert_eq!(lex_high & 0xF000_0000, OVERFLOW_CASE3_PUB_TAG);
        assert_eq!(
            idx.decode_scope_key(lex_high),
            Some(DecodedScopeKey::Case3Profile {
                pub_pid: 20_000,
                req_cid: Some(cid1),
            })
        );
        let batch_sk = PROJ_ROOT_BATCH_TAG | 7;
        assert_ne!(batch_sk & USER_ROOT_PUB_TAG, 0);
        assert_eq!(
            idx.decode_scope_key(batch_sk),
            Some(DecodedScopeKey::ProjRootBatch { batch_id: 7 })
        );
    }
    for &rc in &root_calls[..255] {
        prob.note_tainted_call_entry(rc);
    }
    let sk_255 = prob
        .classify_global_publication(&m, pub_store_iid, FactId(1), &g_fact)
        .expect("255 active roots scope_key");
    prob.note_tainted_call_entry(root_calls[255]);
    let sk_256 = prob
        .classify_global_publication(&m, pub_store_iid, FactId(1), &g_fact)
        .expect("256 active roots scope_key");
    assert_ne!(sk_0, sk_255);
    assert_ne!(
        sk_255, sk_256,
        "scope_key must not saturate across 255 -> 256 active UserCall roots"
    );

    // End-to-end taint & dense-vs-sparse exactness across all 260 UserCall roots:
    let (dense, sparse) = assert_dense_vs_sparse_equiv(&m, &cfg);
    assert_eq!(dense.hits.len(), 1);
    assert_eq!(sparse.hits.len(), 1);
}

/// Case 3: Late `min_seeded_pos` lowering + `take_reopened_unbalanced_funcs` re-enqueues an
/// already-settled unbalanced exit to an earlier lifecycle entry caller, and `batch_eff_pos_for_pid`
/// isolates later roots in a multi-root `PROJ_ROOT_BATCH_TAG`.
#[test]
fn reopened_unbalanced_funcs_delivers_settled_return_on_late_min_seeded_pos_lowering() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/pages/ReopenEntryOrder;");
    let s_abil = m.sym.intern("HostAbility");
    let s_on_create = m.sym.intern("onCreate");
    let s_on_fg = m.sym.intern("onForeground");
    let s_on_bg = m.sym.intern("onBackground");
    let s_src_early = m.sym.intern("SRC_EARLY_DELAYED");
    let s_src_late = m.sym.intern("SRC_LATE_FAST");
    let s_glob = m.sym.intern("G_SHARED_CHAN");
    let s_sink_mid = m.sym.intern("sink_mid_caller");
    let s_sink_late = m.sym.intern("sink_late_caller");
    let c_cnt = m.consts.push(Const::Int32(3));

    // Shared reader helper called by both `onForeground` (mid) and `onBackground` (late):
    // reads `G_SHARED_CHAN` and returns it!
    let (f_shared, b_sh) = add_fn_in(&mut m, cid, "shared_chan_reader", FunctionKind::Function, 3);
    let v_g = get_global(&mut m, b_sh, s_glob);
    let _ = push_op(&mut m, b_sh, Op::Return { value: Some(v_g) }, false);

    // Deep balanced chain inside `onCreate` (early entry pos) so its publication of `G_SHARED_CHAN`
    // fires AFTER `onBackground`'s fast publication has already settled `shared_chan_reader` at `min_seeded_pos = late`!
    let mut prev_hop = None;
    for step in 0..8 {
        let (fh, bh) = add_fn_in(
            &mut m,
            cid,
            &format!("early_delay_hop_{step}"),
            FunctionKind::Function,
            4,
        );
        let ph = m.functions[fh.index()].params[3];
        if let Some(inner) = prev_hop {
            let (_, vf) = push_op(
                &mut m,
                bh,
                Op::DefineFunc {
                    body: inner,
                    env: EnvBase::Current,
                    captures: Vec::new(),
                    length: 1,
                },
                true,
            );
            let _ = push_op(
                &mut m,
                bh,
                Op::Call {
                    callee: vf,
                    this: None,
                    args: vec![ph],
                    kind: CallKind::Direct,
                },
                false,
            );
        } else {
            let _ = push_op(
                &mut m,
                bh,
                Op::StoreGlobal {
                    name: s_glob,
                    value: ph,
                },
                false,
            );
        }
        let _ = push_op(&mut m, bh, Op::Return { value: None }, false);
        prev_hop = Some(fh);
    }
    let top_delay_hop = prev_hop.expect("delay chain");

    let (f_ctor, b_ctor) = add_fn_in(&mut m, cid, "AppAbil", FunctionKind::Constructor, 3);
    let _ = push_op(&mut m, b_ctor, Op::Return { value: None }, false);

    // 1. `onCreate` (earliest lifecycle entry): reads `SRC_EARLY_DELAYED`, sends down 8-hop chain to `G_SHARED_CHAN`.
    let (f_create, b_cr) = add_fn_in(&mut m, cid, "onCreate", FunctionKind::Function, 3);
    let v_se = get_global(&mut m, b_cr, s_src_early);
    let (_, vf_hop) = push_op(
        &mut m,
        b_cr,
        Op::DefineFunc {
            body: top_delay_hop,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_cr,
        Op::Call {
            callee: vf_hop,
            this: None,
            args: vec![v_se],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(&mut m, b_cr, Op::Return { value: None }, false);

    // 2. `onForeground` (middle lifecycle entry): calls `shared_chan_reader()` and passes return to `sink_mid_caller`.
    let (f_fg, b_fg) = add_fn_in(&mut m, cid, "onForeground", FunctionKind::Function, 3);
    let (_, vf_sh_fg) = push_op(
        &mut m,
        b_fg,
        Op::DefineFunc {
            body: f_shared,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (_, v_ret_fg) = push_op(
        &mut m,
        b_fg,
        Op::Call {
            callee: vf_sh_fg,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let sink_fg_iid = call_sink(&mut m, b_fg, s_sink_mid, v_ret_fg);
    let _ = push_op(&mut m, b_fg, Op::Return { value: None }, false);

    // 3. `onBackground` (later lifecycle entry): immediately stores `SRC_LATE_FAST` to `G_SHARED_CHAN`
    // and also calls `shared_chan_reader()` -> `sink_late_caller`.
    let (f_bg, b_bg) = add_fn_in(&mut m, cid, "onBackground", FunctionKind::Function, 3);
    let v_sl = get_global(&mut m, b_bg, s_src_late);
    let _ = push_op(
        &mut m,
        b_bg,
        Op::StoreGlobal {
            name: s_glob,
            value: v_sl,
        },
        false,
    );
    let (_, vf_sh_bg) = push_op(
        &mut m,
        b_bg,
        Op::DefineFunc {
            body: f_shared,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (_, v_ret_bg) = push_op(
        &mut m,
        b_bg,
        Op::Call {
            callee: vf_sh_bg,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let sink_bg_iid = call_sink(&mut m, b_bg, s_sink_late, v_ret_bg);
    let _ = push_op(&mut m, b_bg, Op::Return { value: None }, false);

    // `func_main_0` defines `AppAbil extends HostAbility` in module-init entry block!
    // Actually, to exercise acyclic `b_entry` (`has_entry_order = true`), put sequential calls in `func_main_0`
    // AND let `AppAbil` register lifecycle methods, plus let's also test an explicit acyclic harness!
    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let v_abil = get_global(&mut m, b_main, s_abil);
    let c_n1 = m.consts.push(Const::String(s_on_create));
    let c_m1 = m.consts.push(Const::method_ref(f_create));
    let c_n2 = m.consts.push(Const::String(s_on_fg));
    let c_m2 = m.consts.push(Const::method_ref(f_fg));
    let c_n3 = m.consts.push(Const::String(s_on_bg));
    let c_m3 = m.consts.push(Const::method_ref(f_bg));
    let members = m
        .consts
        .push_array(vec![c_n1, c_m1, c_n2, c_m2, c_n3, c_m3, c_cnt]);
    let _ = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_ctor,
            heritage: Some(v_abil),
            members,
            member_attrs: Vec::new(),
            count: 3,
        })),
        true,
    );
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let cfg = TaintConfig {
        lifecycle_harness: true,
        platform_model: Some(crate::platform::test_support::TestHostModel::arc()),
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "SRC_EARLY_DELAYED".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "SRC_LATE_FAST".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_mid_caller".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_late_caller".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };
    let (dense, sparse) = assert_dense_vs_sparse_equiv(&m, &cfg);
    assert_eq!(sparse.hits.len(), 2);
    assert_eq!(dense.hits.len(), 2);

    // Also construct a direct synthetic acyclic harness (`has_entry_order = true`) with 3 ordered entry roots
    // (`pos = 0 -> f_create`, `pos = 1 -> f_fg`, `pos = 2 -> f_bg`) to verify BOTH `batch_eff_pos_for_pid`
    // AND `take_reopened_unbalanced_funcs` when `min_seeded_pos` drops from `2` to `0`!
    let mut m2 = m.clone();
    let (h_fid, h_entry) = add_fn_in(
        &mut m2,
        cid,
        "__erek_lifecycle_harness__",
        FunctionKind::Function,
        3,
    );
    for &target_fn in &[f_create, f_fg, f_bg] {
        let (_, vf) = push_op(
            &mut m2,
            h_entry,
            Op::DefineFunc {
                body: target_fn,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
            true,
        );
        let _ = push_op(
            &mut m2,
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
    let _ = push_op(&mut m2, h_entry, Op::Return { value: None }, false);

    let links2 = ModuleLinkTable::build(&m2);
    let prop_stores2 = ClassPropStores::build(&m2);
    let base_cg2 = CallGraph::build_with_links(&m2, &links2);
    let pta_cfg2 = PtaConfig {
        harness_func: Some(h_fid),
        ..PtaConfig::default()
    };
    let (cg2, tables2, stats2) =
        analyze_with_links_and_roots(&m2, &links2, &base_cg2, &pta_cfg2, None).into_parts();
    let reg2 = SummaryRegistry::with_builtins();
    let mut prob_sparse = TaintProblem::new_with_indexed(
        &m2,
        Cow::Borrowed(&links2),
        prop_stores2.clone(),
        &cg2,
        Oracle::rung2(Rung2AliasOracle::new(&m2, tables2.clone(), stats2)),
        &reg2,
        &cfg,
        Some(h_fid),
    );
    assert!(prob_sparse.harness.has_entry_order);

    // Check `batch_eff_pos_for_pid`: batch `{root_0 (pos 0), root_2 (pos 2)}` gives `eff_pos = 2` (NOT `0`) to `f_bg`!
    let g_fact = Fact::of(TaintFact {
        base: TaintBase::Global(s_glob),
        fields: FieldChain::new(),
    });
    let _ = prob_sparse.classify_global_publication(&m2, InstId::new(0), FactId(1), &g_fact);
    {
        let idx_ref = prob_sparse.channel_observer_index.borrow();
        let idx = idx_ref.as_ref().expect("observer index");
        let batch_id = idx
            .intern_proj_root_batch(vec![0, 2], &prob_sparse.harness.entry_call_pos)
            .expect("batch") as usize;
        assert_eq!(idx.batch_min_pos(batch_id), 0);
        let pid_bg = idx.profile_of_func[f_bg.index()];
        assert_eq!(
            idx.batch_eff_pos_for_pid(batch_id, pid_bg),
            2,
            "reader matching only root 2 must get eff_pos = 2, not batch_min_pos = 0"
        );
    }

    // Solve acyclic harness with sparse (`GlobalLane` active) vs dense:
    // 1) When ONLY `SRC_LATE_FAST` (pos 2) is tainted, `f_fg` (pos 1 < 2) MUST NOT hit!
    let cfg_late_only = TaintConfig {
        lifecycle_harness: false,
        sources: vec![SourceSpec::GlobalLoad {
            name: "SRC_LATE_FAST".to_owned(),
        }],
        sinks: cfg.sinks.clone(),
        ..TaintConfig::default()
    };
    let prob_late = TaintProblem::new_with_indexed(
        &m2,
        Cow::Borrowed(&links2),
        prop_stores2.clone(),
        &cg2,
        Oracle::rung2(Rung2AliasOracle::new(&m2, tables2.clone(), stats2)),
        &reg2,
        &cfg_late_only,
        Some(h_fid),
    );
    let gap_late = crate::gap::GapCallGraph::new(&cg2, prob_late.gap_edges());
    let res_late = erek_analysis::dataflow::ifds::IfdsSolver::new(
        &m2,
        &prob_late,
        &gap_late,
        erek_analysis::dataflow::ifds::IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: None,
        },
    )
    .solve();
    let z = Fact::Zero;
    assert!(!res_late.has_non_zero_fact_at(sink_fg_iid, &z));
    assert!(res_late.has_non_zero_fact_at(sink_bg_iid, &z));

    // 2) When BOTH `SRC_LATE_FAST` (fast pos 2) AND `SRC_EARLY_DELAYED` (8-hop delayed pos 0) are active,
    // `shared_chan_reader` settles at `min_seeded_pos = 2` first, then `onCreate`'s 8th hop lowers
    // `min_seeded_pos` to `0` and `take_reopened_unbalanced_funcs` re-delivers the return to `f_fg`!
    let _ = &mut prob_sparse;
    let prob_both = TaintProblem::new_with_indexed(
        &m2,
        Cow::Borrowed(&links2),
        prop_stores2,
        &cg2,
        Oracle::rung2(Rung2AliasOracle::new(&m2, tables2, stats2)),
        &reg2,
        &cfg,
        Some(h_fid),
    );
    let gap_both = crate::gap::GapCallGraph::new(&cg2, prob_both.gap_edges());
    let res_both = erek_analysis::dataflow::ifds::IfdsSolver::new(
        &m2,
        &prob_both,
        &gap_both,
        erek_analysis::dataflow::ifds::IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: None,
        },
    )
    .solve();
    assert!(
        res_both.has_non_zero_fact_at(sink_fg_iid, &z),
        "reopened unbalanced exit must deliver taint to earlier onForeground caller once min_seeded_pos drops to 0"
    );
    assert!(res_both.has_non_zero_fact_at(sink_bg_iid, &z));
}

/// 4(a) & 4(b): Dense-vs-sparse exactness for:
/// - `SourceSpec::CallReturn` local bypassing a skipped `arr.push(1)` summary call (`reconcile_sparse_skipped_calls` Step 1),
/// - Multi-successor branch (`CondBranch(cond, b_dead, b_live)`) where `v` is dead on `b_dead`
///   (`dead_arr.push(1); return 0`) and live on `b_live` (`sink(v)`), verifying `dead_arr.push(1)`
///   is NOT recorded in `summaries_applied` in either dense or sparse mode!
#[test]
fn call_return_skipped_summary_and_dead_branch_summary_exact_dense_parity() {
    // Part (a): `CallReturn` local bypassing `arr.push(1)`
    {
        let (mut m, cid) = mk_esm_module("Lwave42/CallReturnBypass;");
        let s_src_fn = m.sym.intern("readSecretToken");
        let s_push = m.sym.intern("push");
        let s_sink = m.sym.intern("sink_token");
        let c_one = m.consts.push(Const::Int32(1));

        let (_, b0) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
        let v_src_callee = get_global(&mut m, b0, s_src_fn);
        let (_, v_tok) = push_op(
            &mut m,
            b0,
            Op::Call {
                callee: v_src_callee,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
            true,
        );
        let (_, v_arr) = push_op(&mut m, b0, Op::AllocArray { shape: None }, true);
        let v_one = load_const(&mut m, b0, c_one);
        let (push_iid, _) = call_method(&mut m, b0, v_arr, s_push, vec![v_one], true);
        let _ = call_sink(&mut m, b0, s_sink, v_tok);
        let _ = push_op(&mut m, b0, Op::Return { value: None }, false);

        let cfg = TaintConfig {
            sources: vec![SourceSpec::CallReturn {
                name: "readSecretToken".to_owned(),
            }],
            sinks: vec![SinkSpec::Call {
                name: "sink_token".to_owned(),
            }],
            lifecycle_harness: false,
            ..TaintConfig::default()
        };
        let (dense, sparse) = assert_dense_vs_sparse_equiv(&m, &cfg);
        assert_eq!(sparse.hits.len(), 1);
        assert_eq!(sparse.summaries_applied, dense.summaries_applied);
        assert!(
            sparse
                .summaries_applied
                .contains(&(push_iid, "Array.prototype.push".to_owned())),
            "CallReturn local bypassing arr.push(1) must reconcile skipped summary: {:?}",
            sparse.summaries_applied
        );
    }

    // Part (b1): Multi-successor branch where `v_taint` is dead on `b_dead` (`arr.push(1); return 0`)
    // and live on `b_live` (`sink(v_taint); return 0`).
    {
        let (mut m, cid) = mk_esm_module("Lwave42/DeadBranchStop;");
        let s_src = m.sym.intern("SRC_BRANCH");
        let s_cond = m.sym.intern("BRANCH_COND");
        let s_push = m.sym.intern("push");
        let s_sink = m.sym.intern("sink_branch");
        let c_zero = m.consts.push(Const::Int32(0));
        let c_one = m.consts.push(Const::Int32(1));

        let (f_main, b_ent) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
        let b_dead = add_block(&mut m, f_main);
        let b_live = add_block(&mut m, f_main);

        let v_taint = get_global(&mut m, b_ent, s_src);
        let v_cond = get_global(&mut m, b_ent, s_cond);
        let _ = push_op(
            &mut m,
            b_ent,
            Op::CondBranch {
                cond: v_cond,
                true_dest: b_dead,
                false_dest: b_live,
            },
            false,
        );
        link_norm(&mut m, b_ent, b_dead);
        link_norm(&mut m, b_ent, b_live);

        // `b_dead`: `v_taint` is DEAD! `arr.push(1); return 0;`
        let (_, v_arr1) = push_op(&mut m, b_dead, Op::AllocArray { shape: None }, true);
        let v_one_d = load_const(&mut m, b_dead, c_one);
        let (dead_push1_iid, _) = call_method(&mut m, b_dead, v_arr1, s_push, vec![v_one_d], true);
        let v_z1 = load_const(&mut m, b_dead, c_zero);
        let _ = push_op(&mut m, b_dead, Op::Return { value: Some(v_z1) }, false);

        // `b_live`: `v_taint` is LIVE! `sink_branch(v_taint); return 0;`
        let _ = call_sink(&mut m, b_live, s_sink, v_taint);
        let v_z2 = load_const(&mut m, b_live, c_zero);
        let _ = push_op(&mut m, b_live, Op::Return { value: Some(v_z2) }, false);

        let cfg = TaintConfig {
            alias_rung: 0,
            lifecycle_harness: false,
            sources: vec![SourceSpec::GlobalLoad {
                name: "SRC_BRANCH".to_owned(),
            }],
            sinks: vec![SinkSpec::Call {
                name: "sink_branch".to_owned(),
            }],
            ..TaintConfig::default()
        };
        let (dense, sparse) = assert_dense_vs_sparse_equiv(&m, &cfg);
        assert_eq!(sparse.hits.len(), 1);
        assert!(
            !dense
                .summaries_applied
                .iter()
                .any(|(iid, _)| *iid == dead_push1_iid),
            "dense mode must not apply summaries on dead branch: {:?}",
            dense.summaries_applied
        );
        assert_eq!(sparse.summaries_applied, dense.summaries_applied);
    }

    // Part (b2): Single-successor `LoadProp` (`*name != prop`) last-use kill of `Local(p_arg).[Named(secretProp)]`
    // before `dead_arr2.push(1)`!
    {
        let (mut m, cid) = mk_esm_module("Lwave42/SingleSuccLastUseStop;");
        let s_src = m.sym.intern("SRC_LASTUSE");
        let s_mk_unk = m.sym.intern("mkUnkCarrier");
        let s_cond = m.sym.intern("LASTUSE_COND");
        let s_push = m.sym.intern("push");
        let s_other = m.sym.intern("otherProp");
        let s_secret = m.sym.intern("secretProp");
        let s_sink = m.sym.intern("sink_lastuse");
        let c_one = m.consts.push(Const::Int32(1));

        let (f_helper, b_h_ent) = add_fn_in(
            &mut m,
            cid,
            "checkDeadAfterLastProp",
            FunctionKind::Function,
            4,
        );
        let p_arg = m.functions[f_helper.index()].params[3];
        let b_h_lastuse = add_block(&mut m, f_helper);
        let b_h_read_sec = add_block(&mut m, f_helper);
        let v_hc = get_global(&mut m, b_h_ent, s_cond);
        let _ = push_op(
            &mut m,
            b_h_ent,
            Op::CondBranch {
                cond: v_hc,
                true_dest: b_h_lastuse,
                false_dest: b_h_read_sec,
            },
            false,
        );
        link_norm(&mut m, b_h_ent, b_h_lastuse);
        link_norm(&mut m, b_h_ent, b_h_read_sec);

        // Single-successor chain in `b_h_lastuse`: `let y = p_arg.otherProp;` is the FINAL use of `p_arg`!
        let (_, v_y) = push_op(
            &mut m,
            b_h_lastuse,
            Op::LoadProp {
                object: p_arg,
                name: s_other,
            },
            true,
        );
        let (_, v_arr2) = push_op(&mut m, b_h_lastuse, Op::AllocArray { shape: None }, true);
        let v_one_h = load_const(&mut m, b_h_lastuse, c_one);
        let (dead_push2_iid, _) =
            call_method(&mut m, b_h_lastuse, v_arr2, s_push, vec![v_one_h], true);
        let _ = push_op(&mut m, b_h_lastuse, Op::Return { value: Some(v_y) }, false);

        // `b_h_read_sec`: reads `p_arg.secretProp -> sink_lastuse` so `Local(p_arg).[secretProp]` enters `f_helper`!
        let (_, v_sec) = push_op(
            &mut m,
            b_h_read_sec,
            Op::LoadProp {
                object: p_arg,
                name: s_secret,
            },
            true,
        );
        let _ = call_sink(&mut m, b_h_read_sec, s_sink, v_sec);
        let _ = push_op(&mut m, b_h_read_sec, Op::Return { value: None }, false);

        let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
        let v_taint = get_global(&mut m, b_main, s_src);
        let v_mk = get_global(&mut m, b_main, s_mk_unk);
        let (_, v_carrier) = push_op(
            &mut m,
            b_main,
            Op::Call {
                callee: v_mk,
                this: None,
                args: vec![v_taint],
                kind: CallKind::Direct,
            },
            true,
        );
        let (_, vf_h) = push_op(
            &mut m,
            b_main,
            Op::DefineFunc {
                body: f_helper,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 1,
            },
            true,
        );
        let _ = push_op(
            &mut m,
            b_main,
            Op::Call {
                callee: vf_h,
                this: None,
                args: vec![v_carrier],
                kind: CallKind::Direct,
            },
            true,
        );
        let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

        let mk_sum = Summary::new("mkUnkCarrier")
            .flow(
                Endpoint::Param(0),
                Endpoint::ReturnField(chain_of(&[FieldKey::Named(s_secret)])),
            )
            .exclusive();
        let cfg = TaintConfig {
            alias_rung: 0,
            lifecycle_harness: false,
            sources: vec![SourceSpec::GlobalLoad {
                name: "SRC_LASTUSE".to_owned(),
            }],
            sinks: vec![SinkSpec::Call {
                name: "sink_lastuse".to_owned(),
            }],
            extra_summaries: vec![("mkUnkCarrier".to_owned(), Some(1), mk_sum)],
            ..TaintConfig::default()
        };
        let (dense, sparse) = assert_dense_vs_sparse_equiv(&m, &cfg);
        assert_eq!(sparse.hits.len(), 1);
        assert!(
            !dense
                .summaries_applied
                .iter()
                .any(|(iid, _)| *iid == dead_push2_iid),
            "dense mode must kill Local(p_arg).[secretProp] at last-use LoadProp(otherProp): {:?}",
            dense.summaries_applied
        );
        assert_eq!(sparse.summaries_applied, dense.summaries_applied);
    }
}

/// 4(c): Method on `this` with 50 `this.otherProp` loads and stores where
/// `Local(this).[Named(secret)]` jumps directly across all 50 irrelevant property
/// accesses (`sparse.path_edges << dense.path_edges`), plus `0-CFA` `has_unknown`
/// depth-2 cycle widening (`context_collapse_threshold: Some(0)`).
#[test]
fn first_field_local_sparse_skips_50_other_prop_ops_and_0cfa_cycle_widens() {
    let (mut m, cid) = mk_esm_module("Lwave42/FirstFieldLocalAnd0Cfa;");
    let s_src = m.sym.intern("SRC_SECRET");
    let s_unk_factory = m.sym.intern("unknownExternalNode");
    let s_secret = m.sym.intern("secret");
    let s_other = m.sym.intern("otherProp");
    let s_next = m.sym.intern("next");
    let s_run = m.sym.intern("run50");
    let s_sink = m.sym.intern("sink_this_secret");
    let c_one = m.consts.push(Const::Int32(1));
    let shape = m.consts.push_object(Vec::new(), Vec::new());

    // Helper `ignoreParam(x)` that reads `x.otherProp` (never `secret`, never returns/escapes `x`):
    // verifies `can_callee_touch_param_prop(secret, ignoreParam, 0) == false`!
    let (f_ignore, b_ig) = add_fn_in(&mut m, cid, "ignoreParam", FunctionKind::Function, 4);
    let p_ig = m.functions[f_ignore.index()].params[3];
    let _ = push_op(
        &mut m,
        b_ig,
        Op::LoadProp {
            object: p_ig,
            name: s_other,
        },
        true,
    );
    let _ = push_op(&mut m, b_ig, Op::Return { value: None }, false);

    // `run50(this)` on an unknown-receiver object (`Rung 0` & `0-CFA` `has_unknown`):
    // executes 25 `this.otherProp` loads + 25 `this.otherProp = 1` stores, then reads `this.secret` -> `sink`.
    let (f_run, b_run) = add_fn_in(&mut m, cid, "run50", FunctionKind::Function, 3);
    let p_this = m.functions[f_run.index()].params[2];
    let v_one_r = load_const(&mut m, b_run, c_one);
    for step in 0..50u32 {
        if step.is_multiple_of(2) {
            let _ = push_op(
                &mut m,
                b_run,
                Op::LoadProp {
                    object: p_this,
                    name: s_other,
                },
                true,
            );
        } else {
            let _ = push_op(
                &mut m,
                b_run,
                Op::StoreProp {
                    object: p_this,
                    name: s_other,
                    value: v_one_r,
                },
                false,
            );
        }
    }
    let (_, v_sec) = push_op(
        &mut m,
        b_run,
        Op::LoadProp {
            object: p_this,
            name: s_secret,
        },
        true,
    );
    let _ = call_sink(&mut m, b_run, s_sink, v_sec);
    let _ = push_op(&mut m, b_run, Op::Return { value: None }, false);

    // `func_main_0`: creates `node = cond ? allocObj : unknownExternalNode()` so in `0-CFA` `node` has
    // BOTH a concrete site AND `has_unknown == true`, runs a cyclic loop `node.next = node`, passes `node`
    // to `ignoreParam(node)`, and calls `run50` on `node`!
    let (f_main, b_m) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let b_loop = add_block(&mut m, f_main);
    let b_exit = add_block(&mut m, f_main);

    let (_, v_concrete) = push_op(&mut m, b_m, Op::AllocObject { shape }, true);
    let v_ext_fn = get_global(&mut m, b_m, s_unk_factory);
    let (_, v_unk) = push_op(
        &mut m,
        b_m,
        Op::Call {
            callee: v_ext_fn,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    // Mix `v_concrete` and `v_unk` via a diamond / loop header Phi:
    let _ = push_op(&mut m, b_m, Op::Branch { dest: b_loop }, false);
    link_norm(&mut m, b_m, b_loop);

    let phi_iid = InstId::new(m.insts.len() as u32);
    let v_node = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Inst(phi_iid),
        ty: Ty::Any,
    });
    m.insts.push(Inst {
        op: Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: b_m,
                        kind: EdgeKind::Normal,
                    },
                    v_concrete,
                ),
                (
                    Edge {
                        from: b_loop,
                        kind: EdgeKind::Normal,
                    },
                    v_unk,
                ),
            ],
        },
        result: Some(v_node),
        block: b_loop,
        loc: None,
    });
    m.blocks[b_loop.index()].insts.push(phi_iid);

    let v_src_val = get_global(&mut m, b_loop, s_src);
    let _ = push_op(
        &mut m,
        b_loop,
        Op::StoreProp {
            object: v_node,
            name: s_secret,
            value: v_src_val,
        },
        false,
    );
    // Cyclic store on partly-unknown receiver: `node.next = node`!
    let _ = push_op(
        &mut m,
        b_loop,
        Op::StoreProp {
            object: v_node,
            name: s_next,
            value: v_node,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_loop,
        Op::CondBranch {
            cond: v_unk,
            true_dest: b_loop,
            false_dest: b_exit,
        },
        false,
    );
    link_norm(&mut m, b_loop, b_loop);
    link_norm(&mut m, b_loop, b_exit);

    let (_, vf_ig) = push_op(
        &mut m,
        b_exit,
        Op::DefineFunc {
            body: f_ignore,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_exit,
        Op::Call {
            callee: vf_ig,
            this: None,
            args: vec![v_node],
            kind: CallKind::Direct,
        },
        false,
    );
    let (_, vf_run) = push_op(
        &mut m,
        b_exit,
        Op::DefineFunc {
            body: f_run,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_exit,
        Op::Call {
            callee: vf_run,
            this: Some(v_node),
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(&mut m, b_exit, Op::Return { value: None }, false);
    let _ = s_run;

    for rung in [0u8, 2] {
        let cfg = TaintConfig {
            alias_rung: rung,
            max_field_chain: 5,
            lifecycle_harness: false,
            sources: vec![SourceSpec::GlobalLoad {
                name: "SRC_SECRET".to_owned(),
            }],
            sinks: vec![SinkSpec::Call {
                name: "sink_this_secret".to_owned(),
            }],
            ..TaintConfig::default()
        };
        let (dense, sparse) = assert_dense_vs_sparse_equiv(&m, &cfg);
        assert_eq!(sparse.hits.len(), 1);
        assert_eq!(sparse.summaries_applied, dense.summaries_applied);
        assert!(
            sparse.path_edges * 2 < dense.path_edges,
            "Local(this).[Named(secret)] must skip 50 this.otherProp ops at rung {rung}: sparse={} vs dense={}",
            sparse.path_edges,
            dense.path_edges
        );
    }

    // Explicitly verify `0-CFA` (`context_collapse_threshold: Some(0)`) widens cyclic chains to `len <= 2`
    // and gates `can_callee_touch_param_prop(secret, f_ignore, 0) == false`:
    let reg = SummaryRegistry::with_builtins();
    let cfg2 = TaintConfig {
        alias_rung: 2,
        max_field_chain: 5,
        lifecycle_harness: false,
        sources: vec![SourceSpec::GlobalLoad {
            name: "SRC_SECRET".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink_this_secret".to_owned(),
        }],
        ..TaintConfig::default()
    };
    let pta_0cfa = PtaConfig {
        context_collapse_threshold: Some(0),
        ..PtaConfig::default()
    };
    let (cg, links, prob) = build_rung2_problem(&m, &reg, &cfg2, pta_0cfa);
    assert!(!prob.can_callee_touch_param_prop(s_secret, f_ignore, 0));
    assert!(!prob.keep_param_field_to_exit(
        p_this,
        &TaintFact {
            base: TaintBase::Local(p_this),
            fields: chain_of(&[FieldKey::Named(s_secret)]),
        }
    ));
    let gap_g = crate::gap::GapCallGraph::new(&cg, prob.gap_edges());
    let res = erek_analysis::dataflow::ifds::IfdsSolver::new(
        &m,
        &prob,
        &gap_g,
        erek_analysis::dataflow::ifds::IfdsConfig {
            follow_returns_past_seeds: true,
            step_budget: None,
        },
    )
    .with_block_func(links.block_func_slice())
    .solve();
    for &(_, d2) in res.reached_node_facts() {
        if let Some(Fact::Taint(tf)) = res.fact_by_id(d2)
            && matches!(tf.base, TaintBase::Local(v) if v == v_node)
        {
            assert!(
                tf.fields.len() <= 2,
                "0-CFA partly-unknown cyclic store must widen Local(v_node) at depth 2, got {tf:?}"
            );
        }
    }
    let _ = PreparedModule::borrowed(&m, &cfg2);
}
