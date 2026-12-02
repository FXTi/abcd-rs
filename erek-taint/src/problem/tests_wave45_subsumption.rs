//! Wave 45 (`#99`, `N20`) unit tests:
//! 1. Wildcard projection & per-`pid` sticky-prefix subsumption (`ESCAPED_SITE_WILDCARD_ID`
//!    `.[AnyDynamic]` collapsing redundant `.[AnyDynamic, prop_i]` and `.[prop_i]`
//!    projections/deliveries across `copyAttrTo`-style dynamic copy loops while
//!    preserving 100% of sink hits, witness paths, and `<= 64`-func debug oracle);
//! 2. Synthetic slot preservation (`$lexN` capture slots and `#private` field symbols
//!    are never subsumed by `[AnyDynamic]`, preserving closure & private-field taint);
//! 3. Negative precision preservation (when `[AnyDynamic]` was NOT published,
//!    `[AnyDynamic, secret]` from `dst[dynKey] = src[dynKey]` is never widened to
//!    `[AnyDynamic]`: `dst["nested"].clean` stays clean while `dst["nested"].secret` hits);
//! 4. `cand_uc_bits` epoch invalidation & dynamic `UserCall` root reopening parity,
//!    plus `CallSparseInfo::reactive_mask` exactness across `@Watch`, `ForEach`,
//!    `StorageLink`, and `observeComponentCreation2`.

use std::borrow::Cow;
use std::rc::Rc;

use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::Rung2AliasOracle;
use erek_analysis::dataflow::heap::{FieldChain, FieldKey};
use erek_analysis::dataflow::ifds::FactId;
use erek_analysis::dataflow::pta::{PtaConfig, analyze_with_links_and_roots};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::module::{ClassData, EsModule};
use erek_ir::op::DefineClassData;
use erek_ir::ty::Ty;
use erek_ir::{
    Block, BlockId, CallKind, ClassId, Const, FuncId, FunctionData, FunctionKind, Inst, InstId,
    LexEnvKind, Modifiers, Module, Op, Sym, Value, ValueDef, ValueId,
};

use crate::driver::{
    SinkSpec, SourceSpec, TaintConfig, TaintReport, run_taint_with_sparse_for_test,
};
use crate::fact::{Fact, HeapKey, TaintBase, TaintFact};
use crate::names::ClassPropStores;
use crate::oracle::Oracle;
use crate::summary::SummaryRegistry;

use super::TaintProblem;
use super::channel::ESCAPED_SITE_WILDCARD_ID;
use super::channel_subsumption::{
    ChannelBaseKey, earliest_non_synthetic_tail_idx, is_sticky_subsumer_chain,
    is_wildcard_heap_base,
};
use super::lex_env::{PRIVATE_SYM_TAG, lex_slot_sym};
use super::sparse::{
    CALL_REACTIVE, REACTIVE_CHANNEL_READ, REACTIVE_CHANNEL_WRITE, REACTIVE_DECLARE_WATCH,
    REACTIVE_FOREACH_UPDATE, REACTIVE_WRAPPER_INIT_OR_RAW_OR_GET,
};

fn mk_esm_module(record_desc: &str) -> (Module, ClassId) {
    let mut m = Module::new();
    let d_rec = m.sym.intern(record_desc);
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
        fd.role = erek_ir::FuncRole::ModuleInit;
    } else if name == "__erek_lifecycle_harness__" {
        fd.role = erek_ir::FuncRole::SyntheticHarness;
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

fn build_rung2_problem<'m>(
    m: &'m Module,
    reg: &'m SummaryRegistry,
    cfg: &'m TaintConfig,
    harness_func: Option<FuncId>,
) -> TaintProblem<'m> {
    let links = ModuleLinkTable::build_with_harness(m, harness_func);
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
        harness_func,
        ..PtaConfig::default()
    };
    let (cg, tables, stats) =
        analyze_with_links_and_roots(m, &links, &base_cg, &pta_cfg, None).into_parts();
    let oracle = Oracle::rung2(Rung2AliasOracle::new(m, tables, stats));
    let cg_box = Box::leak(Box::new(cg));
    TaintProblem::new_with_indexed_and_reactive(
        m,
        Cow::Owned(links),
        prop_stores,
        cg_box,
        oracle,
        reg,
        cfg,
        harness_func,
        rm,
    )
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

/// Suite 1: Wildcard projection & per-`pid` sticky-prefix subsumption across
/// `copyAttrTo`-style dynamic copy loops (`ESCAPED_SITE_WILDCARD_ID.[AnyDynamic]`
/// subsuming `.[AnyDynamic, prop_i]` and `.[prop_i]`, plus universal sticky-tail
/// subsumption on `Global` channels).
#[test]
fn wildcard_sticky_prefix_subsumption_collapses_copy_attr_to_variants_with_exact_hits() {
    let (mut m, cid) = mk_esm_module("Lwave45/WildcardStickySubsumption;");
    let s_src = m.sym.intern("SRC_W45_WILD");
    let s_dyn_k = m.sym.intern("DYN_KEY_W45");
    let s_ext_host = m.sym.intern("extEscapeHost");
    let s_unk_src = m.sym.intern("extUnknownObj");
    let s_glob_chan = m.sym.intern("G_STICKY_CHAN");
    let s_sink_dyn = m.sym.intern("sink_w45_dyn");
    let s_sink_named = m.sym.intern("sink_w45_named");
    let shape = m.consts.push_object(Vec::new(), Vec::new());

    let mut props: Vec<Sym> = Vec::with_capacity(24);
    for i in 0..24 {
        props.push(m.sym.intern(&format!("attr_{i}")));
    }

    // `copyAttrTo(src, dst, k)`: `v = src[k]; dst[k] = v`
    let (f_copy, b_copy) = add_fn_in(&mut m, cid, "copyAttrTo", FunctionKind::Function, 6);
    let p_src = m.functions[f_copy.index()].params[3];
    let p_dst = m.functions[f_copy.index()].params[4];
    let p_key = m.functions[f_copy.index()].params[5];
    let (_, v_loaded) = push_op(
        &mut m,
        b_copy,
        Op::LoadPropDyn {
            object: p_src,
            key: p_key,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_copy,
        Op::StorePropDyn {
            object: p_dst,
            key: p_key,
            value: v_loaded,
        },
        false,
    );
    let _ = push_op(&mut m, b_copy, Op::Return { value: None }, false);

    // Publisher helper (`non-UserRoot` profile): allocates an object that host-escapes,
    // writes `[AnyDynamic]` via `StorePropDyn`, and also writes 24 `[AnyDynamic, attr_i]`
    // and `[attr_i]` variants before invoking `copyAttrTo`.
    let (f_pub, b_pub) = add_fn_in(&mut m, cid, "publish_escaped", FunctionKind::Function, 3);
    let v_taint = get_global(&mut m, b_pub, s_src);
    let v_key = get_global(&mut m, b_pub, s_dyn_k);
    let (s_esc, v_esc) = push_op(&mut m, b_pub, Op::AllocObject { shape }, true);
    let v_host = get_global(&mut m, b_pub, s_ext_host);
    let _ = push_op(
        &mut m,
        b_pub,
        Op::Call {
            callee: v_host,
            this: None,
            args: vec![v_esc],
            kind: CallKind::Direct,
        },
        false,
    );
    let (pub_iid, _) = push_op(
        &mut m,
        b_pub,
        Op::StorePropDyn {
            object: v_esc,
            key: v_key,
            value: v_taint,
        },
        false,
    );
    let (_, v_nested) = push_op(&mut m, b_pub, Op::AllocObject { shape }, true);
    for &p in &props {
        let _ = push_op(
            &mut m,
            b_pub,
            Op::StoreProp {
                object: v_nested,
                name: p,
                value: v_taint,
            },
            false,
        );
        let _ = push_op(
            &mut m,
            b_pub,
            Op::StoreProp {
                object: v_esc,
                name: p,
                value: v_taint,
            },
            false,
        );
    }
    let _ = push_op(
        &mut m,
        b_pub,
        Op::StorePropDyn {
            object: v_esc,
            key: v_key,
            value: v_nested,
        },
        false,
    );
    let (_, v_copy_fn) = push_op(
        &mut m,
        b_pub,
        Op::DefineFunc {
            body: f_copy,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 3,
        },
        true,
    );
    let v_u0 = get_global(&mut m, b_pub, s_unk_src);
    let _ = push_op(
        &mut m,
        b_pub,
        Op::Call {
            callee: v_copy_fn,
            this: None,
            args: vec![v_esc, v_esc, v_key],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_pub,
        Op::StoreGlobal {
            name: s_glob_chan,
            value: v_u0,
        },
        false,
    );
    let _ = push_op(&mut m, b_pub, Op::Return { value: None }, false);

    // Reader helper (`non-UserRoot` profile): reads unknown-escaped object via dynamic
    // and named loads and global `G_STICKY_CHAN` -> sinks.
    let (f_read, b_read) = add_fn_in(&mut m, cid, "read_escaped", FunctionKind::Function, 3);
    let v_unk_fn = get_global(&mut m, b_read, s_unk_src);
    let (_, v_unk_obj) = push_op(
        &mut m,
        b_read,
        Op::Call {
            callee: v_unk_fn,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let v_rk = get_global(&mut m, b_read, s_dyn_k);
    let (_, v_rdyn) = push_op(
        &mut m,
        b_read,
        Op::LoadPropDyn {
            object: v_unk_obj,
            key: v_rk,
        },
        true,
    );
    let _ = call_sink(&mut m, b_read, s_sink_dyn, v_rdyn);
    let (_, v_rnamed) = push_op(
        &mut m,
        b_read,
        Op::LoadProp {
            object: v_unk_obj,
            name: props[17],
        },
        true,
    );
    let _ = call_sink(&mut m, b_read, s_sink_named, v_rnamed);
    let v_g = get_global(&mut m, b_read, s_glob_chan);
    let (_, v_gp) = push_op(
        &mut m,
        b_read,
        Op::LoadProp {
            object: v_g,
            name: props[0],
        },
        true,
    );
    let _ = call_sink(&mut m, b_read, s_sink_named, v_gp);
    let _ = push_op(&mut m, b_read, Op::Return { value: None }, false);

    // Entry `func_main_0`: calls `publish_escaped()`, then `read_escaped()`.
    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, fn_pub) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_pub,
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
            callee: fn_pub,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        false,
    );
    let (_, fn_read) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_read,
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
            callee: fn_read,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "SRC_W45_WILD".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_w45_dyn".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_w45_named".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };

    let (dense_rep, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
    let (sparse_rep, _) = run_taint_with_sparse_for_test(&m, &cfg, true);
    let dense_sites: std::collections::BTreeSet<(&str, InstId, &str)> = dense_rep
        .hits
        .iter()
        .map(|h| (h.sink.as_str(), h.call, h.position.as_str()))
        .collect();
    let sparse_sites: std::collections::BTreeSet<(&str, InstId, &str)> = sparse_rep
        .hits
        .iter()
        .map(|h| (h.sink.as_str(), h.call, h.position.as_str()))
        .collect();
    assert_eq!(
        sparse_sites, dense_sites,
        "sink (name, call, position) set must match 100% between sparse and dense"
    );
    for h in &sparse_rep.hits {
        assert!(!h.path.is_empty(), "every hit must carry a witness path");
    }
    assert!(
        dense_rep.hits.len() > 24 && sparse_rep.hits.len() <= 4,
        "sticky wildcard subsumption must collapse redundant field-variant hits (dense={}, sparse={})",
        dense_rep.hits.len(),
        sparse_rep.hits.len()
    );
    assert!(
        sparse_rep.hits.iter().any(|h| h.sink == "sink_w45_dyn"),
        "expected sink_w45_dyn hit: {:?}",
        sparse_rep.hits
    );
    assert!(
        sparse_rep.hits.iter().any(|h| h.sink == "sink_w45_named"),
        "expected sink_w45_named hit: {:?}",
        sparse_rep.hits
    );

    // White-box verification of 1A (`StickyPrefixDelivery`) and 1B (`is_proj_*_subsumed`).
    let reg = SummaryRegistry::with_builtins();
    let prob = build_rung2_problem(&m, &reg, &cfg, None);
    assert!(is_wildcard_heap_base(ChannelBaseKey::HeapUnknown));
    assert!(is_wildcard_heap_base(ChannelBaseKey::HeapSite(
        ESCAPED_SITE_WILDCARD_ID
    )));
    assert!(!is_wildcard_heap_base(ChannelBaseKey::HeapSite(s_esc)));
    assert!(!is_wildcard_heap_base(ChannelBaseKey::Global(s_glob_chan)));

    let f_esc_any = Fact::of(TaintFact {
        base: TaintBase::Heap(HeapKey::weak(s_esc)),
        fields: chain_of(&[FieldKey::AnyDynamic]),
    });
    let pub_scope = prob
        .classify_global_publication_impl(&m, pub_iid, FactId(10), &f_esc_any)
        .expect("publish_escaped must have valid scope_key");

    // 1B: First projection of `(s_esc, [AnyDynamic])` emits `(ESCAPED_SITE_WILDCARD_ID, [AnyDynamic])`.
    let mut proj_out = Vec::new();
    prob.collect_global_channel_projections_impl(
        &m,
        pub_iid,
        pub_scope,
        FactId(10),
        &f_esc_any,
        &mut proj_out,
    );
    assert!(
        !proj_out.is_empty(),
        "initial [AnyDynamic] escaped site must project onto ESCAPED_SITE_WILDCARD_ID"
    );
    let (_, wild_scope) = proj_out[0];

    // All 24 `[AnyDynamic, attr_i]` and 24 `[attr_i]` variants at `pub_scope` are 100% subsumed!
    for (i, &p) in props.iter().enumerate() {
        let f_dyn_p = Fact::of(TaintFact {
            base: TaintBase::Heap(HeapKey::weak(s_esc)),
            fields: chain_of(&[FieldKey::AnyDynamic, FieldKey::Named(p)]),
        });
        let mut sub_proj = Vec::new();
        prob.collect_global_channel_projections_impl(
            &m,
            pub_iid,
            pub_scope,
            FactId(100 + i as u32),
            &f_dyn_p,
            &mut sub_proj,
        );
        assert!(
            sub_proj.is_empty(),
            "[AnyDynamic, attr_{i}] projection should be subsumed by [AnyDynamic]"
        );

        let f_named_p = Fact::of(TaintFact {
            base: TaintBase::Heap(HeapKey::weak(s_esc)),
            fields: chain_of(&[FieldKey::Named(p)]),
        });
        prob.collect_global_channel_projections_impl(
            &m,
            pub_iid,
            pub_scope,
            FactId(200 + i as u32),
            &f_named_p,
            &mut sub_proj,
        );
        assert!(
            sub_proj.is_empty(),
            "[attr_{i}] wildcard projection should be subsumed by [AnyDynamic]"
        );
    }

    // 1A: Deliver `(ESCAPED_SITE_WILDCARD_ID, [AnyDynamic])` once, then verify all
    // distinct `FactId`s for `[AnyDynamic, attr_i]` and `[attr_i]` deliver `0` readers!
    let f_wild_any = Fact::of(TaintFact {
        base: TaintBase::Heap(HeapKey::weak(ESCAPED_SITE_WILDCARD_ID)),
        fields: chain_of(&[FieldKey::AnyDynamic]),
    });
    let mut wild_readers = Vec::new();
    prob.collect_global_fact_readers_impl(
        &m,
        pub_iid,
        wild_scope,
        FactId(500),
        &f_wild_any,
        &mut wild_readers,
    );
    assert!(
        !wild_readers.is_empty(),
        "initial wildcard [AnyDynamic] delivery must find escaped readers"
    );

    for (i, &p) in props.iter().enumerate() {
        let f_wild_dyn_p = Fact::of(TaintFact {
            base: TaintBase::Heap(HeapKey::weak(ESCAPED_SITE_WILDCARD_ID)),
            fields: chain_of(&[FieldKey::AnyDynamic, FieldKey::Named(p)]),
        });
        let mut r_sub = Vec::new();
        prob.collect_global_fact_readers_impl(
            &m,
            pub_iid,
            wild_scope,
            FactId(600 + i as u32),
            &f_wild_dyn_p,
            &mut r_sub,
        );
        assert!(
            r_sub.is_empty(),
            "per-pid StickyPrefixDelivery must subsume wildcard [AnyDynamic, attr_{i}]"
        );

        let f_wild_named = Fact::of(TaintFact {
            base: TaintBase::Heap(HeapKey::weak(ESCAPED_SITE_WILDCARD_ID)),
            fields: chain_of(&[FieldKey::Named(p)]),
        });
        prob.collect_global_fact_readers_impl(
            &m,
            pub_iid,
            wild_scope,
            FactId(700 + i as u32),
            &f_wild_named,
            &mut r_sub,
        );
        assert!(
            r_sub.is_empty(),
            "per-pid StickyPrefixDelivery must subsume wildcard [attr_{i}]"
        );
    }

    // Universal rule on non-wildcard `Global` base: `[AnyDynamic]` subsumes
    // `[AnyDynamic, attr_0]`, while `[attr_0]` is NOT subsumed on non-wildcard bases.
    let f_g_any = Fact::of(TaintFact {
        base: TaintBase::Global(s_glob_chan),
        fields: chain_of(&[FieldKey::AnyDynamic]),
    });
    let g_scope = prob
        .classify_global_publication_impl(&m, pub_iid, FactId(800), &f_g_any)
        .expect("global pub scope");
    let mut g_readers = Vec::new();
    prob.collect_global_fact_readers_impl(
        &m,
        pub_iid,
        g_scope,
        FactId(800),
        &f_g_any,
        &mut g_readers,
    );
    assert!(!g_readers.is_empty());

    let f_g_dyn_p0 = Fact::of(TaintFact {
        base: TaintBase::Global(s_glob_chan),
        fields: chain_of(&[FieldKey::AnyDynamic, FieldKey::Named(props[0])]),
    });
    let mut g_sub_readers = Vec::new();
    prob.collect_global_fact_readers_impl(
        &m,
        pub_iid,
        g_scope,
        FactId(801),
        &f_g_dyn_p0,
        &mut g_sub_readers,
    );
    assert!(
        g_sub_readers.is_empty(),
        "Global(sym).[AnyDynamic, attr_0] must be subsumed by Global(sym).[AnyDynamic]"
    );

    let f_g_named_p0 = Fact::of(TaintFact {
        base: TaintBase::Global(s_glob_chan),
        fields: chain_of(&[FieldKey::Named(props[0])]),
    });
    let mut g_named_readers = Vec::new();
    prob.collect_global_fact_readers_impl(
        &m,
        pub_iid,
        g_scope,
        FactId(802),
        &f_g_named_p0,
        &mut g_named_readers,
    );
    assert!(
        !g_named_readers.is_empty(),
        "Global(sym).[attr_0] must NOT be subsumed on non-wildcard base"
    );
}

/// Suite 2: Synthetic slot preservation — `$lexN` (`NewLexEnv` capture slots) and
/// `#private` class-field symbols (`is_synthetic_slot_sym == true`) are NEVER subsumed
/// by `[AnyDynamic]`.
#[test]
fn synthetic_lex_and_private_slots_are_never_subsumed_by_sticky_any_dynamic() {
    let (mut m, cid) = mk_esm_module("Lwave45/SyntheticSlotPreservation;");
    let s_src = m.sym.intern("SRC_W45_SYNTH");
    let s_dyn_k = m.sym.intern("DYN_KEY_SYNTH");
    let s_ext = m.sym.intern("extEscapeSynth");
    let s_sink_lex = m.sym.intern("sink_w45_lex");
    let s_sink_priv = m.sym.intern("sink_w45_priv");
    let s_read_m = m.sym.intern("readPriv");
    let s_normal = m.sym.intern("publicProp");
    let shape = m.consts.push_object(Vec::new(), Vec::new());

    // Direct helper assertions on `earliest_non_synthetic_tail_idx`.
    let lex0 = FieldKey::Named(lex_slot_sym(0));
    let priv0 = FieldKey::Named(Sym::new(PRIVATE_SYM_TAG | 3));
    let pub_fk = FieldKey::Named(s_normal);
    assert_eq!(earliest_non_synthetic_tail_idx(&[lex0]), 1);
    assert_eq!(
        earliest_non_synthetic_tail_idx(&[FieldKey::AnyDynamic, lex0]),
        2
    );
    assert_eq!(earliest_non_synthetic_tail_idx(&[priv0]), 1);
    assert_eq!(
        earliest_non_synthetic_tail_idx(&[FieldKey::AnyDynamic, priv0]),
        2
    );
    assert_eq!(earliest_non_synthetic_tail_idx(&[lex0, pub_fk]), 1);
    assert_eq!(
        earliest_non_synthetic_tail_idx(&[FieldKey::AnyDynamic, pub_fk]),
        0
    );

    // Closure reading captured `$lex0` -> `sink_w45_lex`.
    let (f_cb, b_cb) = add_fn_in(&mut m, cid, "lex_cb", FunctionKind::Arrow, 3);
    let (_, v_cap) = push_op(
        &mut m,
        b_cb,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let _ = call_sink(&mut m, b_cb, s_sink_lex, v_cap);
    let _ = push_op(&mut m, b_cb, Op::Return { value: None }, false);

    // Class with `#private` slot 0: constructor stores tainted secret into `#priv` AND
    // also performs a dynamic `this[dynKey] = secret` store + host escape!
    let (f_ctor, b_ctor) = add_fn_in(&mut m, cid, "VaultCtor", FunctionKind::Constructor, 4);
    let p_this = m.functions[f_ctor.index()].params[2];
    let p_sec = m.functions[f_ctor.index()].params[3];
    let v_dk = get_global(&mut m, b_ctor, s_dyn_k);
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::StorePropDyn {
            object: p_this,
            key: v_dk,
            value: p_sec,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::StorePrivate {
            level: 0,
            slot: 0,
            obj: p_this,
            value: p_sec,
        },
        false,
    );
    let v_ext = get_global(&mut m, b_ctor, s_ext);
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::Call {
            callee: v_ext,
            this: None,
            args: vec![p_this],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::Return {
            value: Some(p_this),
        },
        false,
    );

    let (f_read_priv, b_rp) = add_fn_in(&mut m, cid, "readPriv", FunctionKind::Function, 3);
    let p_rp_this = m.functions[f_read_priv.index()].params[2];
    let (_, v_priv_val) = push_op(
        &mut m,
        b_rp,
        Op::LoadPrivate {
            level: 0,
            slot: 0,
            obj: p_rp_this,
        },
        true,
    );
    let _ = call_sink(&mut m, b_rp, s_sink_priv, v_priv_val);
    let _ = push_op(&mut m, b_rp, Op::Return { value: None }, false);

    // Helper runner executing `NewLexEnv` + `PutLexVar` + escaped dynamic store + class `#private`.
    let (f_run, b_run) = add_fn_in(&mut m, cid, "run_synth", FunctionKind::Function, 3);
    let _ = push_op(
        &mut m,
        b_run,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 2,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let v_taint = get_global(&mut m, b_run, s_src);
    let v_dk2 = get_global(&mut m, b_run, s_dyn_k);
    let (s_esc, v_esc) = push_op(&mut m, b_run, Op::AllocObject { shape }, true);
    let v_ext2 = get_global(&mut m, b_run, s_ext);
    let _ = push_op(
        &mut m,
        b_run,
        Op::Call {
            callee: v_ext2,
            this: None,
            args: vec![v_esc],
            kind: CallKind::Direct,
        },
        false,
    );
    let (pub_iid, _) = push_op(
        &mut m,
        b_run,
        Op::StorePropDyn {
            object: v_esc,
            key: v_dk2,
            value: v_taint,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_run,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: v_taint,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let (_, v_cb_fn) = push_op(
        &mut m,
        b_run,
        Op::DefineFunc {
            body: f_cb,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_run,
        Op::Call {
            callee: v_cb_fn,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        false,
    );

    let c_rm_n = m.consts.push(Const::String(s_read_m));
    let c_rm_r = m.consts.push(Const::method_ref(f_read_priv));
    let c_aff = m.consts.push(Const::Int32(2));
    let c_cnt1 = m.consts.push(Const::Int32(1));
    let members = m.consts.push_array(vec![c_rm_n, c_rm_r, c_aff, c_cnt1]);
    let (_, v_cls) = push_op(
        &mut m,
        b_run,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_ctor,
            heritage: None,
            members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    let (_, v_inst) = push_op(
        &mut m,
        b_run,
        Op::Call {
            callee: v_cls,
            this: None,
            args: vec![v_taint],
            kind: CallKind::New,
        },
        true,
    );
    let (_, v_rm) = push_op(
        &mut m,
        b_run,
        Op::LoadProp {
            object: v_inst,
            name: s_read_m,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_run,
        Op::Call {
            callee: v_rm,
            this: Some(v_inst),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        false,
    );
    let _ = push_op(&mut m, b_run, Op::Return { value: None }, false);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, fn_run) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_run,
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
            callee: fn_run,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "SRC_W45_SYNTH".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_w45_lex".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_w45_priv".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };

    let (_, sparse_rep) = assert_dense_vs_sparse_equiv(&m, &cfg);
    assert!(
        sparse_rep.hits.iter().any(|h| h.sink == "sink_w45_lex"),
        "$lex0 closure taint must survive alongside wildcard [AnyDynamic]: {:?}",
        sparse_rep.hits
    );
    assert!(
        sparse_rep.hits.iter().any(|h| h.sink == "sink_w45_priv"),
        "#private field taint must survive alongside wildcard [AnyDynamic]: {:?}",
        sparse_rep.hits
    );

    // White-box check: even after `(s_esc, [AnyDynamic])` is projected onto
    // `ESCAPED_SITE_WILDCARD_ID`, `is_proj_scope_subsumed` returns `false` for
    // `[lex0]`, `[AnyDynamic, lex0]`, `[priv0]`, and `[AnyDynamic, priv0]`.
    let reg = SummaryRegistry::with_builtins();
    let prob = build_rung2_problem(&m, &reg, &cfg, None);
    let f_any = Fact::of(TaintFact {
        base: TaintBase::Heap(HeapKey::weak(s_esc)),
        fields: chain_of(&[FieldKey::AnyDynamic]),
    });
    let pub_scope = prob
        .classify_global_publication_impl(&m, pub_iid, FactId(1), &f_any)
        .expect("pub_scope");
    let mut proj = Vec::new();
    prob.collect_global_channel_projections_impl(
        &m,
        pub_iid,
        pub_scope,
        FactId(1),
        &f_any,
        &mut proj,
    );
    assert!(!proj.is_empty());
    let (_, target_scope) = proj[0];

    let idx_b = prob.channel_observer_index.borrow();
    let idx = idx_b.as_ref().expect("observer index built");
    for synth_chain in [
        chain_of(&[lex0]),
        chain_of(&[FieldKey::AnyDynamic, lex0]),
        chain_of(&[priv0]),
        chain_of(&[FieldKey::AnyDynamic, priv0]),
    ] {
        assert!(
            !idx.is_proj_scope_subsumed(ESCAPED_SITE_WILDCARD_ID, &synth_chain, target_scope),
            "synthetic-slot tail {synth_chain:?} must NEVER be subsumed by [AnyDynamic]"
        );
    }
}

/// Suite 3: Negative precision preservation — when `[AnyDynamic]` was NOT published
/// (`src = { nested: { secret: taint(), clean: "ok" } }; dst[dynKey] = src[dynKey]`),
/// `[AnyDynamic, secret]` is NOT widened to `[AnyDynamic]`: `dst.nested.clean` stays
/// clean while `dst.nested.secret` hits the sink.
#[test]
fn non_sticky_tail_any_dynamic_secret_preserves_sibling_field_precision() {
    let (mut m, cid) = mk_esm_module("Lwave45/NegativePrecision;");
    let s_src = m.sym.intern("SRC_W45_PREC");
    let s_dyn_k = m.sym.intern("DYN_KEY_PREC");
    let s_nested = m.sym.intern("nested");
    let s_secret = m.sym.intern("secret");
    let s_clean = m.sym.intern("clean");
    let s_sink_secret = m.sym.intern("sink_w45_prec_secret");
    let s_sink_clean = m.sym.intern("sink_w45_prec_clean");
    let shape = m.consts.push_object(Vec::new(), Vec::new());
    let c_ok = m.consts.push(Const::String(m.sym.intern("ok")));

    let (f_pub, b_pub) = add_fn_in(&mut m, cid, "build_and_copy", FunctionKind::Function, 3);
    let v_taint = get_global(&mut m, b_pub, s_src);
    let (_, v_ok) = push_op(&mut m, b_pub, Op::LoadConst(c_ok), true);
    let (_, v_inner) = push_op(&mut m, b_pub, Op::AllocObject { shape }, true);
    let _ = push_op(
        &mut m,
        b_pub,
        Op::StoreProp {
            object: v_inner,
            name: s_secret,
            value: v_taint,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_pub,
        Op::StoreProp {
            object: v_inner,
            name: s_clean,
            value: v_ok,
        },
        false,
    );
    let (_, v_src_obj) = push_op(&mut m, b_pub, Op::AllocObject { shape }, true);
    let _ = push_op(
        &mut m,
        b_pub,
        Op::StoreProp {
            object: v_src_obj,
            name: s_nested,
            value: v_inner,
        },
        false,
    );
    let (s_dst, v_dst_obj) = push_op(&mut m, b_pub, Op::AllocObject { shape }, true);
    let v_dk = get_global(&mut m, b_pub, s_dyn_k);
    let (_, v_copied) = push_op(
        &mut m,
        b_pub,
        Op::LoadPropDyn {
            object: v_src_obj,
            key: v_dk,
        },
        true,
    );
    let (store_iid, _) = push_op(
        &mut m,
        b_pub,
        Op::StorePropDyn {
            object: v_dst_obj,
            key: v_dk,
            value: v_copied,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_pub,
        Op::Return {
            value: Some(v_dst_obj),
        },
        false,
    );

    let (f_cons, b_cons) = add_fn_in(&mut m, cid, "check_dst", FunctionKind::Function, 4);
    let p_dst = m.functions[f_cons.index()].params[3];
    let (_, v_n1) = push_op(
        &mut m,
        b_cons,
        Op::LoadProp {
            object: p_dst,
            name: s_nested,
        },
        true,
    );
    let (_, v_sec_out) = push_op(
        &mut m,
        b_cons,
        Op::LoadProp {
            object: v_n1,
            name: s_secret,
        },
        true,
    );
    let (_, v_clean_out) = push_op(
        &mut m,
        b_cons,
        Op::LoadProp {
            object: v_n1,
            name: s_clean,
        },
        true,
    );
    let _ = call_sink(&mut m, b_cons, s_sink_secret, v_sec_out);
    let _ = call_sink(&mut m, b_cons, s_sink_clean, v_clean_out);
    let _ = push_op(&mut m, b_cons, Op::Return { value: None }, false);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, fn_pub) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_pub,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (_, v_built) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: fn_pub,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, fn_cons) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_cons,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: fn_cons,
            this: None,
            args: vec![v_built],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "SRC_W45_PREC".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_w45_prec_secret".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_w45_prec_clean".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };

    let (_, sparse_rep) = assert_dense_vs_sparse_equiv(&m, &cfg);
    assert!(
        sparse_rep
            .hits
            .iter()
            .any(|h| h.sink == "sink_w45_prec_secret"),
        "dst.nested.secret must reach sink_w45_prec_secret: {:?}",
        sparse_rep.hits
    );
    assert!(
        !sparse_rep
            .hits
            .iter()
            .any(|h| h.sink == "sink_w45_prec_clean"),
        "dst.nested.clean must NOT be falsely tainted when [AnyDynamic] was never published: {:?}",
        sparse_rep.hits
    );

    // White-box check: `[AnyDynamic, secret]` is NOT a sticky subsumer chain and never
    // populates `sticky_bases` or `sticky_delivery`.
    let non_sticky = chain_of(&[FieldKey::AnyDynamic, FieldKey::Named(s_secret)]);
    assert!(!is_sticky_subsumer_chain(&non_sticky));
    assert!(is_sticky_subsumer_chain(&chain_of(&[FieldKey::AnyDynamic])));

    let reg = SummaryRegistry::with_builtins();
    let prob = build_rung2_problem(&m, &reg, &cfg, None);
    let f_dyn_sec = Fact::of(TaintFact {
        base: TaintBase::Heap(HeapKey::weak(s_dst)),
        fields: non_sticky,
    });
    let pub_scope = prob
        .classify_global_publication_impl(&m, store_iid, FactId(42), &f_dyn_sec)
        .expect("scope");
    let mut readers = Vec::new();
    prob.collect_global_fact_readers_impl(
        &m,
        store_iid,
        pub_scope,
        FactId(42),
        &f_dyn_sec,
        &mut readers,
    );
    let idx_b = prob.channel_observer_index.borrow();
    let idx = idx_b.as_ref().expect("observer index");
    assert!(
        idx.sticky_bases.borrow().is_empty() && idx.sticky_delivery.borrow().is_empty(),
        "[AnyDynamic, secret] must never register a sticky subsumer entry"
    );
}

/// Suite 4A: `cand_uc_bits` memoization, `tainted_uc_epoch` invalidation across
/// `note_tainted_call_entry` and `propagate_seeded_reader_order`, and dynamic
/// `UserCall` root reopening parity.
#[test]
fn cand_uc_bits_memoizes_per_epoch_and_invalidates_on_user_call_root_activation() {
    let (mut m, cid) = mk_esm_module("Lwave45/CandUcEpoch;");
    let s_src = m.sym.intern("SRC_W45_UC");
    let s_g1 = m.sym.intern("G_STEP1");
    let s_g2 = m.sym.intern("G_STEP2");
    let s_sink = m.sym.intern("sink_w45_uc");

    // `step1_pub()`: reads `SRC_W45_UC` and publishes `G_STEP1`.
    let (f_s1, b_s1) = add_fn_in(&mut m, cid, "step1_pub", FunctionKind::Function, 3);
    let v_src = get_global(&mut m, b_s1, s_src);
    let (s1_pub_iid, _) = push_op(
        &mut m,
        b_s1,
        Op::StoreGlobal {
            name: s_g1,
            value: v_src,
        },
        false,
    );
    let _ = push_op(&mut m, b_s1, Op::Return { value: None }, false);

    // `step2_bridge()`: initially untainted `UserCall` root; reads `G_STEP1`, stores `G_STEP2`,
    // and returns the tainted value so `func_main_0` forwards it as an arg to `step3_sink`.
    let (f_s2, b_s2) = add_fn_in(&mut m, cid, "step2_bridge", FunctionKind::Function, 3);
    let v_g1 = get_global(&mut m, b_s2, s_g1);
    let _ = push_op(
        &mut m,
        b_s2,
        Op::StoreGlobal {
            name: s_g2,
            value: v_g1,
        },
        false,
    );
    let _ = push_op(&mut m, b_s2, Op::Return { value: Some(v_g1) }, false);

    // `step3_sink(x)`: initially untainted `UserCall` root; reads both param `x` and `G_STEP2` -> sink.
    let (f_s3, b_s3) = add_fn_in(&mut m, cid, "step3_sink", FunctionKind::Function, 4);
    let p_x = m.functions[f_s3.index()].params[3];
    let v_g2 = get_global(&mut m, b_s3, s_g2);
    let _ = call_sink(&mut m, b_s3, s_sink, p_x);
    let _ = call_sink(&mut m, b_s3, s_sink, v_g2);
    let _ = push_op(&mut m, b_s3, Op::Return { value: None }, false);

    // Top-level decomposed `UserRoot` `func_main_0`: calls `step1_pub()`, `v = step2_bridge()`, `step3_sink(v)`.
    let (f_main, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, fn_s1) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_s1,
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
            callee: fn_s1,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        false,
    );
    let (_, fn_s2) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_s2,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (_, v_mid) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: fn_s2,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let (_, fn_s3) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_s3,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (call_s3_iid, _) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: fn_s3,
            this: None,
            args: vec![v_mid],
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "SRC_W45_UC".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink_w45_uc".to_owned(),
        }],
        ..TaintConfig::default()
    };

    let (_, sparse_rep) = assert_dense_vs_sparse_equiv(&m, &cfg);
    assert_eq!(
        sparse_rep.hits.len(),
        2,
        "both param and global channel hits in step3_sink must be found: {:?}",
        sparse_rep.hits
    );

    // White-box check of `cand_uc_memo` pointer reuse and `tainted_uc_epoch` bumps.
    let reg = SummaryRegistry::with_builtins();
    let prob = build_rung2_problem(&m, &reg, &cfg, None);
    let f_g1_fact = Fact::of(TaintFact {
        base: TaintBase::Global(s_g1),
        fields: FieldChain::new(),
    });
    let s1_scope = prob
        .classify_global_publication_impl(&m, s1_pub_iid, FactId(1), &f_g1_fact)
        .expect("s1 scope");

    let (epoch0, c0_count, s3_root_idx) = {
        let idx_b = prob.channel_observer_index.borrow();
        let idx = idx_b.as_ref().expect("observer index");
        assert!(
            idx.is_user_root_func.get(f_main.index()),
            "func_main_0 must be decomposed as a UserRoot"
        );
        let decoded = idx.decode_scope_key(s1_scope).expect("decoded");
        let epoch0 = idx.tainted_uc_epoch.get();
        assert_eq!(epoch0, 0);
        let rc1 = prob
            .resolve_cand_uc_set(idx, decoded, None)
            .expect("cand_uc set for step1_pub");
        let rc2 = prob
            .resolve_cand_uc_set(idx, decoded, None)
            .expect("memoized cand_uc set");
        assert!(
            Rc::ptr_eq(&rc1, &rc2),
            "second lookup at same epoch must hit cand_uc_memo"
        );
        assert_eq!(
            rc1.count, 2,
            "both step2_bridge and step3_sink UserCall roots are initially untainted"
        );
        let s3_r = *idx
            .user_call_root_by_inst
            .get(&call_s3_iid)
            .expect("step3 UserCall root");
        assert!(rc1.bits.get(s3_r as usize));
        (epoch0, rc1.count, s3_r)
    };

    // 1) `collect_global_fact_readers_impl` on `G_STEP1` seeds `step2_bridge`, bumping epoch `0 -> 1`
    //    inside `propagate_seeded_reader_order`!
    let mut r_out = Vec::new();
    prob.collect_global_fact_readers_impl(
        &m,
        s1_pub_iid,
        s1_scope,
        FactId(1),
        &f_g1_fact,
        &mut r_out,
    );
    assert!(!r_out.is_empty());
    let epoch1 = {
        let idx_b = prob.channel_observer_index.borrow();
        let idx = idx_b.as_ref().expect("observer index");
        let ep1 = idx.tainted_uc_epoch.get();
        assert_eq!(
            ep1,
            epoch0 + 1,
            "propagate_seeded_reader_order must bump tainted_uc_epoch"
        );
        let decoded = idx.decode_scope_key(s1_scope).expect("decoded");
        let rc_after = prob
            .resolve_cand_uc_set(idx, decoded, None)
            .expect("recomputed cand_uc set at epoch 1");
        assert_eq!(
            rc_after.count,
            c0_count - 1,
            "step2_bridge root is now tainted so untainted cand_uc count drops to 1"
        );
        assert!(rc_after.bits.get(s3_root_idx as usize));
        ep1
    };

    // 2) `note_tainted_call_entry(call_s3_iid)` marks `step3_sink` tainted, bumping epoch `1 -> 2`!
    prob.note_tainted_call_entry(call_s3_iid);
    {
        let idx_b = prob.channel_observer_index.borrow();
        let idx = idx_b.as_ref().expect("observer index");
        assert_eq!(
            idx.tainted_uc_epoch.get(),
            epoch1 + 1,
            "note_tainted_call_entry must bump tainted_uc_epoch"
        );
        let decoded = idx.decode_scope_key(s1_scope).expect("decoded");
        let rc_final = prob
            .resolve_cand_uc_set(idx, decoded, None)
            .expect("recomputed cand_uc set at epoch 2");
        assert_eq!(rc_final.count, 0);
        assert!(!rc_final.bits.get(s3_root_idx as usize));
    }
}

/// Suite 4B: `CallSparseInfo::reactive_mask` exactness across `@Watch` (`declareWatch`),
/// `ForEach` (`forEachUpdateFunction`), `StorageLink` (`GlobalStore.setAndLink`),
/// and `observeComponentCreation2` (`reactive_mask == 0` with zero `HashMap` probes).
#[test]
fn call_sparse_info_reactive_mask_classifies_watch_foreach_storagelink_and_render_closure() {
    let (mut m, cid) = mk_esm_module("Lwave45/ReactiveMask;");
    let s_src = m.sym.intern("SRC_W45_REACTIVE");
    let s_view_pu = m.sym.intern("BaseView");
    let s_create = m.sym.intern("create");
    let s_app_storage = m.sym.intern("GlobalStore");
    let s_set_and_link = m.sym.intern("setAndLink");
    let s_get = m.sym.intern("get");
    let s_decl_watch = m.sym.intern("declareWatch");
    let s_on_watch = m.sym.intern("onWatchProp");
    let s_initial_render = m.sym.intern("initialRender");
    let s_obs_comp2 = m.sym.intern("observeComponentCreation2");
    let s_foreach_upd = m.sym.intern("forEachUpdateFunction");
    let s_text = m.sym.intern("Text");
    let s_item = m.sym.intern("item");
    let s_arr_prop = m.sym.intern("items");
    let s_sink_watch = m.sym.intern("sink_w45_watch");
    let s_sink_foreach = m.sym.intern("sink_w45_foreach");
    let s_sink_storage = m.sym.intern("sink_w45_storage");
    let s_sink_render = m.sym.intern("sink_w45_render");

    let s_tok_key = m.sym.intern("w45_tok");
    let c_prop_item = m.consts.push(Const::String(s_item));
    let c_tok_key = m.consts.push(Const::String(s_tok_key));
    let c_elmt_0 = m.consts.push(Const::Int32(1));
    let c_idx_0 = m.consts.push(Const::Int32(0));
    let arr_shape = m.consts.push_array(Vec::new());

    // `@Watch` callback: `onWatchProp(propName)` reads `this.item` -> `sink_w45_watch`.
    let (f_watch, b_watch) = add_fn_in(&mut m, cid, "onWatchProp", FunctionKind::Function, 4);
    let p_w_this = m.functions[f_watch.index()].params[2];
    let (_, v_w_item) = push_op(
        &mut m,
        b_watch,
        Op::LoadProp {
            object: p_w_this,
            name: s_item,
        },
        true,
    );
    let _ = call_sink(&mut m, b_watch, s_sink_watch, v_w_item);
    let _ = push_op(&mut m, b_watch, Op::Return { value: None }, false);

    // `observeComponentCreation2` render closure: reads `SRC_W45_REACTIVE` -> `sink_w45_render`.
    let (f_rcb, b_rcb) = add_fn_in(&mut m, cid, "render_elmt_cb", FunctionKind::Arrow, 5);
    let v_rsrc = get_global(&mut m, b_rcb, s_src);
    let _ = call_sink(&mut m, b_rcb, s_sink_render, v_rsrc);
    let _ = push_op(&mut m, b_rcb, Op::Return { value: None }, false);

    // `ForEach` item generator `(item) => sink_w45_foreach(item)`.
    let (f_fe_gen, b_feg) = add_fn_in(&mut m, cid, "foreach_item_gen", FunctionKind::Arrow, 4);
    let p_fe_item = m.functions[f_fe_gen.index()].params[3];
    let _ = call_sink(&mut m, b_feg, s_sink_foreach, p_fe_item);
    let _ = push_op(&mut m, b_feg, Op::Return { value: None }, false);

    // `MaskView` constructor:
    // - sets `this.item = SRC_W45_REACTIVE` and `this.items = [SRC_W45_REACTIVE]`
    // - calls `this.declareWatch("item", this.onWatchProp)`
    // - calls `let h = GlobalStore.setAndLink("w45_tok", SRC_W45_REACTIVE); sink_w45_storage(h.get())`
    let (f_ctor, b_ctor) = add_fn_in(&mut m, cid, "MaskView", FunctionKind::Constructor, 3);
    let p_c_this = m.functions[f_ctor.index()].params[2];
    let v_sec = get_global(&mut m, b_ctor, s_src);
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::StoreProp {
            object: p_c_this,
            name: s_item,
            value: v_sec,
        },
        false,
    );
    let (_, v_arr) = push_op(
        &mut m,
        b_ctor,
        Op::AllocArray {
            shape: Some(arr_shape),
        },
        true,
    );
    let (_, v_zero) = push_op(&mut m, b_ctor, Op::LoadConst(c_idx_0), true);
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::StorePropDyn {
            object: v_arr,
            key: v_zero,
            value: v_sec,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::StoreProp {
            object: p_c_this,
            name: s_arr_prop,
            value: v_arr,
        },
        false,
    );

    let (_, v_prop_s) = push_op(&mut m, b_ctor, Op::LoadConst(c_prop_item), true);
    let (_, v_on_w) = push_op(
        &mut m,
        b_ctor,
        Op::LoadProp {
            object: p_c_this,
            name: s_on_watch,
        },
        true,
    );
    let (_, v_dw_fn) = push_op(
        &mut m,
        b_ctor,
        Op::LoadProp {
            object: p_c_this,
            name: s_decl_watch,
        },
        true,
    );
    let (watch_call_iid, _) = push_op(
        &mut m,
        b_ctor,
        Op::Call {
            callee: v_dw_fn,
            this: Some(p_c_this),
            args: vec![v_prop_s, v_on_w],
            kind: CallKind::Dynamic,
        },
        false,
    );

    let v_as = get_global(&mut m, b_ctor, s_app_storage);
    let (_, v_sal_fn) = push_op(
        &mut m,
        b_ctor,
        Op::LoadProp {
            object: v_as,
            name: s_set_and_link,
        },
        true,
    );
    let (_, v_tok_k) = push_op(&mut m, b_ctor, Op::LoadConst(c_tok_key), true);
    let (storage_link_iid, v_link_handle) = push_op(
        &mut m,
        b_ctor,
        Op::Call {
            callee: v_sal_fn,
            this: Some(v_as),
            args: vec![v_tok_k, v_sec],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (_, v_h_get_fn) = push_op(
        &mut m,
        b_ctor,
        Op::LoadProp {
            object: v_link_handle,
            name: s_get,
        },
        true,
    );
    let (h_get_iid, v_h_val) = push_op(
        &mut m,
        b_ctor,
        Op::Call {
            callee: v_h_get_fn,
            this: Some(v_link_handle),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        true,
    );
    let _ = call_sink(&mut m, b_ctor, s_sink_storage, v_h_val);
    let _ = push_op(&mut m, b_ctor, Op::Return { value: None }, false);

    // `initialRender`: calls `this.observeComponentCreation2(cb, Text)` and
    // `this.forEachUpdateFunction(elmtId, this.items, itemGen)`.
    let (f_render, b_ren) = add_fn_in(&mut m, cid, "initialRender", FunctionKind::Function, 3);
    let p_r_this = m.functions[f_render.index()].params[2];
    let (_, v_rcb) = push_op(
        &mut m,
        b_ren,
        Op::DefineFunc {
            body: f_rcb,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let v_text = get_global(&mut m, b_ren, s_text);
    let (_, v_obs2_fn) = push_op(
        &mut m,
        b_ren,
        Op::LoadProp {
            object: p_r_this,
            name: s_obs_comp2,
        },
        true,
    );
    let (obs2_call_iid, _) = push_op(
        &mut m,
        b_ren,
        Op::Call {
            callee: v_obs2_fn,
            this: Some(p_r_this),
            args: vec![v_rcb, v_text],
            kind: CallKind::Dynamic,
        },
        false,
    );

    let (_, v_elmt) = push_op(&mut m, b_ren, Op::LoadConst(c_elmt_0), true);
    let (_, v_items) = push_op(
        &mut m,
        b_ren,
        Op::LoadProp {
            object: p_r_this,
            name: s_arr_prop,
        },
        true,
    );
    let (_, v_feg) = push_op(
        &mut m,
        b_ren,
        Op::DefineFunc {
            body: f_fe_gen,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_fe_fn) = push_op(
        &mut m,
        b_ren,
        Op::LoadProp {
            object: p_r_this,
            name: s_foreach_upd,
        },
        true,
    );
    let (foreach_call_iid, _) = push_op(
        &mut m,
        b_ren,
        Op::Call {
            callee: v_fe_fn,
            this: Some(p_r_this),
            args: vec![v_elmt, v_items, v_feg],
            kind: CallKind::Dynamic,
        },
        false,
    );
    let _ = push_op(&mut m, b_ren, Op::Return { value: None }, false);

    // `func_main_0`: defines `MaskView extends BaseView` and calls `BaseView.create(new MaskView())`.
    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let v_vpu = get_global(&mut m, b_main, s_view_pu);
    let c_ow_n = m.consts.push(Const::String(s_on_watch));
    let c_ow_r = m.consts.push(Const::method_ref(f_watch));
    let c_ir_n = m.consts.push(Const::String(s_initial_render));
    let c_ir_r = m.consts.push(Const::method_ref(f_render));
    let c_aff = m.consts.push(Const::Int32(2));
    let c_cnt2 = m.consts.push(Const::Int32(2));
    let members = m
        .consts
        .push_array(vec![c_ow_n, c_ow_r, c_aff, c_ir_n, c_ir_r, c_aff, c_cnt2]);
    let (_, v_view_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_ctor,
            heritage: Some(v_vpu),
            members,
            member_attrs: Vec::new(),
            count: 2,
        })),
        true,
    );
    let (_, v_view_inst) = push_op(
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
    let (_, v_cr_fn) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_vpu,
            name: s_create,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_cr_fn,
            this: Some(v_vpu),
            args: vec![v_view_inst],
            kind: CallKind::Dynamic,
        },
        false,
    );
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let tok_chan =
        crate::reactive::channel_sym(crate::reactive::ChannelDomain::DOMAIN_0, s_tok_key);
    let model = crate::platform::test_support::TestHostModel::new()
        .with_reactive_model(move |_m, _links, rm| {
            use crate::platform::test_support::channel_wrapper_site;
            use erek_analysis::callgraph::reactive::{
                ChannelApiCall, DeclareWatchCall, ViewRenderCall,
            };
            rm.declare_watch_calls.insert(
                watch_call_iid,
                DeclareWatchCall {
                    recv: p_c_this,
                    cb: v_on_w,
                },
            );
            rm.wrapper_calls.insert(
                storage_link_iid,
                channel_wrapper_site(
                    f_ctor,
                    crate::reactive::ChannelDomain::DOMAIN_0,
                    Some(s_tok_key),
                    Some(v_sec),
                    true,
                ),
            );
            rm.channel_api_calls.insert(
                storage_link_iid,
                ChannelApiCall::Write {
                    domain: crate::reactive::ChannelDomain::DOMAIN_0,
                    key: Some(s_tok_key),
                    value: v_sec,
                },
            );
            rm.all_channel_writer_funcs[0] = Box::new([f_ctor]);
            rm.channel_writer_funcs_by_key[0].insert(s_tok_key, Box::new([f_ctor]));
            rm.channel_write_site_count[0] = 1;
            rm.view_render_calls.insert(
                obs2_call_iid,
                ViewRenderCall::ObserveComponent {
                    cb: v_rcb,
                    view_class: Some(v_text),
                },
            );
            rm.view_render_calls.insert(
                foreach_call_iid,
                ViewRenderCall::ForEachUpdate {
                    arr: v_items,
                    generators: Box::new([v_feg]),
                },
            );
        })
        .with_taint(move |_ctx, idx| {
            idx.wrapper_sites.insert(storage_link_iid);
            idx.wrapper_val_sites.insert(v_link_handle);
            idx.wrapper_init_args.insert(storage_link_iid, v_sec);
            idx.channel_handles.insert(
                storage_link_iid,
                crate::reactive::ChannelHandleInfo {
                    channel_sym: tok_chan,
                    is_two_way: true,
                },
            );
            idx.channel_read_calls.insert(storage_link_iid, tok_chan);
            idx.channel_write_calls
                .insert(storage_link_iid, vec![(tok_chan, v_sec)]);
            idx.channel_value_operands
                .push((tok_chan, storage_link_iid, v_sec));
            idx.handle_get_calls
                .insert(h_get_iid, vec![storage_link_iid]);
            idx.wrapper_get_calls.insert(h_get_iid, v_link_handle);
            idx.readable_wrapper_vals
                .insert(v_link_handle, vec![tok_chan]);
            idx.channel_global_readers.push((tok_chan, f_ctor));
        })
        .with_view_edges(move |_ctx, idx, gap_edges| {
            idx.declare_watch_calls.insert(
                watch_call_iid,
                crate::reactive::DeclareWatchInfo {
                    recv_this: p_c_this,
                    prop_arg: v_prop_s,
                    watch_funcs: vec![f_watch],
                },
            );
            idx.render_closure_calls.insert(
                obs2_call_iid,
                crate::reactive::RenderClosureInfo {
                    kind: crate::reactive::RenderClosureKind::ObserveComponent,
                    cb_funcs: vec![f_rcb],
                },
            );
            idx.foreach_update_calls.insert(
                foreach_call_iid,
                crate::reactive::ForEachUpdateInfo {
                    arr: v_items,
                    gen_funcs: vec![f_fe_gen],
                },
            );
            gap_edges.entry(watch_call_iid).or_default().push(f_watch);
            gap_edges.entry(obs2_call_iid).or_default().push(f_rcb);
            gap_edges
                .entry(foreach_call_iid)
                .or_default()
                .push(f_fe_gen);
        })
        .into_arc();

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "SRC_W45_REACTIVE".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_w45_watch".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_w45_foreach".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_w45_storage".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_w45_render".to_owned(),
            },
        ],
        platform_model: Some(model),
        ..TaintConfig::default()
    };

    let (_, sparse_rep) = assert_dense_vs_sparse_equiv(&m, &cfg);
    for expected in [
        "sink_w45_watch",
        "sink_w45_foreach",
        "sink_w45_storage",
        "sink_w45_render",
    ] {
        assert!(
            sparse_rep.hits.iter().any(|h| h.sink == expected),
            "expected reactive sink {expected} hit: {:?}",
            sparse_rep.hits
        );
    }

    // White-box check of `CallSparseInfo::reactive_mask` bits on the synthesized module.
    let prep = crate::driver::PreparedModule::borrowed(&m, &cfg);
    let aug = prep.module();
    let harness_fid = prep
        .harness()
        .and_then(|h| h.func)
        .expect("BaseView harness must synthesize");
    let reg = SummaryRegistry::with_builtins();
    let prob = build_rung2_problem(aug, &reg, &cfg, Some(harness_fid));
    prob.ensure_func_sparse_index(aug, f_ctor);
    prob.ensure_func_sparse_index(aug, f_render);

    let fidx_b = prob.func_sparse_index.borrow();
    let ctor_idx = fidx_b[f_ctor.index()]
        .as_ref()
        .expect("f_ctor sparse index");
    let watch_ci = ctor_idx
        .call_info
        .get(&watch_call_iid)
        .expect("declareWatch call_info");
    assert_ne!(watch_ci.flags & CALL_REACTIVE, 0);
    assert_eq!(watch_ci.reactive_mask, REACTIVE_DECLARE_WATCH);

    let sl_ci = ctor_idx
        .call_info
        .get(&storage_link_iid)
        .expect("GlobalStore.setAndLink call_info");
    assert_ne!(sl_ci.flags & CALL_REACTIVE, 0);
    assert_eq!(
        sl_ci.reactive_mask,
        REACTIVE_WRAPPER_INIT_OR_RAW_OR_GET | REACTIVE_CHANNEL_READ | REACTIVE_CHANNEL_WRITE
    );

    let ren_idx = fidx_b[f_render.index()]
        .as_ref()
        .expect("f_render sparse index");
    let obs2_ci = ren_idx
        .call_info
        .get(&obs2_call_iid)
        .expect("observeComponentCreation2 call_info");
    assert_ne!(obs2_ci.flags & CALL_REACTIVE, 0);
    assert_eq!(
        obs2_ci.reactive_mask, 0,
        "pure render closure observeComponentCreation2 must precompute reactive_mask == 0"
    );

    let fe_ci = ren_idx
        .call_info
        .get(&foreach_call_iid)
        .expect("forEachUpdateFunction call_info");
    assert_ne!(fe_ci.flags & CALL_REACTIVE, 0);
    assert_eq!(fe_ci.reactive_mask, REACTIVE_FOREACH_UPDATE);
}
