//! Wave 19 scaling & soundness regressions (`#97`, `#98`, `#99`):
//! - `native_identity` whole-value emission + ECMA-262 primitive-return flattening
//!   eliminating $O(|\text{Fields}|^k)$ phantom field-chain multiplication,
//! - Rung-2 `0-CFA` self-store subsumption (`rung2_store_self_subsumed`),
//! - Pre-indexed `channel_write_heap_sites_match` for `Heap(sites)` on context /
//!   storage channels (including witness path replay),
//! - `TAG_HEAP1_*` `sparse_fact_class` sharing for single-site `Heap` facts.

use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::heap::FieldKey;
use erek_analysis::dataflow::ifds::FactId;
use erek_ir::module::{ClassData, ClassRole, EsModule, FuncRole, ModuleRecord, ModuleRecordKind};
use erek_ir::op::{BinOp, DefineClassData, EnvBase};
use erek_ir::ty::Ty;
use erek_ir::{
    Block, BlockId, CallKind, ClassId, Const, ConstId, FuncId, FunctionData, FunctionKind, Inst,
    InstId, LitMethodKind, Modifiers, Module, Op, Sym, Value, ValueDef, ValueId,
};

use crate::driver::{
    SinkSpec, SourceSpec, TaintConfig, TaintReport, run_taint_with_sparse_for_test,
};
use crate::fact::{Fact, TaintBase, TaintFact};
use crate::oracle::Oracle;
use crate::summary::SummaryRegistry;

use super::TaintProblem;

fn mk_esm_module(desc: &str) -> (Module, ClassId) {
    let mut m = Module::new();
    let d_sym = m.sym.intern(desc);
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_sym, d_sym);
    c0.role = ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(ModuleRecord {
        name: d_sym,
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

fn emit_padding(m: &mut Module, bid: BlockId, c_one: ConstId, count: usize) {
    let mut acc = push_op(m, bid, Op::LoadConst(c_one), true).1;
    for i in 0..count {
        if i.is_multiple_of(3) {
            acc = push_op(m, bid, Op::Mov { src: acc }, true).1;
        } else {
            let one = push_op(m, bid, Op::LoadConst(c_one), true).1;
            acc = push_op(
                m,
                bid,
                Op::BinaryOp {
                    op: BinOp::Add,
                    lhs: acc,
                    rhs: one,
                },
                true,
            )
            .1;
        }
    }
}

fn assert_hits_equiv(dense: &TaintReport, sparse: &TaintReport) {
    assert_eq!(sparse.hits.len(), dense.hits.len());
    for (sh, dh) in sparse.hits.iter().zip(dense.hits.iter()) {
        assert_eq!(
            (&sh.sink, sh.call, sh.loc, &sh.position, &sh.fact),
            (&dh.sink, dh.call, dh.loc, &dh.position, &dh.fact),
        );
        assert!(!sh.path.is_empty());
        if dh.path.len() > 1 && sh.seed == dh.seed {
            assert_eq!(
                sh.path.first().map(|s| s.op.as_str()),
                dh.path.first().map(|s| s.op.as_str()),
            );
        }
        assert_eq!(sh.path.last(), dh.path.last());
    }
    for entry in &sparse.summaries_applied {
        assert!(dense.summaries_applied.contains(entry));
    }
    for (k, &sv) in &sparse.summary_hits {
        assert!(sv <= dense.summary_hits.get(k).copied().unwrap_or(0));
    }
    for (k, &sv) in &sparse.summary_misses {
        assert!(sv <= dense.summary_misses.get(k).copied().unwrap_or(0));
    }
}

/// Regression 1 (`#99`): Unmodeled `native_identity` method calls (`v = this.unknownMethod();
/// this.count = v; v2 = this.otherUnknown(); this.start = v2`) and ECMA-262 primitive
/// coercions (`this.path = String(raw); this.n = Number(raw)`) when `this` / `raw`
/// carries `[activeEnd]` taint must taint `this.count` / `this.start` / `this.path` / `this.n`
/// cleanly (`len == 1`) without generating phantom `[start, count, activeEnd]` chains,
/// while still catching downstream `sink(this.count)` and `sink(this.count.sub)`.
#[test]
fn native_identity_and_primitive_coercions_avoid_phantom_field_chain_multiplication() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/Wave19FieldChains;");
    let s_src = m.sym.intern("TAINT_ACTIVE_END");
    let s_init = m.sym.intern("initDataSource");
    let s_active_end = m.sym.intern("activeEnd");
    let s_count = m.sym.intern("count");
    let s_start = m.sym.intern("start");
    let s_path = m.sym.intern("path");
    let s_num = m.sym.intern("n");
    let s_sub = m.sym.intern("sub");
    let s_unk1 = m.sym.intern("unknownMethod");
    let s_unk2 = m.sym.intern("otherUnknown");
    let s_string = m.sym.intern("String");
    let s_number = m.sym.intern("Number");
    let s_sink_cnt = m.sym.intern("sink_count");
    let s_sink_sub = m.sym.intern("sink_count_sub");
    let s_sink_path = m.sym.intern("sink_path");
    let s_sink_num = m.sym.intern("sink_num");

    let (f_init, b_init) = add_fn_in(&mut m, cid, "initDataSource", FunctionKind::Function, 3);
    m.functions[f_init.index()].modifiers = Modifiers::PUBLIC;
    let v_this = m.functions[f_init.index()].params[2];
    let v_taint = get_global(&mut m, b_init, s_src);
    let _ = push_op(
        &mut m,
        b_init,
        Op::StoreProp {
            object: v_this,
            name: s_active_end,
            value: v_taint,
        },
        false,
    );

    // `v = this.unknownMethod(); this.count = v;`
    let (_, fn_u1) = push_op(
        &mut m,
        b_init,
        Op::LoadProp {
            object: v_this,
            name: s_unk1,
        },
        true,
    );
    let (_, v1) = push_op(
        &mut m,
        b_init,
        Op::Call {
            callee: fn_u1,
            this: Some(v_this),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_init,
        Op::StoreProp {
            object: v_this,
            name: s_count,
            value: v1,
        },
        false,
    );

    // `v2 = this.otherUnknown(); this.start = v2;`
    let (_, fn_u2) = push_op(
        &mut m,
        b_init,
        Op::LoadProp {
            object: v_this,
            name: s_unk2,
        },
        true,
    );
    let (_, v2) = push_op(
        &mut m,
        b_init,
        Op::Call {
            callee: fn_u2,
            this: Some(v_this),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_init,
        Op::StoreProp {
            object: v_this,
            name: s_start,
            value: v2,
        },
        false,
    );

    // `this.path = String(this); this.n = Number(this);`
    let fn_str = get_global(&mut m, b_init, s_string);
    let (_, v_str) = push_op(
        &mut m,
        b_init,
        Op::Call {
            callee: fn_str,
            this: None,
            args: vec![v_this],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_init,
        Op::StoreProp {
            object: v_this,
            name: s_path,
            value: v_str,
        },
        false,
    );

    let fn_num = get_global(&mut m, b_init, s_number);
    let (_, v_num) = push_op(
        &mut m,
        b_init,
        Op::Call {
            callee: fn_num,
            this: None,
            args: vec![v_this],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_init,
        Op::StoreProp {
            object: v_this,
            name: s_num,
            value: v_num,
        },
        false,
    );

    let (_, rd_cnt) = push_op(
        &mut m,
        b_init,
        Op::LoadProp {
            object: v_this,
            name: s_count,
        },
        true,
    );
    let _ = call_sink(&mut m, b_init, s_sink_cnt, rd_cnt);

    let (_, rd_sub) = push_op(
        &mut m,
        b_init,
        Op::LoadProp {
            object: rd_cnt,
            name: s_sub,
        },
        true,
    );
    let _ = call_sink(&mut m, b_init, s_sink_sub, rd_sub);

    let (_, rd_path) = push_op(
        &mut m,
        b_init,
        Op::LoadProp {
            object: v_this,
            name: s_path,
        },
        true,
    );
    let _ = call_sink(&mut m, b_init, s_sink_path, rd_path);

    let (_, rd_num) = push_op(
        &mut m,
        b_init,
        Op::LoadProp {
            object: v_this,
            name: s_num,
        },
        true,
    );
    let probe_iid = call_sink(&mut m, b_init, s_sink_num, rd_num);
    let _ = push_op(&mut m, b_init, Op::Return { value: None }, false);

    let c_shape = m.consts.push_object(Vec::new(), Vec::new());
    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_ds) = push_op(&mut m, b_main, Op::AllocObject { shape: c_shape }, true);
    let (_, v_init_fn) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_init,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::StoreProp {
            object: v_ds,
            name: s_init,
            value: v_init_fn,
        },
        false,
    );
    let (_, cal_init) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_ds,
            name: s_init,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: cal_init,
            this: Some(v_ds),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        false,
    );
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    for rung in [0u8, 1, 2] {
        let cfg = TaintConfig {
            sources: vec![SourceSpec::GlobalLoad {
                name: "TAINT_ACTIVE_END".to_owned(),
            }],
            sinks: vec![
                SinkSpec::Call {
                    name: "sink_count".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_count_sub".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_path".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_num".to_owned(),
                },
            ],
            alias_rung: rung,
            lifecycle_harness: false,
            ..TaintConfig::default()
        };
        let (dense, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
        let (sparse, sparse_res) = run_taint_with_sparse_for_test(&m, &cfg, true);
        assert_hits_equiv(&dense, &sparse);
        for expected in ["sink_count", "sink_count_sub", "sink_path", "sink_num"] {
            assert!(
                sparse.hits.iter().any(|h| h.sink == expected),
                "expected hit on {expected} at rung {rung}: {:?}",
                sparse.hits
            );
        }
        // No interned fact at `probe_iid` may carry a phantom chain of length >= 2!
        for fact in sparse_res.facts_at(probe_iid, &Fact::Zero) {
            if let Fact::Taint(tf) = fact {
                assert!(
                    tf.fields.elements().len() <= 1,
                    "unexpected multi-hop phantom chain at rung {rung}: {tf:?}"
                );
            }
        }
    }
}

/// Regression 2 (`#98`, `#99`): Rung-2 PTA self-store (`x.secret = TAINT; x.self = x;`)
/// fires `sink(x.self.secret)` and `sink(x)` soundly while avoiding cyclic
/// `[self, secret]` / `[self, self, secret]` chain multiplication.
#[test]
fn rung2_self_store_subsumes_redundant_cyclic_heap_chains_soundly() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/Wave19SelfStore;");
    let s_src = m.sym.intern("TAINT_SELF_SRC");
    let s_secret = m.sym.intern("secret");
    let s_self = m.sym.intern("selfRef");
    let s_sink_field = m.sym.intern("sink_self_secret");
    let s_sink_obj = m.sym.intern("sink_self_obj");
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_x) = push_op(&mut m, b_main, Op::AllocObject { shape: c_shape }, true);
    let v_taint = get_global(&mut m, b_main, s_src);
    let _ = push_op(
        &mut m,
        b_main,
        Op::StoreProp {
            object: v_x,
            name: s_secret,
            value: v_taint,
        },
        false,
    );
    // Repeated self-stores `x.selfRef = x; x.selfRef = x;`
    for _ in 0..3 {
        let _ = push_op(
            &mut m,
            b_main,
            Op::StoreProp {
                object: v_x,
                name: s_self,
                value: v_x,
            },
            false,
        );
    }
    let (_, v_s1) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_x,
            name: s_self,
        },
        true,
    );
    let (_, v_sec) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_s1,
            name: s_secret,
        },
        true,
    );
    let _ = call_sink(&mut m, b_main, s_sink_field, v_sec);
    let probe_iid = call_sink(&mut m, b_main, s_sink_obj, v_x);
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_SELF_SRC".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_self_secret".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_self_obj".to_owned(),
            },
        ],
        alias_rung: 2,
        lifecycle_harness: false,
        ..TaintConfig::default()
    };
    let (dense, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
    let (sparse, res) = run_taint_with_sparse_for_test(&m, &cfg, true);
    assert_hits_equiv(&dense, &sparse);
    assert!(sparse.hits.iter().any(|h| h.sink == "sink_self_secret"));
    assert!(sparse.hits.iter().any(|h| h.sink == "sink_self_obj"));
    for fact in res.facts_at(probe_iid, &Fact::Zero) {
        if let Fact::Taint(tf) = fact
            && matches!(tf.base, TaintBase::Heap(_))
        {
            assert!(
                !tf.fields.elements().contains(&FieldKey::Named(s_self)),
                "Rung-2 self-store must not re-wrap [selfRef, secret]: {tf:?}"
            );
        }
    }
}

/// Regression 3 & 4 (`#97`, `#99`):
/// - `Heap(sites)` objects written to `GlobalStore` / context channels match via pre-indexed
///   `channel_write_heap_sites_match` and reconstruct full witness paths without
///   materializing `raw_path_edges`;
/// - `TAG_HEAP1_*` `sparse_fact_class` groups single-site `Heap({s})` facts sharing
///   `(s, first_field)` while preserving 100% dense-vs-sparse equivalence.
#[test]
fn preindexed_channel_heap_writes_and_tag_heap1_sparse_classes_match_dense() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/pages/Wave19ChannelAndHeap1;");
    let s_viewpu = m.sym.intern("BaseView");
    let s_create = m.sym.intern("create");
    let s_app_storage = m.sym.intern("GlobalStore");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_set = m.sym.intern("set");
    let s_add_prov = m.sym.intern("addProvidedVar");
    let s_init_cons = m.sym.intern("initializeConsume");
    let s_obs_cls = m.sym.intern("StateCell");
    let s_about = m.sym.intern("aboutToAppear");
    let s_rerender = m.sym.intern("rerender");

    let s_shared = m.sym.intern("sharedBox");
    let s_bshared = m.sym.intern("__sharedBox");
    let s_store_key = m.sym.intern("wave19BoxKey");
    let s_tok = m.sym.intern("tok");
    let s_src_prov = m.sym.intern("SRC_PROV_HEAP");
    let s_src_store = m.sym.intern("SRC_STORE_HEAP");
    let s_sink_prov = m.sym.intern("sink_prov_heap");
    let s_sink_store = m.sym.intern("sink_store_heap");

    let c_one = m.consts.push(Const::Int32(1));
    let c_undef = m.consts.push(Const::Undefined);
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());
    let c_shared_str = m.consts.push(Const::String(s_shared));
    let c_store_str = m.consts.push(Const::String(s_store_key));

    // Parent BaseView: allocates `provBox` and `storeBox` in constructor/aboutToAppear,
    // stores them into context `"sharedBox"` and `GlobalStore.setOrCreate("wave19BoxKey", storeBox)`,
    // then mutates `provBox.tok` and `storeBox.tok` AFTER the channel write so channel
    // readers match via `TaintBase::Heap(sites)`!
    let (f_p_ctor, b_pc) = add_fn_in(&mut m, cid, "Parent_ctor", FunctionKind::Constructor, 3);
    let p_pc_this = m.functions[f_p_ctor.index()].params[2];
    let v_obs = get_global(&mut m, b_pc, s_obs_cls);
    let v_u0 = push_op(&mut m, b_pc, Op::LoadConst(c_undef), true).1;
    let (w_prov_iid, v_pw) = push_op(
        &mut m,
        b_pc,
        Op::Call {
            callee: v_obs,
            this: None,
            args: vec![v_u0, p_pc_this],
            kind: CallKind::New,
        },
        true,
    );
    let (p_store_sh_iid, _) = push_op(
        &mut m,
        b_pc,
        Op::StoreProp {
            object: p_pc_this,
            name: s_bshared,
            value: v_pw,
        },
        false,
    );
    let (_, fn_ap) = push_op(
        &mut m,
        b_pc,
        Op::LoadProp {
            object: p_pc_this,
            name: s_add_prov,
        },
        true,
    );
    let v_sn = push_op(&mut m, b_pc, Op::LoadConst(c_shared_str), true).1;
    let (add_prov_iid, _) = push_op(
        &mut m,
        b_pc,
        Op::Call {
            callee: fn_ap,
            this: Some(p_pc_this),
            args: vec![v_sn, v_pw],
            kind: CallKind::Dynamic,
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

    let (f_p_set, b_ps) = add_fn_in(&mut m, cid, "Parent_set_shared", FunctionKind::Setter, 4);
    let p_ps_this = m.functions[f_p_set.index()].params[2];
    let p_ps_val = m.functions[f_p_set.index()].params[3];
    let (_, v_psw) = push_op(
        &mut m,
        b_ps,
        Op::LoadProp {
            object: p_ps_this,
            name: s_bshared,
        },
        true,
    );
    let (_, fn_set) = push_op(
        &mut m,
        b_ps,
        Op::LoadProp {
            object: v_psw,
            name: s_set,
        },
        true,
    );
    let (ps_set_iid, _) = push_op(
        &mut m,
        b_ps,
        Op::Call {
            callee: fn_set,
            this: Some(v_psw),
            args: vec![p_ps_val],
            kind: CallKind::Dynamic,
        },
        false,
    );
    let _ = push_op(&mut m, b_ps, Op::Return { value: None }, false);

    let (f_p_ab, b_pa) = add_fn_in(
        &mut m,
        cid,
        "Parent_aboutToAppear",
        FunctionKind::Function,
        3,
    );
    let p_pa_this = m.functions[f_p_ab.index()].params[2];
    let (prov_box_site, v_prov_box) =
        push_op(&mut m, b_pa, Op::AllocObject { shape: c_shape }, true);
    let (pa_store_sh_iid, _) = push_op(
        &mut m,
        b_pa,
        Op::StoreProp {
            object: p_pa_this,
            name: s_shared,
            value: v_prov_box,
        },
        false,
    );
    // Post-write field mutation -> `Heap({prov_box_site}).[tok]`!
    emit_padding(&mut m, b_pa, c_one, 50);
    let v_tp = get_global(&mut m, b_pa, s_src_prov);
    let _ = push_op(
        &mut m,
        b_pa,
        Op::StoreProp {
            object: v_prov_box,
            name: s_tok,
            value: v_tp,
        },
        false,
    );

    let (_, v_store_box) = push_op(&mut m, b_pa, Op::AllocObject { shape: c_shape }, true);
    let v_as = get_global(&mut m, b_pa, s_app_storage);
    let (_, fn_soc) = push_op(
        &mut m,
        b_pa,
        Op::LoadProp {
            object: v_as,
            name: s_set_or_create,
        },
        true,
    );
    let v_sk = push_op(&mut m, b_pa, Op::LoadConst(c_store_str), true).1;
    let (soc_iid, _) = push_op(
        &mut m,
        b_pa,
        Op::Call {
            callee: fn_soc,
            this: Some(v_as),
            args: vec![v_sk, v_store_box],
            kind: CallKind::Dynamic,
        },
        false,
    );
    // Post-write field mutation -> `Heap({store_box_site}).[tok]`!
    emit_padding(&mut m, b_pa, c_one, 50);
    let v_ts = get_global(&mut m, b_pa, s_src_store);
    let _ = push_op(
        &mut m,
        b_pa,
        Op::StoreProp {
            object: v_store_box,
            name: s_tok,
            value: v_ts,
        },
        false,
    );
    let _ = push_op(&mut m, b_pa, Op::Return { value: None }, false);

    // Child BaseView reading consumed `"sharedBox".tok` and `GlobalStore.get("wave19BoxKey").tok`
    // across 70 padding instructions (`SparseJumpCache` + `TAG_HEAP1_NAMED` + `channel_fact_matches`).
    let (f_c_ctor, b_cc) = add_fn_in(&mut m, cid, "Child_ctor", FunctionKind::Constructor, 3);
    let p_cc_this = m.functions[f_c_ctor.index()].params[2];
    let v_cu = push_op(&mut m, b_cc, Op::LoadConst(c_undef), true).1;
    let v_csn = push_op(&mut m, b_cc, Op::LoadConst(c_shared_str), true).1;
    let (_, fn_ic) = push_op(
        &mut m,
        b_cc,
        Op::LoadProp {
            object: p_cc_this,
            name: s_init_cons,
        },
        true,
    );
    let (init_cons_iid, v_cw) = push_op(
        &mut m,
        b_cc,
        Op::Call {
            callee: fn_ic,
            this: Some(p_cc_this),
            args: vec![v_cu, v_csn],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_cc,
        Op::StoreProp {
            object: p_cc_this,
            name: s_bshared,
            value: v_cw,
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

    let (f_c_get, b_cg) = add_fn_in(&mut m, cid, "Child_get_shared", FunctionKind::Getter, 3);
    let p_cg_this = m.functions[f_c_get.index()].params[2];
    let (_, v_cgw) = push_op(
        &mut m,
        b_cg,
        Op::LoadProp {
            object: p_cg_this,
            name: s_bshared,
        },
        true,
    );
    let (_, fn_get_w) = push_op(
        &mut m,
        b_cg,
        Op::LoadProp {
            object: v_cgw,
            name: s_get,
        },
        true,
    );
    let (cg_get_iid, v_cgv) = push_op(
        &mut m,
        b_cg,
        Op::Call {
            callee: fn_get_w,
            this: Some(v_cgw),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        true,
    );
    let _ = push_op(&mut m, b_cg, Op::Return { value: Some(v_cgv) }, false);

    let (f_c_rr, b_crr) = add_fn_in(&mut m, cid, "Child_rerender", FunctionKind::Function, 3);
    let p_crr_this = m.functions[f_c_rr.index()].params[2];
    emit_padding(&mut m, b_crr, c_one, 70);
    let (_, v_cons_box) = push_op(
        &mut m,
        b_crr,
        Op::LoadProp {
            object: p_crr_this,
            name: s_shared,
        },
        true,
    );
    let (_, v_cons_tok) = push_op(
        &mut m,
        b_crr,
        Op::LoadProp {
            object: v_cons_box,
            name: s_tok,
        },
        true,
    );
    let _ = call_sink(&mut m, b_crr, s_sink_prov, v_cons_tok);

    let v_cas = get_global(&mut m, b_crr, s_app_storage);
    let (_, fn_as_get) = push_op(
        &mut m,
        b_crr,
        Op::LoadProp {
            object: v_cas,
            name: s_get,
        },
        true,
    );
    let v_csk = push_op(&mut m, b_crr, Op::LoadConst(c_store_str), true).1;
    let (get_store_iid, v_got_box) = push_op(
        &mut m,
        b_crr,
        Op::Call {
            callee: fn_as_get,
            this: Some(v_cas),
            args: vec![v_csk],
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (_, v_got_tok) = push_op(
        &mut m,
        b_crr,
        Op::LoadProp {
            object: v_got_box,
            name: s_tok,
        },
        true,
    );
    let _ = call_sink(&mut m, b_crr, s_sink_store, v_got_tok);
    let _ = push_op(&mut m, b_crr, Op::Return { value: None }, false);

    let c_sh_n = m.consts.push(Const::String(s_shared));
    let c_sh_s = m.consts.push(Const::MethodRef {
        func: f_p_set,
        kind: LitMethodKind::Setter,
    });
    let c_ab_n = m.consts.push(Const::String(s_about));
    let c_ab_m = m.consts.push(Const::method_ref(f_p_ab));
    let c_cnt2 = m.consts.push(Const::Int32(2));
    let p_members = m
        .consts
        .push_array(vec![c_sh_n, c_sh_s, c_ab_n, c_ab_m, c_cnt2]);

    let c_sh_g = m.consts.push(Const::MethodRef {
        func: f_c_get,
        kind: LitMethodKind::Getter,
    });
    let c_rr_n = m.consts.push(Const::String(s_rerender));
    let c_rr_m = m.consts.push(Const::method_ref(f_c_rr));
    let c_members = m
        .consts
        .push_array(vec![c_sh_n, c_sh_g, c_rr_n, c_rr_m, c_cnt2]);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let v_vp = get_global(&mut m, b_main, s_viewpu);
    let (_, fn_vp_create) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_vp,
            name: s_create,
        },
        true,
    );
    let (p_cls_iid, v_p_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_p_ctor,
            heritage: Some(v_vp),
            members: p_members,
            member_attrs: Vec::new(),
            count: 2,
        })),
        true,
    );
    let (_, v_p_inst) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_p_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: fn_vp_create,
            this: Some(v_vp),
            args: vec![v_p_inst],
            kind: CallKind::Dynamic,
        },
        false,
    );

    let (c_cls_iid, v_c_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_c_ctor,
            heritage: Some(v_vp),
            members: c_members,
            member_attrs: Vec::new(),
            count: 2,
        })),
        true,
    );
    let (_, v_c_inst) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_c_cls,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: fn_vp_create,
            this: Some(v_vp),
            args: vec![v_c_inst],
            kind: CallKind::Dynamic,
        },
        false,
    );
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    // Direct unit check on `TAG_HEAP1` class sharing for `(prov_box_site, first_field)`!
    let base_cg = CallGraph::build(&m);
    let reg = SummaryRegistry::with_builtins();
    let base_cfg = TaintConfig::default();
    let prob = TaintProblem::new(
        &m,
        &base_cg,
        Oracle::Rung0(erek_analysis::dataflow::heap::Rung0AliasOracle::new(&m)),
        &reg,
        &base_cfg,
    );
    let f_short = Fact::of(
        TaintFact {
            base: TaintBase::Heap(crate::fact::HeapKey::strong(prov_box_site)),
            fields: Default::default(),
        }
        .pushed(FieldKey::Named(s_tok), 5),
    );
    let f_long = Fact::of(
        TaintFact {
            base: TaintBase::Heap(crate::fact::HeapKey::strong(prov_box_site)),
            fields: Default::default(),
        }
        .pushed(FieldKey::Named(s_tok), 5)
        .pushed(FieldKey::Named(s_shared), 5),
    );
    let cls_short = prob.sparse_fact_class_impl(&m, f_c_rr, FactId(1), &f_short);
    let cls_long = prob.sparse_fact_class_impl(&m, f_c_rr, FactId(2), &f_long);
    assert!(
        cls_short.is_some() && cls_short == cls_long,
        "Heap1 facts sharing (site, first_field) must share sparse_fact_class: {cls_short:?} vs {cls_long:?}"
    );

    let ctx_sym = crate::reactive::context_sym(s_shared);
    let store_sym =
        crate::reactive::channel_sym(crate::reactive::ChannelDomain::DOMAIN_0, s_store_key);
    let model = crate::platform::test_support::TestHostModel::new()
        .with_reactive_model(move |_m, _links, rm| {
            use crate::platform::test_support::{consume_wrapper_site, observed_wrapper_site};
            use erek_analysis::callgraph::reactive::{ChannelApiCall, ContextProvideSite};
            rm.wrapper_calls
                .insert(w_prov_iid, observed_wrapper_site(f_p_ctor, Some(v_u0)));
            rm.wrapper_calls
                .insert(init_cons_iid, consume_wrapper_site(f_c_ctor, s_shared));
            let prov_site = ContextProvideSite {
                func: f_p_ctor,
                call_inst: add_prov_iid,
                alias: s_shared,
                value: v_pw,
            };
            rm.provide_calls_by_inst.insert(add_prov_iid, prov_site);
            rm.providers_by_alias
                .entry(s_shared)
                .or_default()
                .push(prov_site);
            rm.channel_api_calls.insert(
                soc_iid,
                ChannelApiCall::Write {
                    domain: crate::reactive::ChannelDomain::DOMAIN_0,
                    key: Some(s_store_key),
                    value: v_store_box,
                },
            );
            rm.channel_api_calls.insert(
                get_store_iid,
                ChannelApiCall::Read {
                    domain: crate::reactive::ChannelDomain::DOMAIN_0,
                    key: Some(s_store_key),
                },
            );
            rm.all_channel_writer_funcs[0] = Box::new([f_p_ab]);
            rm.channel_writer_funcs_by_key[0].insert(s_store_key, Box::new([f_p_ab]));
            rm.channel_write_site_count[0] = 1;
        })
        .with_taint(move |_ctx, idx| {
            idx.wrapper_sites.extend([w_prov_iid, init_cons_iid]);
            idx.wrapper_val_sites.extend([v_pw, v_cw, v_psw, v_cgw]);
            idx.wrapper_init_args.insert(w_prov_iid, v_u0);
            idx.wrapper_owner_props.insert(
                w_prov_iid,
                vec![
                    (p_store_sh_iid, p_pc_this, s_bshared),
                    (p_store_sh_iid, p_pc_this, s_shared),
                ],
            );
            idx.wrapper_get_calls.insert(cg_get_iid, v_cgw);
            idx.wrapper_set_calls.insert(ps_set_iid, (v_psw, p_ps_val));
            idx.bookkeeping_noop_calls.insert(add_prov_iid);
            for prop in [s_shared, s_bshared] {
                idx.writable_channel_props
                    .insert((cid, Some(p_cls_iid), prop), vec![ctx_sym]);
                idx.readable_channel_props
                    .insert((cid, Some(c_cls_iid), prop), vec![ctx_sym]);
            }
            idx.writable_wrapper_vals.insert(v_psw, vec![ctx_sym]);
            idx.readable_wrapper_vals.insert(v_cgw, vec![ctx_sym]);
            idx.context_provider_links
                .push((init_cons_iid, add_prov_iid, v_pw));
            idx.channel_write_calls
                .insert(add_prov_iid, vec![(ctx_sym, v_u0)]);
            idx.channel_value_operands
                .push((ctx_sym, add_prov_iid, v_u0));
            idx.channel_value_operands
                .push((ctx_sym, pa_store_sh_iid, v_prov_box));
            idx.channel_value_operands
                .push((ctx_sym, ps_set_iid, p_ps_val));
            idx.channel_global_readers.push((ctx_sym, f_c_get));
            idx.channel_global_readers.push((ctx_sym, f_c_rr));
            idx.channel_write_calls
                .insert(soc_iid, vec![(store_sym, v_store_box)]);
            idx.channel_value_operands
                .push((store_sym, soc_iid, v_store_box));
            idx.channel_read_calls.insert(get_store_iid, store_sym);
            idx.channel_global_readers.push((store_sym, f_c_rr));
        })
        .into_arc();

    for rung in [1u8, 2] {
        let cfg = TaintConfig {
            sources: vec![
                SourceSpec::GlobalLoad {
                    name: "SRC_PROV_HEAP".to_owned(),
                },
                SourceSpec::GlobalLoad {
                    name: "SRC_STORE_HEAP".to_owned(),
                },
            ],
            sinks: vec![
                SinkSpec::Call {
                    name: "sink_prov_heap".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_store_heap".to_owned(),
                },
            ],
            alias_rung: rung,
            lifecycle_harness: true,
            platform_model: Some(std::sync::Arc::clone(&model)),
            ..TaintConfig::default()
        };
        let (dense, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
        let (sparse, _) = run_taint_with_sparse_for_test(&m, &cfg, true);
        assert_hits_equiv(&dense, &sparse);
        assert!(
            sparse
                .hits
                .iter()
                .any(|h| h.sink == "sink_prov_heap" && !h.path.is_empty())
        );
        assert!(
            sparse
                .hits
                .iter()
                .any(|h| h.sink == "sink_store_heap" && !h.path.is_empty())
        );
        assert!(sparse.path_edges < dense.path_edges);
    }
}

/// Wave 20 Test 1 (`#99`): Non-variadic `callee` fast-path + variadic `CopyRestArgs` /
/// `GetUnmappedArgs` soundness on `Heap(site)` excess arguments + `O(1)` bitset memo
/// parity for `cannot_be_user_heap_site` vs `cannot_be_user_heap_site_uncached`.
#[test]
fn call_flow_variadic_fast_path_and_non_heap_bitset_memo_parity() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/Wave20VariadicAndNonHeapMemo;");
    let s_src = m.sym.intern("TAINT_VAR_SRC");
    let s_tok = m.sym.intern("tok");
    let s_str = m.sym.intern("String");
    let s_num = m.sym.intern("Number");
    let s_sink_rest = m.sym.intern("sink_rest");
    let s_sink_unmapped = m.sym.intern("sink_unmapped");
    let s_sink_plain = m.sym.intern("sink_plain_clean");

    let c_zero = m.consts.push(Const::Int32(0));
    let c_one = m.consts.push(Const::Int32(1));
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());

    // 1. Non-variadic callee: ignores excess `args[1]` (`Heap(box).[tok]`), returns `p0`.
    let (f_plain, b_plain) = add_fn_in(&mut m, cid, "plain_callee", FunctionKind::Function, 4);
    let p_plain_0 = m.functions[f_plain.index()].params[3];
    let _ = push_op(
        &mut m,
        b_plain,
        Op::Return {
            value: Some(p_plain_0),
        },
        false,
    );

    // 2. `CopyRestArgs { start_index: 1 }` callee: reads `rest[0].tok` -> `sink_rest`.
    let (f_rest, b_rest) = add_fn_in(&mut m, cid, "rest_callee", FunctionKind::Function, 4);
    let (_, v_rest) = push_op(&mut m, b_rest, Op::CopyRestArgs { start_index: 1 }, true);
    let v_idx0 = push_op(&mut m, b_rest, Op::LoadConst(c_zero), true).1;
    let (_, v_r0) = push_op(
        &mut m,
        b_rest,
        Op::LoadPropIdx {
            object: v_rest,
            index: v_idx0,
        },
        true,
    );
    let (_, v_rtok) = push_op(
        &mut m,
        b_rest,
        Op::LoadProp {
            object: v_r0,
            name: s_tok,
        },
        true,
    );
    let _ = call_sink(&mut m, b_rest, s_sink_rest, v_rtok);
    let _ = push_op(&mut m, b_rest, Op::Return { value: None }, false);

    // 3. `GetUnmappedArgs` callee: reads `arguments[1].tok` -> `sink_unmapped`.
    let (f_unmap, b_unmap) = add_fn_in(&mut m, cid, "unmap_callee", FunctionKind::Function, 3);
    let (_, v_uargs) = push_op(&mut m, b_unmap, Op::GetUnmappedArgs, true);
    let v_idx1 = push_op(&mut m, b_unmap, Op::LoadConst(c_one), true).1;
    let (_, v_u1) = push_op(
        &mut m,
        b_unmap,
        Op::LoadPropIdx {
            object: v_uargs,
            index: v_idx1,
        },
        true,
    );
    let (_, v_utok) = push_op(
        &mut m,
        b_unmap,
        Op::LoadProp {
            object: v_u1,
            name: s_tok,
        },
        true,
    );
    let _ = call_sink(&mut m, b_unmap, s_sink_unmapped, v_utok);
    let _ = push_op(&mut m, b_unmap, Op::Return { value: None }, false);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_box) = push_op(&mut m, b_main, Op::AllocObject { shape: c_shape }, true);
    let v_t = get_global(&mut m, b_main, s_src);
    let _ = push_op(
        &mut m,
        b_main,
        Op::StoreProp {
            object: v_box,
            name: s_tok,
            value: v_t,
        },
        false,
    );
    let v_c0 = push_op(&mut m, b_main, Op::LoadConst(c_zero), true).1;
    let v_c1 = push_op(&mut m, b_main, Op::LoadConst(c_one), true).1;
    let (_, v_sum) = push_op(
        &mut m,
        b_main,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: v_c0,
            rhs: v_c1,
        },
        true,
    );
    let fn_s = get_global(&mut m, b_main, s_str);
    let (_, v_coerced_s) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: fn_s,
            this: None,
            args: vec![v_sum],
            kind: CallKind::Direct,
        },
        true,
    );
    let fn_n = get_global(&mut m, b_main, s_num);
    let (_, v_coerced_n) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: fn_n,
            this: None,
            args: vec![v_coerced_s],
            kind: CallKind::Direct,
        },
        true,
    );

    let (_, vf_plain) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_plain,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );
    let (_, v_plain_out) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_plain,
            this: None,
            args: vec![v_coerced_n, v_box],
            kind: CallKind::Direct,
        },
        true,
    );
    let _ = call_sink(&mut m, b_main, s_sink_plain, v_plain_out);

    for var_fn in [f_rest, f_unmap] {
        let (_, vf) = push_op(
            &mut m,
            b_main,
            Op::DefineFunc {
                body: var_fn,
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
                callee: vf,
                this: None,
                args: vec![v_c0, v_box],
                kind: CallKind::Direct,
            },
            false,
        );
    }
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    // Direct check on `cannot_be_user_heap_site` cold miss + warm bitset hit across all values.
    let base_cg = CallGraph::build(&m);
    let reg = SummaryRegistry::with_builtins();
    let base_cfg = TaintConfig::default();
    let prob = TaintProblem::new(
        &m,
        &base_cg,
        Oracle::Rung0(erek_analysis::dataflow::heap::Rung0AliasOracle::new(&m)),
        &reg,
        &base_cfg,
    );
    for raw in 0..m.values.len() {
        let vid = ValueId::new(raw as u32);
        let uncached = prob.cannot_be_user_heap_site_uncached(vid);
        let cold = prob.cannot_be_user_heap_site(vid);
        let warm = prob.cannot_be_user_heap_site(vid);
        assert_eq!(cold, uncached, "cold bitset mismatch on {vid:?}");
        assert_eq!(warm, uncached, "warm bitset mismatch on {vid:?}");
    }
    assert!(!prob.cannot_be_user_heap_site(v_box));
    assert!(prob.cannot_be_user_heap_site(v_coerced_s));
    assert!(prob.cannot_be_user_heap_site(v_coerced_n));
    assert!(prob.cannot_be_user_heap_site(v_sum));

    for rung in [0u8, 1, 2] {
        let cfg = TaintConfig {
            sources: vec![SourceSpec::GlobalLoad {
                name: "TAINT_VAR_SRC".to_owned(),
            }],
            sinks: vec![
                SinkSpec::Call {
                    name: "sink_rest".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_unmapped".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_plain_clean".to_owned(),
                },
            ],
            alias_rung: rung,
            lifecycle_harness: false,
            ..TaintConfig::default()
        };
        let (dense, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
        let (sparse, _) = run_taint_with_sparse_for_test(&m, &cfg, true);
        assert_hits_equiv(&dense, &sparse);
        assert!(sparse.hits.iter().any(|h| h.sink == "sink_rest"));
        assert!(sparse.hits.iter().any(|h| h.sink == "sink_unmapped"));
        assert!(!sparse.hits.iter().any(|h| h.sink == "sink_plain_clean"));
    }
}

/// Wave 20 Test 2 (`#98`, `#99`): `#notifyDataLoaded` mixed `Phi(extArg.newPageData, new PageData())`
/// (`has_unknown == true`, `known_sites_ignoring_unknown == Some(_)`) suppresses phantom
/// `[pageData, pageData, activeStart]` chains via `rung2_store_self_subsumed` while
/// preserving both `sink(this.pageData.activeStart)` AND `Local(extArg)` taint flow!
#[test]
fn rung2_notify_data_loaded_mixed_phi_unknown_and_known_self_store_subsumption() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/Wave20NotifyDataLoaded;");
    let s_src_page = m.sym.intern("TAINT_PAGE_START");
    let s_cond = m.sym.intern("COND_FLAG");
    let s_page_data = m.sym.intern("pageData");
    let s_new_pd = m.sym.intern("newPageData");
    let s_active_start = m.sym.intern("activeStart");
    let s_ext_tok = m.sym.intern("extToken");
    let s_notify = m.sym.intern("notifyDataLoaded");
    let s_sink_start = m.sym.intern("sink_active_start");
    let s_sink_ext = m.sym.intern("sink_ext_page");

    let c_shape = m.consts.push_object(Vec::new(), Vec::new());

    // `notifyDataLoaded(this, extArg)`:
    //   `phi_val = cond ? extArg.newPageData : this; this.pageData = phi_val;`
    let (f_notify, b_ent) = add_fn_in(&mut m, cid, "notifyDataLoaded", FunctionKind::Function, 4);
    let p_this = m.functions[f_notify.index()].params[2];
    let p_ext = m.functions[f_notify.index()].params[3];
    let b_left = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.functions[f_notify.index()].blocks.push(b_left);
    let b_right = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.functions[f_notify.index()].blocks.push(b_right);
    let b_join = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.functions[f_notify.index()].blocks.push(b_join);

    let v_cond = get_global(&mut m, b_ent, s_cond);
    let _ = push_op(
        &mut m,
        b_ent,
        Op::CondBranch {
            cond: v_cond,
            true_dest: b_left,
            false_dest: b_right,
        },
        false,
    );
    m.blocks[b_left.index()].preds.push(erek_ir::Edge {
        from: b_ent,
        kind: erek_ir::EdgeKind::Normal,
    });
    m.blocks[b_right.index()].preds.push(erek_ir::Edge {
        from: b_ent,
        kind: erek_ir::EdgeKind::Normal,
    });

    let (_, v_ext_pd) = push_op(
        &mut m,
        b_left,
        Op::LoadProp {
            object: p_ext,
            name: s_new_pd,
        },
        true,
    );
    let _ = push_op(&mut m, b_left, Op::Branch { dest: b_join }, false);
    m.blocks[b_join.index()].preds.push(erek_ir::Edge {
        from: b_left,
        kind: erek_ir::EdgeKind::Normal,
    });

    let (_, v_fresh_pd) = push_op(&mut m, b_right, Op::AllocObject { shape: c_shape }, true);
    let v_tp = get_global(&mut m, b_right, s_src_page);
    let _ = push_op(
        &mut m,
        b_right,
        Op::StoreProp {
            object: v_fresh_pd,
            name: s_active_start,
            value: v_tp,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_right,
        Op::StoreProp {
            object: p_this,
            name: s_page_data,
            value: v_fresh_pd,
        },
        false,
    );
    let _ = push_op(&mut m, b_right, Op::Branch { dest: b_join }, false);
    m.blocks[b_join.index()].preds.push(erek_ir::Edge {
        from: b_right,
        kind: erek_ir::EdgeKind::Normal,
    });

    let (_, v_phi) = push_op(
        &mut m,
        b_join,
        Op::Phi {
            entries: vec![
                (
                    erek_ir::Edge {
                        from: b_left,
                        kind: erek_ir::EdgeKind::Normal,
                    },
                    v_ext_pd,
                ),
                (
                    erek_ir::Edge {
                        from: b_right,
                        kind: erek_ir::EdgeKind::Normal,
                    },
                    p_this,
                ),
            ],
        },
        true,
    );
    // Repeated `this.pageData = phi_val` where `pts(phi_val)` includes `pts(p_this)` AND `has_unknown == true`!
    for _ in 0..2 {
        let _ = push_op(
            &mut m,
            b_join,
            Op::StoreProp {
                object: p_this,
                name: s_page_data,
                value: v_phi,
            },
            false,
        );
    }
    let (_, v_rd_pd) = push_op(
        &mut m,
        b_join,
        Op::LoadProp {
            object: p_this,
            name: s_page_data,
        },
        true,
    );
    let (_, v_rd_start) = push_op(
        &mut m,
        b_join,
        Op::LoadProp {
            object: v_rd_pd,
            name: s_active_start,
        },
        true,
    );
    let _ = call_sink(&mut m, b_join, s_sink_start, v_rd_start);
    let (_, v_rd_ext_tok) = push_op(
        &mut m,
        b_join,
        Op::LoadProp {
            object: v_rd_pd,
            name: s_ext_tok,
        },
        true,
    );
    let probe_iid = call_sink(&mut m, b_join, s_sink_ext, v_rd_ext_tok);
    let _ = push_op(&mut m, b_join, Op::Return { value: None }, false);

    // `MediaDataSource` class (`DefineClass` + `CallKind::New`, matching `modules.abc`):
    let (f_ds_ctor, b_ds_ctor) =
        add_fn_in(&mut m, cid, "MediaDataSource", FunctionKind::Constructor, 3);
    let p_ctor_this = m.functions[f_ds_ctor.index()].params[2];
    let _ = push_op(
        &mut m,
        b_ds_ctor,
        Op::Return {
            value: Some(p_ctor_this),
        },
        false,
    );
    let c_notify_n = m.consts.push(Const::String(s_notify));
    let c_notify_m = m.consts.push(Const::method_ref(f_notify));
    let c_cnt1 = m.consts.push(Const::Int32(1));
    let ds_members = m.consts.push_array(vec![c_notify_n, c_notify_m, c_cnt1]);

    // `func_main_0(extIn)` instantiates two `MediaDataSource` instances (`vs = {ds1, ds2}`)
    // and invokes `ds.notifyDataLoaded(extIn)`.
    let (f_main, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 4);
    let p_main_ext = m.functions[f_main.index()].params[3];
    let (_, v_ds_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_ds_ctor,
            heritage: None,
            members: ds_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
        true,
    );
    for _ in 0..2 {
        let (_, v_ds) = push_op(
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
        let (_, cal) = push_op(
            &mut m,
            b_main,
            Op::LoadProp {
                object: v_ds,
                name: s_notify,
            },
            true,
        );
        let _ = push_op(
            &mut m,
            b_main,
            Op::Call {
                callee: cal,
                this: Some(v_ds),
                args: vec![p_main_ext],
                kind: CallKind::Dynamic,
            },
            false,
        );
    }
    let _ = push_op(&mut m, b_main, Op::Return { value: None }, false);

    // Sub-case A: Only `TAINT_PAGE_START` tainted -> `sink_active_start` fires and NO
    // `[pageData, pageData, activeStart]` phantom chain is created!
    let cfg_heap = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_PAGE_START".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_active_start".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_ext_page".to_owned(),
            },
        ],
        alias_rung: 2,
        lifecycle_harness: false,
        ..TaintConfig::default()
    };
    let (dense_a, _) = run_taint_with_sparse_for_test(&m, &cfg_heap, false);
    let (sparse_a, res_a) = run_taint_with_sparse_for_test(&m, &cfg_heap, true);
    assert_hits_equiv(&dense_a, &sparse_a);
    assert!(sparse_a.hits.iter().any(|h| h.sink == "sink_active_start"));
    for fact in res_a.facts_at(probe_iid, &Fact::Zero) {
        if let Fact::Taint(tf) = fact
            && matches!(tf.base, TaintBase::Heap(_))
        {
            let pd_count = tf
                .fields
                .elements()
                .iter()
                .filter(|&&k| k == FieldKey::Named(s_page_data))
                .count();
            assert!(
                pd_count <= 1,
                "mixed Phi self-store must not duplicate pageData in Heap chain: {tf:?}"
            );
        }
    }

    // Sub-case B: `extIn` (`func_main_0` param 3) is tainted -> `Local(p_ext)` flows
    // through `extArg.newPageData -> phi_val -> this.pageData -> sink_ext_page`!
    let cfg_both = TaintConfig {
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "TAINT_PAGE_START".to_owned(),
            },
            SourceSpec::FunctionParams {
                name: "func_main_0".to_owned(),
                params: Some(vec![3]),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_active_start".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_ext_page".to_owned(),
            },
        ],
        alias_rung: 2,
        lifecycle_harness: false,
        ..TaintConfig::default()
    };
    let (sparse_b, _) = run_taint_with_sparse_for_test(&m, &cfg_both, true);
    assert!(sparse_b.hits.iter().any(|h| h.sink == "sink_active_start"));
    assert!(
        sparse_b.hits.iter().any(|h| h.sink == "sink_ext_page"),
        "tainted unknown param must still flow through Phi into this.pageData: {:?}",
        sparse_b.hits
    );
}

/// Wave 20 Test 3 & 4 (`#97`, `#99`): `for (const item of arr)` (`GetIterator` +
/// `Iterator.prototype.next` + `.done` + `.value`):
/// - `arr = [{ secret: source(), count: 0 }]`: `sink(item.secret)` fires (`100%` sound),
///   while `sink(item.count)` and `sink(step.done)` stay clean and `other.count = item.count`
///   emits zero phantom `[count, secret]` chains;
/// - `arr` with `[AnyIndex, AnyDynamic]` element taint: `step.done` stays clean, `elem = step.value`
///   carries `[AnyDynamic]` (not whole-object `[]`), and `album.count = elem.count` stays length `<= 1`.
#[test]
fn for_of_iterator_next_preserves_element_fields_and_bounds_any_dynamic() {
    let (mut m, cid) = mk_esm_module("Lentry/src/app/Wave20ForOfIteratorNext;");
    let s_src_sec = m.sym.intern("TAINT_FOR_OF_SECRET");
    let s_src_dyn = m.sym.intern("TAINT_FOR_OF_DYN");
    let s_dyn_key = m.sym.intern("DYN_KEY_GLOBAL");
    let s_secret = m.sym.intern("secret");
    let s_count = m.sym.intern("count");
    let s_next = m.sym.intern("next");
    let s_done = m.sym.intern("done");
    let s_value = m.sym.intern("value");

    let s_sink_sec = m.sym.intern("sink_for_of_secret");
    let s_sink_cnt = m.sym.intern("sink_for_of_clean_count");
    let s_sink_done = m.sym.intern("sink_for_of_done");
    let s_sink_dyn_cnt = m.sym.intern("sink_for_of_dyn_count");
    let s_sink_dyn_done = m.sym.intern("sink_for_of_dyn_done");

    let c_zero = m.consts.push(Const::Int32(0));
    let c_shape = m.consts.push_object(Vec::new(), Vec::new());

    // Arm A: `arr = [{ secret: TAINT_FOR_OF_SECRET, count: 0 }]`
    let (f_arm_a, b_a) = add_fn_in(&mut m, cid, "arm_named_elem", FunctionKind::Function, 3);
    let (_, v_item0) = push_op(&mut m, b_a, Op::AllocObject { shape: c_shape }, true);
    let v_tsec = get_global(&mut m, b_a, s_src_sec);
    let v_z = push_op(&mut m, b_a, Op::LoadConst(c_zero), true).1;
    let _ = push_op(
        &mut m,
        b_a,
        Op::StoreProp {
            object: v_item0,
            name: s_secret,
            value: v_tsec,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_a,
        Op::StoreProp {
            object: v_item0,
            name: s_count,
            value: v_z,
        },
        false,
    );
    let (_, v_arr_a) = push_op(&mut m, b_a, Op::AllocArray { shape: None }, true);
    let _ = push_op(
        &mut m,
        b_a,
        Op::StorePropIdx {
            object: v_arr_a,
            index: v_z,
            value: v_item0,
        },
        false,
    );
    let (_, v_it_a) = push_op(&mut m, b_a, Op::GetIterator { obj: v_arr_a }, true);
    let (_, fn_next_a) = push_op(
        &mut m,
        b_a,
        Op::LoadProp {
            object: v_it_a,
            name: s_next,
        },
        true,
    );
    let (_, v_step_a) = push_op(
        &mut m,
        b_a,
        Op::Call {
            callee: fn_next_a,
            this: Some(v_it_a),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (_, v_done_a) = push_op(
        &mut m,
        b_a,
        Op::LoadProp {
            object: v_step_a,
            name: s_done,
        },
        true,
    );
    let (_, v_elem_a) = push_op(
        &mut m,
        b_a,
        Op::LoadProp {
            object: v_step_a,
            name: s_value,
        },
        true,
    );
    let (_, v_got_sec) = push_op(
        &mut m,
        b_a,
        Op::LoadProp {
            object: v_elem_a,
            name: s_secret,
        },
        true,
    );
    let (_, v_got_cnt) = push_op(
        &mut m,
        b_a,
        Op::LoadProp {
            object: v_elem_a,
            name: s_count,
        },
        true,
    );
    let (_, v_other) = push_op(&mut m, b_a, Op::AllocObject { shape: c_shape }, true);
    let _ = push_op(
        &mut m,
        b_a,
        Op::StoreProp {
            object: v_other,
            name: s_count,
            value: v_got_cnt,
        },
        false,
    );
    let _ = call_sink(&mut m, b_a, s_sink_sec, v_got_sec);
    let _ = call_sink(&mut m, b_a, s_sink_cnt, v_got_cnt);
    let _ = call_sink(&mut m, b_a, s_sink_done, v_done_a);
    let _ = push_op(&mut m, b_a, Op::Return { value: None }, false);

    // Arm B: `item1[dynKey] = TAINT_FOR_OF_DYN; arrB[0] = item1;` (`[AnyIndex, AnyDynamic]`)
    let (f_arm_b, b_b) = add_fn_in(&mut m, cid, "arm_dyn_elem", FunctionKind::Function, 3);
    let (_, v_item1) = push_op(&mut m, b_b, Op::AllocObject { shape: c_shape }, true);
    let v_tdyn = get_global(&mut m, b_b, s_src_dyn);
    let v_dkey = get_global(&mut m, b_b, s_dyn_key);
    let v_zb = push_op(&mut m, b_b, Op::LoadConst(c_zero), true).1;
    let _ = push_op(
        &mut m,
        b_b,
        Op::StorePropDyn {
            object: v_item1,
            key: v_dkey,
            value: v_tdyn,
        },
        false,
    );
    let (_, v_arr_b) = push_op(&mut m, b_b, Op::AllocArray { shape: None }, true);
    let _ = push_op(
        &mut m,
        b_b,
        Op::StorePropIdx {
            object: v_arr_b,
            index: v_zb,
            value: v_item1,
        },
        false,
    );
    let (_, v_it_b) = push_op(&mut m, b_b, Op::GetIterator { obj: v_arr_b }, true);
    let (_, fn_next_b) = push_op(
        &mut m,
        b_b,
        Op::LoadProp {
            object: v_it_b,
            name: s_next,
        },
        true,
    );
    let (_, v_step_b) = push_op(
        &mut m,
        b_b,
        Op::Call {
            callee: fn_next_b,
            this: Some(v_it_b),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        true,
    );
    let (_, v_done_b) = push_op(
        &mut m,
        b_b,
        Op::LoadProp {
            object: v_step_b,
            name: s_done,
        },
        true,
    );
    let (_, v_elem_b) = push_op(
        &mut m,
        b_b,
        Op::LoadProp {
            object: v_step_b,
            name: s_value,
        },
        true,
    );
    let (_, v_cnt_b) = push_op(
        &mut m,
        b_b,
        Op::LoadProp {
            object: v_elem_b,
            name: s_count,
        },
        true,
    );
    let (_, v_album) = push_op(&mut m, b_b, Op::AllocObject { shape: c_shape }, true);
    let _ = push_op(
        &mut m,
        b_b,
        Op::StoreProp {
            object: v_album,
            name: s_count,
            value: v_cnt_b,
        },
        false,
    );
    let (_, v_album_cnt) = push_op(
        &mut m,
        b_b,
        Op::LoadProp {
            object: v_album,
            name: s_count,
        },
        true,
    );
    let _ = call_sink(&mut m, b_b, s_sink_dyn_cnt, v_album_cnt);
    let probe_b_iid = call_sink(&mut m, b_b, s_sink_dyn_done, v_done_b);
    let _ = push_op(&mut m, b_b, Op::Return { value: None }, false);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    for f_arm in [f_arm_a, f_arm_b] {
        let (_, vf) = push_op(
            &mut m,
            b_main,
            Op::DefineFunc {
                body: f_arm,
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

    for rung in [0u8, 1, 2] {
        let cfg = TaintConfig {
            sources: vec![
                SourceSpec::GlobalLoad {
                    name: "TAINT_FOR_OF_SECRET".to_owned(),
                },
                SourceSpec::GlobalLoad {
                    name: "TAINT_FOR_OF_DYN".to_owned(),
                },
            ],
            sinks: vec![
                SinkSpec::Call {
                    name: "sink_for_of_secret".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_for_of_clean_count".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_for_of_done".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_for_of_dyn_count".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_for_of_dyn_done".to_owned(),
                },
            ],
            alias_rung: rung,
            lifecycle_harness: false,
            ..TaintConfig::default()
        };
        let (dense, _) = run_taint_with_sparse_for_test(&m, &cfg, false);
        let (sparse, res) = run_taint_with_sparse_for_test(&m, &cfg, true);
        assert_hits_equiv(&dense, &sparse);
        assert!(
            sparse.hits.iter().any(|h| h.sink == "sink_for_of_secret"),
            "for-of must preserve element field taint item.secret at rung {rung}: {:?}",
            sparse.hits
        );
        assert!(
            !sparse
                .hits
                .iter()
                .any(|h| h.sink == "sink_for_of_clean_count"),
            "for-of must NOT pollute sibling clean field item.count at rung {rung}: {:?}",
            sparse.hits
        );
        assert!(
            !sparse.hits.iter().any(|h| h.sink == "sink_for_of_done"),
            "step.done must remain untainted on named element field at rung {rung}: {:?}",
            sparse.hits
        );
        assert!(
            sparse
                .hits
                .iter()
                .any(|h| h.sink == "sink_for_of_dyn_count"),
            "AnyDynamic element taint must reach elem.count at rung {rung}: {:?}",
            sparse.hits
        );
        if rung == 2 {
            assert!(
                !sparse.hits.iter().any(|h| h.sink == "sink_for_of_dyn_done"),
                "step.done must remain untainted on AnyDynamic element at rung 2: {:?}",
                sparse.hits
            );
        }
        for fact in res.facts_at(probe_b_iid, &Fact::Zero) {
            if let Fact::Taint(tf) = fact
                && tf.base == TaintBase::Local(v_cnt_b)
            {
                assert!(
                    tf.fields.is_empty(),
                    "elem.count from AnyDynamic element must cut to scalar [] at rung {rung}: {tf:?}"
                );
            }
        }
    }
}
