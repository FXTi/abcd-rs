//! Wave 47 (`#97`–`#100`, `N20`) unit tests:
//! 1. Wrapper-only `@StorageLink` / `@Consume` (`createStorageLink`, `initializeConsume`,
//!    `setAndLink`) pruning from `channel_read_calls` & storage `wrapper_init_args`,
//!    with full sink parity across `this.prop`, `this.__prop.get()`, child `@Link`,
//!    `setAndLink` defaults, and direct `return GlobalStore.link(...)` / `GlobalStore.get(...)`;
//! 2. Rung-2 provably-primitive method return detection & `store_rule` suffix flattening
//!    (`len == 1` `[lastTotalCount]`), plus Rung-2 subsumed container chain depth cap;
//! 3. `Op::PutLexVar` Rung-2 heap subsumption avoiding redundant `Heap(env_site)` facts
//!    while preserving deep-field and whole-object closure sinks.

use std::borrow::Cow;

use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::Rung2AliasOracle;
use erek_analysis::dataflow::heap::FieldKey;
use erek_analysis::dataflow::pta::{PtaConfig, analyze_with_links_and_roots};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::consts::LitMethodKind;
use erek_ir::module::{ClassData, ClassRole, EsModule, FuncRole, ModuleRecord, ModuleRecordKind};
use erek_ir::op::{BinOp, DefineClassData, EnvBase};
use erek_ir::ty::Ty;
use erek_ir::{
    Block, BlockId, CallKind, ClassId, Const, ConstId, FuncId, FunctionData, FunctionKind, Inst,
    InstId, LexEnvKind, Modifiers, Module, Op, Sym, Value, ValueDef, ValueId,
};

use crate::driver::{
    SinkSpec, SourceSpec, TaintConfig, TaintReport, run_taint_with_sparse_for_test,
};
use crate::fact::{Fact, TaintBase};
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

fn lp(m: &mut Module, b: BlockId, object: ValueId, name: Sym) -> ValueId {
    push_op(m, b, Op::LoadProp { object, name }, true).1
}

fn sp(m: &mut Module, b: BlockId, object: ValueId, name: Sym, value: ValueId) -> InstId {
    push_op(
        m,
        b,
        Op::StoreProp {
            object,
            name,
            value,
        },
        false,
    )
    .0
}

fn lc(m: &mut Module, b: BlockId, cid: ConstId) -> ValueId {
    push_op(m, b, Op::LoadConst(cid), true).1
}

fn alloc_obj(m: &mut Module, b: BlockId, shape: ConstId) -> (InstId, ValueId) {
    push_op(m, b, Op::AllocObject { shape }, true)
}

fn call_new(m: &mut Module, b: BlockId, callee: ValueId, args: Vec<ValueId>) -> (InstId, ValueId) {
    push_op(
        m,
        b,
        Op::Call {
            callee,
            this: None,
            args,
            kind: CallKind::New,
        },
        true,
    )
}

fn call_dir(
    m: &mut Module,
    b: BlockId,
    callee: ValueId,
    args: Vec<ValueId>,
    res: bool,
) -> (InstId, ValueId) {
    push_op(
        m,
        b,
        Op::Call {
            callee,
            this: None,
            args,
            kind: CallKind::Direct,
        },
        res,
    )
}

fn call_sink(m: &mut Module, bid: BlockId, sink_sym: Sym, arg: ValueId) -> InstId {
    let callee = get_global(m, bid, sink_sym);
    call_dir(m, bid, callee, vec![arg], false).0
}

fn ret_val(m: &mut Module, b: BlockId, val: Option<ValueId>) -> InstId {
    push_op(m, b, Op::Return { value: val }, false).0
}

fn call_m_res(
    m: &mut Module,
    b: BlockId,
    recv: ValueId,
    msym: Sym,
    args: Vec<ValueId>,
) -> (InstId, ValueId) {
    let cal = lp(m, b, recv, msym);
    push_op(
        m,
        b,
        Op::Call {
            callee: cal,
            this: Some(recv),
            args,
            kind: CallKind::Dynamic,
        },
        true,
    )
}

fn cfg_of(srcs: &[&str], sinks: &[&str]) -> TaintConfig {
    TaintConfig {
        lifecycle_harness: false,
        sources: srcs
            .iter()
            .map(|&n| SourceSpec::GlobalLoad { name: n.to_owned() })
            .collect(),
        sinks: sinks
            .iter()
            .map(|&n| SinkSpec::Call { name: n.to_owned() })
            .collect(),
        ..TaintConfig::default()
    }
}

fn assert_dense_vs_sparse_equiv(
    m: &Module,
    cfg: &TaintConfig,
) -> (TaintReport, erek_analysis::dataflow::ifds::IfdsResult<Fact>) {
    let (dense, _) = run_taint_with_sparse_for_test(m, cfg, false);
    let (sparse, sparse_res) = run_taint_with_sparse_for_test(m, cfg, true);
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
    (sparse, sparse_res)
}

#[test]
fn wave47_wrapper_only_storage_and_consume_prune_ctor_channel_reads_soundly() {
    let (mut m, cid) = mk_esm_module("Lw47_wrapper_prune;");
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let s_view_pu = m.sym.intern("BaseView");
    let s_app_storage = m.sym.intern("GlobalStore");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_set_and_link = m.sym.intern("setAndLink");
    let s_link = m.sym.intern("link");
    let s_get = m.sym.intern("get");
    let s_create_sl = m.sym.intern("createStorageLink");
    let s_init_cons = m.sym.intern("initializeConsume");
    let s_add_prov = m.sym.intern("addProvidedVar");
    let s_synched_tw = m.sym.intern("TwoWayCell");
    let s_obs_simple = m.sym.intern("StateCell");
    let s_sl_prop = m.sym.intern("slProp");
    let s_bsl_prop = m.sym.intern("__slProp");
    let s_cons_prop = m.sym.intern("consProp");
    let s_bcons_prop = m.sym.intern("__consProp");
    let s_prov_prop = m.sym.intern("provProp");
    let s_bprov_prop = m.sym.intern("__provProp");
    let s_child_prop = m.sym.intern("childLink");
    let s_bchild_prop = m.sym.intern("__childLink");
    let s_sub = m.sym.intern("sub");
    let s_rerender = m.sym.intern("rerender");
    let s_src_sl = m.sym.intern("SRC_W47_SL");
    let s_src_cons = m.sym.intern("SRC_W47_CONS");
    let s_src_def = m.sym.intern("SRC_W47_DEF");
    let s_sink_sl_prop = m.sym.intern("sink_w47_sl_prop");
    let s_sink_sl_get = m.sym.intern("sink_w47_sl_get");
    let s_sink_cons_prop = m.sym.intern("sink_w47_cons_prop");
    let s_sink_def = m.sym.intern("sink_w47_def");
    let s_sink_child_link = m.sym.intern("sink_w47_child_link");
    let s_sink_direct_link = m.sym.intern("sink_w47_direct_link");
    let s_sink_direct_get = m.sym.intern("sink_w47_direct_get");

    let s_k1 = m.sym.intern("w47_sl_key");
    let s_k2 = m.sym.intern("w47_cons_key");
    let s_k3 = m.sym.intern("w47_def_key");
    let c_sl_key = m.consts.push(Const::String(s_k1));
    let c_cons_key = m.consts.push(Const::String(s_k2));
    let c_def_key = m.consts.push(Const::String(s_k3));
    let c_undef = m.consts.push(Const::Undefined);
    let c_zero = m.consts.push(Const::Int32(0));

    let mk_getter = |m: &mut Module, name: &str, backing: Sym| -> (FuncId, InstId, ValueId) {
        let (fg, bg) = add_fn_in(m, cid, name, FunctionKind::Getter, 3);
        let p_this = m.functions[fg.index()].params[2];
        let bw = lp(m, bg, p_this, backing);
        let (giid, val) = call_m_res(m, bg, bw, s_get, Vec::new());
        let _ = ret_val(m, bg, Some(val));
        (fg, giid, bw)
    };

    let (f_prov_ctor, b_pc) = add_fn_in(&mut m, cid, "ProvView_ctor", FunctionKind::Constructor, 3);
    let p_pc_this = m.functions[f_prov_ctor.index()].params[2];
    let (_, v_cons_box) = alloc_obj(&mut m, b_pc, empty_shape);
    let v_src_c = get_global(&mut m, b_pc, s_src_cons);
    let _ = sp(&mut m, b_pc, v_cons_box, s_sub, v_src_c);
    let v_obs_cls = get_global(&mut m, b_pc, s_obs_simple);
    let (prov_w_iid, v_prov_w) = call_new(&mut m, b_pc, v_obs_cls, vec![v_cons_box, p_pc_this]);
    let prov_store_iid = sp(&mut m, b_pc, p_pc_this, s_bprov_prop, v_prov_w);
    let v_ck0 = lc(&mut m, b_pc, c_cons_key);
    let (add_prov_iid, _) = call_m_res(&mut m, b_pc, p_pc_this, s_add_prov, vec![v_ck0, v_prov_w]);
    let _ = ret_val(&mut m, b_pc, Some(p_pc_this));
    let (f_prov_get, prov_get_iid, bw_prov) = mk_getter(&mut m, "ProvView_get", s_bprov_prop);

    let (f_child_ctor, b_cc) =
        add_fn_in(&mut m, cid, "ChildLink_ctor", FunctionKind::Constructor, 4);
    let p_cc_this = m.functions[f_child_ctor.index()].params[2];
    let p_cc_init = m.functions[f_child_ctor.index()].params[3];
    let v_stw_cls = get_global(&mut m, b_cc, s_synched_tw);
    let (child_w_iid, v_child_w) = call_new(&mut m, b_cc, v_stw_cls, vec![p_cc_init, p_cc_this]);
    let child_store_iid = sp(&mut m, b_cc, p_cc_this, s_bchild_prop, v_child_w);
    let _ = ret_val(&mut m, b_cc, Some(p_cc_this));
    let (f_child_get, child_get_iid, bw_child) = mk_getter(&mut m, "ChildLink_get", s_bchild_prop);

    let (f_child_rr, b_cr) = add_fn_in(&mut m, cid, "ChildLink_rr", FunctionKind::Function, 3);
    let p_cr_this = m.functions[f_child_rr.index()].params[2];
    let v_cr_p = lp(&mut m, b_cr, p_cr_this, s_child_prop);
    let v_cr_sub = lp(&mut m, b_cr, v_cr_p, s_sub);
    let _ = call_sink(&mut m, b_cr, s_sink_child_link, v_cr_sub);
    let _ = ret_val(&mut m, b_cr, None);

    let (f_photo_ctor, b_phc) =
        add_fn_in(&mut m, cid, "PhotoItem_ctor", FunctionKind::Constructor, 4);
    let p_ph_this = m.functions[f_photo_ctor.index()].params[2];
    let (v_slk, v_def0) = (lc(&mut m, b_phc, c_sl_key), lc(&mut m, b_phc, c_zero));
    let (create_sl_iid, v_sl_wrap) =
        call_m_res(&mut m, b_phc, p_ph_this, s_create_sl, vec![v_slk, v_def0]);
    let _ = sp(&mut m, b_phc, p_ph_this, s_bsl_prop, v_sl_wrap);
    let (v_u0, v_ck1) = (lc(&mut m, b_phc, c_undef), lc(&mut m, b_phc, c_cons_key));
    let (init_cons_iid, v_cons_wrap) =
        call_m_res(&mut m, b_phc, p_ph_this, s_init_cons, vec![v_u0, v_ck1]);
    let store_cons_iid = sp(&mut m, b_phc, p_ph_this, s_bcons_prop, v_cons_wrap);
    let ctor_ret_iid = ret_val(&mut m, b_phc, Some(p_ph_this));
    let (f_photo_get_sl, photo_sl_get_iid, bw_psl) =
        mk_getter(&mut m, "PhotoItem_get_sl", s_bsl_prop);
    let (f_photo_get_cons, photo_cons_get_iid, bw_pcons) =
        mk_getter(&mut m, "PhotoItem_get_cons", s_bcons_prop);

    let (f_photo_rr, b_prr) =
        add_fn_in(&mut m, cid, "PhotoItem_rerender", FunctionKind::Function, 4);
    let p_prr_this = m.functions[f_photo_rr.index()].params[2];
    let p_prr_child_cls = m.functions[f_photo_rr.index()].params[3];
    let v_r_sl = lp(&mut m, b_prr, p_prr_this, s_sl_prop);
    let v_r_sl_sub = lp(&mut m, b_prr, v_r_sl, s_sub);
    let _ = call_sink(&mut m, b_prr, s_sink_sl_prop, v_r_sl_sub);
    let v_r_bsl = lp(&mut m, b_prr, p_prr_this, s_bsl_prop);
    let (prr_bsl_get_iid, v_r_bsl_g) = call_m_res(&mut m, b_prr, v_r_bsl, s_get, Vec::new());
    let v_r_bsl_sub = lp(&mut m, b_prr, v_r_bsl_g, s_sub);
    let _ = call_sink(&mut m, b_prr, s_sink_sl_get, v_r_bsl_sub);
    let v_r_cons = lp(&mut m, b_prr, p_prr_this, s_cons_prop);
    let v_r_cons_sub = lp(&mut m, b_prr, v_r_cons, s_sub);
    let _ = call_sink(&mut m, b_prr, s_sink_cons_prop, v_r_cons_sub);
    let v_pass_bsl = lp(&mut m, b_prr, p_prr_this, s_bsl_prop);
    let (_, v_child_inst) = call_new(&mut m, b_prr, p_prr_child_cls, vec![v_pass_bsl]);
    let _ = call_m_res(&mut m, b_prr, v_child_inst, s_rerender, Vec::new());
    let _ = ret_val(&mut m, b_prr, None);

    let (f_ret_link, b_rl) = add_fn_in(&mut m, cid, "ret_direct_link", FunctionKind::Function, 3);
    let v_as_rl = get_global(&mut m, b_rl, s_app_storage);
    let v_k_rl = lc(&mut m, b_rl, c_sl_key);
    let (direct_link_iid, v_direct_h) = call_m_res(&mut m, b_rl, v_as_rl, s_link, vec![v_k_rl]);
    let _ = ret_val(&mut m, b_rl, Some(v_direct_h));

    let (f_main, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let v_vpu = get_global(&mut m, b_main, s_view_pu);
    let mk_cls = |m: &mut Module,
                  b: BlockId,
                  ctor: FuncId,
                  entries: &[(Sym, FuncId, bool)]|
     -> (InstId, ValueId) {
        let mut arr = Vec::new();
        for &(ps, mf, is_get) in entries {
            arr.push(m.consts.push(Const::String(ps)));
            arr.push(if is_get {
                m.consts.push(Const::MethodRef {
                    func: mf,
                    kind: LitMethodKind::Getter,
                })
            } else {
                m.consts.push(Const::method_ref(mf))
            });
        }
        arr.push(m.consts.push(Const::Int32(entries.len() as u32)));
        let members = m.consts.push_array(arr);
        let cls = DefineClassData {
            ctor,
            heritage: Some(v_vpu),
            members,
            member_attrs: Vec::new(),
            count: entries.len() as u16,
        };
        push_op(m, b, Op::DefineClass(Box::new(cls)), true)
    };

    let (_prov_cls_iid, v_prov_cls) = mk_cls(
        &mut m,
        b_main,
        f_prov_ctor,
        &[(s_prov_prop, f_prov_get, true)],
    );
    let (_, v_child_cls) = mk_cls(
        &mut m,
        b_main,
        f_child_ctor,
        &[
            (s_child_prop, f_child_get, true),
            (s_rerender, f_child_rr, false),
        ],
    );
    let (photo_cls_iid, v_photo_cls) = mk_cls(
        &mut m,
        b_main,
        f_photo_ctor,
        &[
            (s_sl_prop, f_photo_get_sl, true),
            (s_cons_prop, f_photo_get_cons, true),
            (s_rerender, f_photo_rr, false),
        ],
    );

    let v_as_m = get_global(&mut m, b_main, s_app_storage);
    let (_, v_sl_box) = alloc_obj(&mut m, b_main, empty_shape);
    let v_src_s = get_global(&mut m, b_main, s_src_sl);
    let _ = sp(&mut m, b_main, v_sl_box, s_sub, v_src_s);
    let v_k_m = lc(&mut m, b_main, c_sl_key);
    let (soc_main_iid, _) = call_m_res(
        &mut m,
        b_main,
        v_as_m,
        s_set_or_create,
        vec![v_k_m, v_sl_box],
    );
    let _ = call_new(&mut m, b_main, v_prov_cls, Vec::new());
    let (_, v_photo_inst) = call_new(&mut m, b_main, v_photo_cls, vec![v_child_cls]);
    let _ = call_m_res(&mut m, b_main, v_photo_inst, s_rerender, vec![v_child_cls]);

    let v_dk_m = lc(&mut m, b_main, c_def_key);
    let v_src_d = get_global(&mut m, b_main, s_src_def);
    let (sal_unused_iid, v_sal_unused) = call_m_res(
        &mut m,
        b_main,
        v_as_m,
        s_set_and_link,
        vec![v_dk_m, v_src_d],
    );
    let (get_def_iid, v_got_def) = call_m_res(&mut m, b_main, v_as_m, s_get, vec![v_dk_m]);
    let _ = call_sink(&mut m, b_main, s_sink_def, v_got_def);

    let (_, v_fn_rl) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_ret_link,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (_, v_ret_h) = call_dir(&mut m, b_main, v_fn_rl, Vec::new(), true);
    let _ = call_sink(&mut m, b_main, s_sink_direct_link, v_ret_h);
    let (get_sl_iid, v_got_sl) = call_m_res(&mut m, b_main, v_as_m, s_get, vec![v_k_m]);
    let v_got_sl_sub = lp(&mut m, b_main, v_got_sl, s_sub);
    let _ = call_sink(&mut m, b_main, s_sink_direct_get, v_got_sl_sub);
    let _ = ret_val(&mut m, b_main, None);

    let sink_names = [
        "sink_w47_sl_prop",
        "sink_w47_sl_get",
        "sink_w47_cons_prop",
        "sink_w47_def",
        "sink_w47_child_link",
        "sink_w47_direct_link",
        "sink_w47_direct_get",
    ];
    let sl_chan = crate::reactive::channel_sym(crate::reactive::ChannelDomain::DOMAIN_0, s_k1);
    let cons_chan = crate::reactive::context_sym(s_k2);
    let def_chan = crate::reactive::channel_sym(crate::reactive::ChannelDomain::DOMAIN_0, s_k3);
    let model = crate::platform::test_support::TestHostModel::new()
        .with_reactive_model(move |_m, _links, rm| {
            use crate::platform::test_support::{
                channel_wrapper_site, consume_wrapper_site, observed_wrapper_site,
                two_way_wrapper_site,
            };
            use erek_analysis::callgraph::reactive::{ChannelApiCall, ContextProvideSite};
            rm.wrapper_calls.insert(
                prov_w_iid,
                observed_wrapper_site(f_prov_ctor, Some(v_cons_box)),
            );
            let prov_site = ContextProvideSite {
                func: f_prov_ctor,
                call_inst: add_prov_iid,
                alias: s_k2,
                value: v_prov_w,
            };
            rm.provide_calls_by_inst.insert(add_prov_iid, prov_site);
            rm.providers_by_alias
                .entry(s_k2)
                .or_default()
                .push(prov_site);
            rm.wrapper_calls.insert(
                child_w_iid,
                two_way_wrapper_site(f_child_ctor, Some(p_cc_init)),
            );
            rm.wrapper_calls.insert(
                create_sl_iid,
                channel_wrapper_site(
                    f_photo_ctor,
                    crate::reactive::ChannelDomain::DOMAIN_0,
                    Some(s_k1),
                    Some(v_def0),
                    true,
                ),
            );
            rm.wrapper_calls
                .insert(init_cons_iid, consume_wrapper_site(f_photo_ctor, s_k2));
            rm.wrapper_calls.insert(
                direct_link_iid,
                channel_wrapper_site(
                    f_ret_link,
                    crate::reactive::ChannelDomain::DOMAIN_0,
                    Some(s_k1),
                    None,
                    true,
                ),
            );
            rm.wrapper_calls.insert(
                sal_unused_iid,
                channel_wrapper_site(
                    f_main,
                    crate::reactive::ChannelDomain::DOMAIN_0,
                    Some(s_k3),
                    Some(v_src_d),
                    true,
                ),
            );
            rm.channel_api_calls.insert(
                soc_main_iid,
                ChannelApiCall::Write {
                    domain: crate::reactive::ChannelDomain::DOMAIN_0,
                    key: Some(s_k1),
                    value: v_sl_box,
                },
            );
            rm.channel_api_calls.insert(
                create_sl_iid,
                ChannelApiCall::Write {
                    domain: crate::reactive::ChannelDomain::DOMAIN_0,
                    key: Some(s_k1),
                    value: v_def0,
                },
            );
            rm.channel_api_calls.insert(
                sal_unused_iid,
                ChannelApiCall::Write {
                    domain: crate::reactive::ChannelDomain::DOMAIN_0,
                    key: Some(s_k3),
                    value: v_src_d,
                },
            );
            rm.channel_api_calls.insert(
                get_def_iid,
                ChannelApiCall::Read {
                    domain: crate::reactive::ChannelDomain::DOMAIN_0,
                    key: Some(s_k3),
                },
            );
            rm.channel_api_calls.insert(
                get_sl_iid,
                ChannelApiCall::Read {
                    domain: crate::reactive::ChannelDomain::DOMAIN_0,
                    key: Some(s_k1),
                },
            );
            rm.all_channel_writer_funcs[0] = Box::new([f_photo_ctor, f_main]);
            rm.channel_writer_funcs_by_key[0].insert(s_k1, Box::new([f_photo_ctor, f_main]));
            rm.channel_writer_funcs_by_key[0].insert(s_k3, Box::new([f_main]));
            rm.channel_write_site_count[0] = 3;
        })
        .with_taint(move |ctx, idx| {
            let mut context_provide_calls = std::collections::HashMap::new();
            context_provide_calls.insert(add_prov_iid, (cons_chan, v_prov_w));

            idx.wrapper_sites.extend([
                prov_w_iid,
                child_w_iid,
                create_sl_iid,
                init_cons_iid,
                direct_link_iid,
                sal_unused_iid,
            ]);
            idx.wrapper_val_sites.extend([
                v_prov_w,
                v_child_w,
                v_sl_wrap,
                v_cons_wrap,
                v_direct_h,
                v_sal_unused,
                bw_prov,
                bw_child,
                bw_psl,
                bw_pcons,
                v_r_bsl,
            ]);
            idx.wrapper_init_args.insert(prov_w_iid, v_cons_box);
            idx.wrapper_init_args.insert(child_w_iid, p_cc_init);
            idx.wrapper_init_args.insert(create_sl_iid, v_def0);
            idx.wrapper_init_args.insert(sal_unused_iid, v_src_d);
            idx.synched_two_way_inits.push((child_w_iid, p_cc_init));
            idx.wrapper_owner_props.insert(
                prov_w_iid,
                vec![
                    (prov_store_iid, p_pc_this, s_bprov_prop),
                    (prov_store_iid, p_pc_this, s_prov_prop),
                ],
            );
            idx.wrapper_owner_props.insert(
                child_w_iid,
                vec![
                    (child_store_iid, p_cc_this, s_bchild_prop),
                    (child_store_iid, p_cc_this, s_child_prop),
                ],
            );
            idx.wrapper_get_calls.insert(prov_get_iid, bw_prov);
            idx.wrapper_get_calls.insert(child_get_iid, bw_child);
            idx.wrapper_get_calls.insert(photo_sl_get_iid, bw_psl);
            idx.wrapper_get_calls.insert(photo_cons_get_iid, bw_pcons);
            idx.wrapper_get_calls.insert(prr_bsl_get_iid, v_r_bsl);
            idx.bookkeeping_noop_calls.insert(add_prov_iid);

            for hs in [create_sl_iid, direct_link_iid] {
                idx.channel_handles.insert(
                    hs,
                    crate::reactive::ChannelHandleInfo {
                        channel_sym: sl_chan,
                        is_two_way: true,
                    },
                );
            }
            idx.channel_handles.insert(
                sal_unused_iid,
                crate::reactive::ChannelHandleInfo {
                    channel_sym: def_chan,
                    is_two_way: true,
                },
            );
            idx.handle_get_calls
                .insert(photo_sl_get_iid, vec![create_sl_iid]);
            idx.handle_get_calls
                .insert(prr_bsl_get_iid, vec![create_sl_iid]);

            for prop in [s_sl_prop, s_bsl_prop] {
                idx.readable_channel_props
                    .insert((cid, Some(photo_cls_iid), prop), vec![sl_chan]);
                idx.writable_channel_props
                    .insert((cid, Some(photo_cls_iid), prop), vec![sl_chan]);
            }
            for prop in [s_cons_prop, s_bcons_prop] {
                idx.readable_channel_props
                    .insert((cid, Some(photo_cls_iid), prop), vec![cons_chan]);
            }
            idx.readable_wrapper_vals.insert(bw_psl, vec![sl_chan]);
            idx.readable_wrapper_vals.insert(v_r_bsl, vec![sl_chan]);
            idx.readable_wrapper_vals.insert(bw_pcons, vec![cons_chan]);
            idx.context_provider_links
                .push((init_cons_iid, add_prov_iid, v_prov_w));

            idx.channel_write_calls
                .insert(add_prov_iid, vec![(cons_chan, v_cons_box)]);
            idx.channel_value_operands
                .push((cons_chan, add_prov_iid, v_cons_box));
            idx.channel_write_calls
                .insert(soc_main_iid, vec![(sl_chan, v_sl_box)]);
            idx.channel_value_operands
                .push((sl_chan, soc_main_iid, v_sl_box));
            idx.channel_write_calls
                .insert(create_sl_iid, vec![(sl_chan, v_def0)]);
            idx.channel_value_operands
                .push((sl_chan, create_sl_iid, v_def0));
            idx.channel_write_calls
                .insert(sal_unused_iid, vec![(def_chan, v_src_d)]);
            idx.channel_value_operands
                .push((def_chan, sal_unused_iid, v_src_d));

            // Initial unpruned channel_read_calls before `prune_pure_wrapper_channel_reads`:
            idx.channel_read_calls.insert(create_sl_iid, sl_chan);
            idx.channel_read_calls.insert(init_cons_iid, cons_chan);
            idx.channel_read_calls.insert(direct_link_iid, sl_chan);
            idx.channel_read_calls.insert(sal_unused_iid, def_chan);
            idx.channel_read_calls.insert(get_def_iid, def_chan);
            idx.channel_read_calls.insert(get_sl_iid, sl_chan);

            idx.channel_global_readers.extend([
                (sl_chan, f_photo_get_sl),
                (sl_chan, f_photo_rr),
                (sl_chan, f_ret_link),
                (sl_chan, f_main),
                (cons_chan, f_photo_get_cons),
                (cons_chan, f_photo_rr),
                (def_chan, f_main),
            ]);

            let (_, handle_prop_stores) =
                idx.propagate_channel_handle_vals(ctx.module, ctx.links, ctx.static_lex_env);
            idx.handle_prop_stores = handle_prop_stores;

            let candidates = [
                (f_photo_ctor, create_sl_iid, Some(v_sl_wrap)),
                (f_photo_ctor, init_cons_iid, Some(v_cons_wrap)),
                (f_ret_link, direct_link_iid, Some(v_direct_h)),
                (f_main, sal_unused_iid, Some(v_sal_unused)),
            ];
            let mut read_calls = std::mem::take(&mut idx.channel_read_calls);
            let mut init_args = std::mem::take(&mut idx.wrapper_init_args);
            let pctx = crate::reactive::WrapperReadPruneCtx {
                module: ctx.module,
                links: ctx.links,
                func_class_sites: &idx.func_class_sites,
                readable_channel_props: &idx.readable_channel_props,
                wrapper_get_calls: &idx.wrapper_get_calls,
                wrapper_set_calls: &idx.wrapper_set_calls,
                handle_get_calls: &idx.handle_get_calls,
                handle_set_calls: &idx.handle_set_calls,
                bookkeeping_noop_calls: &idx.bookkeeping_noop_calls,
                context_provide_calls: &context_provide_calls,
                channel_handles: &idx.channel_handles,
                channel_write_calls: &idx.channel_write_calls,
            };
            crate::reactive::prune_pure_wrapper_channel_reads(
                &pctx,
                &candidates,
                &mut read_calls,
                &mut init_args,
            );
            idx.channel_read_calls = read_calls;
            idx.wrapper_init_args = init_args;
        })
        .into_arc();

    let mut cfg = cfg_of(&["SRC_W47_SL", "SRC_W47_CONS", "SRC_W47_DEF"], &sink_names);
    cfg.platform_model = Some(model);
    let links = ModuleLinkTable::build(&m);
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
        ClassPropStores::build(&m),
        &cg,
        Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats)),
        &reg,
        &cfg,
        None,
        Some(rm),
    );

    assert!(
        !prob
            .reactive
            .channel_read_calls
            .contains_key(&create_sl_iid)
    );
    assert!(!prob.reactive.wrapper_init_args.contains_key(&create_sl_iid));
    assert!(
        !prob
            .reactive
            .channel_read_calls
            .contains_key(&init_cons_iid)
    );
    assert!(
        !prob
            .reactive
            .channel_read_calls
            .contains_key(&sal_unused_iid)
    );
    assert!(
        !prob
            .reactive
            .wrapper_init_args
            .contains_key(&sal_unused_iid)
    );
    assert!(
        prob.reactive
            .channel_read_calls
            .contains_key(&direct_link_iid)
    );

    let (sparse_rep, ifds_res) = assert_dense_vs_sparse_equiv(&m, &cfg);
    for check_iid in [store_cons_iid, ctor_ret_iid] {
        for f in ifds_res.facts_at(check_iid, &Fact::Zero) {
            if let Fact::Taint(tf) = f {
                assert_ne!(tf.base, TaintBase::Local(v_sl_wrap));
                assert_ne!(tf.base, TaintBase::Local(v_cons_wrap));
                if tf.base == TaintBase::Local(p_ph_this) {
                    assert!(
                        !matches!(
                            tf.fields.elements().first(),
                            Some(&FieldKey::Named(p)) if p == s_bsl_prop || p == s_bcons_prop
                        ),
                        "PhotoItem_ctor must not carry unwrapped channel chains on Local(this): {tf:?}"
                    );
                }
            }
        }
    }
    for want in sink_names {
        assert!(
            sparse_rep.hits.iter().any(|h| h.sink == want),
            "expected hit on {want}, got: {:?}",
            sparse_rep.hits
        );
    }
}

#[test]
fn wave47_rung2_primitive_method_store_flattens_suffix_fields_and_caps_container_chains() {
    let (mut m, cid) = mk_esm_module("Lw47_prim_store;");
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let s_string = m.sym.intern("String");
    let s_compute = m.sym.intern("computeCount");
    let s_id_prim = m.sym.intern("idPrim");
    let s_item = m.sym.intern("item");
    let s_thumb = m.sym.intern("thumbnail");
    let s_last_total = m.sym.intern("lastTotalCount");
    let s_media = m.sym.intern("media");
    let s_ds = m.sym.intern("dataSource");
    let s_clean = m.sym.intern("cleanField");
    let s_src = m.sym.intern("SRC_W47_THUMB");
    let s_sink_count = m.sym.intern("sink_w47_count");
    let s_sink_deep = m.sym.intern("sink_w47_deep_thumb");
    let s_sink_clean = m.sym.intern("sink_w47_clean");

    let (f_ds_ctor, b_dsc) =
        add_fn_in(&mut m, cid, "DataSource_ctor", FunctionKind::Constructor, 3);
    let p_dsc_this = m.functions[f_ds_ctor.index()].params[2];
    let _ = ret_val(&mut m, b_dsc, Some(p_dsc_this));

    let (f_compute, b_cmp) = add_fn_in(&mut m, cid, "computeCount", FunctionKind::Function, 3);
    let p_cmp_this = m.functions[f_compute.index()].params[2];
    let v_it = lp(&mut m, b_cmp, p_cmp_this, s_item);
    let v_str_fn = get_global(&mut m, b_cmp, s_string);
    let (_, v_str_res) = call_dir(&mut m, b_cmp, v_str_fn, vec![v_it], true);
    let _ = ret_val(&mut m, b_cmp, Some(v_str_res));

    let (f_id_prim, b_idp) = add_fn_in(&mut m, cid, "idPrim", FunctionKind::Function, 4);
    let p_idp_arg = m.functions[f_id_prim.index()].params[3];
    let _ = ret_val(&mut m, b_idp, Some(p_idp_arg));

    let c_cmp_n = m.consts.push(Const::String(s_compute));
    let c_cmp_m = m.consts.push(Const::method_ref(f_compute));
    let c_idp_n = m.consts.push(Const::String(s_id_prim));
    let c_idp_m = m.consts.push(Const::method_ref(f_id_prim));
    let c_cnt2 = m.consts.push(Const::Int32(2));
    let ds_members = m
        .consts
        .push_array(vec![c_cmp_n, c_cmp_m, c_idp_n, c_idp_m, c_cnt2]);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let ds_cls_data = DefineClassData {
        ctor: f_ds_ctor,
        heritage: None,
        members: ds_members,
        member_attrs: Vec::new(),
        count: 2,
    };
    let (_, v_ds_cls) = push_op(&mut m, b_main, Op::DefineClass(Box::new(ds_cls_data)), true);
    let (_, v_ds) = call_new(&mut m, b_main, v_ds_cls, Vec::new());
    let (_, v_item) = alloc_obj(&mut m, b_main, empty_shape);
    let v_src = get_global(&mut m, b_main, s_src);
    let _ = sp(&mut m, b_main, v_item, s_thumb, v_src);
    let _ = sp(&mut m, b_main, v_ds, s_item, v_item);
    let (_, v_media) = alloc_obj(&mut m, b_main, empty_shape);
    let _ = sp(&mut m, b_main, v_media, s_item, v_item);
    let _ = sp(&mut m, b_main, v_ds, s_media, v_media);

    let (_, v_count) = call_m_res(&mut m, b_main, v_ds, s_compute, Vec::new());
    let _ = sp(&mut m, b_main, v_ds, s_last_total, v_count);
    let c_one = m.consts.push(Const::Int32(1));
    let v_one = lc(&mut m, b_main, c_one);
    let (_, v_two) = push_op(
        &mut m,
        b_main,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: v_one,
            rhs: v_one,
        },
        true,
    );
    let (_, v_id_prim) = call_m_res(&mut m, b_main, v_ds, s_id_prim, vec![v_two]);
    let (view_site, v_view) = alloc_obj(&mut m, b_main, empty_shape);
    let _ = sp(&mut m, b_main, v_view, s_ds, v_ds);

    let (read_cnt_iid, v_read_cnt) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_ds,
            name: s_last_total,
        },
        true,
    );
    let _ = call_sink(&mut m, b_main, s_sink_count, v_read_cnt);
    let (read_ds_iid, v_r_ds) = push_op(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_view,
            name: s_ds,
        },
        true,
    );
    let v_r_clean = lp(&mut m, b_main, v_r_ds, s_clean);
    let _ = call_sink(&mut m, b_main, s_sink_clean, v_r_clean);
    let v_r_med = lp(&mut m, b_main, v_r_ds, s_media);
    let v_r_it = lp(&mut m, b_main, v_r_med, s_item);
    let v_r_th = lp(&mut m, b_main, v_r_it, s_thumb);
    let _ = call_sink(&mut m, b_main, s_sink_deep, v_r_th);
    let _ = ret_val(&mut m, b_main, None);

    let cfg = cfg_of(
        &["SRC_W47_THUMB"],
        &["sink_w47_count", "sink_w47_deep_thumb", "sink_w47_clean"],
    );
    let links = ModuleLinkTable::build(&m);
    let base_cg = CallGraph::build_with_links(&m, &links);
    let (cg, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base_cg, &PtaConfig::default(), None)
            .into_parts();
    let reg = SummaryRegistry::with_builtins();
    let prob = TaintProblem::new_with_indexed(
        &m,
        Cow::Borrowed(&links),
        ClassPropStores::build(&m),
        &cg,
        Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats)),
        &reg,
        &cfg,
        None,
    );
    assert!(prob.cannot_be_user_heap_site(v_count));
    assert!(prob.is_provably_primitive_value(v_count));
    assert!(prob.cannot_be_user_heap_site(v_id_prim));
    assert!(prob.is_provably_primitive_value(v_id_prim));

    let (sparse_rep, ifds_res) = assert_dense_vs_sparse_equiv(&m, &cfg);
    let mut saw_flat_last_total = false;
    for check_iid in [read_cnt_iid, read_ds_iid] {
        for f in ifds_res.facts_at(check_iid, &Fact::Zero) {
            if let Fact::Taint(tf) = f {
                if tf.fields.elements().first() == Some(&FieldKey::Named(s_last_total)) {
                    assert_eq!(
                        tf.fields.len(),
                        1,
                        "expected len==1 [lastTotalCount]: {tf:?}"
                    );
                    saw_flat_last_total = true;
                }
                if let TaintBase::Heap(hk) = tf.base
                    && hk.site() == Some(view_site)
                {
                    assert!(tf.fields.len() <= 3, "expected capped chain len<=3: {tf:?}");
                }
                if tf.base == TaintBase::Local(v_view) {
                    assert!(tf.fields.len() <= 3, "expected capped chain len<=3: {tf:?}");
                }
            }
        }
    }
    assert!(saw_flat_last_total);
    assert!(sparse_rep.hits.iter().any(|h| h.sink == "sink_w47_count"));
    assert!(
        sparse_rep
            .hits
            .iter()
            .any(|h| h.sink == "sink_w47_deep_thumb")
    );
    assert!(!sparse_rep.hits.iter().any(|h| h.sink == "sink_w47_clean"));
}

#[test]
fn wave47_put_lex_var_rung2_subsumption_avoids_env_reroot_and_preserves_sinks() {
    let (mut m, cid) = mk_esm_module("Lw47_put_lex_var;");
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let s_ok = m.sym.intern("clean_ok");
    let c_clean_str = m.consts.push(Const::String(s_ok));
    let s_f1 = m.sym.intern("f1");
    let s_f2 = m.sym.intern("f2");
    let s_clean = m.sym.intern("clean");
    let s_src = m.sym.intern("SRC_W47_LEX");
    let s_sink_deep = m.sym.intern("sink_w47_lex_deep");
    let s_sink_whole = m.sym.intern("sink_w47_lex_whole");
    let s_sink_clean = m.sym.intern("sink_w47_lex_clean");

    let (f_cb, b_cb) = add_fn_in(&mut m, cid, "lex_cb", FunctionKind::Arrow, 3);
    let (_, v_cap) = push_op(
        &mut m,
        b_cb,
        Op::GetLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let v_c_f1 = lp(&mut m, b_cb, v_cap, s_f1);
    let v_c_f2 = lp(&mut m, b_cb, v_c_f1, s_f2);
    let cb_sink_iid = call_sink(&mut m, b_cb, s_sink_deep, v_c_f2);
    let _ = call_sink(&mut m, b_cb, s_sink_whole, v_cap);
    let v_c_clean = lp(&mut m, b_cb, v_cap, s_clean);
    let _ = call_sink(&mut m, b_cb, s_sink_clean, v_c_clean);
    let _ = ret_val(&mut m, b_cb, None);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (env_site, _) = push_op(
        &mut m,
        b_main,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
        true,
    );
    let (_, v_inner) = alloc_obj(&mut m, b_main, empty_shape);
    let v_src = get_global(&mut m, b_main, s_src);
    let _ = sp(&mut m, b_main, v_inner, s_f2, v_src);
    let (_, v_obj) = alloc_obj(&mut m, b_main, empty_shape);
    let _ = sp(&mut m, b_main, v_obj, s_f1, v_inner);
    let v_clean_v = lc(&mut m, b_main, c_clean_str);
    let _ = sp(&mut m, b_main, v_obj, s_clean, v_clean_v);
    let _ = push_op(
        &mut m,
        b_main,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: v_obj,
            kind: LexEnvKind::Plain,
        },
        false,
    );
    let (_, v_cb) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_cb,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 0,
        },
        true,
    );
    let (call_cb_iid, _) = call_dir(&mut m, b_main, v_cb, Vec::new(), false);
    let _ = ret_val(&mut m, b_main, None);

    let cfg = cfg_of(
        &["SRC_W47_LEX"],
        &[
            "sink_w47_lex_deep",
            "sink_w47_lex_whole",
            "sink_w47_lex_clean",
        ],
    );
    let links = ModuleLinkTable::build(&m);
    let base_cg = CallGraph::build_with_links(&m, &links);
    let (cg, tables, stats) =
        analyze_with_links_and_roots(&m, &links, &base_cg, &PtaConfig::default(), None)
            .into_parts();
    let reg = SummaryRegistry::with_builtins();
    let prob = TaintProblem::new_with_indexed(
        &m,
        Cow::Borrowed(&links),
        ClassPropStores::build(&m),
        &cg,
        Oracle::rung2(Rung2AliasOracle::new(&m, tables, stats)),
        &reg,
        &cfg,
        None,
    );
    assert!(prob.is_lex_slot_rung2_clean(env_site, 0));

    let (sparse_rep, ifds_res) = assert_dense_vs_sparse_equiv(&m, &cfg);
    for check_iid in [call_cb_iid, cb_sink_iid] {
        for f in ifds_res.facts_at(check_iid, &Fact::Zero) {
            if let Fact::Taint(tf) = f
                && let TaintBase::Heap(hk) = tf.base
            {
                assert_ne!(
                    hk.site(),
                    Some(env_site),
                    "unexpected Heap(env_site): {tf:?}"
                );
            }
        }
    }
    assert!(
        sparse_rep
            .hits
            .iter()
            .any(|h| h.sink == "sink_w47_lex_deep")
    );
    assert!(
        sparse_rep
            .hits
            .iter()
            .any(|h| h.sink == "sink_w47_lex_whole")
    );
    assert!(
        !sparse_rep
            .hits
            .iter()
            .any(|h| h.sink == "sink_w47_lex_clean")
    );
}
