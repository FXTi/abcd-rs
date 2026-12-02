//! Unit tests for Wave 15b (`#97`, `#99`):
//! 1. Deduplicating `arkui_enum_consts.rs` onto `ArkUiPropertyIndex::resolve_const_string_sym`
//!    (`es2abc` `Op::DefineMethod` `#static_initializer` `Constants.KEY` on `AppStorage`
//!    and `initializeConsume(undefined, Constants.KEY)`).
//! 2. Thin `AppStorage` / `LocalStorage` forwarding wrapper call-site specialization
//!    (`StorageUtil.setOrCreate`, `StorageUtil.get` with default parameter, `ANY_SYM`
//!    footprint pruning, and witness-path replay).
//! 3. Soundness controls for non-constant keys and impure wrapper side effects.

use std::borrow::Cow;

use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::Rung2AliasOracle;
use erek_analysis::dataflow::pta::{PtaConfig, analyze_with_links_and_roots};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::module::{ClassData, EsModule, ModuleRequest};
use erek_ir::op::DefineClassData;
use erek_ir::ty::Ty;
use erek_ir::{
    Block, BlockId, CallKind, ClassId, Const, ConstId, Edge, EdgeKind, FuncId, FunctionData,
    FunctionKind, Inst, InstId, LitMethodKind, Modifiers, Module, Op, Sym, Value, ValueDef,
    ValueId,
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

/// Build an ArkUI `ViewPU` component class with either `@StorageLink(key_val)` or
/// `@Consume` (`this.initializeConsume(undefined, key_val)`), bridged `val -> __val`,
/// and `rerender()` forwarding `this.val` into `sink_sym`.
fn build_storage_or_consume_view(
    m: &mut Module,
    cid: ClassId,
    prefix: &str,
    is_consume: bool,
    make_key: impl FnOnce(&mut Module, BlockId) -> ValueId,
    sink_sym: Sym,
) -> (FuncId, ConstId) {
    let s_val = m.sym.intern("val");
    let s_bval = m.sym.intern("__val");
    let s_get = m.sym.intern("get");
    let s_create_link = m.sym.intern("createStorageLink");
    let s_init_consume = m.sym.intern("initializeConsume");
    let s_rerender = m.sym.intern("rerender");
    let s_empty = m.sym.intern("");
    let c_empty_str = m.consts.push(Const::String(s_empty));
    let c_undef = m.consts.push(Const::Undefined);

    let (f_ctor, b_ctor) = add_fn_in(
        m,
        cid,
        &format!("{prefix}_ctor"),
        FunctionKind::Constructor,
        3,
    );
    let p_ctor_this = m.functions[f_ctor.index()].params[2];
    let v_key = make_key(m, b_ctor);
    let v_wrapper = if is_consume {
        let v_u = load_const(m, b_ctor, c_undef);
        call_method(
            m,
            b_ctor,
            p_ctor_this,
            s_init_consume,
            vec![v_u, v_key],
            true,
        )
    } else {
        let v_init = load_const(m, b_ctor, c_empty_str);
        call_method(
            m,
            b_ctor,
            p_ctor_this,
            s_create_link,
            vec![v_key, v_init],
            true,
        )
    };
    store_prop(m, b_ctor, p_ctor_this, s_bval, v_wrapper);
    let _ = push_op(
        m,
        b_ctor,
        Op::Return {
            value: Some(p_ctor_this),
        },
        false,
    );

    let (f_getter, b_get) = add_fn_in(
        m,
        cid,
        &format!("{prefix}_get_val"),
        FunctionKind::Getter,
        3,
    );
    let p_get_this = m.functions[f_getter.index()].params[2];
    let v_bw = load_prop(m, b_get, p_get_this, s_bval);
    let v_got = call_method(m, b_get, v_bw, s_get, Vec::new(), true);
    let _ = push_op(m, b_get, Op::Return { value: Some(v_got) }, false);

    let (f_rerender, b_rr) = add_fn_in(
        m,
        cid,
        &format!("{prefix}_rerender"),
        FunctionKind::Function,
        3,
    );
    let p_rr_this = m.functions[f_rerender.index()].params[2];
    let v_read = load_prop(m, b_rr, p_rr_this, s_val);
    call_sink(m, b_rr, sink_sym, v_read);
    ret_none(m, b_rr);

    let c_val_n = m.consts.push(Const::String(s_val));
    let c_val_g = m.consts.push(Const::MethodRef {
        func: f_getter,
        kind: LitMethodKind::Getter,
    });
    let c_rr_n = m.consts.push(Const::String(s_rerender));
    let c_rr_m = m.consts.push(Const::method_ref(f_rerender));
    let c_cnt2 = m.consts.push(Const::Int32(2));
    let members = m
        .consts
        .push_array(vec![c_val_n, c_val_g, c_rr_n, c_rr_m, c_cnt2]);
    (f_ctor, members)
}

/// Test 1: `es2abc`-style `Op::DefineMethod` `#static_initializer` `Constants.KEY`
/// passed to `AppStorage.setOrCreate(Constants.KEY, taint)` taints `@StorageLink("sameKey")`
/// and does **not** taint `@StorageLink("otherKey")` (and likewise for 2nd-arg
/// `this.initializeConsume(undefined, Constants.KEY)`).
#[test]
fn static_initializer_constants_key_app_storage_isolates_storage_link() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lentry/src/main/ets/StaticInitStorage;");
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

    let s_empty = m.sym.intern("");
    let s_key = m.sym.intern("KEY");
    let s_prov_key = m.sym.intern("PROV_KEY");
    let s_other = m.sym.intern("OTHER");
    let s_same_val = m.sym.intern("sameKey");
    let s_prov_val = m.sym.intern("provSameKey");
    let s_other_val = m.sym.intern("otherKey");
    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_view_pu = m.sym.intern("ViewPU");
    let s_create = m.sym.intern("create");
    let s_add_prov = m.sym.intern("addProvidedVar");
    let s_sink_same = m.sym.intern("sink_same_key");
    let s_sink_other = m.sym.intern("sink_other_key");
    let s_sink_cons_same = m.sym.intern("sink_consume_same");
    let s_sink_cons_other = m.sym.intern("sink_consume_other");

    let c_same = m.consts.push(Const::String(s_same_val));
    let c_prov = m.consts.push(Const::String(s_prov_val));
    let c_other = m.consts.push(Const::String(s_other_val));
    let c_cnt0 = m.consts.push(Const::Int32(0));
    let empty_members = m.consts.push_array(vec![c_cnt0]);

    // `Constants` constructor + `#static_initializer` attached via `Op::DefineMethod`.
    let (f_const_ctor, b_cctor) = add_fn_in(&mut m, cid, "Constants", FunctionKind::Constructor, 3);
    let p_cc_this = m.functions[f_const_ctor.index()].params[2];
    let _ = push_op(
        &mut m,
        b_cctor,
        Op::Return {
            value: Some(p_cc_this),
        },
        false,
    );

    let (f_sinit, b_sinit) = add_fn_in(
        &mut m,
        cid,
        "#static_initializer",
        FunctionKind::Function,
        3,
    );
    let p_sinit_this = m.functions[f_sinit.index()].params[2];
    let v_same_init = load_const(&mut m, b_sinit, c_same);
    let v_prov_init = load_const(&mut m, b_sinit, c_prov);
    let v_other_init = load_const(&mut m, b_sinit, c_other);
    store_prop(&mut m, b_sinit, p_sinit_this, s_key, v_same_init);
    store_prop(&mut m, b_sinit, p_sinit_this, s_prov_key, v_prov_init);
    store_prop(&mut m, b_sinit, p_sinit_this, s_other, v_other_init);
    ret_none(&mut m, b_sinit);

    // `@StorageLink("sameKey")` vs `@StorageLink("otherKey")` views.
    let (f_view_same, m_view_same) = build_storage_or_consume_view(
        &mut m,
        cid,
        "ViewSame",
        false,
        |m, b| load_const(m, b, c_same),
        s_sink_same,
    );
    let (f_view_other, m_view_other) = build_storage_or_consume_view(
        &mut m,
        cid,
        "ViewOther",
        false,
        |m, b| load_const(m, b, c_other),
        s_sink_other,
    );

    // Provider view + `@Consume` 2nd-arg (`initializeConsume(undefined, Constants.PROV_KEY)`) views.
    let (f_prov_ctor, b_pctor) =
        add_fn_in(&mut m, cid, "ProvView_ctor", FunctionKind::Constructor, 3);
    let p_prov_this = m.functions[f_prov_ctor.index()].params[2];
    let (_, v_consts_in_prov) = push_op(
        &mut m,
        b_pctor,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: erek_ir::LexEnvKind::Plain,
        },
        true,
    );
    let v_pk_prov = load_prop(&mut m, b_pctor, v_consts_in_prov, s_prov_key);
    let s_taint_prov = m.sym.intern("TAINT_PROV");
    let v_t_prov = get_global(&mut m, b_pctor, s_taint_prov);
    let _ = call_method(
        &mut m,
        b_pctor,
        p_prov_this,
        s_add_prov,
        vec![v_pk_prov, v_t_prov],
        false,
    );
    let _ = push_op(
        &mut m,
        b_pctor,
        Op::Return {
            value: Some(p_prov_this),
        },
        false,
    );

    let (f_cons_same, m_cons_same) = build_storage_or_consume_view(
        &mut m,
        cid,
        "ConsSame",
        true,
        |m, b| {
            let (_, vc) = push_op(
                m,
                b,
                Op::GetLexVar {
                    env: erek_ir::EnvBase::Current,
                    level: 0,
                    slot: 0,
                    kind: erek_ir::LexEnvKind::Plain,
                },
                true,
            );
            load_prop(m, b, vc, s_prov_key)
        },
        s_sink_cons_same,
    );
    let (f_cons_other, m_cons_other) = build_storage_or_consume_view(
        &mut m,
        cid,
        "ConsOther",
        true,
        |m, b| {
            let (_, vc) = push_op(
                m,
                b,
                Op::GetLexVar {
                    env: erek_ir::EnvBase::Current,
                    level: 0,
                    slot: 0,
                    kind: erek_ir::LexEnvKind::Plain,
                },
                true,
            );
            load_prop(m, b, vc, s_other)
        },
        s_sink_cons_other,
    );

    // `func_main_0`: initializes `Constants` via `DefineMethod("#static_initializer")`,
    // writes `AppStorage.setOrCreate(Constants.KEY, TAINT_STORAGE)`, and mounts all views.
    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let _ = push_op(
        &mut m,
        b_main,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 1,
            kind: erek_ir::LexEnvKind::Plain,
        },
        true,
    );
    let (_, v_const_cls) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_const_ctor,
            heritage: None,
            members: empty_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );
    let c_sinit_ref = m.consts.push(Const::method_ref(f_sinit));
    let v_sinit_ref = load_const(&mut m, b_main, c_sinit_ref);
    let (_, v_sinit_fn) = push_op(
        &mut m,
        b_main,
        Op::DefineMethod {
            object: v_const_cls,
            name: s_empty,
            func: v_sinit_ref,
            length: 0,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_sinit_fn,
            this: Some(v_const_cls),
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_main,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: v_const_cls,
            kind: erek_ir::LexEnvKind::Plain,
        },
        false,
    );

    let v_as = get_global(&mut m, b_main, s_app_storage);
    let v_const_key = load_prop(&mut m, b_main, v_const_cls, s_key);
    let s_taint_storage = m.sym.intern("TAINT_STORAGE");
    let v_taint = get_global(&mut m, b_main, s_taint_storage);
    let _ = call_method(
        &mut m,
        b_main,
        v_as,
        s_set_or_create,
        vec![v_const_key, v_taint],
        false,
    );

    let v_vpu = get_global(&mut m, b_main, s_view_pu);
    for (v_ctor, v_members) in [
        (f_view_same, m_view_same),
        (f_view_other, m_view_other),
        (f_prov_ctor, empty_members),
        (f_cons_same, m_cons_same),
        (f_cons_other, m_cons_other),
    ] {
        let (_, v_cls) = push_op(
            &mut m,
            b_main,
            Op::DefineClass(Box::new(DefineClassData {
                ctor: v_ctor,
                heritage: Some(v_vpu),
                members: v_members,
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
        let _ = call_method(&mut m, b_main, v_vpu, s_create, vec![v_inst], false);
    }
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        ohos_lifecycle: true,
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "TAINT_STORAGE".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_PROV".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_same_key".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_other_key".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_consume_same".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_consume_other".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };

    let rep = crate::run_taint(&m, &cfg);
    for expected in ["sink_same_key", "sink_consume_same"] {
        assert!(
            rep.hits
                .iter()
                .any(|h| h.sink == expected && !h.path.is_empty()),
            "expected hit with witness path on {expected}, got {:?}",
            rep.hits
        );
    }
    for forbidden in ["sink_other_key", "sink_consume_other"] {
        assert!(
            !rep.hits.iter().any(|h| h.sink == forbidden),
            "Constants.KEY must NOT cross-taint {forbidden} via ANY_SYM: {:?}",
            rep.hits
        );
    }
}

/// Helper: synthesize a `StorageUtil` class with thin `setOrCreate(key, val)` and
/// `get(key, defaultVal?)` (`AppStorage.get(key) ?? defaultVal`) static methods.
fn build_storage_util_methods(m: &mut Module, cid: ClassId) -> (FuncId, FuncId, ConstId) {
    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let c_undef = m.consts.push(Const::Undefined);

    let (f_util_ctor, b_uctor) = add_fn_in(m, cid, "StorageUtil", FunctionKind::Constructor, 3);
    let p_uc_this = m.functions[f_util_ctor.index()].params[2];
    let _ = push_op(
        m,
        b_uctor,
        Op::Return {
            value: Some(p_uc_this),
        },
        false,
    );

    // `static setOrCreate(key, val) { AppStorage.setOrCreate(key, val); }`
    let (f_soc, b_soc) = add_fn_in(m, cid, "StorageUtil_setOrCreate", FunctionKind::Function, 5);
    let p_soc_key = m.functions[f_soc.index()].params[3];
    let p_soc_val = m.functions[f_soc.index()].params[4];
    let v_as_w = get_global(m, b_soc, s_app_storage);
    let _ = call_method(
        m,
        b_soc,
        v_as_w,
        s_set_or_create,
        vec![p_soc_key, p_soc_val],
        false,
    );
    ret_none(m, b_soc);

    // `static get(key, defaultVal) { const r = AppStorage.get(key); return r !== undefined ? r : defaultVal; }`
    let (f_get, b_get_entry) = add_fn_in(m, cid, "StorageUtil_get", FunctionKind::Function, 5);
    let p_get_key = m.functions[f_get.index()].params[3];
    let p_get_def = m.functions[f_get.index()].params[4];
    let b_ret_got = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let b_ret_def = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let b_join = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.functions[f_get.index()]
        .blocks
        .extend([b_ret_got, b_ret_def, b_join]);

    let v_as_r = get_global(m, b_get_entry, s_app_storage);
    let v_got = call_method(m, b_get_entry, v_as_r, s_get, vec![p_get_key], true);
    let v_undef = load_const(m, b_get_entry, c_undef);
    let (_, v_cmp) = push_op(
        m,
        b_get_entry,
        Op::Compare {
            op: erek_ir::op::CmpOp::StrictNotEq,
            lhs: v_got,
            rhs: v_undef,
        },
        true,
    );
    let _ = push_op(
        m,
        b_get_entry,
        Op::CondBranch {
            cond: v_cmp,
            true_dest: b_ret_got,
            false_dest: b_ret_def,
        },
        false,
    );
    m.blocks[b_ret_got.index()].preds = vec![Edge {
        from: b_get_entry,
        kind: EdgeKind::Normal,
    }];
    m.blocks[b_ret_def.index()].preds = vec![Edge {
        from: b_get_entry,
        kind: EdgeKind::Normal,
    }];
    m.blocks[b_join.index()].preds = vec![
        Edge {
            from: b_ret_got,
            kind: EdgeKind::Normal,
        },
        Edge {
            from: b_ret_def,
            kind: EdgeKind::Normal,
        },
    ];
    let _ = push_op(m, b_ret_got, Op::Branch { dest: b_join }, false);
    let _ = push_op(m, b_ret_def, Op::Branch { dest: b_join }, false);
    let (_, v_ret_phi) = push_op(
        m,
        b_join,
        Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: b_ret_got,
                        kind: EdgeKind::Normal,
                    },
                    v_got,
                ),
                (
                    Edge {
                        from: b_ret_def,
                        kind: EdgeKind::Normal,
                    },
                    p_get_def,
                ),
            ],
        },
        true,
    );
    let _ = push_op(
        m,
        b_join,
        Op::Return {
            value: Some(v_ret_phi),
        },
        false,
    );

    let c_soc_n = m.consts.push(Const::String(s_set_or_create));
    let c_soc_m = m.consts.push(Const::method_ref(f_soc));
    let c_get_n = m.consts.push(Const::String(s_get));
    let c_get_m = m.consts.push(Const::method_ref(f_get));
    let c_cnt0 = m.consts.push(Const::Int32(0));
    let util_members = m
        .consts
        .push_array(vec![c_soc_n, c_soc_m, c_get_n, c_get_m, c_cnt0]);
    (f_util_ctor, f_soc, util_members)
}

/// Test 2: Thin `StorageUtil.setOrCreate(key, val)` + `StorageUtil.get(key, defaultVal?)`
/// called with `"secretKey"` (tainted) and `"photosGlobalContext"` (clean `ctx`;
/// `old = ctx.area; ctx.area = EL1; ctx.area = old; sink(ctx.area)`) taints
/// `StorageUtil.get("secretKey")` and `StorageUtil.get("missingKey", taintDefault)`
/// with valid witness paths while keeping `StorageUtil.get("photosGlobalContext")`
/// and `ctx.area` completely untainted and pruning `APP_STORAGE_ANY_SYM`.
#[test]
fn thin_storage_util_wrappers_specialize_constant_keys_without_ctx_cascade() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lentry/src/main/ets/StorageUtilTest;");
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

    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_area = m.sym.intern("area");
    let s_secret_key = m.sym.intern("secretKey");
    let s_ctx_key = m.sym.intern("photosGlobalContext");
    let s_missing_key = m.sym.intern("missingKey");
    let s_el1 = m.sym.intern("EL1");
    let s_el2 = m.sym.intern("EL2");
    let s_sink_secret = m.sym.intern("sink_secret");
    let s_sink_def = m.sym.intern("sink_default_arg");
    let s_sink_ctx_area = m.sym.intern("sink_ctx_area");
    let s_sink_ctx_whole = m.sym.intern("sink_ctx_whole");

    let c_secret_k = m.consts.push(Const::String(s_secret_key));
    let c_ctx_k = m.consts.push(Const::String(s_ctx_key));
    let c_missing_k = m.consts.push(Const::String(s_missing_key));
    let c_el1 = m.consts.push(Const::String(s_el1));
    let c_el2 = m.consts.push(Const::String(s_el2));
    let empty_shape = m.consts.push_object(Vec::new(), Vec::new());

    let (f_util_ctor, _f_soc, util_members) = build_storage_util_methods(&mut m, cid);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_util) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_util_ctor,
            heritage: None,
            members: util_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );

    // 1. `StorageUtil.setOrCreate("secretKey", TAINT_CAMERA_SHOT)`
    let v_sk_w = load_const(&mut m, b_main, c_secret_k);
    let s_taint_shot = m.sym.intern("TAINT_CAMERA_SHOT");
    let v_taint_shot = get_global(&mut m, b_main, s_taint_shot);
    let _ = call_method(
        &mut m,
        b_main,
        v_util,
        s_set_or_create,
        vec![v_sk_w, v_taint_shot],
        false,
    );

    // 2. `StorageUtil.setOrCreate("photosGlobalContext", cleanCtx)`
    let (_, v_clean_ctx) = push_op(&mut m, b_main, Op::AllocObject { shape: empty_shape }, true);
    let v_el2 = load_const(&mut m, b_main, c_el2);
    store_prop(&mut m, b_main, v_clean_ctx, s_area, v_el2);
    let v_ck_w = load_const(&mut m, b_main, c_ctx_k);
    let _ = call_method(
        &mut m,
        b_main,
        v_util,
        s_set_or_create,
        vec![v_ck_w, v_clean_ctx],
        false,
    );

    // 3. True positive: `StorageUtil.get("secretKey") -> sink_secret`
    let v_sk_r = load_const(&mut m, b_main, c_secret_k);
    let v_got_secret = call_method(&mut m, b_main, v_util, s_get, vec![v_sk_r], true);
    call_sink(&mut m, b_main, s_sink_secret, v_got_secret);

    // 4. True positive: `StorageUtil.get("missingKey", TAINT_DEF) -> sink_default_arg`
    let v_mk_r = load_const(&mut m, b_main, c_missing_k);
    let s_taint_def = m.sym.intern("TAINT_DEF");
    let v_taint_def = get_global(&mut m, b_main, s_taint_def);
    let v_got_def = call_method(
        &mut m,
        b_main,
        v_util,
        s_get,
        vec![v_mk_r, v_taint_def],
        true,
    );
    call_sink(&mut m, b_main, s_sink_def, v_got_def);

    // 5. Clean context (`MediaSaveManager` pattern):
    //    `ctx = StorageUtil.get("photosGlobalContext"); old = ctx.area; ctx.area = EL1; ctx.area = old; sink(ctx.area)`
    let v_ck_r = load_const(&mut m, b_main, c_ctx_k);
    let v_ctx = call_method(&mut m, b_main, v_util, s_get, vec![v_ck_r], true);
    let v_old_area = load_prop(&mut m, b_main, v_ctx, s_area);
    let v_el1 = load_const(&mut m, b_main, c_el1);
    store_prop(&mut m, b_main, v_ctx, s_area, v_el1);
    store_prop(&mut m, b_main, v_ctx, s_area, v_old_area);
    let v_final_area = load_prop(&mut m, b_main, v_ctx, s_area);
    call_sink(&mut m, b_main, s_sink_ctx_area, v_final_area);
    call_sink(&mut m, b_main, s_sink_ctx_whole, v_ctx);
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "TAINT_CAMERA_SHOT".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_DEF".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_secret".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_default_arg".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_ctx_area".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_ctx_whole".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };

    let prepared = crate::PreparedModule::borrowed(&m, &cfg);
    let reg = SummaryRegistry::with_builtins();
    let (cg, links, ps, oracle) = build_rung2_parts(prepared.module(), None);
    let prob = TaintProblem::new_with_indexed(
        prepared.module(),
        Cow::Owned(links),
        ps,
        &cg,
        oracle,
        &reg,
        &cfg,
        None,
    );
    assert!(
        !prob.arkui.has_dynamic_app_storage_writer,
        "fully-specialized StorageUtil.setOrCreate must prune APP_STORAGE_ANY_SYM writer"
    );
    assert!(
        prob.arkui.dynamic_app_storage_reader_funcs().is_empty(),
        "fully-specialized StorageUtil.get must prune APP_STORAGE_ANY_SYM reader"
    );
    assert_eq!(
        prob.arkui.specialized_thin_storage_calls.len(),
        5,
        "all 5 constant-key StorageUtil call sites must be specialized"
    );

    let rep = crate::run_taint_prepared(&prepared, &cfg);
    for expected in ["sink_secret", "sink_default_arg"] {
        assert!(
            rep.hits
                .iter()
                .any(|h| h.sink == expected && !h.path.is_empty()),
            "expected hit with non-empty witness path on {expected}, got {:?}",
            rep.hits
        );
    }
    for forbidden in ["sink_ctx_area", "sink_ctx_whole"] {
        assert!(
            !rep.hits.iter().any(|h| h.sink == forbidden),
            "photosGlobalContext must stay completely clean (zero false positive on {forbidden}): {:?}",
            rep.hits
        );
    }
}

/// Test 3 (Soundness control): Calling `StorageUtil.setOrCreate(dynamicKey, taint)`
/// with a non-constant key still soundly taints `StorageUtil.get("photosGlobalContext")`.
#[test]
fn thin_storage_util_dynamic_key_writer_soundly_taints_constant_reader() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lentry/src/main/ets/StorageUtilDynSoundness;");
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

    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_ctx_key = m.sym.intern("photosGlobalContext");
    let s_dyn_key = m.sym.intern("RUNTIME_DYN_KEY");
    let s_taint = m.sym.intern("TAINT_DYN");
    let s_sink = m.sym.intern("sink_dyn_sound");

    let c_ctx_k = m.consts.push(Const::String(s_ctx_key));
    let (f_util_ctor, _f_soc, util_members) = build_storage_util_methods(&mut m, cid);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_util) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_util_ctor,
            heritage: None,
            members: util_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );

    // Non-constant key write: `StorageUtil.setOrCreate(RUNTIME_DYN_KEY, TAINT_DYN)`
    let v_dyn_k = get_global(&mut m, b_main, s_dyn_key);
    let v_taint = get_global(&mut m, b_main, s_taint);
    let _ = call_method(
        &mut m,
        b_main,
        v_util,
        s_set_or_create,
        vec![v_dyn_k, v_taint],
        false,
    );

    // Constant-key read: `StorageUtil.get("photosGlobalContext")` must still observe `ANY_SYM`!
    let v_ck_r = load_const(&mut m, b_main, c_ctx_k);
    let v_got = call_method(&mut m, b_main, v_util, s_get, vec![v_ck_r], true);
    call_sink(&mut m, b_main, s_sink, v_got);
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_DYN".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink_dyn_sound".to_owned(),
        }],
        ..TaintConfig::default()
    };

    let rep = crate::run_taint(&m, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_dyn_sound" && !h.path.is_empty()),
        "dynamic-key StorageUtil.setOrCreate must soundly taint StorageUtil.get(\"photosGlobalContext\"): {:?}",
        rep.hits
    );
}

/// Test 4 (Soundness control): An impure wrapper that also performs a global/property
/// store must NOT be specialized away.
#[test]
fn impure_storage_wrapper_with_side_effect_is_not_specialized() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lentry/src/main/ets/ImpureStorageWrapper;");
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

    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_side_leak = m.sym.intern("SIDE_LEAK");
    let s_clean_key = m.sym.intern("cleanKey");
    let s_taint = m.sym.intern("TAINT_SIDE");
    let s_sink = m.sym.intern("sink_side_leak");
    let c_clean_k = m.consts.push(Const::String(s_clean_key));

    let (f_impure, b_imp) = add_fn_in(&mut m, cid, "impure_set", FunctionKind::Function, 5);
    let p_k = m.functions[f_impure.index()].params[3];
    let p_v = m.functions[f_impure.index()].params[4];
    let v_as = get_global(&mut m, b_imp, s_app_storage);
    let _ = call_method(&mut m, b_imp, v_as, s_set_or_create, vec![p_k, p_v], false);
    let _ = push_op(
        &mut m,
        b_imp,
        Op::StoreGlobal {
            name: s_side_leak,
            value: p_v,
        },
        false,
    );
    ret_none(&mut m, b_imp);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, vf) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_impure,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let v_k = load_const(&mut m, b_main, c_clean_k);
    let v_t = get_global(&mut m, b_main, s_taint);
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf,
            this: None,
            args: vec![v_k, v_t],
            kind: CallKind::Direct,
        },
        false,
    );
    let v_leaked = get_global(&mut m, b_main, s_side_leak);
    call_sink(&mut m, b_main, s_sink, v_leaked);
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_SIDE".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink_side_leak".to_owned(),
        }],
        ..TaintConfig::default()
    };

    let rep = crate::run_taint(&m, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_side_leak" && !h.path.is_empty()),
        "impure wrapper side-effect must not be suppressed: {:?}",
        rep.hits
    );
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

/// Test 5: Multi-call `if (AppStorage.has(key)) { AppStorage.set(key, val); } else {
/// hilog.warn(0, "TAG", "missing"); AppStorage.setOrCreate(key, val); }` + multi-branch
/// `AppStorage.has` / `AppStorage.get` specializes constant keys and prunes `APP_STORAGE_ANY_SYM`
/// even when `@ohos.hilog.warn` is a configured sink (because all `hilog.warn` args are constants).
#[test]
fn multi_call_has_set_set_or_create_with_const_hilog_warn_specializes_and_prunes() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lentry/src/main/ets/MultiCallStorageUtil;");
    let s_hilog_mod = m.sym.intern("@ohos.hilog");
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
                specifier: s_hilog_mod,
                lazy: false,
            }],
            ..EsModule::default()
        }),
    });

    let s_app_storage = m.sym.intern("AppStorage");
    let s_has = m.sym.intern("has");
    let s_set = m.sym.intern("set");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_warn = m.sym.intern("warn");
    let s_put = m.sym.intern("put");
    let s_fetch = m.sym.intern("fetch");
    let s_secret_k = m.sym.intern("secretKey");
    let s_clean_k = m.sym.intern("cleanKey");
    let s_tag = m.sym.intern("StorageUtil");
    let s_missing = m.sym.intern("missing key, creating");
    let s_empty = m.sym.intern("");
    let s_taint = m.sym.intern("TAINT_MULTI_SRC");
    let s_sink_secret = m.sym.intern("sink_multi_secret");
    let s_sink_clean = m.sym.intern("sink_multi_clean");

    let c_zero = m.consts.push(Const::Int32(0));
    let c_tag = m.consts.push(Const::String(s_tag));
    let c_missing = m.consts.push(Const::String(s_missing));
    let c_empty = m.consts.push(Const::String(s_empty));
    let c_clean_val = m.consts.push(Const::Int32(42));
    let c_secret_k = m.consts.push(Const::String(s_secret_k));
    let c_clean_k = m.consts.push(Const::String(s_clean_k));

    let (f_ctor, b_ctor) = add_fn_in(&mut m, cid, "MultiUtil_ctor", FunctionKind::Constructor, 3);
    let p_ctor_this = m.functions[f_ctor.index()].params[2];
    let _ = push_op(
        &mut m,
        b_ctor,
        Op::Return {
            value: Some(p_ctor_this),
        },
        false,
    );

    // `static put(key, val)`:
    // `if (AppStorage.has(key)) { AppStorage.set(key, val); } else { hilog.warn(0, "StorageUtil", "missing key, creating"); AppStorage.setOrCreate(key, val); }`
    let (f_put, b_put_entry) = add_fn_in(&mut m, cid, "MultiUtil_put", FunctionKind::Function, 5);
    let b_put_then = add_block(&mut m, f_put);
    let b_put_else = add_block(&mut m, f_put);
    let b_put_exit = add_block(&mut m, f_put);
    let p_put_k = m.functions[f_put.index()].params[3];
    let p_put_v = m.functions[f_put.index()].params[4];

    let v_as0 = get_global(&mut m, b_put_entry, s_app_storage);
    let v_exists = call_method(&mut m, b_put_entry, v_as0, s_has, vec![p_put_k], true);
    let _ = push_op(
        &mut m,
        b_put_entry,
        Op::CondBranch {
            cond: v_exists,
            true_dest: b_put_then,
            false_dest: b_put_else,
        },
        false,
    );
    link_edge(&mut m, b_put_entry, b_put_then, EdgeKind::Normal);
    link_edge(&mut m, b_put_entry, b_put_else, EdgeKind::Normal);

    let v_as_then = get_global(&mut m, b_put_then, s_app_storage);
    let _ = call_method(
        &mut m,
        b_put_then,
        v_as_then,
        s_set,
        vec![p_put_k, p_put_v],
        false,
    );
    let _ = push_op(&mut m, b_put_then, Op::Branch { dest: b_put_exit }, false);
    link_edge(&mut m, b_put_then, b_put_exit, EdgeKind::Normal);

    let (_, v_hilog_ns) = push_op(
        &mut m,
        b_put_else,
        Op::GetModuleNamespace { index: 0 },
        true,
    );
    let v_dom = load_const(&mut m, b_put_else, c_zero);
    let v_tag = load_const(&mut m, b_put_else, c_tag);
    let v_msg = load_const(&mut m, b_put_else, c_missing);
    let _ = call_method(
        &mut m,
        b_put_else,
        v_hilog_ns,
        s_warn,
        vec![v_dom, v_tag, v_msg],
        false,
    );
    let v_as_else = get_global(&mut m, b_put_else, s_app_storage);
    let _ = call_method(
        &mut m,
        b_put_else,
        v_as_else,
        s_set_or_create,
        vec![p_put_k, p_put_v],
        false,
    );
    let _ = push_op(&mut m, b_put_else, Op::Branch { dest: b_put_exit }, false);
    link_edge(&mut m, b_put_else, b_put_exit, EdgeKind::Normal);
    ret_none(&mut m, b_put_exit);

    // `static fetch(key)`: `if (AppStorage.has(key)) { return AppStorage.get(key); } return "";`
    let (f_fetch, b_f_entry) = add_fn_in(&mut m, cid, "MultiUtil_fetch", FunctionKind::Function, 4);
    let b_f_then = add_block(&mut m, f_fetch);
    let b_f_else = add_block(&mut m, f_fetch);
    let p_f_k = m.functions[f_fetch.index()].params[3];
    let v_fas = get_global(&mut m, b_f_entry, s_app_storage);
    let v_fhas = call_method(&mut m, b_f_entry, v_fas, s_has, vec![p_f_k], true);
    let _ = push_op(
        &mut m,
        b_f_entry,
        Op::CondBranch {
            cond: v_fhas,
            true_dest: b_f_then,
            false_dest: b_f_else,
        },
        false,
    );
    link_edge(&mut m, b_f_entry, b_f_then, EdgeKind::Normal);
    link_edge(&mut m, b_f_entry, b_f_else, EdgeKind::Normal);

    let v_fas2 = get_global(&mut m, b_f_then, s_app_storage);
    let v_fgot = call_method(&mut m, b_f_then, v_fas2, s_get, vec![p_f_k], true);
    let _ = push_op(
        &mut m,
        b_f_then,
        Op::Return {
            value: Some(v_fgot),
        },
        false,
    );

    let v_fempty = load_const(&mut m, b_f_else, c_empty);
    let _ = push_op(
        &mut m,
        b_f_else,
        Op::Return {
            value: Some(v_fempty),
        },
        false,
    );

    let c_put_n = m.consts.push(Const::String(s_put));
    let c_put_m = m.consts.push(Const::method_ref(f_put));
    let c_fetch_n = m.consts.push(Const::String(s_fetch));
    let c_fetch_m = m.consts.push(Const::method_ref(f_fetch));
    let members = m
        .consts
        .push_array(vec![c_put_n, c_put_m, c_fetch_n, c_fetch_m, c_zero]);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, v_util) = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_ctor,
            heritage: None,
            members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );

    let v_sk = load_const(&mut m, b_main, c_secret_k);
    let v_taint = get_global(&mut m, b_main, s_taint);
    let _ = call_method(&mut m, b_main, v_util, s_put, vec![v_sk, v_taint], false);

    let v_ck = load_const(&mut m, b_main, c_clean_k);
    let v_cval = load_const(&mut m, b_main, c_clean_val);
    let _ = call_method(&mut m, b_main, v_util, s_put, vec![v_ck, v_cval], false);

    let v_sk_r = load_const(&mut m, b_main, c_secret_k);
    let v_got_secret = call_method(&mut m, b_main, v_util, s_fetch, vec![v_sk_r], true);
    call_sink(&mut m, b_main, s_sink_secret, v_got_secret);

    let v_ck_r = load_const(&mut m, b_main, c_clean_k);
    let v_got_clean = call_method(&mut m, b_main, v_util, s_fetch, vec![v_ck_r], true);
    call_sink(&mut m, b_main, s_sink_clean, v_got_clean);
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_MULTI_SRC".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "@ohos.hilog.warn".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_multi_secret".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_multi_clean".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };

    let prepared = crate::PreparedModule::borrowed(&m, &cfg);
    let reg = SummaryRegistry::with_builtins();
    let (cg, links, ps, oracle) = build_rung2_parts(prepared.module(), None);
    let prob = TaintProblem::new_with_indexed(
        prepared.module(),
        Cow::Owned(links),
        ps,
        &cg,
        oracle,
        &reg,
        &cfg,
        None,
    );
    assert!(
        !prob.arkui.has_dynamic_app_storage_writer,
        "multi-call put(has/set/setOrCreate + const hilog.warn) must prune APP_STORAGE_ANY_SYM writer"
    );
    assert!(
        prob.arkui.dynamic_app_storage_reader_funcs().is_empty(),
        "multi-call fetch(has/get) must prune APP_STORAGE_ANY_SYM reader"
    );
    assert_eq!(prob.arkui.specialized_thin_storage_calls.len(), 4);

    let rep = crate::run_taint_prepared(&prepared, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_multi_secret" && !h.path.is_empty()),
        "expected secretKey hit: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.sink == "sink_multi_clean"),
        "cleanKey must not suffer cross-key taint bleed: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.sink == "@ohos.hilog.warn"),
        "constant-only hilog.warn must not produce a sink hit: {:?}",
        rep.hits
    );
}

/// Test 6 (Critical Soundness): A wrapper calling `hilog.info(0, "TAG", val)` where
/// `@ohos.hilog.info` is a configured sink and `val` is dynamic MUST NOT be bypassed!
#[test]
fn storage_wrapper_logging_tainted_val_to_hilog_sink_is_not_bypassed() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lentry/src/main/ets/HilogValLeakWrapper;");
    let s_hilog_mod = m.sym.intern("@ohos.hilog");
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
                specifier: s_hilog_mod,
                lazy: false,
            }],
            ..EsModule::default()
        }),
    });

    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_info = m.sym.intern("info");
    let s_key = m.sym.intern("loggedKey");
    let s_tag = m.sym.intern("TAG");
    let s_taint = m.sym.intern("TAINT_LOGGED_VAL");
    let c_zero = m.consts.push(Const::Int32(0));
    let c_tag = m.consts.push(Const::String(s_tag));
    let c_key = m.consts.push(Const::String(s_key));

    let (f_wrap, b_wrap) = add_fn_in(&mut m, cid, "put_and_log", FunctionKind::Function, 5);
    let p_k = m.functions[f_wrap.index()].params[3];
    let p_v = m.functions[f_wrap.index()].params[4];
    let (_, v_hilog_ns) = push_op(&mut m, b_wrap, Op::GetModuleNamespace { index: 0 }, true);
    let v_dom = load_const(&mut m, b_wrap, c_zero);
    let v_tag = load_const(&mut m, b_wrap, c_tag);
    let _ = call_method(
        &mut m,
        b_wrap,
        v_hilog_ns,
        s_info,
        vec![v_dom, v_tag, p_v],
        false,
    );
    let v_as = get_global(&mut m, b_wrap, s_app_storage);
    let _ = call_method(&mut m, b_wrap, v_as, s_set_or_create, vec![p_k, p_v], false);
    ret_none(&mut m, b_wrap);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, vf) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_wrap,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let v_k = load_const(&mut m, b_main, c_key);
    let v_taint = get_global(&mut m, b_main, s_taint);
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf,
            this: None,
            args: vec![v_k, v_taint],
            kind: CallKind::Direct,
        },
        false,
    );
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_LOGGED_VAL".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "@ohos.hilog.info".to_owned(),
        }],
        ..TaintConfig::default()
    };

    let prepared = crate::PreparedModule::borrowed(&m, &cfg);
    let reg = SummaryRegistry::with_builtins();
    let (cg, links, ps, oracle) = build_rung2_parts(prepared.module(), None);
    let prob = TaintProblem::new_with_indexed(
        prepared.module(),
        Cow::Owned(links),
        ps,
        &cg,
        oracle,
        &reg,
        &cfg,
        None,
    );
    assert!(
        prob.arkui.specialized_thin_storage_calls.is_empty(),
        "wrapper logging dynamic val into @ohos.hilog.info sink MUST NOT be specialized!"
    );

    let rep = crate::run_taint_prepared(&prepared, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "@ohos.hilog.info" && !h.path.is_empty()),
        "hilog.info sink hit inside wrapper must be reported: {:?}",
        rep.hits
    );
}

/// Test 7: When a thin wrapper class (`StorageUtil`) is marked `externally_invocable`
/// by PTA (passed to an unknown external hook `registerGlobalUtil(StorageUtil)`),
/// `APP_STORAGE_ANY_SYM` is STILL soundly pruned whenever 100% of `GapCallGraph`
/// call sites are constant-key specialized and the wrapper is not an `initial_seeds` root.
#[test]
fn externally_invocable_thin_wrapper_prunes_any_sym_when_all_callers_specialized() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lentry/src/main/ets/ExportedStorageUtil;");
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

    let s_register_ext = m.sym.intern("registerGlobalUtil");
    let s_secret_k = m.sym.intern("secretKey");
    let s_clean_k = m.sym.intern("cleanKey");
    let s_taint = m.sym.intern("TAINT_EXP_SRC");
    let s_sink_secret = m.sym.intern("sink_exp_secret");
    let s_sink_clean = m.sym.intern("sink_exp_clean");

    let c_secret_k = m.consts.push(Const::String(s_secret_k));
    let c_clean_k = m.consts.push(Const::String(s_clean_k));
    let c_clean_v = m.consts.push(Const::Int32(7));

    let (f_util_ctor, f_soc, util_members) = build_storage_util_methods(&mut m, cid);
    let f_get = FuncId::new(f_soc.raw() + 1);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let _ = push_op(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_util_ctor,
            heritage: None,
            members: util_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );
    let (_, vf_soc) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_soc,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 2,
        },
        true,
    );
    let (_, vf_get) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_get,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        true,
    );

    // Escape `vf_soc` and `vf_get` to an unknown external function so PTA marks both
    // wrapper functions `externally_invocable == true` while direct call sites remain
    // `resolution_complete == true`.
    let v_reg = get_global(&mut m, b_main, s_register_ext);
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: v_reg,
            this: None,
            args: vec![vf_soc, vf_get],
            kind: CallKind::Direct,
        },
        false,
    );

    let v_sk = load_const(&mut m, b_main, c_secret_k);
    let v_taint = get_global(&mut m, b_main, s_taint);
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_soc,
            this: None,
            args: vec![v_sk, v_taint],
            kind: CallKind::Direct,
        },
        false,
    );

    let v_ck = load_const(&mut m, b_main, c_clean_k);
    let v_cv = load_const(&mut m, b_main, c_clean_v);
    let _ = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_soc,
            this: None,
            args: vec![v_ck, v_cv],
            kind: CallKind::Direct,
        },
        false,
    );

    let v_sk_r = load_const(&mut m, b_main, c_secret_k);
    let (_, v_got_s) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_get,
            this: None,
            args: vec![v_sk_r],
            kind: CallKind::Direct,
        },
        true,
    );
    call_sink(&mut m, b_main, s_sink_secret, v_got_s);

    let v_ck_r = load_const(&mut m, b_main, c_clean_k);
    let (_, v_got_c) = push_op(
        &mut m,
        b_main,
        Op::Call {
            callee: vf_get,
            this: None,
            args: vec![v_ck_r],
            kind: CallKind::Direct,
        },
        true,
    );
    call_sink(&mut m, b_main, s_sink_clean, v_got_c);
    ret_none(&mut m, b_main);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_EXP_SRC".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_exp_secret".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_exp_clean".to_owned(),
            },
        ],
        ..TaintConfig::default()
    };

    let prepared = crate::PreparedModule::borrowed(&m, &cfg);
    let reg = SummaryRegistry::with_builtins();
    let (cg, links, ps, oracle) = build_rung2_parts(prepared.module(), None);
    assert!(
        oracle.is_func_externally_invocable(f_soc),
        "escaping StorageUtil to registerGlobalUtil must mark setOrCreate externally_invocable in PTA"
    );
    let prob = TaintProblem::new_with_indexed(
        prepared.module(),
        Cow::Owned(links),
        ps,
        &cg,
        oracle,
        &reg,
        &cfg,
        None,
    );
    assert!(
        !prob.arkui.has_dynamic_app_storage_writer,
        "IFDS-unreachable externally_invocable wrapper must still prune APP_STORAGE_ANY_SYM writer"
    );
    assert!(
        prob.arkui.dynamic_app_storage_reader_funcs().is_empty(),
        "IFDS-unreachable externally_invocable wrapper must still prune APP_STORAGE_ANY_SYM reader"
    );

    let rep = crate::run_taint_prepared(&prepared, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink == "sink_exp_secret" && !h.path.is_empty()),
        "expected secretKey hit: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.sink == "sink_exp_clean"),
        "cleanKey must stay clean even when StorageUtil is externally_invocable: {:?}",
        rep.hits
    );
}
