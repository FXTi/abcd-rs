use super::*;
use crate::platform::test_support::{TEST_HOST_CTX_GLOBAL, TEST_HOST_INTENT_GLOBAL, TestHostModel};
use erek_analysis::dataflow::heap::FieldKey;
use erek_analysis::lifecycle::DEFAULT_LIFECYCLE_HARNESS_FUNC;
use erek_ir::consts::Const;
use erek_ir::function::{Block, FunctionData, Inst, Value};
use erek_ir::module::{ClassData, FunctionKind, Modifiers};
use erek_ir::ty::Ty;
use erek_ir::{BlockId, CallKind, ClassId, DefineClassData, ValueDef, ValueId};

fn add_fn(
    m: &mut Module,
    cid: ClassId,
    name: &str,
    kind: FunctionKind,
    num_params: u16,
) -> (FuncId, BlockId, Vec<ValueId>) {
    let sym = m.sym.intern(name);
    let fid = FuncId::new(m.functions.len() as u32);
    let mut fd = FunctionData::new(cid, sym, kind);
    fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    if name == "func_main_0" {
        fd.role = erek_ir::FuncRole::ModuleInit;
    } else if name == "<cctor>" {
        fd.role = erek_ir::FuncRole::ClassStaticInit;
    }
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    fd.blocks.push(bid);
    let mut params = Vec::with_capacity(num_params as usize);
    for idx in 0..num_params {
        let vid = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Param(idx),
            ty: Ty::Any,
        });
        params.push(vid);
    }
    fd.params.clone_from(&params);
    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);
    (fid, bid, params)
}

fn emit_val(m: &mut Module, block: BlockId, op: Op) -> ValueId {
    let iid = InstId::new(m.insts.len() as u32);
    let vid = ValueId::new(m.values.len() as u32);
    m.insts.push(Inst {
        op,
        result: Some(vid),
        block,
        loc: None,
    });
    m.values.push(Value {
        def: ValueDef::Inst(iid),
        ty: Ty::Any,
    });
    m.blocks[block.index()].insts.push(iid);
    vid
}

fn emit_void(m: &mut Module, block: BlockId, op: Op) -> InstId {
    let iid = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op,
        result: None,
        block,
        loc: None,
    });
    m.blocks[block.index()].insts.push(iid);
    iid
}

/// `#73`: Verify `report.hits` sorts strictly by `(call, position, fact, sink)`
/// when multiple distinct `TaintFact`s and matching `SinkSpec`s collide on the
/// exact same `(call, position)`.
#[test]
fn hits_sort_strictly_by_fact_and_sink_at_same_call_and_position() {
    let mut m = Module::new();
    let d_glob = m.sym.intern("L_GLOBAL;");
    let n_glob = m.sym.intern("_GLOBAL");
    let cid = ClassId::new(0);
    m.classes.push(ClassData::new(d_glob, n_glob));

    // Intern `first_prop` before `second_prop` so `Sym(first_prop) < Sym(second_prop)`.
    let sym_first = m.sym.intern("first_prop");
    let sym_second = m.sym.intern("second_prop");
    assert!(sym_first < sym_second);

    // Internal sink body named `"alpha_sink"` loaded via `LoadConst(MethodRef)` and
    // stored on `globalThis.zeta_sink` so callee-name resolution yields BOTH
    // `"zeta_sink"` and `"alpha_sink"` at the exact same call site.
    let (sink_fn, b_sink, _) = add_fn(&mut m, cid, "alpha_sink", FunctionKind::Function, 4);
    emit_void(&mut m, b_sink, Op::Return { value: None });

    let (_main_fn, b_main, _) = add_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let src_sym = m.sym.intern("TAINT_SRC");
    let taint = emit_val(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: src_sym,
            default: None,
        },
    );
    let empty_shape = m.consts.push_object(Vec::new(), Vec::new());
    let obj = emit_val(&mut m, b_main, Op::AllocObject { shape: empty_shape });

    // Store `second_prop` FIRST and `first_prop` SECOND so solver arrival order
    // at the sink is `[second_prop, first_prop]` (`fact[0] > fact[1]` prior to sort).
    emit_void(
        &mut m,
        b_main,
        Op::StoreProp {
            object: obj,
            name: sym_second,
            value: taint,
        },
    );
    emit_void(
        &mut m,
        b_main,
        Op::StoreProp {
            object: obj,
            name: sym_first,
            value: taint,
        },
    );

    let zeta_sym = m.sym.intern("zeta_sink");
    let sink_ref_cid = m.consts.push(Const::method_ref(sink_fn));
    let sink_ref_v = emit_val(&mut m, b_main, Op::LoadConst(sink_ref_cid));
    emit_void(
        &mut m,
        b_main,
        Op::StoreGlobal {
            name: zeta_sym,
            value: sink_ref_v,
        },
    );
    let dyn_callee = emit_val(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: zeta_sym,
            default: None,
        },
    );
    // Phi merges `dyn_callee` (`TryGetGlobal("zeta_sink")`) and `sink_ref_v` (`alpha_sink`)
    // in a straight-line block? Simpler: call `sink_ref_v` directly while registering
    // duplicate/distinct sinks? Better: `DefineClass` / `TryGetGlobal`: a direct call to
    // `dyn_callee` when `Rung2` resolves `StoreGlobal`? Let's pass `sink_ref_v` via `Mov`
    // or test two `SinkSpec::Call`s matching `"console.log"` vs `"Console.log"` or
    // `TryGetGlobal("zeta_sink")` resolved via module var!
    let _ = dyn_callee;
    let mod_slot = 0u32;
    emit_void(
        &mut m,
        b_main,
        Op::StoreModuleVar {
            index: mod_slot,
            value: sink_ref_v,
        },
    );
    // Calling `sink_ref_v` directly resolves `FunctionData::name` == `"alpha_sink"`;
    // calling a `LoadProp` on `TryGetGlobal("zeta_ns")` that PTA resolves to `sink_fn`
    // yields BOTH `"zeta_ns.run"` (from global load chain) and `"alpha_sink"` (from
    // resolved callee `FunctionData::name`)!
    let ns_sym = m.sym.intern("zeta_ns");
    let run_sym = m.sym.intern("run");
    let ns_obj = emit_val(&mut m, b_main, Op::AllocObject { shape: empty_shape });
    emit_void(
        &mut m,
        b_main,
        Op::StoreProp {
            object: ns_obj,
            name: run_sym,
            value: sink_ref_v,
        },
    );
    emit_void(
        &mut m,
        b_main,
        Op::StoreGlobal {
            name: ns_sym,
            value: ns_obj,
        },
    );
    let ns_loaded = emit_val(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: ns_sym,
            default: None,
        },
    );
    let callee_v = emit_val(
        &mut m,
        b_main,
        Op::LoadProp {
            object: ns_loaded,
            name: run_sym,
        },
    );
    let sink_call = InstId::new(m.insts.len() as u32);
    let _ = emit_val(
        &mut m,
        b_main,
        Op::Call {
            callee: callee_v,
            this: Some(ns_loaded),
            args: vec![obj],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, b_main, Op::Return { value: None });

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_SRC".to_owned(),
        }],
        // Intentionally list `"zeta_ns.run"` BEFORE `"alpha_sink"`.
        sinks: vec![
            SinkSpec::Call {
                name: "zeta_ns.run".to_owned(),
            },
            SinkSpec::Call {
                name: "alpha_sink".to_owned(),
            },
        ],
        lifecycle_harness: false,
        ..TaintConfig::default()
    };

    let rep = run_taint(&m, &cfg);
    let arg0_hits: Vec<&SinkHit> = rep
        .hits
        .iter()
        .filter(|h| h.call == sink_call && h.position == "arg 0")
        .collect();
    assert!(
        arg0_hits.len() >= 4,
        "expected >= 4 hits (2 field facts x 2 sink names), got {}",
        arg0_hits.len()
    );
    for pair in arg0_hits.windows(2) {
        let lhs = (
            pair[0].call,
            &pair[0].position,
            &pair[0].fact,
            &pair[0].sink,
        );
        let rhs = (
            pair[1].call,
            &pair[1].position,
            &pair[1].fact,
            &pair[1].sink,
        );
        assert!(
            lhs <= rhs,
            "SinkHit slice must be strictly sorted by (call, position, fact, sink): {lhs:?} > {rhs:?}"
        );
    }
    // Verify `sym_first` appears strictly before `sym_second` among field-bearing hits,
    // and `"alpha_sink"` appears before `"zeta_ns.run"` for identical facts.
    let named_hits: Vec<(erek_ir::Sym, &str)> = arg0_hits
        .iter()
        .filter_map(|h| match h.fact.fields.elements() {
            [FieldKey::Named(s)] => Some((*s, h.sink.as_str())),
            _ => None,
        })
        .collect();
    assert!(named_hits.contains(&(sym_first, "alpha_sink")));
    assert!(named_hits.contains(&(sym_first, "zeta_ns.run")));
    assert!(named_hits.contains(&(sym_second, "alpha_sink")));
    assert!(named_hits.contains(&(sym_second, "zeta_ns.run")));
    for w in named_hits.windows(2) {
        assert!(w[0] <= w[1], "unsorted (field_sym, sink): {w:?}");
    }
}

/// `#71` & `#74`: HostAbility module WITHOUT `"context"` pre-interned in `module.sym`:
/// `PreparedModule::owned` synthesizes the harness in-place, drops hash indexes,
/// resolves `"context"` without `<sym N>`, and matches `run_taint(&orig, &cfg)`.
#[test]
fn prepared_module_owned_and_borrowed_preserve_harness_context_sym_and_parity() {
    let mut m = Module::new();
    let d_glob = m.sym.intern("L_GLOBAL;");
    let n_glob = m.sym.intern("_GLOBAL");
    let cid = ClassId::new(0);
    m.classes.push(ClassData::new(d_glob, n_glob));

    let (ctor, b_ctor, _) = add_fn(&mut m, cid, "EntryAbility", FunctionKind::Constructor, 3);
    emit_void(&mut m, b_ctor, Op::Return { value: None });

    // `onCreate(this, intent)` forwards `this` (whose `.context` slot is initialized
    // by `__erek_lifecycle_harness__`) directly to `sink(this)` WITHOUT mentioning `"context"`!
    let (on_create, b_oc, p_oc) = add_fn(&mut m, cid, "onCreate", FunctionKind::Function, 5);
    let s_sink = m.sym.intern("sink");
    let sink_callee = emit_val(
        &mut m,
        b_oc,
        Op::TryGetGlobal {
            name: s_sink,
            default: None,
        },
    );
    let _ = emit_val(
        &mut m,
        b_oc,
        Op::Call {
            callee: sink_callee,
            this: None,
            args: vec![p_oc[2]],
            kind: CallKind::Direct,
        },
    );
    emit_void(&mut m, b_oc, Op::Return { value: None });

    let (_main_fn, b_main, _) = add_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let s_host_ab = m.sym.intern("HostAbility");
    let host_ab = emit_val(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: s_host_ab,
            default: None,
        },
    );
    let s_oc = m.sym.intern("onCreate");
    let c_oc_name = m.consts.push(Const::String(s_oc));
    let c_oc_ref = m.consts.push(Const::method_ref(on_create));
    let c_aff = m.consts.push(Const::Int32(2));
    let c_cnt = m.consts.push(Const::Int32(1));
    let members = m.consts.push_array(vec![c_oc_name, c_oc_ref, c_aff, c_cnt]);
    let _ = emit_val(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor,
            heritage: Some(host_ab),
            members,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    emit_void(&mut m, b_main, Op::Return { value: None });

    // Precondition: `"context"` is NOT interned in `m.sym` prior to preparation!
    assert_eq!(m.sym.get("context"), None);

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: TEST_HOST_CTX_GLOBAL.to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink".to_owned(),
        }],
        lifecycle_harness: true,
        platform_model: Some(TestHostModel::arc()),
        ..TaintConfig::default()
    };

    let orig_rep = run_taint(&m, &cfg);
    let borrowed_prep = PreparedModule::borrowed(&m, &cfg);
    let borrowed_rep = run_taint_prepared(&borrowed_prep, &cfg);

    let owned_prep = PreparedModule::owned(m.clone(), &cfg);
    assert!(owned_prep.harness().and_then(|h| h.func).is_some());
    assert!(!owned_prep.module().sym.has_index());
    assert!(!owned_prep.module().consts.has_index());
    let owned_rep = run_taint_prepared(&owned_prep, &cfg);

    assert!(
        !owned_rep.hits.is_empty(),
        "expected tainted this.context hit"
    );
    assert_eq!(owned_rep.hits, orig_rep.hits);
    assert_eq!(owned_rep.hits, borrowed_rep.hits);
    assert_eq!(owned_rep.path_edges, orig_rep.path_edges);
    assert_eq!(owned_rep.alias_rung_used, orig_rep.alias_rung_used);

    let mut saw_context_field = false;
    for hit in &owned_rep.hits {
        for key in hit.fact.fields.elements() {
            if let FieldKey::Named(sym) = key {
                let resolved_owned = owned_prep.module().sym.resolve(*sym);
                let resolved_borrowed = borrowed_prep.module().sym.resolve(*sym);
                assert!(
                    resolved_owned.is_some(),
                    "Sym {sym:?} must resolve on PreparedModule::module() (no <sym N>)"
                );
                assert_eq!(resolved_owned, resolved_borrowed);
                if resolved_owned == Some("context") {
                    saw_context_field = true;
                }
            }
        }
    }
    assert!(
        saw_context_field,
        "expected TaintFact carrying harness-interned `.context` field"
    );

    // Also verify `PreparedModule::borrowed` on a plain single-record module does ZERO clone.
    let mut plain = Module::new();
    let pd = plain.sym.intern("L_GLOBAL;");
    let pn = plain.sym.intern("_GLOBAL");
    plain.classes.push(ClassData::new(pd, pn));
    let (_, pb, _) = add_fn(
        &mut plain,
        ClassId::new(0),
        "func_main_0",
        FunctionKind::Function,
        3,
    );
    emit_void(&mut plain, pb, Op::Return { value: None });
    let plain_prep = PreparedModule::borrowed(&plain, &cfg);
    assert!(plain_prep.harness().is_some_and(|h| h.func.is_none()));
    assert!(
        std::ptr::eq(plain_prep.module(), &plain),
        "PreparedModule::borrowed must borrow in-place when !plan.needs_harness()"
    );
}

/// `#75`: A user function literally named `"__erek_lifecycle_harness__"` must never be
/// suppressed or scrubbed, both standalone and alongside a genuine synthesized
/// HostAbility lifecycle harness.
#[test]
fn decoy_user_func_named_lifecycle_harness_is_never_suppressed_or_scrubbed() {
    let build_module = |with_real_ability: bool| -> (Module, FuncId) {
        let mut m = Module::new();
        let d_glob = m.sym.intern("L_GLOBAL;");
        let n_glob = m.sym.intern("_GLOBAL");
        let cid = ClassId::new(0);
        m.classes.push(ClassData::new(d_glob, n_glob));

        // User decoy function literally named `"__erek_lifecycle_harness__"` reading a global
        // source AND forwarding to `sink`.
        let (decoy_fn, b_decoy, _) = add_fn(
            &mut m,
            cid,
            DEFAULT_LIFECYCLE_HARNESS_FUNC,
            FunctionKind::Function,
            3,
        );
        let s_src = m.sym.intern("USER_SECRET");
        let s_sink = m.sym.intern("sink");
        let secret = emit_val(
            &mut m,
            b_decoy,
            Op::TryGetGlobal {
                name: s_src,
                default: None,
            },
        );
        let sink_fn = emit_val(
            &mut m,
            b_decoy,
            Op::TryGetGlobal {
                name: s_sink,
                default: None,
            },
        );
        let _ = emit_val(
            &mut m,
            b_decoy,
            Op::Call {
                callee: sink_fn,
                this: None,
                args: vec![secret],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_decoy, Op::Return { value: None });

        if with_real_ability {
            let (ctor, b_ctor, _) =
                add_fn(&mut m, cid, "RealAbility", FunctionKind::Constructor, 3);
            emit_void(&mut m, b_ctor, Op::Return { value: None });

            let (on_create, b_oc, p_oc) =
                add_fn(&mut m, cid, "onCreate", FunctionKind::Function, 5);
            let sink_oc = emit_val(
                &mut m,
                b_oc,
                Op::TryGetGlobal {
                    name: s_sink,
                    default: None,
                },
            );
            let _ = emit_val(
                &mut m,
                b_oc,
                Op::Call {
                    callee: sink_oc,
                    this: None,
                    args: vec![p_oc[3]],
                    kind: CallKind::Direct,
                },
            );
            emit_void(&mut m, b_oc, Op::Return { value: None });

            let (_main_fn, b_main, _) =
                add_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
            let s_host_ab = m.sym.intern("HostAbility");
            let host_ab = emit_val(
                &mut m,
                b_main,
                Op::TryGetGlobal {
                    name: s_host_ab,
                    default: None,
                },
            );
            let s_oc = m.sym.intern("onCreate");
            let c_oc_name = m.consts.push(Const::String(s_oc));
            let c_oc_ref = m.consts.push(Const::method_ref(on_create));
            let c_aff = m.consts.push(Const::Int32(2));
            let c_cnt = m.consts.push(Const::Int32(1));
            let members = m.consts.push_array(vec![c_oc_name, c_oc_ref, c_aff, c_cnt]);
            let _ = emit_val(
                &mut m,
                b_main,
                Op::DefineClass(Box::new(DefineClassData {
                    ctor,
                    heritage: Some(host_ab),
                    members,
                    member_attrs: Vec::new(),
                    count: 1,
                })),
            );
            // Invoke user's decoy `__erek_lifecycle_harness__` from `func_main_0`.
            let decoy_ref_cid = m.consts.push(Const::method_ref(decoy_fn));
            let decoy_callee = emit_val(&mut m, b_main, Op::LoadConst(decoy_ref_cid));
            let _ = emit_val(
                &mut m,
                b_main,
                Op::Call {
                    callee: decoy_callee,
                    this: None,
                    args: Vec::new(),
                    kind: CallKind::Direct,
                },
            );
            emit_void(&mut m, b_main, Op::Return { value: None });
        } else {
            let (_main_fn, b_main, _) =
                add_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
            let decoy_ref_cid = m.consts.push(Const::method_ref(decoy_fn));
            let decoy_callee = emit_val(&mut m, b_main, Op::LoadConst(decoy_ref_cid));
            let _ = emit_val(
                &mut m,
                b_main,
                Op::Call {
                    callee: decoy_callee,
                    this: None,
                    args: Vec::new(),
                    kind: CallKind::Direct,
                },
            );
            emit_void(&mut m, b_main, Op::Return { value: None });
        }

        (m, decoy_fn)
    };

    let cfg = TaintConfig {
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "USER_SECRET".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: TEST_HOST_INTENT_GLOBAL.to_owned(),
            },
        ],
        sinks: vec![SinkSpec::Call {
            name: "sink".to_owned(),
        }],
        lifecycle_harness: true,
        platform_model: Some(TestHostModel::arc()),
        ..TaintConfig::default()
    };

    // 1. Standalone module with decoy `"__erek_lifecycle_harness__"`.
    let (m_standalone, decoy_standalone) = build_module(false);
    let prep_standalone = PreparedModule::owned(m_standalone, &cfg);
    assert!(prep_standalone.harness().is_some_and(|h| h.func.is_none()));
    let rep_standalone = run_taint_prepared(&prep_standalone, &cfg);
    assert!(
        rep_standalone
            .hits
            .iter()
            .any(|h| h.seed.0 == decoy_standalone),
        "standalone decoy __erek_lifecycle_harness__ hit must not be suppressed: {:?}",
        rep_standalone.hits
    );

    // 2. Module with BOTH user decoy `"__erek_lifecycle_harness__"` AND a real Ability
    //    (so a genuine synthetic harness is ALSO synthesized at `FuncId(base_funcs)`).
    let (m_both, decoy_both) = build_module(true);
    let prep_both = PreparedModule::owned(m_both, &cfg);
    let synth_fid = prep_both
        .harness()
        .and_then(|h| h.func)
        .expect("genuine harness synthesized");
    assert_ne!(synth_fid, decoy_both);
    let rep_both = run_taint_prepared(&prep_both, &cfg);
    assert!(
        rep_both.hits.iter().any(|h| h.seed.0 == decoy_both),
        "user decoy __erek_lifecycle_harness__ hit must survive alongside synthetic harness: {:?}",
        rep_both.hits
    );
    assert!(
        rep_both.hits.len() >= 2,
        "both decoy USER_SECRET flow and Ability onCreate(intent) flow must fire"
    );
    assert!(
        rep_both.hits.iter().all(|h| h.seed.0 != synth_fid),
        "synthetic harness FuncId must still be scrubbed from user-facing seeds"
    );
}

#[test]
fn local_new_lex_env_does_not_leak_across_harness_or_shared_base_caller() {
    use erek_ir::LexEnvKind;
    use erek_ir::module::{EsModule, ExportDecl};

    let mut m = Module::new();
    let rec_sym = m.sym.intern("Lpages;");
    let mut cls_rec = ClassData::new(rec_sym, rec_sym);
    cls_rec.role = erek_ir::ClassRole::ModuleRecord;
    let ds_exp = m.sym.intern("sharedDs");
    let cid = ClassId::new(0);
    m.classes.push(cls_rec);
    m.add_module_record(erek_ir::ModuleRecord {
        name: rec_sym,
        owner_class: Some(cid),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            module_requests: Vec::new(),
            imports: Vec::new(),
            exports: vec![ExportDecl::Local {
                local_name: ds_exp,
                export_name: ds_exp,
            }],
        }),
    });

    let s_secret = m.sym.intern("SECRET_SRC");
    let s_sink = m.sym.intern("sink");
    let s_load = m.sym.intern("loadData");
    let s_reload = m.sym.intern("reload");
    let s_for_each = m.sym.intern("forEach");

    // `BaseDataSource.reload(this)` -> `this.loadData()` (shared polymorphic caller of A and B).
    let (base_ctor, b_base_ctor, _) =
        add_fn(&mut m, cid, "BaseDataSource", FunctionKind::Constructor, 3);
    emit_void(&mut m, b_base_ctor, Op::Return { value: None });

    let (reload_fn, b_reload, p_reload) = add_fn(&mut m, cid, "reload", FunctionKind::Function, 3);
    let ld_callee = emit_val(
        &mut m,
        b_reload,
        Op::LoadProp {
            object: p_reload[2],
            name: s_load,
        },
    );
    let _ = emit_val(
        &mut m,
        b_reload,
        Op::Call {
            callee: ld_callee,
            this: Some(p_reload[2]),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, b_reload, Op::Return { value: None });

    // Local synchronous arrow callback inside `SmartAlbumDataSource.loadData` reading `slot 1` (no sink).
    let (local_arrow, b_arrow, _) = add_fn(&mut m, cid, "smartLocalArrow", FunctionKind::Arrow, 4);
    let _ = emit_val(
        &mut m,
        b_arrow,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 1,
            kind: LexEnvKind::Plain,
        },
    );
    emit_void(&mut m, b_arrow, Op::Return { value: None });

    // `SmartAlbumDataSource.loadData` (`A`): async method with local `NewLexEnv` + `PutLexVar(0, 1, secret)`
    // + synchronous `arr.forEach(local_arrow)` reading `slot 1`.
    let (ctor_a, b_ctor_a, _) = add_fn(
        &mut m,
        cid,
        "SmartAlbumDataSource",
        FunctionKind::Constructor,
        3,
    );
    emit_void(&mut m, b_ctor_a, Op::Return { value: None });

    let (load_a, b_load_a, _) = add_fn(&mut m, cid, "loadDataA", FunctionKind::Async, 3);
    let _ = emit_val(&mut m, b_load_a, Op::AsyncFunctionEnter);
    let _ = emit_val(
        &mut m,
        b_load_a,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 2,
            kind: LexEnvKind::Plain,
        },
    );
    let secret_val = emit_val(
        &mut m,
        b_load_a,
        Op::TryGetGlobal {
            name: s_secret,
            default: None,
        },
    );
    emit_void(
        &mut m,
        b_load_a,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 1,
            value: secret_val,
            kind: LexEnvKind::Plain,
        },
    );
    let empty_arr_lit = m.consts.push_array(Vec::new());
    let arr_v = emit_val(
        &mut m,
        b_load_a,
        Op::AllocArray {
            shape: Some(empty_arr_lit),
        },
    );
    let fe_callee = emit_val(
        &mut m,
        b_load_a,
        Op::LoadProp {
            object: arr_v,
            name: s_for_each,
        },
    );
    let arrow_v = emit_val(
        &mut m,
        b_load_a,
        Op::DefineFunc {
            body: local_arrow,
            env: erek_ir::EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
    );
    let _ = emit_val(
        &mut m,
        b_load_a,
        Op::Call {
            callee: fe_callee,
            this: Some(arr_v),
            args: vec![arrow_v],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, b_load_a, Op::Return { value: None });

    // `MoreAlbumsDataSource.loadData` (`B`, in the SAME ES module record `cid` and sharing `reload`!):
    // reads imprecise `slot 0` (slot mismatch!) AND its own local `NewLexEnv` `slot 1`, passing both to `sink`.
    let (ctor_b, b_ctor_b, _) = add_fn(
        &mut m,
        cid,
        "MoreAlbumsDataSource",
        FunctionKind::Constructor,
        3,
    );
    emit_void(&mut m, b_ctor_b, Op::Return { value: None });

    let (load_b, b_load_b, _) = add_fn(&mut m, cid, "loadDataB", FunctionKind::Async, 3);
    let imp_slot0 = emit_val(
        &mut m,
        b_load_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: LexEnvKind::Plain,
        },
    );
    let _ = emit_val(
        &mut m,
        b_load_b,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 2,
            kind: LexEnvKind::Plain,
        },
    );
    let own_slot1 = emit_val(
        &mut m,
        b_load_b,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 1,
            kind: LexEnvKind::Plain,
        },
    );
    let sink_b = emit_val(
        &mut m,
        b_load_b,
        Op::TryGetGlobal {
            name: s_sink,
            default: None,
        },
    );
    let _ = emit_val(
        &mut m,
        b_load_b,
        Op::Call {
            callee: sink_b,
            this: None,
            args: vec![imp_slot0, own_slot1],
            kind: CallKind::Direct,
        },
    );
    emit_void(&mut m, b_load_b, Op::Return { value: None });

    // Two `BaseView` components `CompA` and `CompB` dispatched by `__erek_lifecycle_harness__`.
    let (comp_a_ctor, b_ca_ctor, _) = add_fn(&mut m, cid, "CompA", FunctionKind::Constructor, 3);
    emit_void(&mut m, b_ca_ctor, Op::Return { value: None });
    let (comp_a_appear, b_ca_app, _) =
        add_fn(&mut m, cid, "aboutToAppearA", FunctionKind::Function, 3);
    let cls_a_mod = emit_val(
        &mut m,
        b_ca_app,
        Op::LoadModuleVar {
            index: 0,
            kind: erek_ir::ModuleVarKind::Local,
        },
    );
    let ds_a = emit_val(
        &mut m,
        b_ca_app,
        Op::Call {
            callee: cls_a_mod,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    let rel_a = emit_val(
        &mut m,
        b_ca_app,
        Op::LoadProp {
            object: ds_a,
            name: s_reload,
        },
    );
    let _ = emit_val(
        &mut m,
        b_ca_app,
        Op::Call {
            callee: rel_a,
            this: Some(ds_a),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, b_ca_app, Op::Return { value: None });

    let (comp_b_ctor, b_cb_ctor, _) = add_fn(&mut m, cid, "CompB", FunctionKind::Constructor, 3);
    emit_void(&mut m, b_cb_ctor, Op::Return { value: None });
    let (comp_b_appear, b_cb_app, _) =
        add_fn(&mut m, cid, "aboutToAppearB", FunctionKind::Function, 3);
    let cls_b_mod = emit_val(
        &mut m,
        b_cb_app,
        Op::LoadModuleVar {
            index: 1,
            kind: erek_ir::ModuleVarKind::Local,
        },
    );
    let ds_b = emit_val(
        &mut m,
        b_cb_app,
        Op::Call {
            callee: cls_b_mod,
            this: None,
            args: Vec::new(),
            kind: CallKind::New,
        },
    );
    let rel_b = emit_val(
        &mut m,
        b_cb_app,
        Op::LoadProp {
            object: ds_b,
            name: s_reload,
        },
    );
    let _ = emit_val(
        &mut m,
        b_cb_app,
        Op::Call {
            callee: rel_b,
            this: Some(ds_b),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, b_cb_app, Op::Return { value: None });

    // `func_main_0`: defines `BaseDataSource`, `SmartAlbumDataSource`, `MoreAlbumsDataSource`, `CompA`, `CompB`.
    let (_main_fn, b_main, _) = add_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let push_single_method_members =
        |m: &mut Module, method_sym: erek_ir::Sym, method_fid: FuncId| -> erek_ir::ConstId {
            let c_name = m.consts.push(Const::String(method_sym));
            let c_ref = m.consts.push(Const::method_ref(method_fid));
            let c_aff = m.consts.push(Const::Int32(2));
            let c_cnt = m.consts.push(Const::Int32(1));
            m.consts.push_array(vec![c_name, c_ref, c_aff, c_cnt])
        };
    let base_members = push_single_method_members(&mut m, s_reload, reload_fn);
    let base_cls_v = emit_val(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: base_ctor,
            heritage: None,
            members: base_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    let a_members = push_single_method_members(&mut m, s_load, load_a);
    let cls_a_v = emit_val(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ctor_a,
            heritage: Some(base_cls_v),
            members: a_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    emit_void(
        &mut m,
        b_main,
        Op::StoreModuleVar {
            index: 0,
            value: cls_a_v,
        },
    );
    let b_members = push_single_method_members(&mut m, s_load, load_b);
    let cls_b_v = emit_val(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: ctor_b,
            heritage: Some(base_cls_v),
            members: b_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    emit_void(
        &mut m,
        b_main,
        Op::StoreModuleVar {
            index: 1,
            value: cls_b_v,
        },
    );

    let s_viewpu = m.sym.intern("BaseView");
    let s_about = m.sym.intern("aboutToAppear");
    let viewpu_v = emit_val(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: s_viewpu,
            default: None,
        },
    );
    let ca_members = push_single_method_members(&mut m, s_about, comp_a_appear);
    let _ = emit_val(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: comp_a_ctor,
            heritage: Some(viewpu_v),
            members: ca_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    let cb_members = push_single_method_members(&mut m, s_about, comp_b_appear);
    let _ = emit_val(
        &mut m,
        b_main,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: comp_b_ctor,
            heritage: Some(viewpu_v),
            members: cb_members,
            member_attrs: Vec::new(),
            count: 1,
        })),
    );
    emit_void(&mut m, b_main, Op::Return { value: None });

    let cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "SECRET_SRC".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink".to_owned(),
        }],
        lifecycle_harness: true,
        platform_model: Some(TestHostModel::arc()),
        ..TaintConfig::default()
    };
    let rep = run_taint(&m, &cfg);
    assert_eq!(rep.alias_rung_used, 2);
    assert!(
        rep.hits.is_empty(),
        "function-local NewLexEnv in A.loadData must NOT leak to B.loadData: {:?}",
        rep.hits
    );
}

#[test]
fn escaped_lex_env_closures_on_global_module_var_this_and_loop_reentry_reach_sink() {
    use erek_ir::module::{EsModule, ExportDecl, ImportDecl, ModuleRequest};
    use erek_ir::{LexEnvKind, ModuleVarKind};

    #[derive(Clone, Copy)]
    enum EscapeMode {
        Global,
        ModuleVar,
        ComponentThis,
        LoopReentry,
    }

    let run_case = |mode: EscapeMode| -> TaintReport {
        let mut m = Module::new();
        let a_sym = m.sym.intern("LcompA;");
        let b_sym = m.sym.intern("LcompB;");
        let a_req = m.sym.intern("./compA");
        let exp_cb_sym = m.sym.intern("exportedCb");

        let mut cls_a = ClassData::new(a_sym, a_sym);
        cls_a.role = erek_ir::ClassRole::ModuleRecord;
        let cid_a = ClassId::new(0);
        m.classes.push(cls_a);
        m.add_module_record(erek_ir::ModuleRecord {
            name: a_sym,
            owner_class: Some(cid_a),
            entry_func: None,
            kind: erek_ir::ModuleRecordKind::Esm(EsModule {
                module_requests: Vec::new(),
                imports: Vec::new(),
                exports: vec![ExportDecl::Local {
                    local_name: exp_cb_sym,
                    export_name: exp_cb_sym,
                }],
            }),
        });

        let mut cls_b = ClassData::new(b_sym, b_sym);
        cls_b.role = erek_ir::ClassRole::ModuleRecord;
        let cid_b = ClassId::new(1);
        m.classes.push(cls_b);
        m.add_module_record(erek_ir::ModuleRecord {
            name: b_sym,
            owner_class: Some(cid_b),
            entry_func: None,
            kind: erek_ir::ModuleRecordKind::Esm(EsModule {
                module_requests: vec![ModuleRequest {
                    specifier: a_req,
                    lazy: false,
                }],
                imports: vec![ImportDecl::Regular {
                    module_request: a_req,
                    import_name: exp_cb_sym,
                    local_name: exp_cb_sym,
                }],
                exports: Vec::new(),
            }),
        });

        let s_secret = m.sym.intern("SECRET_SRC");
        let s_sink_a = m.sym.intern("sink_a");
        let s_sink_b = m.sym.intern("sink_b");
        let s_gcb = m.sym.intern("gCb");
        let s_saved = m.sym.intern("savedCb");
        let s_about = m.sym.intern("aboutToAppear");
        let s_render = m.sym.intern("initialRender");
        let s_show = m.sym.intern("onPageShow");
        let s_viewpu = m.sym.intern("BaseView");

        // Escaped bare `DefineFunc` closure in `cid_a` capturing `slot 1` -> `sink_a(v)`.
        let (esc_cb_a, b_esc_a, _) = add_fn(&mut m, cid_a, "escapedCbA", FunctionKind::Arrow, 3);
        let cap_v = emit_val(
            &mut m,
            b_esc_a,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 1,
                kind: LexEnvKind::Plain,
            },
        );
        let sink_a_fn = emit_val(
            &mut m,
            b_esc_a,
            Op::TryGetGlobal {
                name: s_sink_a,
                default: None,
            },
        );
        let _ = emit_val(
            &mut m,
            b_esc_a,
            Op::Call {
                callee: sink_a_fn,
                this: None,
                args: vec![cap_v],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_esc_a, Op::Return { value: None });

        // Clean closure in `cid_b` -> `sink_b("clean")` for `ComponentThis` negative control.
        let (clean_cb_b, b_clean_b, _) = add_fn(&mut m, cid_b, "cleanCbB", FunctionKind::Arrow, 3);
        let s_clean = m.sym.intern("clean");
        let c_clean = m.consts.push(Const::String(s_clean));
        let v_clean = emit_val(&mut m, b_clean_b, Op::LoadConst(c_clean));
        let sink_b_fn = emit_val(
            &mut m,
            b_clean_b,
            Op::TryGetGlobal {
                name: s_sink_b,
                default: None,
            },
        );
        let _ = emit_val(
            &mut m,
            b_clean_b,
            Op::Call {
                callee: sink_b_fn,
                this: None,
                args: vec![v_clean],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_clean_b, Op::Return { value: None });

        let (ca_ctor, b_ca_ctor, _) = add_fn(&mut m, cid_a, "CompA", FunctionKind::Constructor, 3);
        emit_void(&mut m, b_ca_ctor, Op::Return { value: None });
        let (ca_method, b_ca_m, p_ca_m) =
            add_fn(&mut m, cid_a, "methodA", FunctionKind::Function, 3);
        if matches!(mode, EscapeMode::LoopReentry) {
            // Re-entering `owner` in harness loop invokes `globalThis.gCb()` BEFORE allocating fresh env!
            let prev_cb = emit_val(
                &mut m,
                b_ca_m,
                Op::TryGetGlobal {
                    name: s_gcb,
                    default: None,
                },
            );
            let _ = emit_val(
                &mut m,
                b_ca_m,
                Op::Call {
                    callee: prev_cb,
                    this: None,
                    args: Vec::new(),
                    kind: CallKind::Dynamic,
                },
            );
        }
        let _ = emit_val(
            &mut m,
            b_ca_m,
            Op::NewLexEnv {
                parent: erek_ir::EnvBase::Current,
                num_vars: 2,
                kind: LexEnvKind::Plain,
            },
        );
        let secret = emit_val(
            &mut m,
            b_ca_m,
            Op::TryGetGlobal {
                name: s_secret,
                default: None,
            },
        );
        emit_void(
            &mut m,
            b_ca_m,
            Op::PutLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 1,
                value: secret,
                kind: LexEnvKind::Plain,
            },
        );
        let cb_v = emit_val(
            &mut m,
            b_ca_m,
            Op::DefineFunc {
                body: esc_cb_a,
                env: erek_ir::EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
        );
        match mode {
            EscapeMode::Global | EscapeMode::LoopReentry => {
                emit_void(
                    &mut m,
                    b_ca_m,
                    Op::StoreGlobal {
                        name: s_gcb,
                        value: cb_v,
                    },
                );
            }
            EscapeMode::ModuleVar => {
                emit_void(
                    &mut m,
                    b_ca_m,
                    Op::StoreModuleVar {
                        index: 0,
                        value: cb_v,
                    },
                );
            }
            EscapeMode::ComponentThis => {
                emit_void(
                    &mut m,
                    b_ca_m,
                    Op::StoreProp {
                        object: p_ca_m[2],
                        name: s_saved,
                        value: cb_v,
                    },
                );
            }
        }
        emit_void(&mut m, b_ca_m, Op::Return { value: None });

        let (ca_render, b_ca_r, p_ca_r) =
            add_fn(&mut m, cid_a, "renderA", FunctionKind::Function, 3);
        if matches!(mode, EscapeMode::ComponentThis) {
            let fn_v = emit_val(
                &mut m,
                b_ca_r,
                Op::LoadProp {
                    object: p_ca_r[2],
                    name: s_saved,
                },
            );
            let _ = emit_val(
                &mut m,
                b_ca_r,
                Op::Call {
                    callee: fn_v,
                    this: Some(p_ca_r[2]),
                    args: Vec::new(),
                    kind: CallKind::Dynamic,
                },
            );
        }
        emit_void(&mut m, b_ca_r, Op::Return { value: None });

        let (cb_ctor, b_cb_ctor, _) = add_fn(&mut m, cid_b, "CompB", FunctionKind::Constructor, 3);
        emit_void(&mut m, b_cb_ctor, Op::Return { value: None });
        let (cb_about, b_cb_ab, p_cb_ab) =
            add_fn(&mut m, cid_b, "aboutB", FunctionKind::Function, 3);
        if matches!(mode, EscapeMode::ComponentThis) {
            let clean_v = emit_val(
                &mut m,
                b_cb_ab,
                Op::DefineFunc {
                    body: clean_cb_b,
                    env: erek_ir::EnvBase::Current,
                    captures: Vec::new(),
                    length: 0,
                },
            );
            emit_void(
                &mut m,
                b_cb_ab,
                Op::StoreProp {
                    object: p_cb_ab[2],
                    name: s_saved,
                    value: clean_v,
                },
            );
        }
        emit_void(&mut m, b_cb_ab, Op::Return { value: None });

        let (cb_render, b_cb_r, p_cb_r) =
            add_fn(&mut m, cid_b, "renderB", FunctionKind::Function, 3);
        match mode {
            EscapeMode::Global => {
                let fn_v = emit_val(
                    &mut m,
                    b_cb_r,
                    Op::TryGetGlobal {
                        name: s_gcb,
                        default: None,
                    },
                );
                let _ = emit_val(
                    &mut m,
                    b_cb_r,
                    Op::Call {
                        callee: fn_v,
                        this: None,
                        args: Vec::new(),
                        kind: CallKind::Dynamic,
                    },
                );
            }
            EscapeMode::ModuleVar => {
                let fn_v = emit_val(
                    &mut m,
                    b_cb_r,
                    Op::LoadModuleVar {
                        index: 0,
                        kind: ModuleVarKind::External,
                    },
                );
                let _ = emit_val(
                    &mut m,
                    b_cb_r,
                    Op::Call {
                        callee: fn_v,
                        this: None,
                        args: Vec::new(),
                        kind: CallKind::Dynamic,
                    },
                );
            }
            EscapeMode::ComponentThis => {
                let fn_v = emit_val(
                    &mut m,
                    b_cb_r,
                    Op::LoadProp {
                        object: p_cb_r[2],
                        name: s_saved,
                    },
                );
                let _ = emit_val(
                    &mut m,
                    b_cb_r,
                    Op::Call {
                        callee: fn_v,
                        this: Some(p_cb_r[2]),
                        args: Vec::new(),
                        kind: CallKind::Dynamic,
                    },
                );
            }
            EscapeMode::LoopReentry => {}
        }
        emit_void(&mut m, b_cb_r, Op::Return { value: None });

        // `cid_a::func_main_0` and `cid_b::func_main_0`.
        let (_main_a, b_ma, _) = add_fn(&mut m, cid_a, "func_main_0", FunctionKind::Function, 3);
        let vpu_a = emit_val(
            &mut m,
            b_ma,
            Op::TryGetGlobal {
                name: s_viewpu,
                default: None,
            },
        );
        let m1_sym = if matches!(mode, EscapeMode::LoopReentry) {
            s_show
        } else {
            s_about
        };
        let c_m1_n = m.consts.push(Const::String(m1_sym));
        let c_m1_r = m.consts.push(Const::method_ref(ca_method));
        let c_m2_n = m.consts.push(Const::String(s_render));
        let c_m2_r = m.consts.push(Const::method_ref(ca_render));
        let c_aff = m.consts.push(Const::Int32(2));
        let c_cnt2 = m.consts.push(Const::Int32(2));
        let ca_members = m
            .consts
            .push_array(vec![c_m1_n, c_m1_r, c_aff, c_m2_n, c_m2_r, c_aff, c_cnt2]);
        let _ = emit_val(
            &mut m,
            b_ma,
            Op::DefineClass(Box::new(DefineClassData {
                ctor: ca_ctor,
                heritage: Some(vpu_a),
                members: ca_members,
                member_attrs: Vec::new(),
                count: 2,
            })),
        );
        emit_void(&mut m, b_ma, Op::Return { value: None });

        let (_main_b, b_mb, _) = add_fn(&mut m, cid_b, "func_main_0", FunctionKind::Function, 3);
        let vpu_b = emit_val(
            &mut m,
            b_mb,
            Op::TryGetGlobal {
                name: s_viewpu,
                default: None,
            },
        );
        let c_b1_n = m.consts.push(Const::String(s_about));
        let c_b1_r = m.consts.push(Const::method_ref(cb_about));
        let c_b2_n = m.consts.push(Const::String(s_render));
        let c_b2_r = m.consts.push(Const::method_ref(cb_render));
        let cb_members = m
            .consts
            .push_array(vec![c_b1_n, c_b1_r, c_aff, c_b2_n, c_b2_r, c_aff, c_cnt2]);
        let _ = emit_val(
            &mut m,
            b_mb,
            Op::DefineClass(Box::new(DefineClassData {
                ctor: cb_ctor,
                heritage: Some(vpu_b),
                members: cb_members,
                member_attrs: Vec::new(),
                count: 2,
            })),
        );
        emit_void(&mut m, b_mb, Op::Return { value: None });

        let cfg = TaintConfig {
            sources: vec![SourceSpec::GlobalLoad {
                name: "SECRET_SRC".to_owned(),
            }],
            sinks: vec![
                SinkSpec::Call {
                    name: "sink_a".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_b".to_owned(),
                },
            ],
            lifecycle_harness: true,
            platform_model: Some(TestHostModel::arc()),
            ..TaintConfig::default()
        };
        run_taint(&m, &cfg)
    };

    for (label, mode) in [
        ("Global", EscapeMode::Global),
        ("ModuleVar", EscapeMode::ModuleVar),
        ("ComponentThis", EscapeMode::ComponentThis),
        ("LoopReentry", EscapeMode::LoopReentry),
    ] {
        let rep = run_case(mode);
        assert_eq!(rep.alias_rung_used, 2, "{label}: expected Rung 2");
        assert!(
            rep.hits.iter().any(|h| h.sink == "sink_a"),
            "{label}: escaped closure capturing slot 1 must reach sink_a: {:?}",
            rep.hits
        );
        assert!(
            !rep.hits.iter().any(|h| h.sink == "sink_b"),
            "{label}: CompA's closure must not cross-pollute CompB's sink_b: {:?}",
            rep.hits
        );
    }
}

#[test]
fn local_new_lex_env_downward_callbacks_and_sibling_isolation() {
    use erek_ir::LexEnvKind;
    use erek_ir::module::{EsModule, ExportDecl, ImportDecl, ModuleRequest};
    use erek_ir::op::ModuleVarKind;

    #[derive(Clone, Copy)]
    enum Mode {
        NonOutliving,
        HelperStoresOnThis,
        ReturnedFromOwner,
    }

    let run_case = |mode: Mode| -> TaintReport {
        let mut m = Module::new();
        let spec_h = m.sym.intern("Lhelper;");
        let req_h = m.sym.intern("./helper");
        let spec_a = m.sym.intern("LcompA;");
        let spec_b = m.sym.intern("LcompB;");
        let s_svc = m.sym.intern("sharedSvc");

        let mut cls_h = ClassData::new(spec_h, spec_h);
        cls_h.role = erek_ir::ClassRole::ModuleRecord;
        let cid_h = ClassId::new(0);
        m.classes.push(cls_h);
        m.add_module_record(erek_ir::ModuleRecord {
            name: spec_h,
            owner_class: Some(cid_h),
            entry_func: None,
            kind: erek_ir::ModuleRecordKind::Esm(EsModule {
                module_requests: Vec::new(),
                imports: Vec::new(),
                exports: vec![ExportDecl::Local {
                    local_name: s_svc,
                    export_name: s_svc,
                }],
            }),
        });

        let mut add_consumer_cls = |spec| {
            let cid = ClassId::new(m.classes.len() as u32);
            let mut cls = ClassData::new(spec, spec);
            cls.role = erek_ir::ClassRole::ModuleRecord;
            m.classes.push(cls);
            m.add_module_record(erek_ir::ModuleRecord {
                name: spec,
                owner_class: Some(cid),
                entry_func: None,
                kind: erek_ir::ModuleRecordKind::Esm(EsModule {
                    module_requests: vec![ModuleRequest {
                        specifier: req_h,
                        lazy: false,
                    }],
                    imports: vec![ImportDecl::Regular {
                        module_request: req_h,
                        import_name: s_svc,
                        local_name: s_svc,
                    }],
                    exports: Vec::new(),
                }),
            });
            cid
        };
        let cid_a = add_consumer_cls(spec_a);
        let cid_b = add_consumer_cls(spec_b);

        let s_viewpu = m.sym.intern("BaseView");
        let s_about = m.sym.intern("aboutToAppear");
        let s_render = m.sym.intern("initialRender");
        let s_load = m.sym.intern("loadData");
        let s_run = m.sym.intern("run");
        let s_saved = m.sym.intern("saved");
        let s_promise = m.sym.intern("Promise");
        let s_resolve = m.sym.intern("resolve");
        let s_then = m.sym.intern("then");
        let s_secret = m.sym.intern("SECRET_SRC");
        let s_sink_then = m.sym.intern("sink_then");
        let s_sink_help = m.sym.intern("sink_help");
        let s_sink_imp = m.sym.intern("sink_imprecise");
        let s_sink_b = m.sym.intern("sink_sibling_b");

        // HelperSvc in `cid_h`: `run(cb)` calls `cb()` in NonOutliving, or stores `this.saved = cb` in HelperStoresOnThis.
        let (h_ctor, b_h_ctor, _) =
            add_fn(&mut m, cid_h, "HelperSvc", FunctionKind::Constructor, 3);
        emit_void(&mut m, b_h_ctor, Op::Return { value: None });

        let (h_run, b_h_run, p_h_run) = add_fn(&mut m, cid_h, "run", FunctionKind::Function, 4);
        match mode {
            Mode::NonOutliving => {
                let _ = emit_val(
                    &mut m,
                    b_h_run,
                    Op::Call {
                        callee: p_h_run[3],
                        this: None,
                        args: Vec::new(),
                        kind: CallKind::Dynamic,
                    },
                );
            }
            Mode::HelperStoresOnThis => {
                emit_void(
                    &mut m,
                    b_h_run,
                    Op::StoreProp {
                        object: p_h_run[2],
                        name: s_saved,
                        value: p_h_run[3],
                    },
                );
            }
            Mode::ReturnedFromOwner => {}
        }
        emit_void(&mut m, b_h_run, Op::Return { value: None });

        let (_main_h, b_mh, _) = add_fn(&mut m, cid_h, "func_main_0", FunctionKind::Function, 3);
        let c_run_n = m.consts.push(Const::String(s_run));
        let c_run_r = m.consts.push(Const::method_ref(h_run));
        let c_aff = m.consts.push(Const::Int32(2));
        let c_cnt1 = m.consts.push(Const::Int32(1));
        let h_members = m.consts.push_array(vec![c_run_n, c_run_r, c_aff, c_cnt1]);
        let h_cls_v = emit_val(
            &mut m,
            b_mh,
            Op::DefineClass(Box::new(DefineClassData {
                ctor: h_ctor,
                heritage: None,
                members: h_members,
                member_attrs: Vec::new(),
                count: 1,
            })),
        );
        let h_inst = emit_val(
            &mut m,
            b_mh,
            Op::Call {
                callee: h_cls_v,
                this: None,
                args: Vec::new(),
                kind: CallKind::New,
            },
        );
        emit_void(
            &mut m,
            b_mh,
            Op::StoreModuleVar {
                index: 0,
                value: h_inst,
            },
        );
        emit_void(&mut m, b_mh, Op::Return { value: None });

        // `cid_a`: `cb_then_a`, `cb_help_a`, non-descendant `sibling_imprecise_a`, `loadDataA`, `renderA`.
        let (cb_then_a, b_then_a, _) = add_fn(&mut m, cid_a, "cbThenA", FunctionKind::Arrow, 4);
        let cap_then = emit_val(
            &mut m,
            b_then_a,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 1,
                kind: LexEnvKind::Plain,
            },
        );
        let sink_then_fn = emit_val(
            &mut m,
            b_then_a,
            Op::TryGetGlobal {
                name: s_sink_then,
                default: None,
            },
        );
        let _ = emit_val(
            &mut m,
            b_then_a,
            Op::Call {
                callee: sink_then_fn,
                this: None,
                args: vec![cap_then],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_then_a, Op::Return { value: None });

        let (cb_help_a, b_help_a, _) = add_fn(&mut m, cid_a, "cbHelpA", FunctionKind::Arrow, 3);
        let cap_help = emit_val(
            &mut m,
            b_help_a,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 1,
                kind: LexEnvKind::Plain,
            },
        );
        let sink_help_fn = emit_val(
            &mut m,
            b_help_a,
            Op::TryGetGlobal {
                name: s_sink_help,
                default: None,
            },
        );
        let _ = emit_val(
            &mut m,
            b_help_a,
            Op::Call {
                callee: sink_help_fn,
                this: None,
                args: vec![cap_help],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_help_a, Op::Return { value: None });

        // Non-descendant function in `cid_a` with an imprecise `GetLexVar(level=4, slot=1)`.
        let (sib_imp_a, b_sib_a, _) =
            add_fn(&mut m, cid_a, "sibImpreciseA", FunctionKind::Function, 3);
        let imp_v = emit_val(
            &mut m,
            b_sib_a,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 4,
                slot: 1,
                kind: LexEnvKind::Plain,
            },
        );
        let sink_imp_fn = emit_val(
            &mut m,
            b_sib_a,
            Op::TryGetGlobal {
                name: s_sink_imp,
                default: None,
            },
        );
        let _ = emit_val(
            &mut m,
            b_sib_a,
            Op::Call {
                callee: sink_imp_fn,
                this: None,
                args: vec![imp_v],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_sib_a, Op::Return { value: None });

        let (ca_ctor, b_ca_ctor, _) = add_fn(&mut m, cid_a, "CompA", FunctionKind::Constructor, 3);
        emit_void(&mut m, b_ca_ctor, Op::Return { value: None });

        let (ca_load, b_ca_l, _) = add_fn(&mut m, cid_a, "loadDataA", FunctionKind::Function, 3);
        let _ = emit_val(
            &mut m,
            b_ca_l,
            Op::NewLexEnv {
                parent: erek_ir::EnvBase::Current,
                num_vars: 2,
                kind: LexEnvKind::Plain,
            },
        );
        let secret = emit_val(
            &mut m,
            b_ca_l,
            Op::TryGetGlobal {
                name: s_secret,
                default: None,
            },
        );
        emit_void(
            &mut m,
            b_ca_l,
            Op::PutLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 1,
                value: secret,
                kind: LexEnvKind::Plain,
            },
        );
        let v_cb_then = emit_val(
            &mut m,
            b_ca_l,
            Op::DefineFunc {
                body: cb_then_a,
                env: erek_ir::EnvBase::Current,
                captures: Vec::new(),
                length: 1,
            },
        );
        let prom_g = emit_val(
            &mut m,
            b_ca_l,
            Op::TryGetGlobal {
                name: s_promise,
                default: None,
            },
        );
        let res_fn = emit_val(
            &mut m,
            b_ca_l,
            Op::LoadProp {
                object: prom_g,
                name: s_resolve,
            },
        );
        let c0 = m.consts.push(Const::Int32(0));
        let v0 = emit_val(&mut m, b_ca_l, Op::LoadConst(c0));
        let prom_v = emit_val(
            &mut m,
            b_ca_l,
            Op::Call {
                callee: res_fn,
                this: Some(prom_g),
                args: vec![v0],
                kind: CallKind::Dynamic,
            },
        );
        let then_fn = emit_val(
            &mut m,
            b_ca_l,
            Op::LoadProp {
                object: prom_v,
                name: s_then,
            },
        );
        let _ = emit_val(
            &mut m,
            b_ca_l,
            Op::Call {
                callee: then_fn,
                this: Some(prom_v),
                args: vec![v_cb_then],
                kind: CallKind::Dynamic,
            },
        );

        let v_cb_help = emit_val(
            &mut m,
            b_ca_l,
            Op::DefineFunc {
                body: cb_help_a,
                env: erek_ir::EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
        );
        match mode {
            Mode::NonOutliving | Mode::HelperStoresOnThis => {
                let svc_v = emit_val(
                    &mut m,
                    b_ca_l,
                    Op::LoadModuleVar {
                        index: 0,
                        kind: ModuleVarKind::External,
                    },
                );
                let run_v = emit_val(
                    &mut m,
                    b_ca_l,
                    Op::LoadProp {
                        object: svc_v,
                        name: s_run,
                    },
                );
                let _ = emit_val(
                    &mut m,
                    b_ca_l,
                    Op::Call {
                        callee: run_v,
                        this: Some(svc_v),
                        args: vec![v_cb_help],
                        kind: CallKind::Dynamic,
                    },
                );
                emit_void(&mut m, b_ca_l, Op::Return { value: None });
            }
            Mode::ReturnedFromOwner => {
                emit_void(
                    &mut m,
                    b_ca_l,
                    Op::Return {
                        value: Some(v_cb_help),
                    },
                );
            }
        }

        let (ca_render, b_ca_r, p_ca_r) =
            add_fn(&mut m, cid_a, "renderA", FunctionKind::Function, 3);
        let load_fn = emit_val(
            &mut m,
            b_ca_r,
            Op::LoadProp {
                object: p_ca_r[2],
                name: s_load,
            },
        );
        let ret_cb = emit_val(
            &mut m,
            b_ca_r,
            Op::Call {
                callee: load_fn,
                this: Some(p_ca_r[2]),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
        );
        let c_sib = m.consts.push(Const::method_ref(sib_imp_a));
        let v_sib = emit_val(&mut m, b_ca_r, Op::LoadConst(c_sib));
        let _ = emit_val(
            &mut m,
            b_ca_r,
            Op::Call {
                callee: v_sib,
                this: None,
                args: Vec::new(),
                kind: CallKind::Direct,
            },
        );
        match mode {
            Mode::NonOutliving => {}
            Mode::HelperStoresOnThis => {
                let svc_v = emit_val(
                    &mut m,
                    b_ca_r,
                    Op::LoadModuleVar {
                        index: 0,
                        kind: ModuleVarKind::External,
                    },
                );
                let saved_fn = emit_val(
                    &mut m,
                    b_ca_r,
                    Op::LoadProp {
                        object: svc_v,
                        name: s_saved,
                    },
                );
                let _ = emit_val(
                    &mut m,
                    b_ca_r,
                    Op::Call {
                        callee: saved_fn,
                        this: Some(svc_v),
                        args: Vec::new(),
                        kind: CallKind::Dynamic,
                    },
                );
            }
            Mode::ReturnedFromOwner => {
                let _ = emit_val(
                    &mut m,
                    b_ca_r,
                    Op::Call {
                        callee: ret_cb,
                        this: None,
                        args: Vec::new(),
                        kind: CallKind::Dynamic,
                    },
                );
            }
        }
        emit_void(&mut m, b_ca_r, Op::Return { value: None });

        // `cid_b`: sibling caller of `sharedSvc.run(cb_help_b)` with clean local `NewLexEnv`.
        let (cb_help_b, b_help_b, _) = add_fn(&mut m, cid_b, "cbHelpB", FunctionKind::Arrow, 3);
        let cap_b = emit_val(
            &mut m,
            b_help_b,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 1,
                kind: LexEnvKind::Plain,
            },
        );
        let sink_b_fn = emit_val(
            &mut m,
            b_help_b,
            Op::TryGetGlobal {
                name: s_sink_b,
                default: None,
            },
        );
        let _ = emit_val(
            &mut m,
            b_help_b,
            Op::Call {
                callee: sink_b_fn,
                this: None,
                args: vec![cap_b],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_help_b, Op::Return { value: None });

        let (cb_ctor, b_cb_ctor, _) = add_fn(&mut m, cid_b, "CompB", FunctionKind::Constructor, 3);
        emit_void(&mut m, b_cb_ctor, Op::Return { value: None });
        let (cb_about, b_cb_ab, _) = add_fn(&mut m, cid_b, "aboutB", FunctionKind::Function, 3);
        let _ = emit_val(
            &mut m,
            b_cb_ab,
            Op::NewLexEnv {
                parent: erek_ir::EnvBase::Current,
                num_vars: 2,
                kind: LexEnvKind::Plain,
            },
        );
        let s_clean = m.sym.intern("clean");
        let c_clean = m.consts.push(Const::String(s_clean));
        let v_clean = emit_val(&mut m, b_cb_ab, Op::LoadConst(c_clean));
        emit_void(
            &mut m,
            b_cb_ab,
            Op::PutLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 1,
                value: v_clean,
                kind: LexEnvKind::Plain,
            },
        );
        let v_cb_b = emit_val(
            &mut m,
            b_cb_ab,
            Op::DefineFunc {
                body: cb_help_b,
                env: erek_ir::EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
        );
        let svc_b = emit_val(
            &mut m,
            b_cb_ab,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let run_b = emit_val(
            &mut m,
            b_cb_ab,
            Op::LoadProp {
                object: svc_b,
                name: s_run,
            },
        );
        let _ = emit_val(
            &mut m,
            b_cb_ab,
            Op::Call {
                callee: run_b,
                this: Some(svc_b),
                args: vec![v_cb_b],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, b_cb_ab, Op::Return { value: None });

        let (_main_a, b_ma, _) = add_fn(&mut m, cid_a, "func_main_0", FunctionKind::Function, 3);
        let vpu_a = emit_val(
            &mut m,
            b_ma,
            Op::TryGetGlobal {
                name: s_viewpu,
                default: None,
            },
        );
        let c_a1_n = m.consts.push(Const::String(s_load));
        let c_a1_r = m.consts.push(Const::method_ref(ca_load));
        let c_a2_n = m.consts.push(Const::String(s_render));
        let c_a2_r = m.consts.push(Const::method_ref(ca_render));
        let c_cnt2 = m.consts.push(Const::Int32(2));
        let ca_members = m
            .consts
            .push_array(vec![c_a1_n, c_a1_r, c_aff, c_a2_n, c_a2_r, c_aff, c_cnt2]);
        let _ = emit_val(
            &mut m,
            b_ma,
            Op::DefineClass(Box::new(DefineClassData {
                ctor: ca_ctor,
                heritage: Some(vpu_a),
                members: ca_members,
                member_attrs: Vec::new(),
                count: 2,
            })),
        );
        emit_void(&mut m, b_ma, Op::Return { value: None });

        let (_main_b, b_mb, _) = add_fn(&mut m, cid_b, "func_main_0", FunctionKind::Function, 3);
        let vpu_b = emit_val(
            &mut m,
            b_mb,
            Op::TryGetGlobal {
                name: s_viewpu,
                default: None,
            },
        );
        let c_b1_n = m.consts.push(Const::String(s_about));
        let c_b1_r = m.consts.push(Const::method_ref(cb_about));
        let cb_members = m.consts.push_array(vec![c_b1_n, c_b1_r, c_aff, c_cnt1]);
        let _ = emit_val(
            &mut m,
            b_mb,
            Op::DefineClass(Box::new(DefineClassData {
                ctor: cb_ctor,
                heritage: Some(vpu_b),
                members: cb_members,
                member_attrs: Vec::new(),
                count: 1,
            })),
        );
        emit_void(&mut m, b_mb, Op::Return { value: None });

        let cfg = TaintConfig {
            sources: vec![SourceSpec::GlobalLoad {
                name: "SECRET_SRC".to_owned(),
            }],
            sinks: vec![
                SinkSpec::Call {
                    name: "sink_then".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_help".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_imprecise".to_owned(),
                },
                SinkSpec::Call {
                    name: "sink_sibling_b".to_owned(),
                },
            ],
            lifecycle_harness: true,
            platform_model: Some(TestHostModel::arc()),
            ..TaintConfig::default()
        };
        run_taint(&m, &cfg)
    };

    for (label, mode) in [
        ("NonOutliving", Mode::NonOutliving),
        ("HelperStoresOnThis", Mode::HelperStoresOnThis),
        ("ReturnedFromOwner", Mode::ReturnedFromOwner),
    ] {
        let rep = run_case(mode);
        assert_eq!(rep.alias_rung_used, 2, "{label}: expected Rung 2");
        assert!(
            rep.hits.iter().any(|h| h.sink == "sink_then"),
            "{label}: Promise.prototype.then callback must receive slot 1 taint: {:?}",
            rep.hits
        );
        assert!(
            rep.hits.iter().any(|h| h.sink == "sink_help"),
            "{label}: helper callback must fire sink_help: {:?}",
            rep.hits
        );
        assert!(
            !rep.hits.iter().any(|h| h.sink == "sink_imprecise"),
            "{label}: non-descendant sibling imprecise GetLexVar must not be seeded: {:?}",
            rep.hits
        );
        assert!(
            !rep.hits.iter().any(|h| h.sink == "sink_sibling_b"),
            "{label}: sibling caller of shared helper must not receive CompA's local env: {:?}",
            rep.hits
        );
    }
}

#[test]
fn prepared_module_pins_platform_model_across_bare_run_taint_prepared() {
    #[derive(Debug)]
    struct PinnedNameRules;

    impl PlatformNameRules for PinnedNameRules {
        fn global_alias(&self, global_name: &str) -> Option<&'static str> {
            match global_name {
                "__raw_sdk_xform__" => Some("PinnedSdk.Transform"),
                "__raw_sdk_sink__" => Some("PinnedSdk.Sink"),
                _ => None,
            }
        }
    }

    let mut m = Module::new();
    let d_glob = m.sym.intern("L_GLOBAL;");
    let n_glob = m.sym.intern("_GLOBAL");
    let cid = ClassId::new(0);
    m.classes.push(ClassData::new(d_glob, n_glob));

    let (_main_fn, b_main, _) = add_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let s_src = m.sym.intern("TAINT_SRC");
    let s_xform_g = m.sym.intern("__raw_sdk_xform__");
    let s_encode = m.sym.intern("encode");
    let s_sink_g = m.sym.intern("__raw_sdk_sink__");
    let s_send = m.sym.intern("send");

    let v_src = emit_val(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: s_src,
            default: None,
        },
    );
    let v_xform_recv = emit_val(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: s_xform_g,
            default: None,
        },
    );
    let v_encode = emit_val(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_xform_recv,
            name: s_encode,
        },
    );
    let v_encoded = emit_val(
        &mut m,
        b_main,
        Op::Call {
            callee: v_encode,
            this: Some(v_xform_recv),
            args: vec![v_src],
            kind: CallKind::Dynamic,
        },
    );
    let v_sink_recv = emit_val(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: s_sink_g,
            default: None,
        },
    );
    let v_send = emit_val(
        &mut m,
        b_main,
        Op::LoadProp {
            object: v_sink_recv,
            name: s_send,
        },
    );
    let sink_iid = emit_void(
        &mut m,
        b_main,
        Op::Call {
            callee: v_send,
            this: Some(v_sink_recv),
            args: vec![v_encoded],
            kind: CallKind::Dynamic,
        },
    );
    emit_void(&mut m, b_main, Op::Return { value: None });

    let model = TestHostModel::new()
        .with_name_rules(Arc::new(PinnedNameRules))
        .with_summary(
            "PinnedSdk.Transform.encode",
            Some(1),
            Summary::new("PinnedSdk.Transform.encode")
                .flow(
                    crate::summary::Endpoint::Param(0),
                    crate::summary::Endpoint::Return,
                )
                .exclusive(),
        )
        .into_arc();

    let prep_cfg = TaintConfig {
        platform_model: Some(Arc::clone(&model)),
        lifecycle_harness: false,
        ..TaintConfig::default()
    };
    let prepared_borrowed = PreparedModule::borrowed(&m, &prep_cfg);
    assert!(prepared_borrowed.platform_model().is_some());
    let prepared_owned = PreparedModule::owned(m.clone(), &prep_cfg);
    assert!(prepared_owned.platform_model().is_some());

    // Omit `platform_model` and disable `native_identity` so flow from `v_src` ->
    // `v_encoded` -> `PinnedSdk.Sink.send` requires BOTH the pinned framework summary
    // (`PinnedSdk.Transform.encode`) AND the pinned `PlatformNameRules` in `TaintProblem`
    // and `collect_hits`.
    let run_cfg = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_SRC".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "PinnedSdk.Sink.send".to_owned(),
        }],
        native_identity: false,
        lifecycle_harness: false,
        platform_model: None,
        ..TaintConfig::default()
    };
    for prepared in [&prepared_borrowed, &prepared_owned] {
        let rep = run_taint_prepared(prepared, &run_cfg);
        assert!(
            rep.hits
                .iter()
                .any(|h| h.call == sink_iid && h.sink == "PinnedSdk.Sink.send"),
            "run_taint_prepared with bare TaintConfig must preserve pinned platform_model: {:?}",
            rep.hits
        );
        assert_eq!(
            rep.summary_hits.get("PinnedSdk.Transform.encode").copied(),
            Some(1)
        );
    }
}

/// Verify `SourceSpec::CallbackParam` on `sub = sensor.subscribe(onData, onError)`:
/// - `onData(pos, meta)` (`args[0]`, visible formal `0`) is tainted and reaches the sink
///   with a valid multi-step witness path;
/// - `onData`'s non-selected formal `meta` (`param 1`), `onError(err)` (`args[1]`), and
///   the registration call's own return value `sub` are NOT tainted (even when `onData`
///   returns `pos`);
/// - `sparse == dense` report equivalence holds across alias rungs `0`, `1`, and `2` and
///   under both 3-implicit-slot (`FrameSlots::DEFAULT`) and 1-implicit-slot
///   (`FrameSlots::THIS_ONLY`) callback frame conventions.
#[test]
fn callback_param_source_taints_only_selected_callback_formal_and_matches_dense() {
    use erek_ir::frame::{FrameAbi, FrameSlots};

    for this_only_abi in [false, true] {
        let mut m = Module::new();
        let d_root = m.sym.intern("RootMod");
        let cid = ClassId::new(0);
        let mut c0 = ClassData::new(d_root, d_root);
        c0.role = erek_ir::ClassRole::Global;
        m.classes.push(c0);

        let implicit_slots: u16 = if this_only_abi { 1 } else { 3 };
        let sym_coords = m.sym.intern("coords");
        let sym_sensor = m.sym.intern("sensor");
        let sym_subscribe = m.sym.intern("subscribe");
        let sym_sink_data = m.sym.intern("sink_data");
        let sym_sink_meta = m.sym.intern("sink_meta");
        let sym_sink_err = m.sym.intern("sink_err");
        let sym_sink_sub = m.sym.intern("sink_sub");

        // `onData(pos, meta)`: visible formal 0 (`pos`) -> `pos.coords` -> `sink_data`;
        // visible formal 1 (`meta`) -> `sink_meta`; returns `pos`.
        let (on_data_fn, b_data, data_params) = add_fn(
            &mut m,
            cid,
            "onData",
            FunctionKind::Arrow,
            implicit_slots + 2,
        );
        if this_only_abi {
            m.functions[on_data_fn.index()].modifiers = Modifiers::PUBLIC;
            m.functions[on_data_fn.index()].frame_abi = FrameAbi {
                slots: FrameSlots::THIS_ONLY,
                explicit: true,
                has_extra_argc: false,
            };
        }
        let v_pos = data_params[usize::from(implicit_slots)];
        let v_meta = data_params[usize::from(implicit_slots) + 1];
        let v_coords = emit_val(
            &mut m,
            b_data,
            Op::LoadProp {
                object: v_pos,
                name: sym_coords,
            },
        );
        let v_sink_data = emit_val(
            &mut m,
            b_data,
            Op::TryGetGlobal {
                name: sym_sink_data,
                default: None,
            },
        );
        let sink_data_iid = emit_void(
            &mut m,
            b_data,
            Op::Call {
                callee: v_sink_data,
                this: None,
                args: vec![v_coords],
                kind: CallKind::Direct,
            },
        );
        let v_sink_meta = emit_val(
            &mut m,
            b_data,
            Op::TryGetGlobal {
                name: sym_sink_meta,
                default: None,
            },
        );
        emit_void(
            &mut m,
            b_data,
            Op::Call {
                callee: v_sink_meta,
                this: None,
                args: vec![v_meta],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_data, Op::Return { value: Some(v_pos) });

        // `onError(err)`: `args[1]` callback -> `sink_err(err)` (must stay untainted).
        let (on_error_fn, b_err, err_params) = add_fn(
            &mut m,
            cid,
            "onError",
            FunctionKind::Arrow,
            implicit_slots + 1,
        );
        if this_only_abi {
            m.functions[on_error_fn.index()].modifiers = Modifiers::PUBLIC;
            m.functions[on_error_fn.index()].frame_abi = FrameAbi {
                slots: FrameSlots::THIS_ONLY,
                explicit: true,
                has_extra_argc: false,
            };
        }
        let v_err = err_params[usize::from(implicit_slots)];
        let v_sink_err = emit_val(
            &mut m,
            b_err,
            Op::TryGetGlobal {
                name: sym_sink_err,
                default: None,
            },
        );
        emit_void(
            &mut m,
            b_err,
            Op::Call {
                callee: v_sink_err,
                this: None,
                args: vec![v_err],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_err, Op::Return { value: None });

        // Module entry: `const sub = sensor.subscribe(onData, onError); sink_sub(sub);`
        let (entry_fn, b_entry, _) = add_fn(&mut m, cid, "entry_main", FunctionKind::Function, 3);
        m.functions[entry_fn.index()].role = erek_ir::FuncRole::ModuleInit;
        let v_sensor = emit_val(
            &mut m,
            b_entry,
            Op::TryGetGlobal {
                name: sym_sensor,
                default: None,
            },
        );
        let v_subscribe = emit_val(
            &mut m,
            b_entry,
            Op::LoadProp {
                object: v_sensor,
                name: sym_subscribe,
            },
        );
        let v_on_data = emit_val(
            &mut m,
            b_entry,
            Op::DefineFunc {
                body: on_data_fn,
                env: erek_ir::EnvBase::Current,
                captures: Vec::new(),
                length: 2,
            },
        );
        let v_on_error = emit_val(
            &mut m,
            b_entry,
            Op::DefineFunc {
                body: on_error_fn,
                env: erek_ir::EnvBase::Current,
                captures: Vec::new(),
                length: 1,
            },
        );
        let v_sub = emit_val(
            &mut m,
            b_entry,
            Op::Call {
                callee: v_subscribe,
                this: Some(v_sensor),
                args: vec![v_on_data, v_on_error],
                kind: CallKind::Dynamic,
            },
        );
        let v_sink_sub = emit_val(
            &mut m,
            b_entry,
            Op::TryGetGlobal {
                name: sym_sink_sub,
                default: None,
            },
        );
        emit_void(
            &mut m,
            b_entry,
            Op::Call {
                callee: v_sink_sub,
                this: None,
                args: vec![v_sub],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_entry, Op::Return { value: None });

        for rung in [0u8, 1, 2] {
            let cfg = TaintConfig {
                sources: vec![SourceSpec::CallbackParam {
                    name: "sensor.subscribe".into(),
                    callback_arg: 0,
                    tainted_params: vec![0],
                }],
                sinks: vec![
                    SinkSpec::Call {
                        name: "sink_data".into(),
                    },
                    SinkSpec::Call {
                        name: "sink_meta".into(),
                    },
                    SinkSpec::Call {
                        name: "sink_err".into(),
                    },
                    SinkSpec::Call {
                        name: "sink_sub".into(),
                    },
                ],
                alias_rung: rung,
                ..TaintConfig::default()
            };

            let (sparse_rep, _) = run_taint_with_sparse_for_test(&m, &cfg, true);
            let (dense_rep, _) = run_taint_with_sparse_for_test(&m, &cfg, false);

            assert_eq!(
                sparse_rep.hits.len(),
                dense_rep.hits.len(),
                "sparse vs dense hit count mismatch (this_only_abi={this_only_abi}, rung={rung})"
            );
            for (sh, dh) in sparse_rep.hits.iter().zip(dense_rep.hits.iter()) {
                assert_eq!(sh.sink, dh.sink);
                assert_eq!(sh.call, dh.call);
                assert_eq!(sh.loc, dh.loc);
                assert_eq!(sh.position, dh.position);
                assert_eq!(sh.fact, dh.fact);
                assert_eq!(sh.seed, dh.seed);
                assert_eq!(sh.path.first(), dh.path.first());
                assert_eq!(sh.path.last(), dh.path.last());
            }
            assert_eq!(
                sparse_rep.summaries_applied, dense_rep.summaries_applied,
                "sparse vs dense summaries_applied mismatch (this_only_abi={this_only_abi}, rung={rung})"
            );
            assert_eq!(
                sparse_rep.summary_hits, dense_rep.summary_hits,
                "sparse vs dense summary_hits mismatch (this_only_abi={this_only_abi}, rung={rung})"
            );
            assert_eq!(
                sparse_rep.summary_misses, dense_rep.summary_misses,
                "sparse vs dense summary_misses mismatch (this_only_abi={this_only_abi}, rung={rung})"
            );
            assert_eq!(
                sparse_rep.gap_sites_resolved, dense_rep.gap_sites_resolved,
                "sparse vs dense gap_sites_resolved mismatch"
            );
            assert_eq!(
                sparse_rep.gap_sites_unresolved, dense_rep.gap_sites_unresolved,
                "sparse vs dense gap_sites_unresolved mismatch"
            );

            assert_eq!(
                sparse_rep.hits.len(),
                1,
                "expected exactly sink_data hit (this_only_abi={this_only_abi}, rung={rung}), got: {:?}",
                sparse_rep.hits
            );
            let hit = &sparse_rep.hits[0];
            assert_eq!(hit.sink, "sink_data");
            assert_eq!(hit.call, sink_data_iid);
            assert_eq!(hit.position, "arg 0");
            assert_eq!(hit.seed, (on_data_fn, Fact::of(TaintFact::local(v_pos))));
            assert!(
                hit.path.len() >= 2,
                "expected multi-step witness path in callback body, got: {:?}",
                hit.path
            );
            assert_eq!(
                hit.path.last().map(|s| s.inst),
                Some(sink_data_iid),
                "witness path must end at sink_data call: {:?}",
                hit.path
            );
            assert!(
                hit.path.iter().any(|s| s.op == "LoadProp"),
                "witness path must include LoadProp step `pos.coords`: {:?}",
                hit.path
            );
        }
    }
}
