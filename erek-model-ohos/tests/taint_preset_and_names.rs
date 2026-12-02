//! Unit & integration tests for `OhosNameRules`, `OhosPlatformModel`, `ohos_preset`,
//! `apply_ohos_preset` idempotency, and decoy user-function harness safety.

use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::function::{Block, FunctionData, Inst, Value};
use erek_ir::module::{
    ClassData, ClassRole, EsModule, FuncRole, FunctionKind, ImportDecl, Modifiers, ModuleRecord,
    ModuleRecordKind, ModuleRequest,
};
use erek_ir::op::{DefineClassData, ModuleVarKind};
use erek_ir::ty::Ty;
use erek_ir::{BlockId, CallKind, ClassId, Const, FuncId, InstId, Module, Op, ValueDef, ValueId};
use erek_model_ohos::taint::{
    kit_canonical_alias, normalize_sdk_specifier, sdk_factory_return_type,
};
use erek_model_ohos::{
    OHOS_HARNESS_FUNC, OHOS_PRESET_VERSION, OHOS_SPECIFIER_POLICY, OHOS_WANT_GLOBAL, OhosNameRules,
    apply_ohos_preset, attach_ohos_model, ohos_platform_model, ohos_preset, ohos_sinks,
    ohos_sources, ohos_summaries,
};
use erek_taint::driver::{SinkSpec, SourceSpec, TaintConfig, run_taint};
use erek_taint::names::{
    ClassPropStores, callee_name_candidates_indexed_with_rules, normalize_specifier_with_rules,
    quick_callee_leaf_sym_with_rules,
};
use erek_taint::platform::PlatformNameRules;
use erek_taint::summary::SummaryRegistry;

fn add_fn(
    m: &mut Module,
    cid: ClassId,
    name: &str,
    kind: FunctionKind,
    total_params: usize,
) -> (FuncId, BlockId, Vec<ValueId>) {
    let raw = name;
    let sym = m.sym.intern(name);
    let fid = FuncId::new(m.functions.len() as u32);
    let mut fd = FunctionData::new(cid, sym, kind);
    fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    if raw == "func_main_0" {
        fd.role = FuncRole::ModuleInit;
    }
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    fd.blocks.push(bid);
    let mut params = Vec::with_capacity(total_params);
    for i in 0..total_params {
        let vid = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Param(i as u16),
            ty: Ty::Any,
        });
        fd.params.push(vid);
        params.push(vid);
    }
    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);
    (fid, bid, params)
}

fn emit_val(m: &mut Module, b: BlockId, op: Op) -> ValueId {
    let iid = InstId::new(m.insts.len() as u32);
    let vid = ValueId::new(m.values.len() as u32);
    m.insts.push(Inst {
        op,
        result: Some(vid),
        block: b,
        loc: None,
    });
    m.values.push(Value {
        def: ValueDef::Inst(iid),
        ty: Ty::Any,
    });
    m.blocks[b.index()].insts.push(iid);
    vid
}

fn emit_void(m: &mut Module, b: BlockId, op: Op) -> InstId {
    let iid = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op,
        result: None,
        block: b,
        loc: None,
    });
    m.blocks[b.index()].insts.push(iid);
    iid
}

#[test]
fn ohos_preset_and_apply_ohos_preset_are_idempotent_and_wire_platform_model() {
    assert_eq!(OHOS_PRESET_VERSION, "1.0.0");
    let p = ohos_preset();
    assert!(p.lifecycle_harness);
    assert!(p.platform_model.is_some());
    assert_eq!(p.sources.len(), ohos_sources().len());
    assert_eq!(p.sinks.len(), ohos_sinks().len());
    assert_eq!(p.extra_summaries.len(), ohos_summaries().len());

    // Applying `apply_ohos_preset` twice must NOT duplicate sources, sinks, or summaries.
    let mut cfg = ohos_preset();
    let n_src = cfg.sources.len();
    let n_snk = cfg.sinks.len();
    let n_sum = cfg.extra_summaries.len();
    apply_ohos_preset(&mut cfg);
    assert_eq!(cfg.sources.len(), n_src);
    assert_eq!(cfg.sinks.len(), n_snk);
    assert_eq!(cfg.extra_summaries.len(), n_sum);

    // JSON stringify summaries carry both `json_stringify_like` and `returns_primitive`.
    let mut reg = SummaryRegistry::with_builtins();
    for (name, arity, sum) in ohos_summaries() {
        reg.register(name, arity, sum);
    }
    let fw_sums = ohos_platform_model().framework_summaries();
    assert!(
        fw_sums
            .iter()
            .any(|(name, _, s)| *name == "@ohos.util.json.stringify"
                && s.json_stringify_like
                && s.returns_primitive)
    );
    assert!(
        fw_sums
            .iter()
            .any(|(name, _, s)| *name == "@kit.ArkTS.JSON.stringify"
                && s.json_stringify_like
                && s.returns_primitive)
    );
    assert!(
        ohos_platform_model()
            .name_rules()
            .is_sdk_receiver_candidate("UIAbilityContext")
    );
}

#[test]
fn ohos_name_rules_normalize_kits_factories_context_and_telemetry() {
    let rules = OhosNameRules;
    assert_eq!(
        normalize_sdk_specifier("@kit:NetworkKit"),
        "@kit.NetworkKit"
    );
    assert_eq!(
        normalize_specifier_with_rules("@hms:net.http", Some(&rules)),
        "@hms.net.http"
    );
    assert_eq!(
        kit_canonical_alias("@kit.NetworkKit", "http"),
        Some("@ohos.net.http")
    );
    assert_eq!(
        sdk_factory_return_type("@ohos.net.http.createHttp"),
        Some("@ohos.net.http.HttpRequest")
    );
    assert!(rules.is_non_escaping_call("@ohos.hilog.info", 3, false));
    assert!(rules.is_non_escaping_call("@ohos.hiSysEvent.write", 2, false));
    assert!(rules.is_non_escaping_call("If.branchId", 1, true));
    assert!(!rules.is_non_escaping_call("If.branchId", 1, false));
    assert_eq!(
        rules.intrinsic_method_prefix("observeComponentCreation2"),
        Some("ViewPU")
    );
    assert!(!rules.jsbridge_registrars().is_empty());
    assert_eq!(rules.global_source_wildcard_depth(OHOS_WANT_GLOBAL), 2);
    assert!(rules.is_unshadowable_sdk_global("AppStorage"));
    assert!(rules.is_unshadowable_sdk_global("LocalStorage"));
    assert!(rules.is_unshadowable_sdk_global("Environment"));
    assert!(rules.is_unshadowable_sdk_global("PersistentStorage"));
    assert!(rules.is_unshadowable_sdk_global("console"));
    assert!(!rules.is_unshadowable_sdk_global("hilog"));
    for has_name in ["has", "Has", "hasProp", "HasProp"] {
        assert!(rules.is_channel_has_method_name(has_name));
    }
    assert!(!rules.is_channel_has_method_name("get"));

    // Build an ESM record importing `{ http } from "@kit.NetworkKit"` and calling
    // `http.createHttp().request(...)` + `this.context.startAbility(...)`.
    let mut m = Module::new();
    let d_rec = m.sym.intern("L@bundle:com.app/entry/ets/Page;");
    let n_rec = m.sym.intern("@bundle:com.app/entry/ets/Page");
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, n_rec);
    c0.role = ClassRole::ModuleRecord;
    m.classes.push(c0);

    let s_kit_net = m.sym.intern("@kit.NetworkKit");
    let s_http = m.sym.intern("http");
    m.add_module_record(ModuleRecord {
        name: n_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            imports: vec![ImportDecl::Regular {
                local_name: s_http,
                import_name: s_http,
                module_request: s_kit_net,
            }],
            exports: Vec::new(),
            module_requests: vec![ModuleRequest {
                specifier: s_kit_net,
                lazy: false,
            }],
        }),
    });

    let (f_m, b_m, p_m) = add_fn(&mut m, cid, "doFetch", FunctionKind::Function, 3);
    let v_http = emit_val(
        &mut m,
        b_m,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
    );
    let s_create_http = m.sym.intern("createHttp");
    let v_create = emit_val(
        &mut m,
        b_m,
        Op::LoadProp {
            object: v_http,
            name: s_create_http,
        },
    );
    let v_req_obj = emit_val(
        &mut m,
        b_m,
        Op::Call {
            callee: v_create,
            this: Some(v_http),
            args: Vec::new(),
            kind: CallKind::Direct,
        },
    );
    let s_request = m.sym.intern("request");
    let v_request = emit_val(
        &mut m,
        b_m,
        Op::LoadProp {
            object: v_req_obj,
            name: s_request,
        },
    );

    let s_context = m.sym.intern("context");
    let v_ctx = emit_val(
        &mut m,
        b_m,
        Op::LoadProp {
            object: p_m[2],
            name: s_context,
        },
    );
    let s_start_ability = m.sym.intern("startAbility");
    let v_start = emit_val(
        &mut m,
        b_m,
        Op::LoadProp {
            object: v_ctx,
            name: s_start_ability,
        },
    );
    emit_void(&mut m, b_m, Op::Return { value: None });

    let links = ModuleLinkTable::build_with_policy(&m, None, OHOS_SPECIFIER_POLICY);
    let ps = ClassPropStores::build(&m);
    assert_eq!(
        quick_callee_leaf_sym_with_rules(&m, &links, &ps, Some(&rules), f_m, v_ctx),
        None
    );
    let req_cands = callee_name_candidates_indexed_with_rules(
        &m,
        &links,
        Some(&ps),
        Some(&rules),
        f_m,
        v_request,
    );
    assert!(
        req_cands
            .iter()
            .any(|c| c == "@ohos.net.http.HttpRequest.request"),
        "req_cands: {req_cands:?}"
    );
    let ctx_cands = callee_name_candidates_indexed_with_rules(
        &m,
        &links,
        Some(&ps),
        Some(&rules),
        f_m,
        v_start,
    );
    assert!(
        ctx_cands
            .iter()
            .any(|c| c == "UIAbilityContext.startAbility"),
        "ctx_cands: {ctx_cands:?}"
    );
}

#[test]
fn decoy_user_func_named_ohos_harness_is_never_suppressed_or_scrubbed() {
    let build_module = |with_real_ability: bool| -> (Module, FuncId) {
        let mut m = Module::new();
        let d_glob = m.sym.intern("L_GLOBAL;");
        let n_glob = m.sym.intern("_GLOBAL");
        let cid = ClassId::new(0);
        m.classes.push(ClassData::new(d_glob, n_glob));

        let (decoy_fn, b_decoy, _) =
            add_fn(&mut m, cid, OHOS_HARNESS_FUNC, FunctionKind::Function, 3);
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
            let s_uiab = m.sym.intern("UIAbility");
            let uiab = emit_val(
                &mut m,
                b_main,
                Op::TryGetGlobal {
                    name: s_uiab,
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
                    heritage: Some(uiab),
                    members,
                    member_attrs: Vec::new(),
                    count: 1,
                })),
            );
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

    for with_real_ability in [false, true] {
        let (m, decoy_fn) = build_module(with_real_ability);
        let mut cfg = TaintConfig {
            sources: vec![
                SourceSpec::GlobalLoad {
                    name: "USER_SECRET".to_owned(),
                },
                SourceSpec::GlobalLoad {
                    name: OHOS_WANT_GLOBAL.to_owned(),
                },
            ],
            sinks: vec![SinkSpec::Call {
                name: "sink".to_owned(),
            }],
            lifecycle_harness: true,
            ..TaintConfig::default()
        };
        attach_ohos_model(&mut cfg);
        let rep = run_taint(&m, &cfg);
        assert!(
            rep.hits.iter().any(|h| h.seed.0 == decoy_fn),
            "decoy __erek_ohos_harness__ sink hit must never be suppressed (with_real_ability={with_real_ability}): {:?}",
            rep.hits
        );
        if with_real_ability {
            assert!(
                rep.hits.iter().any(|h| h.seed.0 != decoy_fn),
                "expected real Ability want hits alongside decoy hit: {:?}",
                rep.hits
            );
            assert_eq!(rep.hits.len(), 4);
        } else {
            assert_eq!(rep.hits.len(), 1);
        }
    }
}

#[test]
fn context_animate_to_summary_path_spawns_on_finish_prop_callback() {
    use erek_ir::{EnvBase, LexEnvKind};

    let mut m = Module::new();
    let d_rec = m.sym.intern("L_GLOBAL;");
    let n_rec = m.sym.intern("_GLOBAL");
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, n_rec);
    c0.role = ClassRole::Global;
    m.classes.push(c0);

    let s_secret = m.sym.intern("ANIM_SECRET");
    let s_sink = m.sym.intern("sink");
    let s_context = m.sym.intern("Context");
    let s_anim = m.sym.intern("animateTo");
    let s_anim_imm = m.sym.intern("animateToImmediately");
    let s_on_finish = m.sym.intern("onFinish");
    let empty_shape = m.consts.push_array(Vec::new());

    // Store `.animateTo` and `.animateToImmediately` on a formal parameter of a
    // helper function so `view.rs` sets `shadowed_animate_to = true` /
    // `shadowed_animate_to_imm = true` and delegates `Context.animateTo*` to the
    // summary path (`OhosPlatformModel::framework_summaries` / `ohos_summaries`).
    let (_shadow_fn, b_shadow, p_shadow) = add_fn(
        &mut m,
        cid,
        "shadow_animate_props",
        FunctionKind::Function,
        4,
    );
    let c_zero = m.consts.push(Const::Int32(0));
    let v_zero = emit_val(&mut m, b_shadow, Op::LoadConst(c_zero));
    emit_void(
        &mut m,
        b_shadow,
        Op::StoreProp {
            object: p_shadow[3],
            name: s_anim,
            value: v_zero,
        },
    );
    emit_void(
        &mut m,
        b_shadow,
        Op::StoreProp {
            object: p_shadow[3],
            name: s_anim_imm,
            value: v_zero,
        },
    );
    emit_void(&mut m, b_shadow, Op::Return { value: None });

    let (noop_cb, b_noop, _) = add_fn(&mut m, cid, "noop_anim_cb", FunctionKind::Arrow, 3);
    emit_void(&mut m, b_noop, Op::Return { value: None });

    let make_finish_cb = |m: &mut Module, name: &str| -> (FuncId, InstId) {
        let (cb_fn, b_cb, _) = add_fn(m, cid, name, FunctionKind::Arrow, 3);
        let tainted = emit_val(
            m,
            b_cb,
            Op::GetLexVar {
                env: EnvBase::Current,
                level: 0,
                slot: 0,
                kind: LexEnvKind::Plain,
            },
        );
        let sink_fn = emit_val(
            m,
            b_cb,
            Op::TryGetGlobal {
                name: s_sink,
                default: None,
            },
        );
        let sink_iid = InstId::new(m.insts.len() as u32);
        let _ = emit_val(
            m,
            b_cb,
            Op::Call {
                callee: sink_fn,
                this: None,
                args: vec![tainted],
                kind: CallKind::Direct,
            },
        );
        emit_void(m, b_cb, Op::Return { value: None });
        (cb_fn, sink_iid)
    };

    let (finish_cb_1, sink_iid_1) = make_finish_cb(&mut m, "on_finish_1");
    let (finish_cb_2, sink_iid_2) = make_finish_cb(&mut m, "on_finish_2");

    let (_main_fn, b_main, _) = add_fn(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let _ = emit_val(
        &mut m,
        b_main,
        Op::NewLexEnv {
            parent: EnvBase::Current,
            num_vars: 1,
            kind: LexEnvKind::Plain,
        },
    );
    let secret = emit_val(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: s_secret,
            default: None,
        },
    );
    emit_void(
        &mut m,
        b_main,
        Op::PutLexVar {
            env: EnvBase::Current,
            level: 0,
            slot: 0,
            value: secret,
            kind: LexEnvKind::Plain,
        },
    );

    let ctx_obj = emit_val(
        &mut m,
        b_main,
        Op::TryGetGlobal {
            name: s_context,
            default: None,
        },
    );
    let v_noop = emit_val(
        &mut m,
        b_main,
        Op::DefineFunc {
            env: EnvBase::Current,
            body: noop_cb,
            captures: Vec::new(),
            length: 0,
        },
    );

    for (method_sym, finish_fn) in [(s_anim, finish_cb_1), (s_anim_imm, finish_cb_2)] {
        let param_obj = emit_val(&mut m, b_main, Op::AllocObject { shape: empty_shape });
        let v_finish = emit_val(
            &mut m,
            b_main,
            Op::DefineFunc {
                env: EnvBase::Current,
                body: finish_fn,
                captures: Vec::new(),
                length: 0,
            },
        );
        emit_void(
            &mut m,
            b_main,
            Op::StoreProp {
                object: param_obj,
                name: s_on_finish,
                value: v_finish,
            },
        );
        let anim_fn = emit_val(
            &mut m,
            b_main,
            Op::LoadProp {
                object: ctx_obj,
                name: method_sym,
            },
        );
        let _ = emit_val(
            &mut m,
            b_main,
            Op::Call {
                callee: anim_fn,
                this: Some(ctx_obj),
                args: vec![param_obj, v_noop],
                kind: CallKind::Dynamic,
            },
        );
    }
    emit_void(&mut m, b_main, Op::Return { value: None });

    // 1) `attach_ohos_model` (`OhosPlatformModel::framework_summaries`)
    let mut cfg_model = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "ANIM_SECRET".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink".to_owned(),
        }],
        ..TaintConfig::default()
    };
    attach_ohos_model(&mut cfg_model);
    let rep_model = run_taint(&m, &cfg_model);
    let hits_model: Vec<InstId> = rep_model.hits.iter().map(|h| h.call).collect();
    assert!(
        hits_model.contains(&sink_iid_1) && hits_model.contains(&sink_iid_2),
        "expected both Context.animateTo and Context.animateToImmediately onFinish sink hits via framework_summaries, got {hits_model:?}"
    );

    // 2) `ohos_preset` (`ohos_summaries` in `extra_summaries`)
    let mut cfg_preset = ohos_preset();
    cfg_preset.sources.push(SourceSpec::GlobalLoad {
        name: "ANIM_SECRET".to_owned(),
    });
    cfg_preset.sinks.push(SinkSpec::Call {
        name: "sink".to_owned(),
    });
    let rep_preset = run_taint(&m, &cfg_preset);
    let hits_preset: Vec<InstId> = rep_preset.hits.iter().map(|h| h.call).collect();
    assert!(
        hits_preset.contains(&sink_iid_1) && hits_preset.contains(&sink_iid_2),
        "expected both Context.animateTo and Context.animateToImmediately onFinish sink hits via ohos_preset, got {hits_preset:?}"
    );
}
