//! Hole-heritage `Constants` class & 1-arg `JSON.stringify` non-escape into `hilog`.

use super::arrow_listeners::*;
use super::*;

#[test]
fn constants_class_with_hole_heritage_and_branching_func_main_0_isolates_app_storage() {
    let mut m = Module::new();
    let d_const = m.sym.intern("LConstants;");
    let d_feat = m.sym.intern("LFeature;");
    let cid_const = ClassId::new(0);
    let cid_feat = ClassId::new(1);
    m.classes.push(ClassData::new(d_const, d_const));
    m.classes.push(ClassData::new(d_feat, d_feat));

    let s_const_req = m.sym.intern("./Constants");
    let s_constants = m.sym.intern("Constants");
    let s_num_prop = m.sym.intern("NUM");
    let s_select_prop = m.sym.intern("SELECT_PARAMS");
    let s_clean_prop = m.sym.intern("CLEAN_KEY");
    let s_branch_prop = m.sym.intern("BRANCH_ONLY_KEY");
    let s_select_val = m.sym.intern("selectParams");
    let s_clean_val = m.sym.intern("cleanParams");
    let s_branch_val = m.sym.intern("branchOnlyVal");
    let s_probe_val = m.sym.intern("branchFallbackProbe");

    m.classes[cid_const.index()].role = ClassRole::ModuleRecord;
    m.add_module_record(ModuleRecord {
        name: d_const,
        owner_class: Some(cid_const),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: Vec::new(),
            imports: Vec::new(),
            exports: vec![ExportDecl::Local {
                export_name: s_constants,
                local_name: s_constants,
            }],
        }),
    });
    m.classes[cid_feat.index()].role = ClassRole::ModuleRecord;
    m.add_module_record(ModuleRecord {
        name: d_feat,
        owner_class: Some(cid_feat),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: vec![ModuleRequest {
                specifier: s_const_req,
                lazy: false,
            }],
            imports: vec![ImportDecl::Regular {
                local_name: s_constants,
                import_name: s_constants,
                module_request: s_const_req,
            }],
            exports: Vec::new(),
        }),
    });

    let c_hole = m.consts.push(Const::Hole);
    let c_one = m.consts.push(Const::Int32(1));
    let c_two = m.consts.push(Const::Int32(2));
    let c_select_val = m.consts.push(Const::String(s_select_val));
    let c_clean_val = m.consts.push(Const::String(s_clean_val));
    let c_branch_val = m.consts.push(Const::String(s_branch_val));
    let c_probe_val = m.consts.push(Const::String(s_probe_val));
    let empty_members = m.consts.push(Const::ArrayLiteral(Vec::new()));

    let (f_cctor, b_cctor) =
        add_fn_in(&mut m, cid_const, "Constants", FunctionKind::Constructor, 3);
    let p_cthis = m.functions[f_cctor.index()].params[2];
    let _ = push_op(
        &mut m,
        b_cctor,
        Op::Return {
            value: Some(p_cthis),
        },
        false,
    );

    // `LConstants::func_main_0`: `entry -> (b_then | b_else) -> b_merge -> Return`.
    let (f_cmain, b_entry) = add_fn_in(&mut m, cid_const, "func_main_0", FunctionKind::Function, 3);
    let b_then = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let b_else = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let b_merge = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.functions[f_cmain.index()]
        .blocks
        .extend([b_then, b_else, b_merge]);

    let v_hole = load_const(&mut m, b_entry, c_hole);
    let (_, v_cls) = push_op(
        &mut m,
        b_entry,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_cctor,
            heritage: Some(v_hole),
            members: empty_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );
    let s_is_phone = m.sym.intern("IS_PHONE_COND");
    let v_cond = get_global(&mut m, b_entry, s_is_phone);
    let _ = push_op(
        &mut m,
        b_entry,
        Op::CondBranch {
            cond: v_cond,
            true_dest: b_then,
            false_dest: b_else,
        },
        false,
    );
    m.blocks[b_then.index()].preds = vec![Edge {
        from: b_entry,
        kind: EdgeKind::Normal,
    }];
    m.blocks[b_else.index()].preds = vec![Edge {
        from: b_entry,
        kind: EdgeKind::Normal,
    }];
    m.blocks[b_merge.index()].preds = vec![
        Edge {
            from: b_then,
            kind: EdgeKind::Normal,
        },
        Edge {
            from: b_else,
            kind: EdgeKind::Normal,
        },
    ];

    let v_one = load_const(&mut m, b_then, c_one);
    store_prop(&mut m, b_then, v_cls, s_num_prop, v_one);
    let v_bv = load_const(&mut m, b_then, c_branch_val);
    store_prop(&mut m, b_then, v_cls, s_branch_prop, v_bv);
    let _ = push_op(&mut m, b_then, Op::Branch { dest: b_merge }, false);

    let v_two = load_const(&mut m, b_else, c_two);
    store_prop(&mut m, b_else, v_cls, s_num_prop, v_two);
    let _ = push_op(&mut m, b_else, Op::Branch { dest: b_merge }, false);

    // Post-dominating `b_merge`: initializes `SELECT_PARAMS` and `CLEAN_KEY`, then exports `Constants`.
    let v_sv = load_const(&mut m, b_merge, c_select_val);
    let v_cv = load_const(&mut m, b_merge, c_clean_val);
    store_prop(&mut m, b_merge, v_cls, s_select_prop, v_sv);
    store_prop(&mut m, b_merge, v_cls, s_clean_prop, v_cv);
    let _ = push_op(
        &mut m,
        b_merge,
        Op::StoreModuleVar {
            index: 0,
            value: v_cls,
        },
        false,
    );
    ret_none(&mut m, b_merge);

    let s_as = m.sym.intern("AppStorage");
    let s_soc = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_taint_sel = m.sym.intern("TAINT_SELECT");
    let s_taint_br = m.sym.intern("TAINT_BRANCH_ONLY");
    let s_sink_sel_ok = m.sym.intern("sink_select_ok");
    let s_sink_bad_clean = m.sym.intern("sink_bad_clean");
    let s_sink_br_fallback = m.sym.intern("sink_branch_only_fallback_ok");

    let (f_feat, b_f) = add_fn_in(&mut m, cid_feat, "run_feature", FunctionKind::Function, 3);
    let v_as = get_global(&mut m, b_f, s_as);
    let (_, v_imp) = push_op(
        &mut m,
        b_f,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_f,
        Op::ThrowUndefinedIfHoleWithName {
            name: s_constants,
            value: v_imp,
        },
        false,
    );
    let v_k_sel = load_prop(&mut m, b_f, v_imp, s_select_prop);
    let v_t_sel = get_global(&mut m, b_f, s_taint_sel);
    let _ = call_method(&mut m, b_f, v_as, s_soc, vec![v_k_sel, v_t_sel], false);

    let v_k_sel_r = load_prop(&mut m, b_f, v_imp, s_select_prop);
    let v_got_sel = call_method(&mut m, b_f, v_as, s_get, vec![v_k_sel_r], true);
    call_sink(&mut m, b_f, s_sink_sel_ok, v_got_sel);

    let v_k_clean_r = load_prop(&mut m, b_f, v_imp, s_clean_prop);
    let v_got_clean = call_method(&mut m, b_f, v_as, s_get, vec![v_k_clean_r], true);
    call_sink(&mut m, b_f, s_sink_bad_clean, v_got_clean);

    let v_k_br = load_prop(&mut m, b_f, v_imp, s_branch_prop);
    let v_t_br = get_global(&mut m, b_f, s_taint_br);
    let _ = call_method(&mut m, b_f, v_as, s_soc, vec![v_k_br, v_t_br], false);
    let v_probe = load_const(&mut m, b_f, c_probe_val);
    let v_got_probe = call_method(&mut m, b_f, v_as, s_get, vec![v_probe], true);
    call_sink(&mut m, b_f, s_sink_br_fallback, v_got_probe);
    ret_none(&mut m, b_f);

    let (_, b_fmain) = add_fn_in(&mut m, cid_feat, "func_main_0", FunctionKind::Function, 3);
    let (_, vf) = push_op(
        &mut m,
        b_fmain,
        Op::DefineFunc {
            body: f_feat,
            env: EnvBase::Current,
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
    ret_none(&mut m, b_fmain);

    // Sub-run 1: `TAINT_SELECT` -> `sink_select_ok` MUST hit, `sink_bad_clean` MUST NOT hit!
    let cfg_precise = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_SELECT".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_select_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_clean".to_owned(),
            },
        ],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };
    let rep1 = erek_taint::run_taint(&m, &cfg_precise);
    assert!(
        rep1.hits
            .iter()
            .any(|h| h.sink == "sink_select_ok" && !h.path.is_empty()),
        "post-dominating Constants.SELECT_PARAMS must resolve: {:?}",
        rep1.hits
    );
    assert!(
        !rep1.hits.iter().any(|h| h.sink == "sink_bad_clean"),
        "post-dominating Constants.SELECT_PARAMS must isolate from CLEAN_KEY: {:?}",
        rep1.hits
    );

    // Sub-run 2: `TAINT_BRANCH_ONLY` (written only in `b_then`, NOT post-dominating) -> degrades to `STORAGE_ANY_SYM`!
    let cfg_branch_sound = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_BRANCH_ONLY".to_owned(),
        }],
        sinks: vec![SinkSpec::Call {
            name: "sink_branch_only_fallback_ok".to_owned(),
        }],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };
    let rep2 = erek_taint::run_taint(&m, &cfg_branch_sound);
    assert!(
        rep2.hits
            .iter()
            .any(|h| h.sink == "sink_branch_only_fallback_ok" && !h.path.is_empty()),
        "non-post-dominating Constants.BRANCH_ONLY_KEY must degrade to STORAGE_ANY_SYM: {:?}",
        rep2.hits
    );
}

#[test]
fn one_arg_json_stringify_keeps_select_params_unescaped_while_propagating_taint_to_hilog() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("Lentry/src/main/ets/PickerParse;");
    let s_kit_arkts = m.sym.intern("@kit.ArkTS");
    let s_kit_perf = m.sym.intern("@kit.PerformanceAnalysisKit");
    let s_json = m.sym.intern("JSON");
    let s_hilog = m.sym.intern("hilog");
    let cid = ClassId::new(0);
    let mut c0 = ClassData::new(d_rec, d_rec);
    c0.role = ClassRole::ModuleRecord;
    m.classes.push(c0);
    m.add_module_record(ModuleRecord {
        name: d_rec,
        owner_class: Some(cid),
        entry_func: None,
        kind: ModuleRecordKind::Esm(EsModule {
            module_requests: vec![
                ModuleRequest {
                    specifier: s_kit_arkts,
                    lazy: false,
                },
                ModuleRequest {
                    specifier: s_kit_perf,
                    lazy: false,
                },
            ],
            imports: vec![
                ImportDecl::Regular {
                    local_name: s_json,
                    import_name: s_json,
                    module_request: s_kit_arkts,
                },
                ImportDecl::Regular {
                    local_name: s_hilog,
                    import_name: s_hilog,
                    module_request: s_kit_perf,
                },
            ],
            exports: Vec::new(),
        }),
    });

    let s_stringify = m.sym.intern("stringify");
    let s_info = m.sym.intern("info");
    let s_bundle = m.sym.intern("bundleName");
    let s_taint_src = m.sym.intern("TAINT_WANT_BUNDLE");
    let s_dyn_rep = m.sym.intern("DYN_REPLACER");
    let s_ext_other = m.sym.intern("extGetOtherParam");
    let s_sink_bad_other = m.sym.intern("sink_bad_other_bundle");

    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let c_dom = m.consts.push(Const::Int32(0));
    let s_tag = m.sym.intern("PickerTag");
    let c_tag = m.consts.push(Const::String(s_tag));

    let (f_parse, b_p) = add_fn_in(&mut m, cid, "parseWant", FunctionKind::Function, 3);
    let (s_select_param, v_sp) = push_op(&mut m, b_p, Op::AllocObject { shape: empty_shape }, true);
    let v_taint = get_global(&mut m, b_p, s_taint_src);
    store_prop(&mut m, b_p, v_sp, s_bundle, v_taint);

    // 1-arg global `JSON.stringify(selectParam)` AND `@kit.ArkTS` `JSON.stringify(selectParam)` -> `hilog.info`.
    let v_glob_json = get_global(&mut m, b_p, s_json);
    let v_str1 = call_method(&mut m, b_p, v_glob_json, s_stringify, vec![v_sp], true);
    let (_, v_kit_json) = push_op(
        &mut m,
        b_p,
        Op::LoadModuleVar {
            index: 0,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let v_str2 = call_method(&mut m, b_p, v_kit_json, s_stringify, vec![v_sp], true);
    let (_, v_hilog) = push_op(
        &mut m,
        b_p,
        Op::LoadModuleVar {
            index: 1,
            kind: ModuleVarKind::External,
        },
        true,
    );
    let v_dom = load_const(&mut m, b_p, c_dom);
    let v_tag = load_const(&mut m, b_p, c_tag);
    let _ = call_method(
        &mut m,
        b_p,
        v_hilog,
        s_info,
        vec![v_dom, v_tag, v_str1, v_str2],
        false,
    );

    // 2-arg `JSON.stringify(replacerTarget, DYN_REPLACER)` MUST mark `replacerTarget` escaped!
    let (s_replacer_obj, v_rep_obj) =
        push_op(&mut m, b_p, Op::AllocObject { shape: empty_shape }, true);
    let v_dyn_rep = get_global(&mut m, b_p, s_dyn_rep);
    let _ = call_method(
        &mut m,
        b_p,
        v_glob_json,
        s_stringify,
        vec![v_rep_obj, v_dyn_rep],
        true,
    );

    // Unrelated external object's `.bundleName` must NOT be tainted by `selectParam`!
    let v_ext = get_global(&mut m, b_p, s_ext_other);
    let (_, v_other_obj) = push_op(
        &mut m,
        b_p,
        Op::Call {
            callee: v_ext,
            this: None,
            args: Vec::new(),
            kind: CallKind::Direct,
        },
        true,
    );
    let v_other_bundle = load_prop(&mut m, b_p, v_other_obj, s_bundle);
    call_sink(&mut m, b_p, s_sink_bad_other, v_other_bundle);
    ret_none(&mut m, b_p);

    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let (_, vf) = push_op(
        &mut m,
        b_main,
        Op::DefineFunc {
            body: f_parse,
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
    ret_none(&mut m, b_main);

    let mut cfg = erek_model_ohos::ohos_preset();
    cfg.sources.push(SourceSpec::GlobalLoad {
        name: "TAINT_WANT_BUNDLE".to_owned(),
    });
    cfg.sinks.push(SinkSpec::Call {
        name: "sink_bad_other_bundle".to_owned(),
    });

    let rep = erek_taint::run_taint(&m, &cfg);
    assert!(
        rep.hits
            .iter()
            .any(|h| h.sink.contains("hilog.info") && !h.path.is_empty()),
        "expected JSON.stringify(selectParam) -> hilog.info hit: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.sink == "sink_bad_other_bundle"),
        "1-arg JSON.stringify(selectParam) must NOT host-escape selectParam: {:?}",
        rep.hits
    );

    let prob = crate::taint_reactive::TestTaintInspector::build(&m, None);
    assert!(
        !prob.site_may_reach_unknown(s_select_param),
        "1-arg JSON.stringify must NOT mark selectParam in escaped_sites"
    );
    assert!(
        prob.site_may_reach_unknown(s_replacer_obj),
        "2-arg JSON.stringify with dynamic replacer MUST mark arg0 in escaped_sites"
    );
}
