//! `Constants` class / enum / `LexVar` closure constant-string carriers for `AppStorage`.

use super::ability_super_and_sealed::*;
use super::*;

#[test]
fn constants_class_and_enum_object_carriers_isolate_app_storage_across_esm() {
    let mut m = Module::new();
    let d_const = m.sym.intern("LConstants;");
    let d_feat = m.sym.intern("LFeature;");
    let cid_const = ClassId::new(0);
    let cid_feat = ClassId::new(1);
    m.classes.push(ClassData::new(d_const, d_const));
    m.classes.push(ClassData::new(d_feat, d_feat));

    let s_constants = m.sym.intern("Constants");
    let s_enum_keys = m.sym.intern("EnumKeys");
    let s_obj_keys = m.sym.intern("ObjKeys");
    let s_taint_prop = m.sym.intern("TAINT_KEY");
    let s_clean_prop = m.sym.intern("CLEAN_KEY");
    let s_enum_taint_prop = m.sym.intern("ENUM_TAINT");
    let s_enum_clean_prop = m.sym.intern("ENUM_CLEAN");
    let s_obj_taint_prop = m.sym.intern("OBJ_TAINT");
    let s_obj_clean_prop = m.sym.intern("OBJ_CLEAN");
    let s_taint_val = m.sym.intern("selectParamsTaint");
    let s_clean_val = m.sym.intern("selectParamsClean");
    let s_enum_taint_val = m.sym.intern("enumKeyTaint");
    let s_enum_clean_val = m.sym.intern("enumKeyClean");
    let s_obj_taint_val = m.sym.intern("objKeyTaint");
    let s_obj_clean_val = m.sym.intern("objKeyClean");

    let s_const_req = m.sym.intern("./Constants");
    m.classes[cid_const.index()].role = erek_ir::ClassRole::ModuleRecord;
    m.classes[cid_feat.index()].role = erek_ir::ClassRole::ModuleRecord;
    m.add_module_record(erek_ir::ModuleRecord {
        name: d_const,
        owner_class: Some(cid_const),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            module_requests: Vec::new(),
            imports: Vec::new(),
            exports: vec![
                ExportDecl::Local {
                    export_name: s_constants,
                    local_name: s_constants,
                },
                ExportDecl::Local {
                    export_name: s_enum_keys,
                    local_name: s_enum_keys,
                },
                ExportDecl::Local {
                    export_name: s_obj_keys,
                    local_name: s_obj_keys,
                },
            ],
        }),
    });
    m.add_module_record(erek_ir::ModuleRecord {
        name: d_feat,
        owner_class: Some(cid_feat),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            module_requests: vec![ModuleRequest {
                specifier: s_const_req,
                lazy: false,
            }],
            imports: vec![
                ImportDecl::Regular {
                    local_name: s_constants,
                    import_name: s_constants,
                    module_request: s_const_req,
                },
                ImportDecl::Regular {
                    local_name: s_enum_keys,
                    import_name: s_enum_keys,
                    module_request: s_const_req,
                },
                ImportDecl::Regular {
                    local_name: s_obj_keys,
                    import_name: s_obj_keys,
                    module_request: s_const_req,
                },
            ],
            exports: Vec::new(),
        }),
    });

    let c_taint_val = m.consts.push(Const::String(s_taint_val));
    let c_clean_val = m.consts.push(Const::String(s_clean_val));
    let c_enum_taint_prop = m.consts.push(Const::String(s_enum_taint_prop));
    let c_enum_clean_prop = m.consts.push(Const::String(s_enum_clean_prop));
    let c_enum_taint_val = m.consts.push(Const::String(s_enum_taint_val));
    let c_enum_clean_val = m.consts.push(Const::String(s_enum_clean_val));
    let c_obj_tp = m.consts.push(Const::String(s_obj_taint_prop));
    let c_obj_cp = m.consts.push(Const::String(s_obj_clean_prop));
    let c_obj_tv = m.consts.push(Const::String(s_obj_taint_val));
    let c_obj_cv = m.consts.push(Const::String(s_obj_clean_val));
    let empty_members = m.consts.push(Const::ArrayLiteral(Vec::new()));
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });
    let lit_obj_shape = m.consts.push(Const::ObjectLiteral {
        keys: vec![c_obj_tp, c_obj_cp],
        values: vec![c_obj_tv, c_obj_cv],
    });

    let (f_const_ctor, b_cctor) =
        add_fn_in(&mut m, cid_const, "Constants", FunctionKind::Constructor, 3);
    let p_cthis = m.functions[f_const_ctor.index()].params[2];
    let _ = push_op(
        &mut m,
        b_cctor,
        Op::Return {
            value: Some(p_cthis),
        },
        false,
    );

    // Record 0 (`LConstants;`): `func_main_0` defines `Constants` class, `EnumKeys` (`StorePropDyn`),
    // and `ObjKeys` (`Const::ObjectLiteral`).
    let (_, b_cmain) = add_fn_in(&mut m, cid_const, "func_main_0", FunctionKind::Function, 3);
    let (_, v_cls) = push_op(
        &mut m,
        b_cmain,
        Op::DefineClass(Box::new(DefineClassData {
            ctor: f_const_ctor,
            heritage: None,
            members: empty_members,
            member_attrs: Vec::new(),
            count: 0,
        })),
        true,
    );
    let v_tv = load_const(&mut m, b_cmain, c_taint_val);
    let v_cv = load_const(&mut m, b_cmain, c_clean_val);
    store_prop(&mut m, b_cmain, v_cls, s_taint_prop, v_tv);
    store_prop(&mut m, b_cmain, v_cls, s_clean_prop, v_cv);
    let _ = push_op(
        &mut m,
        b_cmain,
        Op::StoreModuleVar {
            index: 0,
            value: v_cls,
        },
        false,
    );

    let (_, v_enum) = push_op(
        &mut m,
        b_cmain,
        Op::AllocObject { shape: empty_shape },
        true,
    );
    let v_etp = load_const(&mut m, b_cmain, c_enum_taint_prop);
    let v_ecp = load_const(&mut m, b_cmain, c_enum_clean_prop);
    let v_etv = load_const(&mut m, b_cmain, c_enum_taint_val);
    let v_ecv = load_const(&mut m, b_cmain, c_enum_clean_val);
    let _ = push_op(
        &mut m,
        b_cmain,
        Op::StorePropDyn {
            object: v_enum,
            key: v_etp,
            value: v_etv,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_cmain,
        Op::StorePropDyn {
            object: v_enum,
            key: v_ecp,
            value: v_ecv,
        },
        false,
    );
    let _ = push_op(
        &mut m,
        b_cmain,
        Op::StoreModuleVar {
            index: 1,
            value: v_enum,
        },
        false,
    );

    let (_, v_obj_lit) = push_op(
        &mut m,
        b_cmain,
        Op::AllocObject {
            shape: lit_obj_shape,
        },
        true,
    );
    let _ = push_op(
        &mut m,
        b_cmain,
        Op::StoreModuleVar {
            index: 2,
            value: v_obj_lit,
        },
        false,
    );
    ret_none(&mut m, b_cmain);

    // Record 1 (`LFeature;`): imports `Constants`, `EnumKeys`, and `ObjKeys` across ESM.
    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_src_cls = m.sym.intern("TAINT_CLS");
    let s_src_enum = m.sym.intern("TAINT_ENUM");
    let s_src_obj = m.sym.intern("TAINT_OBJ");
    let s_sink_cls_ok = m.sym.intern("sink_const_cls_ok");
    let s_sink_bad_cls = m.sym.intern("sink_bad_const_cls_clean");
    let s_sink_enum_ok = m.sym.intern("sink_enum_ok");
    let s_sink_bad_enum = m.sym.intern("sink_bad_enum_clean");
    let s_sink_obj_ok = m.sym.intern("sink_obj_ok");
    let s_sink_bad_obj = m.sym.intern("sink_bad_obj_clean");

    let (f_writer, b_w) = add_fn_in(&mut m, cid_feat, "writer", FunctionKind::Function, 3);
    let v_as_w = get_global(&mut m, b_w, s_app_storage);
    let load_imported = |m: &mut Module, bid: BlockId, idx: u32, sym: Sym| -> ValueId {
        let (_, vm) = push_op(
            m,
            bid,
            Op::LoadModuleVar {
                index: idx,
                kind: ModuleVarKind::External,
            },
            true,
        );
        let _ = push_op(
            m,
            bid,
            Op::ThrowUndefinedIfHoleWithName {
                name: sym,
                value: vm,
            },
            false,
        );
        vm
    };
    let v_imp_cls_w = load_imported(&mut m, b_w, 0, s_constants);
    let v_imp_enum_w = load_imported(&mut m, b_w, 1, s_enum_keys);
    let v_imp_obj_w = load_imported(&mut m, b_w, 2, s_obj_keys);
    let v_k_cls_t = load_prop(&mut m, b_w, v_imp_cls_w, s_taint_prop);
    let v_k_enum_t = load_prop(&mut m, b_w, v_imp_enum_w, s_enum_taint_prop);
    let v_k_obj_t = load_prop(&mut m, b_w, v_imp_obj_w, s_obj_taint_prop);
    let v_t1 = get_global(&mut m, b_w, s_src_cls);
    let v_t2 = get_global(&mut m, b_w, s_src_enum);
    let v_t3 = get_global(&mut m, b_w, s_src_obj);
    let _ = call_method(
        &mut m,
        b_w,
        v_as_w,
        s_set_or_create,
        vec![v_k_cls_t, v_t1],
        false,
    );
    let _ = call_method(
        &mut m,
        b_w,
        v_as_w,
        s_set_or_create,
        vec![v_k_enum_t, v_t2],
        false,
    );
    let _ = call_method(
        &mut m,
        b_w,
        v_as_w,
        s_set_or_create,
        vec![v_k_obj_t, v_t3],
        false,
    );
    ret_none(&mut m, b_w);

    let (f_reader, b_r) = add_fn_in(&mut m, cid_feat, "reader", FunctionKind::Function, 3);
    let v_as_r = get_global(&mut m, b_r, s_app_storage);
    let v_imp_cls_r = load_imported(&mut m, b_r, 0, s_constants);
    let v_imp_enum_r = load_imported(&mut m, b_r, 1, s_enum_keys);
    let v_imp_obj_r = load_imported(&mut m, b_r, 2, s_obj_keys);
    for (carrier, prop, sink) in [
        (v_imp_cls_r, s_taint_prop, s_sink_cls_ok),
        (v_imp_cls_r, s_clean_prop, s_sink_bad_cls),
        (v_imp_enum_r, s_enum_taint_prop, s_sink_enum_ok),
        (v_imp_enum_r, s_enum_clean_prop, s_sink_bad_enum),
        (v_imp_obj_r, s_obj_taint_prop, s_sink_obj_ok),
        (v_imp_obj_r, s_obj_clean_prop, s_sink_bad_obj),
    ] {
        let vk = load_prop(&mut m, b_r, carrier, prop);
        let vr = call_method(&mut m, b_r, v_as_r, s_get, vec![vk], true);
        call_sink(&mut m, b_r, sink, vr);
    }
    ret_none(&mut m, b_r);

    let (_, b_fmain) = add_fn_in(&mut m, cid_feat, "func_main_0", FunctionKind::Function, 3);
    for f in [f_writer, f_reader] {
        let (_, vf) = push_op(
            &mut m,
            b_fmain,
            Op::DefineFunc {
                body: f,
                env: erek_ir::EnvBase::Current,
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
    }
    ret_none(&mut m, b_fmain);

    let cfg = TaintConfig {
        lifecycle_harness: true,
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "TAINT_CLS".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_ENUM".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_OBJ".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_const_cls_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_const_cls_clean".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_enum_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_enum_clean".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_obj_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_obj_clean".to_owned(),
            },
        ],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };

    let rep = erek_taint::run_taint(&m, &cfg);
    for ok_sink in ["sink_const_cls_ok", "sink_enum_ok", "sink_obj_ok"] {
        assert!(
            rep.hits
                .iter()
                .any(|h| h.sink == ok_sink && !h.path.is_empty()),
            "expected hit on {ok_sink}, got {:?}",
            rep.hits
        );
    }
    for bad_sink in [
        "sink_bad_const_cls_clean",
        "sink_bad_enum_clean",
        "sink_bad_obj_clean",
    ] {
        assert!(
            !rep.hits.iter().any(|h| h.sink == bad_sink),
            "unexpected cross-key bleed into {bad_sink}: {:?}",
            rep.hits
        );
    }
}

#[test]
fn lex_var_closure_keys_phi_undefined_guard_and_mutated_constants_fallback() {
    let mut m = Module::new();
    let d_rec = m.sym.intern("LLexAndSoundness;");
    let cid = ClassId::new(0);
    m.classes.push(ClassData::new(d_rec, d_rec));

    let s_app_storage = m.sym.intern("AppStorage");
    let s_set_or_create = m.sym.intern("setOrCreate");
    let s_get = m.sym.intern("get");
    let s_lex_key = m.sym.intern("ScreenManagerKey");
    let s_other_key = m.sym.intern("UnrelatedScreenKey");
    let s_mut_prop = m.sym.intern("MUT_KEY");
    let s_init_key = m.sym.intern("initialKey");
    let s_reassigned_key = m.sym.intern("reassignedKey");
    let s_phi_key = m.sym.intern("phiKey");
    let s_phi_probe = m.sym.intern("phiFallbackProbe");

    let c_lex_key = m.consts.push(Const::String(s_lex_key));
    let c_other_key = m.consts.push(Const::String(s_other_key));
    let c_init_key = m.consts.push(Const::String(s_init_key));
    let c_reassigned_key = m.consts.push(Const::String(s_reassigned_key));
    let c_phi_key = m.consts.push(Const::String(s_phi_key));
    let c_phi_probe = m.consts.push(Const::String(s_phi_probe));
    let c_undef = m.consts.push(Const::Undefined);
    let empty_shape = m.consts.push(Const::ObjectLiteral {
        keys: Vec::new(),
        values: Vec::new(),
    });

    // Part A: `GetLexVar(slot 0)` isolates `ScreenManagerKey` from `UnrelatedScreenKey`.
    let (f_lex_rw, b_lrw) = add_fn_in(&mut m, cid, "lex_rw", FunctionKind::Function, 3);
    let v_as_l = get_global(&mut m, b_lrw, s_app_storage);
    let (_, v_k_lex_w) = push_op(
        &mut m,
        b_lrw,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: erek_ir::LexEnvKind::Plain,
        },
        true,
    );
    let s_taint_lex = m.sym.intern("TAINT_LEX");
    let v_t_lex = get_global(&mut m, b_lrw, s_taint_lex);
    let _ = call_method(
        &mut m,
        b_lrw,
        v_as_l,
        s_set_or_create,
        vec![v_k_lex_w, v_t_lex],
        false,
    );
    let (_, v_k_lex_r) = push_op(
        &mut m,
        b_lrw,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            kind: erek_ir::LexEnvKind::Plain,
        },
        true,
    );
    let v_got_lex = call_method(&mut m, b_lrw, v_as_l, s_get, vec![v_k_lex_r], true);
    let s_sink_lex_ok = m.sym.intern("sink_lex_ok");
    call_sink(&mut m, b_lrw, s_sink_lex_ok, v_got_lex);
    let v_k_other = load_const(&mut m, b_lrw, c_other_key);
    let v_got_other = call_method(&mut m, b_lrw, v_as_l, s_get, vec![v_k_other], true);
    let s_sink_bad_lex = m.sym.intern("sink_bad_lex_other");
    call_sink(&mut m, b_lrw, s_sink_bad_lex, v_got_other);
    ret_none(&mut m, b_lrw);

    // Part B: Mutated `MutConstants.MUT_KEY` (`slot 1`) must NOT resolve to `initialKey` —
    // must degrade to `STORAGE_ANY_SYM` so reading `reassignedKey` observes taint!
    let (f_mut_rw, b_mrw) = add_fn_in(&mut m, cid, "mut_rw", FunctionKind::Function, 3);
    let v_as_m = get_global(&mut m, b_mrw, s_app_storage);
    let (_, v_mut_obj) = push_op(
        &mut m,
        b_mrw,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 1,
            kind: erek_ir::LexEnvKind::Plain,
        },
        true,
    );
    let v_reassigned = load_const(&mut m, b_mrw, c_reassigned_key);
    store_prop(&mut m, b_mrw, v_mut_obj, s_mut_prop, v_reassigned);
    let v_mut_k = load_prop(&mut m, b_mrw, v_mut_obj, s_mut_prop);
    let s_taint_mut = m.sym.intern("TAINT_MUT");
    let v_t_mut = get_global(&mut m, b_mrw, s_taint_mut);
    let _ = call_method(
        &mut m,
        b_mrw,
        v_as_m,
        s_set_or_create,
        vec![v_mut_k, v_t_mut],
        false,
    );
    let v_rk = load_const(&mut m, b_mrw, c_reassigned_key);
    let v_got_mut = call_method(&mut m, b_mrw, v_as_m, s_get, vec![v_rk], true);
    let s_sink_mut_ok = m.sym.intern("sink_mut_fallback_ok");
    call_sink(&mut m, b_mrw, s_sink_mut_ok, v_got_mut);
    ret_none(&mut m, b_mrw);

    // Part C: `Phi("phiKey", undefined)` must NOT ignore `undefined` arm — must degrade to
    // `STORAGE_ANY_SYM`!
    let (f_phi, b_p_entry) = add_fn_in(&mut m, cid, "phi_undef_check", FunctionKind::Function, 4);
    let p_cond = m.functions[f_phi.index()].params[3];
    let b_then = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let b_else = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    let b_join = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.functions[f_phi.index()]
        .blocks
        .extend([b_then, b_else, b_join]);
    let _ = push_op(
        &mut m,
        b_p_entry,
        Op::CondBranch {
            cond: p_cond,
            true_dest: b_then,
            false_dest: b_else,
        },
        false,
    );
    m.blocks[b_then.index()].preds = vec![erek_ir::Edge {
        from: b_p_entry,
        kind: erek_ir::EdgeKind::Normal,
    }];
    m.blocks[b_else.index()].preds = vec![erek_ir::Edge {
        from: b_p_entry,
        kind: erek_ir::EdgeKind::Normal,
    }];
    m.blocks[b_join.index()].preds = vec![
        erek_ir::Edge {
            from: b_then,
            kind: erek_ir::EdgeKind::Normal,
        },
        erek_ir::Edge {
            from: b_else,
            kind: erek_ir::EdgeKind::Normal,
        },
    ];

    let v_pk = load_const(&mut m, b_then, c_phi_key);
    let _ = push_op(&mut m, b_then, Op::Branch { dest: b_join }, false);
    let v_pu = load_const(&mut m, b_else, c_undef);
    let _ = push_op(&mut m, b_else, Op::Branch { dest: b_join }, false);

    let (_, v_phi_k) = push_op(
        &mut m,
        b_join,
        Op::Phi {
            entries: vec![
                (
                    erek_ir::Edge {
                        from: b_then,
                        kind: erek_ir::EdgeKind::Normal,
                    },
                    v_pk,
                ),
                (
                    erek_ir::Edge {
                        from: b_else,
                        kind: erek_ir::EdgeKind::Normal,
                    },
                    v_pu,
                ),
            ],
        },
        true,
    );
    let v_as_p = get_global(&mut m, b_join, s_app_storage);
    let s_taint_phi = m.sym.intern("TAINT_PHI");
    let v_t_phi = get_global(&mut m, b_join, s_taint_phi);
    let _ = call_method(
        &mut m,
        b_join,
        v_as_p,
        s_set_or_create,
        vec![v_phi_k, v_t_phi],
        false,
    );
    let v_probe = load_const(&mut m, b_join, c_phi_probe);
    let v_got_phi = call_method(&mut m, b_join, v_as_p, s_get, vec![v_probe], true);
    let s_sink_phi_ok = m.sym.intern("sink_phi_fallback_ok");
    call_sink(&mut m, b_join, s_sink_phi_ok, v_got_phi);
    ret_none(&mut m, b_join);

    // `func_main_0`: sets up `NewLexEnv(2)`, runs Part A strictly first in an isolated module,
    // and we run two sub-runs (Part A clean vs Part B/C dynamic fallback) so `STORAGE_ANY_SYM`
    // from Part B/C doesn't mask Part A's channel isolation!
    let (_, b_main) = add_fn_in(&mut m, cid, "func_main_0", FunctionKind::Function, 3);
    let _ = push_op(
        &mut m,
        b_main,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 2,
            kind: erek_ir::LexEnvKind::Plain,
        },
        true,
    );
    let v_lk = load_const(&mut m, b_main, c_lex_key);
    let _ = push_op(
        &mut m,
        b_main,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 0,
            value: v_lk,
            kind: erek_ir::LexEnvKind::Plain,
        },
        false,
    );
    let (_, v_mc) = push_op(&mut m, b_main, Op::AllocObject { shape: empty_shape }, true);
    let v_ik = load_const(&mut m, b_main, c_init_key);
    store_prop(&mut m, b_main, v_mc, s_mut_prop, v_ik);
    let _ = push_op(
        &mut m,
        b_main,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 1,
            value: v_mc,
            kind: erek_ir::LexEnvKind::Plain,
        },
        false,
    );
    let s_flag = m.sym.intern("COND_FLAG");
    let v_flag = get_global(&mut m, b_main, s_flag);
    for (f, args) in [
        (f_lex_rw, vec![]),
        (f_mut_rw, vec![]),
        (f_phi, vec![v_flag]),
    ] {
        let (_, vf) = push_op(
            &mut m,
            b_main,
            Op::DefineFunc {
                body: f,
                env: erek_ir::EnvBase::Current,
                captures: Vec::new(),
                length: args.len() as u16,
            },
            true,
        );
        let _ = push_op(
            &mut m,
            b_main,
            Op::Call {
                callee: vf,
                this: None,
                args,
                kind: CallKind::Direct,
            },
            false,
        );
    }
    ret_none(&mut m, b_main);

    // Sub-run 1: Only `TAINT_LEX` active -> `sink_lex_ok` MUST hit, `sink_bad_lex_other` MUST NOT hit!
    let cfg_lex = TaintConfig {
        sources: vec![SourceSpec::GlobalLoad {
            name: "TAINT_LEX".to_owned(),
        }],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_lex_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_bad_lex_other".to_owned(),
            },
        ],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };
    let rep_lex = erek_taint::run_taint(&m, &cfg_lex);
    assert!(
        rep_lex
            .hits
            .iter()
            .any(|h| h.sink == "sink_lex_ok" && !h.path.is_empty()),
        "expected hit on sink_lex_ok: {:?}",
        rep_lex.hits
    );
    assert!(
        !rep_lex.hits.iter().any(|h| h.sink == "sink_bad_lex_other"),
        "GetLexVar key must isolate ScreenManagerKey from UnrelatedScreenKey: {:?}",
        rep_lex.hits
    );

    // Sub-run 2: `TAINT_MUT` and `TAINT_PHI` active -> both must degrade to `STORAGE_ANY_SYM`!
    let cfg_sound = TaintConfig {
        sources: vec![
            SourceSpec::GlobalLoad {
                name: "TAINT_MUT".to_owned(),
            },
            SourceSpec::GlobalLoad {
                name: "TAINT_PHI".to_owned(),
            },
        ],
        sinks: vec![
            SinkSpec::Call {
                name: "sink_mut_fallback_ok".to_owned(),
            },
            SinkSpec::Call {
                name: "sink_phi_fallback_ok".to_owned(),
            },
        ],
        platform_model: Some(erek_model_ohos::ohos_platform_model()),
        ..erek_taint::TaintConfig::default()
    };
    let rep_sound = erek_taint::run_taint(&m, &cfg_sound);
    assert!(
        rep_sound
            .hits
            .iter()
            .any(|h| h.sink == "sink_mut_fallback_ok" && !h.path.is_empty()),
        "mutated Constants.MUT_KEY must fall back to STORAGE_ANY_SYM: {:?}",
        rep_sound.hits
    );
    assert!(
        rep_sound
            .hits
            .iter()
            .any(|h| h.sink == "sink_phi_fallback_ok" && !h.path.is_empty()),
        "Phi(str, undefined) must fall back to STORAGE_ANY_SYM: {:?}",
        rep_sound.hits
    );
}
