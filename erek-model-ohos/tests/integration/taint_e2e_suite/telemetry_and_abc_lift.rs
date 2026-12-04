//! `HiSysEvent` shallow-copy telemetry & `.abc` HSP->HAP lift-to-taint tests.

mod shallow_copy_hisysevent {
    use crate::taint_ohos_e2e::taint_common::{
        add_block, add_param, alloc_array, alloc_object, emit, emit_void, intern, link,
        load_string, push_const, try_get_global,
    };
    use erek_ir::consts::Const;
    use erek_ir::module::{
        ClassData, EsModule, FunctionKind, ImportDecl, Modifiers, ModuleRequest,
    };
    use erek_ir::{
        BlockId, CallKind, ClassId, DefineClassData, FuncId, InstId, LexEnvKind, LitMethodKind,
        MemberAttrs, Module, ModuleVarKind, Op, Sym, ValueId,
    };
    use erek_taint::{PreparedModule, SinkSpec, SourceSpec, TaintConfig, run_taint_prepared};

    fn add_static_fn(
        m: &mut Module,
        cid: ClassId,
        name: &str,
        kind: FunctionKind,
        formals: usize,
    ) -> (FuncId, BlockId, ValueId, Vec<ValueId>) {
        let sym = m.sym.intern(name);
        let fid = FuncId::new(m.functions.len() as u32);
        let mut fd = erek_ir::function::FunctionData::new(cid, sym, kind);
        fd.modifiers = Modifiers::STATIC;
        m.functions.push(fd);
        m.classes[cid.index()].methods.push(fid);
        let b = add_block(m, fid);
        let _func_slot = add_param(m, fid, 0);
        let _new_target = add_param(m, fid, 1);
        let this_v = add_param(m, fid, 2);
        let mut args = Vec::with_capacity(formals);
        for i in 0..formals {
            args.push(add_param(m, fid, (3 + i) as u16));
        }
        (fid, b, this_v, args)
    }

    fn emit_inst(m: &mut Module, b: BlockId, op: Op) -> InstId {
        let v = emit(m, b, op);
        match m.value(v).unwrap().def {
            erek_ir::ValueDef::Inst(iid) => iid,
            _ => unreachable!(),
        }
    }

    fn load_method_const(m: &mut Module, b: BlockId, body: FuncId) -> ValueId {
        let cid = push_const(
            m,
            Const::MethodRef {
                func: body,
                kind: LitMethodKind::Method,
            },
        );
        let val = ValueId::new(m.values.len() as u32);
        m.values.push(erek_ir::function::Value {
            def: erek_ir::ValueDef::Const(cid),
            ty: erek_ir::ty::Ty::Any,
        });
        let owner = m
            .functions
            .iter()
            .position(|fd| fd.blocks.contains(&b))
            .map(|i| FuncId::new(i as u32))
            .unwrap();
        m.func_mut(owner).unwrap().frame_init_consts.push(val);
        val
    }

    fn emit_object_assign(m: &mut Module, b: BlockId, args: Vec<ValueId>) -> ValueId {
        let obj_ctor = try_get_global(m, b, "Object");
        let assign_sym = intern(m, "assign");
        let assign_fn = emit(
            m,
            b,
            Op::LoadProp {
                object: obj_ctor,
                name: assign_sym,
            },
        );
        emit(
            m,
            b,
            Op::Call {
                callee: assign_fn,
                this: Some(obj_ctor),
                args,
                kind: CallKind::Dynamic,
            },
        )
    }

    fn mk_two_esm_records(m: &mut Module, import_telemetry_in_a: bool) -> (ClassId, ClassId) {
        let req_perf_kit = m.sym.intern("@kit:PerformanceAnalysisKit");
        let req_bytrace = m.sym.intern("@ohos:bytrace");
        let hi_sym = m.sym.intern("hiSysEvent");
        let trace_sym = m.sym.intern("hiTraceMeter");
        let bytrace_sym = m.sym.intern("bytrace");
        let default_sym = m.sym.intern("default");
        let d_a = m.sym.intern("LrecA;");
        let mut cls_a = ClassData::new(d_a, d_a);
        cls_a.role = erek_ir::ClassRole::ModuleRecord;
        m.classes.push(cls_a);
        m.add_module_record(erek_ir::ModuleRecord {
            name: d_a,
            owner_class: Some(ClassId::new(0)),
            entry_func: None,
            kind: erek_ir::ModuleRecordKind::Esm(if import_telemetry_in_a {
                EsModule {
                    imports: vec![
                        ImportDecl::Regular {
                            local_name: hi_sym,
                            import_name: hi_sym,
                            module_request: req_perf_kit,
                        },
                        ImportDecl::Regular {
                            local_name: trace_sym,
                            import_name: trace_sym,
                            module_request: req_perf_kit,
                        },
                        ImportDecl::Regular {
                            local_name: bytrace_sym,
                            import_name: default_sym,
                            module_request: req_bytrace,
                        },
                    ],
                    exports: vec![],
                    module_requests: vec![
                        ModuleRequest {
                            specifier: req_perf_kit,
                            lazy: false,
                        },
                        ModuleRequest {
                            specifier: req_bytrace,
                            lazy: false,
                        },
                    ],
                }
            } else {
                EsModule {
                    imports: vec![],
                    exports: vec![],
                    module_requests: vec![],
                }
            }),
        });

        let d_b = m.sym.intern("LrecB;");
        let mut cls_b = ClassData::new(d_b, d_b);
        cls_b.role = erek_ir::ClassRole::ModuleRecord;
        m.classes.push(cls_b);
        m.add_module_record(erek_ir::ModuleRecord {
            name: d_b,
            owner_class: Some(ClassId::new(1)),
            entry_func: None,
            kind: erek_ir::ModuleRecordKind::Esm(EsModule {
                imports: vec![],
                exports: vec![],
                module_requests: vec![],
            }),
        });
        (ClassId::new(0), ClassId::new(1))
    }

    fn store_prop(m: &mut Module, b: BlockId, object: ValueId, name: Sym, value: ValueId) {
        emit_void(
            m,
            b,
            Op::StoreProp {
                object,
                name,
                value,
            },
        );
    }

    #[test]
    fn plain_shallow_copy_into_hisysevent_hits_sink_without_leaking_to_unknown_dyn_or_losing_closure_env()
     {
        let run_hisysevent_case = |with_closure_taint: bool| {
            let mut m = Module::new();
            let (cid_a, cid_b) = mk_two_esm_records(&mut m, true);
            let entry_sym = intern(&mut m, "entryFromHap");
            let params_sym = intern(&mut m, "params");
            let cap_sym = intern(&mut m, "capSecret");
            let write_sym = intern(&mut m, "write");
            let start_trace_sym = intern(&mut m, "startTrace");

            // Async callback `(err) => capturedObj` passed as `args[1]` of `hiSysEvent.write`:
            // private `[[Environment]]` capture alone does not host-escape lexical slots, whereas
            // returning `captured` from the host-invoked callback escapes `cap_obj` -> `cap_inner`.
            let (cb_fid, b_cb, _, _) =
                add_static_fn(&mut m, cid_a, "onWriteErr", FunctionKind::Function, 1);
            {
                let captured = emit(
                    &mut m,
                    b_cb,
                    Op::GetLexVar {
                        env: erek_ir::EnvBase::Current,
                        level: 0,
                        slot: 0,
                        kind: LexEnvKind::Plain,
                    },
                );
                emit_void(
                    &mut m,
                    b_cb,
                    Op::Return {
                        value: Some(captured),
                    },
                );
            }

            let (probe_b_fid, b_main_b, _, _) =
                add_static_fn(&mut m, cid_b, "probeUnknowns", FunctionKind::Function, 0);
            let (unk_dyn_sink_iid, cap_unk_sink_iid) = {
                let get_unk = try_get_global(&mut m, b_main_b, "getUnknown");
                let unk_arr = emit(
                    &mut m,
                    b_main_b,
                    Op::Call {
                        callee: get_unk,
                        this: None,
                        args: vec![],
                        kind: CallKind::Direct,
                    },
                );
                let dyn_idx = try_get_global(&mut m, b_main_b, "DYN_IDX");
                let elem = emit(
                    &mut m,
                    b_main_b,
                    Op::LoadPropDyn {
                        object: unk_arr,
                        key: dyn_idx,
                    },
                );
                let leaked_entry = emit(
                    &mut m,
                    b_main_b,
                    Op::LoadProp {
                        object: elem,
                        name: entry_sym,
                    },
                );
                let print_fn = try_get_global(&mut m, b_main_b, "print");
                let unk_s = emit_inst(
                    &mut m,
                    b_main_b,
                    Op::Call {
                        callee: print_fn,
                        this: None,
                        args: vec![leaked_entry],
                        kind: CallKind::Direct,
                    },
                );

                let unk_cap = emit(
                    &mut m,
                    b_main_b,
                    Op::Call {
                        callee: get_unk,
                        this: None,
                        args: vec![],
                        kind: CallKind::Direct,
                    },
                );
                let c_val = emit(
                    &mut m,
                    b_main_b,
                    Op::LoadProp {
                        object: unk_cap,
                        name: cap_sym,
                    },
                );
                let cap_s = emit_inst(
                    &mut m,
                    b_main_b,
                    Op::Call {
                        callee: print_fn,
                        this: None,
                        args: vec![c_val],
                        kind: CallKind::Direct,
                    },
                );
                emit_void(&mut m, b_main_b, Op::Return { value: None });
                (unk_s, cap_s)
            };

            let hisysevent_call_iid;
            let (_, b_main_a, _, _) =
                add_static_fn(&mut m, cid_a, "func_main_0", FunctionKind::Function, 0);
            {
                let _lex_env = emit(
                    &mut m,
                    b_main_a,
                    Op::NewLexEnv {
                        parent: erek_ir::EnvBase::Current,
                        num_vars: 1,
                        kind: LexEnvKind::Plain,
                    },
                );
                let taint = try_get_global(&mut m, b_main_a, "TAINT");
                let clean = load_string(&mut m, b_main_a, "clean");
                let msg_val = if with_closure_taint { clean } else { taint };
                let cap_val = if with_closure_taint { taint } else { clean };

                // 1. Exact `modules.abc` `ReportToBigDataUtil` pattern:
                //    `msg = { entryFromHap: msg_val }` -> `v_fresh = Object.assign({}, base, msg)`
                //    -> `eventInfo = { params: v_fresh }` -> `hiSysEvent.write(eventInfo, cb)`.
                let msg = alloc_object(&mut m, b_main_a);
                store_prop(&mut m, b_main_a, msg, entry_sym, msg_val);
                let dst = alloc_object(&mut m, b_main_a);
                let base = alloc_object(&mut m, b_main_a);
                let v_fresh = emit_object_assign(&mut m, b_main_a, vec![dst, base, msg]);
                let event_info = alloc_object(&mut m, b_main_a);
                store_prop(&mut m, b_main_a, event_info, params_sym, v_fresh);

                // Captured object in `cb`'s lexical environment (`cap_obj.inner = { capSecret: cap_val }`):
                // proves `cb` (`DefineFunc`) still marks its captured `NewLexEnv` + child sites escaped!
                let inner_sym = intern(&mut m, "inner");
                let cap_inner = alloc_object(&mut m, b_main_a);
                store_prop(&mut m, b_main_a, cap_inner, cap_sym, cap_val);
                let cap_obj = alloc_object(&mut m, b_main_a);
                store_prop(&mut m, b_main_a, cap_obj, inner_sym, cap_inner);
                emit_void(
                    &mut m,
                    b_main_a,
                    Op::PutLexVar {
                        env: erek_ir::EnvBase::Current,
                        level: 0,
                        slot: 0,
                        value: cap_obj,
                        kind: LexEnvKind::Plain,
                    },
                );
                // Pass `DefineFunc` directly (matching real `es2abc` closure bytecode, `keyed: false`)!
                let cb_def = emit(
                    &mut m,
                    b_main_a,
                    Op::DefineFunc {
                        body: cb_fid,
                        env: erek_ir::EnvBase::Current,
                        captures: vec![],
                        length: 1,
                    },
                );

                let hi_mod = emit(
                    &mut m,
                    b_main_a,
                    Op::LoadModuleVar {
                        index: 0,
                        kind: ModuleVarKind::External,
                    },
                );
                let write_fn = emit(
                    &mut m,
                    b_main_a,
                    Op::LoadProp {
                        object: hi_mod,
                        name: write_sym,
                    },
                );
                hisysevent_call_iid = emit_inst(
                    &mut m,
                    b_main_a,
                    Op::Call {
                        callee: write_fn,
                        this: Some(hi_mod),
                        args: vec![event_info, cb_def],
                        kind: CallKind::Dynamic,
                    },
                );

                // Also pass a plain telemetry payload to `hiTraceMeter.startTrace` and
                // `bytrace.startTrace` to verify all OHOS telemetry writers are non-escaping.
                let trace_payload = alloc_object(&mut m, b_main_a);
                store_prop(&mut m, b_main_a, trace_payload, entry_sym, msg_val);
                for slot_idx in [1u32, 2u32] {
                    let trace_mod = emit(
                        &mut m,
                        b_main_a,
                        Op::LoadModuleVar {
                            index: slot_idx,
                            kind: ModuleVarKind::External,
                        },
                    );
                    let start_fn = emit(
                        &mut m,
                        b_main_a,
                        Op::LoadProp {
                            object: trace_mod,
                            name: start_trace_sym,
                        },
                    );
                    let _ = emit(
                        &mut m,
                        b_main_a,
                        Op::Call {
                            callee: start_fn,
                            this: Some(trace_mod),
                            args: vec![trace_payload],
                            kind: CallKind::Dynamic,
                        },
                    );
                }

                // Also shallow-copy `msg` into `copy_dst` (`CopyDataProps`) and `rest_obj`
                // (`CreateObjectWithExcludedKeys`), sanitize `entryFromHap` on the copies, and pass
                // the copies to an unknown external function: `msg` itself STILL must not escape!
                let copy_dst = alloc_object(&mut m, b_main_a);
                emit_void(
                    &mut m,
                    b_main_a,
                    Op::CopyDataProps {
                        dst: copy_dst,
                        src: msg,
                    },
                );
                store_prop(&mut m, b_main_a, copy_dst, entry_sym, clean);
                let rest_obj = emit(
                    &mut m,
                    b_main_a,
                    Op::CreateObjectWithExcludedKeys {
                        obj: msg,
                        keys: vec![],
                    },
                );
                store_prop(&mut m, b_main_a, rest_obj, entry_sym, clean);
                let ext_fn = try_get_global(&mut m, b_main_a, "extConsumeCopies");
                let _ = emit(
                    &mut m,
                    b_main_a,
                    Op::Call {
                        callee: ext_fn,
                        this: None,
                        args: vec![copy_dst, rest_obj],
                        kind: CallKind::Direct,
                    },
                );
                let probe_ref = load_method_const(&mut m, b_main_a, probe_b_fid);
                let _ = emit(
                    &mut m,
                    b_main_a,
                    Op::Call {
                        callee: probe_ref,
                        this: None,
                        args: vec![],
                        kind: CallKind::Direct,
                    },
                );
                emit_void(&mut m, b_main_a, Op::Return { value: None });
            }

            let vrep = erek_ir::verify_module(&m);
            assert!(vrep.is_ok(), "invalid IR: {:?}", vrep.errors);
            let cfg = TaintConfig {
                sources: vec![SourceSpec::GlobalLoad {
                    name: "TAINT".to_owned(),
                }],
                sinks: vec![
                    SinkSpec::Call {
                        name: "@ohos.hiSysEvent.write".to_owned(),
                    },
                    SinkSpec::Call {
                        name: "print".to_owned(),
                    },
                ],
                platform_model: Some(erek_model_ohos::ohos_platform_model()),
                ..TaintConfig::default()
            };
            let prepared = PreparedModule::borrowed(&m, &cfg);
            let rep = run_taint_prepared(&prepared, &cfg);
            assert_eq!(rep.alias_rung_used, 2);
            (rep, hisysevent_call_iid, unk_dyn_sink_iid, cap_unk_sink_iid)
        };

        // Sub-run A (`with_closure_taint = false`): taint on `msg.entryFromHap` and `trace_payload`,
        // clean closure environment -> `@ohos.hiSysEvent.write` sink fires, while `unk_arr[dyn_idx]`
        // does NOT fire (neither `msg`, `v_fresh`, `eventInfo`, nor `trace_payload` escaped!).
        let (rep_plain, hi_iid, unk_dyn_iid, _) = run_hisysevent_case(false);
        assert!(
            rep_plain.hits.iter().any(|h| h.call == hi_iid),
            "`@ohos.hiSysEvent.write` must still trigger when configured as a sink: {:?}",
            rep_plain.hits
        );
        assert!(
            !rep_plain.hits.iter().any(|h| h.call == unk_dyn_iid),
            "plain `{{ entryFromHap: taint }}` shallow-copied into `hiSysEvent.write` must NOT leak to `unknownArr[dynIdx]`: {:?}",
            rep_plain.hits
        );

        // Sub-run B (`with_closure_taint = true`): taint on `cap_inner.capSecret` captured inside
        // `(err) => ...` (`Op::DefineFunc`) passed to `hiSysEvent.write` -> `unk_cap.capSecret` FIRES!
        let (rep_closure, _, _, cap_unk_iid) = run_hisysevent_case(true);
        assert!(
            rep_closure.hits.iter().any(|h| h.call == cap_unk_iid),
            "`cap_obj` captured in `(err) => ...` closure passed to `hiSysEvent.write` MUST still escape: {:?}",
            rep_closure.hits
        );
    }
}

mod abc_lift_ohos_e2e {
    use erek_abc_file::{AccessFlags, Builder, CodeEntity, ModuleRecordDef, SourceLang, Type};
    use erek_abc_isa::{Bytecode, EntityId, Imm, Reg};
    use erek_analysis::module_link::merge_ir_modules_with_policy;
    use erek_ir::verify::verify_module;
    use erek_model_ohos::{OHOS_SPECIFIER_POLICY, ohos_preset};

    #[test]
    fn cross_abc_hsp_to_hap_oaid_into_hilog_under_ohos_preset() {
        let placeholder = EntityId(u16::MAX as u32);
        let hsp_bytes = {
            let mut b = Builder::new();
            b.set_api(12, "");
            let cls = b.add_global_class();
            b.class_set_source_lang(cls, SourceLang::EcmaScript);
            let es_rec = b.add_class("L_ESModuleRecord;");
            let es_field = b.class_add_field(es_rec, "SharedHsp", Type::U32, AccessFlags::PUBLIC);
            let req_oaid = b.add_string("@ohos.identifier.oaid");
            let s_get_oaid = b.add_string("getOAID");
            let s_oaid_val = b.add_string("oaidVal");
            let mod_la = b.add_literal_array("hsp_mod");
            b.literal_array_add_module_data(
                mod_la,
                &[req_oaid],
                &[
                    ModuleRecordDef::RegularImport {
                        local_name: s_get_oaid,
                        import_name: s_get_oaid,
                        module_request_idx: 0,
                    },
                    ModuleRecordDef::LocalExport {
                        local_name: s_oaid_val,
                        export_name: s_oaid_val,
                    },
                ],
            )
            .unwrap();
            b.field_set_value_literalarray(es_field, mod_la).unwrap();
            let proto = b.create_proto(Type::Void, &[]);
            let (code, _) = erek_abc_isa::encode(&[
                Bytecode::Ldexternalmodulevar(Imm(0)),
                Bytecode::Callarg0(Imm(0)),
                Bytecode::Stmodulevar(Imm(0)),
                Bytecode::Returnundefined,
            ])
            .unwrap();
            b.class_add_method(cls, "func_main_0", proto, AccessFlags::STATIC, &code, 2, 3);
            b.deduplicate();
            b.finalize().expect("hsp finalize")
        };

        let hap_bytes = {
            let mut b = Builder::new();
            b.set_api(12, "");
            let cls = b.add_global_class();
            b.class_set_source_lang(cls, SourceLang::EcmaScript);
            let es_rec = b.add_class("L_ESModuleRecord;");
            let es_field = b.class_add_field(es_rec, "EntryHap", Type::U32, AccessFlags::PUBLIC);
            let req_hsp = b.add_string("../shared/hsp");
            let req_hl = b.add_string("@ohos.hilog");
            let s_oaid_val = b.add_string("oaidVal");
            let s_hilog = b.add_string("hilog");
            let s_default = b.add_string("default");
            let mod_la = b.add_literal_array("hap_mod");
            b.literal_array_add_module_data(
                mod_la,
                &[req_hsp, req_hl],
                &[
                    ModuleRecordDef::RegularImport {
                        local_name: s_oaid_val,
                        import_name: s_oaid_val,
                        module_request_idx: 0,
                    },
                    ModuleRecordDef::RegularImport {
                        local_name: s_hilog,
                        import_name: s_default,
                        module_request_idx: 1,
                    },
                ],
            )
            .unwrap();
            b.field_set_value_literalarray(es_field, mod_la).unwrap();
            let proto = b.create_proto(Type::Void, &[]);
            let (code, offsets) = erek_abc_isa::encode(&[
                Bytecode::Ldexternalmodulevar(Imm(0)),
                Bytecode::Sta(Reg(0)),
                Bytecode::Ldexternalmodulevar(Imm(1)),
                Bytecode::Sta(Reg(1)),
                Bytecode::Ldobjbyname(Imm(0), placeholder),
                Bytecode::Sta(Reg(2)),
                Bytecode::Ldai(Imm(0)),
                Bytecode::Sta(Reg(3)),
                Bytecode::LdaStr(placeholder),
                Bytecode::Sta(Reg(4)),
                Bytecode::Lda(Reg(2)),
                Bytecode::Callthis3(Imm(2), Reg(1), Reg(3), Reg(4), Reg(0)),
                Bytecode::Returnundefined,
            ])
            .unwrap();
            let m_handle =
                b.class_add_method(cls, "func_main_0", proto, AccessFlags::STATIC, &code, 6, 3);
            let s_info = b.add_string("info");
            b.relocate_code_id(m_handle, offsets[4], 0, CodeEntity::String(s_info))
                .unwrap();
            let s_tag = b.add_string("T");
            b.relocate_code_id(m_handle, offsets[8], 0, CodeEntity::String(s_tag))
                .unwrap();
            b.deduplicate();
            b.finalize().expect("hap finalize")
        };

        let hsp_ir = erek_abc_lift::lift_file(&erek_abc_file::decode(&hsp_bytes).unwrap()).unwrap();
        let hap_ir = erek_abc_lift::lift_file(&erek_abc_file::decode(&hap_bytes).unwrap()).unwrap();
        let merged = merge_ir_modules_with_policy(
            &[("shared/hsp", &hsp_ir), ("entry/index", &hap_ir)],
            OHOS_SPECIFIER_POLICY,
        );
        assert!(verify_module(&merged).errors.is_empty());
        let rep = erek_taint::run_taint(&merged, &ohos_preset());
        assert_eq!(rep.hits.len(), 1, "expected 1 cross-.abc hit: {rep:?}");
        assert_eq!(rep.hits[0].sink, "@ohos.hilog.info");
        assert_eq!(rep.hits[0].position, "arg 2");
    }
}
