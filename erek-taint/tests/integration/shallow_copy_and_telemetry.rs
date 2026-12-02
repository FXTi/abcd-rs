//! Shallow-copy (`Object.assign`, `CopyDataProps`, `CreateObjectWithExcludedKeys`,
//! `ArraySpread`) vs element-store separation and platform telemetry writer
//! (`@ext.telemetry.write`) escape regression suite (`#98`).

use erek_ir::consts::Const;
use erek_ir::module::{ClassData, EsModule, FunctionKind, ImportDecl, Modifiers, ModuleRequest};
use erek_ir::{
    BlockId, CallKind, ClassId, DefineClassData, FuncId, InstId, LexEnvKind, LitMethodKind,
    MemberAttrs, Module, ModuleVarKind, Op, Sym, ValueId,
};
use erek_taint::{PreparedModule, SinkSpec, SourceSpec, TaintConfig, run_taint_prepared};

use crate::common::{
    add_block, add_param, alloc_array, alloc_object, emit, emit_void, intern, link, load_string,
    push_const, try_get_global,
};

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
    let req_perf_kit = m.sym.intern("@ext:telemetryKit");
    let req_tracer = m.sym.intern("@ext:trace");
    let tel_sym = m.sym.intern("telemetry");
    let trace_sym = m.sym.intern("traceMeter");
    let tracer_sym = m.sym.intern("tracer");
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
                        local_name: tel_sym,
                        import_name: tel_sym,
                        module_request: req_perf_kit,
                    },
                    ImportDecl::Regular {
                        local_name: trace_sym,
                        import_name: trace_sym,
                        module_request: req_perf_kit,
                    },
                    ImportDecl::Regular {
                        local_name: tracer_sym,
                        import_name: default_sym,
                        module_request: req_tracer,
                    },
                ],
                exports: vec![],
                module_requests: vec![
                    ModuleRequest {
                        specifier: req_perf_kit,
                        lazy: false,
                    },
                    ModuleRequest {
                        specifier: req_tracer,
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
fn plain_shallow_copy_into_telemetry_hits_sink_without_leaking_to_unknown_dyn_or_losing_closure_env()
 {
    let run_telemetry_case = |with_closure_taint: bool| {
        let mut m = Module::new();
        let (cid_a, cid_b) = mk_two_esm_records(&mut m, true);
        let entry_sym = intern(&mut m, "entryPayload");
        let params_sym = intern(&mut m, "params");
        let cap_sym = intern(&mut m, "capSecret");
        let write_sym = intern(&mut m, "write");
        let start_trace_sym = intern(&mut m, "startTrace");

        // Async callback `(err) => capturedObj` passed as `args[1]` of `@ext.telemetry.write`:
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

        let telemetry_call_iid;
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

            // 1. Shallow-copy telemetry reporter pattern:
            //    `msg = { entryPayload: msg_val }` -> `v_fresh = Object.assign({}, base, msg)`
            //    -> `eventInfo = { params: v_fresh }` -> `telemetry.write(eventInfo, cb)`.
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
            // Pass `DefineFunc` directly (`keyed: false`)!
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

            let tel_mod = emit(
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
                    object: tel_mod,
                    name: write_sym,
                },
            );
            telemetry_call_iid = emit_inst(
                &mut m,
                b_main_a,
                Op::Call {
                    callee: write_fn,
                    this: Some(tel_mod),
                    args: vec![event_info, cb_def],
                    kind: CallKind::Dynamic,
                },
            );

            // Also pass a plain telemetry payload to `traceMeter.startTrace` and
            // `tracer.startTrace` to verify all platform telemetry writers are non-escaping.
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

        #[derive(Debug)]
        struct TelemetryRules;
        impl erek_taint::platform::PlatformNameRules for TelemetryRules {
            fn normalize_specifier<'a>(&self, raw: &'a str) -> std::borrow::Cow<'a, str> {
                if let Some(rest) = raw.strip_prefix("@ext:") {
                    std::borrow::Cow::Owned(format!("@ext.{rest}"))
                } else {
                    std::borrow::Cow::Borrowed(raw)
                }
            }
            fn canonical_import_alias(&self, spec: &str, import: &str) -> Option<&'static str> {
                match (spec, import) {
                    ("@ext.telemetryKit", "telemetry") => Some("@ext.telemetry"),
                    ("@ext.telemetryKit", "traceMeter") => Some("@ext.traceMeter"),
                    _ => None,
                }
            }
            fn is_non_escaping_call(
                &self,
                cand: &str,
                _arg_count: usize,
                _arg0_non_heap: bool,
            ) -> bool {
                matches!(
                    cand,
                    "@ext.telemetry.write"
                        | "@ext.telemetryKit.telemetry.write"
                        | "@ext.traceMeter.startTrace"
                        | "@ext.telemetryKit.traceMeter.startTrace"
                        | "@ext.trace.startTrace"
                )
            }
        }

        let vrep = erek_ir::verify_module(&m);
        assert!(vrep.is_ok(), "invalid IR: {:?}", vrep.errors);
        let cfg = TaintConfig {
            sources: vec![SourceSpec::GlobalLoad {
                name: "TAINT".to_owned(),
            }],
            sinks: vec![
                SinkSpec::Call {
                    name: "@ext.telemetry.write".to_owned(),
                },
                SinkSpec::Call {
                    name: "print".to_owned(),
                },
            ],
            platform_model: Some(
                crate::common::TestHostModel::new()
                    .with_name_rules(std::sync::Arc::new(TelemetryRules))
                    .into_arc(),
            ),
            ..TaintConfig::default()
        };
        let prepared = PreparedModule::borrowed(&m, &cfg);
        let rep = run_taint_prepared(&prepared, &cfg);
        assert_eq!(rep.alias_rung_used, 2);
        (rep, telemetry_call_iid, unk_dyn_sink_iid, cap_unk_sink_iid)
    };

    // Sub-run A (`with_closure_taint = false`): taint on `msg.entryPayload` and `trace_payload`,
    // clean closure environment -> `@ext.telemetry.write` sink fires, while `unk_arr[dyn_idx]`
    // does NOT fire (neither `msg`, `v_fresh`, `eventInfo`, nor `trace_payload` escaped!).
    let (rep_plain, hi_iid, unk_dyn_iid, _) = run_telemetry_case(false);
    assert!(
        rep_plain.hits.iter().any(|h| h.call == hi_iid),
        "`@ext.telemetry.write` must still trigger when configured as a sink: {:?}",
        rep_plain.hits
    );
    assert!(
        !rep_plain.hits.iter().any(|h| h.call == unk_dyn_iid),
        "plain `{{ entryPayload: taint }}` shallow-copied into `telemetry.write` must NOT leak to `unknownArr[dynIdx]`: {:?}",
        rep_plain.hits
    );

    // Sub-run B (`with_closure_taint = true`): taint on `cap_inner.capSecret` captured inside
    // `(err) => ...` (`Op::DefineFunc`) passed to `telemetry.write` -> `unk_cap.capSecret` FIRES!
    let (rep_closure, _, _, cap_unk_iid) = run_telemetry_case(true);
    assert!(
        rep_closure.hits.iter().any(|h| h.call == cap_unk_iid),
        "`cap_obj` captured in `(err) => ...` closure passed to `telemetry.write` MUST still escape: {:?}",
        rep_closure.hits
    );
}

#[test]
fn object_assign_and_spread_separate_plain_msg_from_nested_children_and_getter_sources() {
    let mut m = Module::new();
    let (cid_a, cid_b) = mk_two_esm_records(&mut m, false);
    let entry_sym = intern(&mut m, "entryFromHap");
    let nested_sym = intern(&mut m, "nested");
    let child_sec_sym = intern(&mut m, "childSecret");
    let getter_sec_sym = intern(&mut m, "getterSecret");
    let cycle_sec_sym = intern(&mut m, "cycleSecret");

    // Getter `get selfRef() { return this; }` on `getterSrc`.
    let (getter_fid, b_get, g_this, _) =
        add_static_fn(&mut m, cid_a, "get_selfRef", FunctionKind::Getter, 0);
    emit_void(
        &mut m,
        b_get,
        Op::Return {
            value: Some(g_this),
        },
    );

    let (probe2_fid, b_main_b, _, _) =
        add_static_fn(&mut m, cid_b, "probeCases", FunctionKind::Function, 0);
    let (plain_unk_sink, child_unk_sink, getter_unk_sink, cycle_unk_sink) = {
        let print_fn = try_get_global(&mut m, b_main_b, "print");
        let get_unk = try_get_global(&mut m, b_main_b, "getUnknown");
        let unk_obj = emit(
            &mut m,
            b_main_b,
            Op::Call {
                callee: get_unk,
                this: None,
                args: vec![],
                kind: CallKind::Direct,
            },
        );
        let p_sec = emit(
            &mut m,
            b_main_b,
            Op::LoadProp {
                object: unk_obj,
                name: entry_sym,
            },
        );
        let s1 = emit_inst(
            &mut m,
            b_main_b,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![p_sec],
                kind: CallKind::Direct,
            },
        );
        let c_sec = emit(
            &mut m,
            b_main_b,
            Op::LoadProp {
                object: unk_obj,
                name: child_sec_sym,
            },
        );
        let s2 = emit_inst(
            &mut m,
            b_main_b,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![c_sec],
                kind: CallKind::Direct,
            },
        );
        let g_sec = emit(
            &mut m,
            b_main_b,
            Op::LoadProp {
                object: unk_obj,
                name: getter_sec_sym,
            },
        );
        let s3 = emit_inst(
            &mut m,
            b_main_b,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![g_sec],
                kind: CallKind::Direct,
            },
        );
        let cyc_sec = emit(
            &mut m,
            b_main_b,
            Op::LoadProp {
                object: unk_obj,
                name: cycle_sec_sym,
            },
        );
        let s4 = emit_inst(
            &mut m,
            b_main_b,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![cyc_sec],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_main_b, Op::Return { value: None });
        (s1, s2, s3, s4)
    };

    let (_, b_main_a, _, _) =
        add_static_fn(&mut m, cid_a, "func_main_0", FunctionKind::Function, 0);
    {
        let taint = try_get_global(&mut m, b_main_a, "TAINT");
        let ext_fn = try_get_global(&mut m, b_main_a, "unknownExternal");

        // Case 1: Plain `msg = { entryFromHap: TAINT }` shallow-copied via `Object.assign({}, msg)`,
        // copy's `entryFromHap` overwritten with `"clean"`, and copy passed to `unknownExternal`:
        // `msg` itself must NOT escape via `store_edges`!
        let msg = alloc_object(&mut m, b_main_a);
        store_prop(&mut m, b_main_a, msg, entry_sym, taint);
        let dst_plain = alloc_object(&mut m, b_main_a);
        let merged_msg = emit_object_assign(&mut m, b_main_a, vec![dst_plain, msg]);
        let clean_s = load_string(&mut m, b_main_a, "clean");
        store_prop(&mut m, b_main_a, merged_msg, entry_sym, clean_s);
        let _ = emit(
            &mut m,
            b_main_a,
            Op::Call {
                callee: ext_fn,
                this: None,
                args: vec![merged_msg],
                kind: CallKind::Direct,
            },
        );

        // Case 2: Nested child `{ nested: childObj }` shallow-copied via `Object.assign({}, wrapper)`
        // and passed to `unknownExternal(dst)` MUST mark `childObj` escaped!
        let child_obj = alloc_object(&mut m, b_main_a);
        store_prop(&mut m, b_main_a, child_obj, child_sec_sym, taint);
        let wrapper = alloc_object(&mut m, b_main_a);
        store_prop(&mut m, b_main_a, wrapper, nested_sym, child_obj);
        let dst_n = alloc_object(&mut m, b_main_a);
        let dst_nested = emit_object_assign(&mut m, b_main_a, vec![dst_n, wrapper]);
        let _ = emit(
            &mut m,
            b_main_a,
            Op::Call {
                callee: ext_fn,
                this: None,
                args: vec![dst_nested],
                kind: CallKind::Direct,
            },
        );

        // Case 3: Getter-bearing `getterSrc` (`DefineGetterSetterByValue` returning `this`) passed
        // to `Object.assign({}, getterSrc)` -> `unknownExternal(dst)` MUST mark `getterSrc` escaped!
        let getter_src = alloc_object(&mut m, b_main_a);
        store_prop(&mut m, b_main_a, getter_src, getter_sec_sym, taint);
        let key_s = load_string(&mut m, b_main_a, "selfRef");
        let g_ref = load_method_const(&mut m, b_main_a, getter_fid);
        let undef_c = push_const(&mut m, Const::Undefined);
        let undef_v = emit(&mut m, b_main_a, Op::LoadConst(undef_c));
        let false_c = push_const(&mut m, Const::Bool(false));
        let false_v = emit(&mut m, b_main_a, Op::LoadConst(false_c));
        let _ = emit(
            &mut m,
            b_main_a,
            Op::DefineGetterSetterByValue {
                obj: getter_src,
                key: key_s,
                getter: g_ref,
                setter: undef_v,
                set_name: false_v,
            },
        );
        let dst_g = alloc_object(&mut m, b_main_a);
        let dst_getter = emit_object_assign(&mut m, b_main_a, vec![dst_g, getter_src]);
        let _ = emit(
            &mut m,
            b_main_a,
            Op::Call {
                callee: ext_fn,
                this: None,
                args: vec![dst_getter],
                kind: CallKind::Direct,
            },
        );

        // Case 4: Self-referential `arr.push(arr)` shallow-copied via `ArraySpread` (`[...arr]`)
        // -> `unknownExternal(spreadArr)` MUST preserve `arr ∈ store_edges[arr]` and escape `arr`!
        let cyc_arr = alloc_array(&mut m, b_main_a);
        store_prop(&mut m, b_main_a, cyc_arr, cycle_sec_sym, taint);
        let push_sym = intern(&mut m, "push");
        let push_fn = emit(
            &mut m,
            b_main_a,
            Op::LoadProp {
                object: cyc_arr,
                name: push_sym,
            },
        );
        let _ = emit(
            &mut m,
            b_main_a,
            Op::Call {
                callee: push_fn,
                this: Some(cyc_arr),
                args: vec![cyc_arr],
                kind: CallKind::Dynamic,
            },
        );
        let spread_dst = alloc_array(&mut m, b_main_a);
        let zero_c = push_const(&mut m, Const::Int32(0));
        let zero_v = emit(&mut m, b_main_a, Op::LoadConst(zero_c));
        let _ = emit(
            &mut m,
            b_main_a,
            Op::ArraySpread {
                dst: spread_dst,
                src: cyc_arr,
                index: zero_v,
            },
        );
        let _ = emit(
            &mut m,
            b_main_a,
            Op::Call {
                callee: ext_fn,
                this: None,
                args: vec![spread_dst],
                kind: CallKind::Direct,
            },
        );
        let probe2_ref = load_method_const(&mut m, b_main_a, probe2_fid);
        let _ = emit(
            &mut m,
            b_main_a,
            Op::Call {
                callee: probe2_ref,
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
        sinks: vec![SinkSpec::Call {
            name: "print".to_owned(),
        }],
        ..TaintConfig::default()
    };
    let prepared = PreparedModule::borrowed(&m, &cfg);
    let rep = run_taint_prepared(&prepared, &cfg);
    assert_eq!(rep.alias_rung_used, 2);

    assert!(
        !rep.hits.iter().any(|h| h.call == plain_unk_sink),
        "plain `msg` source of `Object.assign({{}}, msg)` must NOT itself escape: {:?}",
        rep.hits
    );
    assert!(
        rep.hits.iter().any(|h| h.call == child_unk_sink),
        "nested `childObj` inside shallow-copied `wrapper` MUST escape: {:?}",
        rep.hits
    );
    assert!(
        rep.hits.iter().any(|h| h.call == getter_unk_sink),
        "getter-bearing `getterSrc` passed to `Object.assign` MUST escape: {:?}",
        rep.hits
    );
    assert!(
        rep.hits.iter().any(|h| h.call == cycle_unk_sink),
        "self-referential `arr.push(arr)` shallow-copied via `[...arr]` MUST escape: {:?}",
        rep.hits
    );
}

#[test]
fn locked_screen_boolean_singleton_does_not_escape_while_direct_boolean_coercion_propagates() {
    let mut m = Module::new();
    let (cid_a, cid_b) = mk_two_esm_records(&mut m, false);
    let inst_sym = intern(&mut m, "instance");
    let locked_sym = intern(&mut m, "isFromLockedScreen");
    let mgr_method_sym = intern(&mut m, "lockedScreenMgr");

    // `class Mgr { constructor() { return this; } static lockedScreenMgr() { ... } }`
    let (ctor_fid, b_ctor, ctor_this, _) =
        add_static_fn(&mut m, cid_a, "Mgr", FunctionKind::Function, 0);
    emit_void(
        &mut m,
        b_ctor,
        Op::Return {
            value: Some(ctor_this),
        },
    );

    // `static lockedScreenMgr()`:
    // `if (!Boolean(Mgr.instance)) { Mgr.instance = new Mgr(); } return Mgr.instance;`
    let (mgr_get_fid, b_entry, _, _) =
        add_static_fn(&mut m, cid_a, "lockedScreenMgr", FunctionKind::Function, 0);
    let b_init = add_block(&mut m, mgr_get_fid);
    let b_ret = add_block(&mut m, mgr_get_fid);
    {
        let cls_v = emit(
            &mut m,
            b_entry,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                kind: LexEnvKind::Plain,
            },
        );
        let cur_inst = emit(
            &mut m,
            b_entry,
            Op::LoadProp {
                object: cls_v,
                name: inst_sym,
            },
        );
        let bool_fn = try_get_global(&mut m, b_entry, "Boolean");
        let cond_v = emit(
            &mut m,
            b_entry,
            Op::Call {
                callee: bool_fn,
                this: None,
                args: vec![cur_inst],
                kind: CallKind::Direct,
            },
        );
        emit_void(
            &mut m,
            b_entry,
            Op::CondBranch {
                cond: cond_v,
                true_dest: b_ret,
                false_dest: b_init,
            },
        );
        link(&mut m, b_entry, b_ret);
        link(&mut m, b_entry, b_init);

        let fresh_mgr = emit(
            &mut m,
            b_init,
            Op::Call {
                callee: cls_v,
                this: None,
                args: vec![],
                kind: CallKind::New,
            },
        );
        store_prop(&mut m, b_init, cls_v, inst_sym, fresh_mgr);
        emit_void(&mut m, b_init, Op::Branch { dest: b_ret });
        link(&mut m, b_init, b_ret);

        let ret_inst = emit(
            &mut m,
            b_ret,
            Op::LoadProp {
                object: cls_v,
                name: inst_sym,
            },
        );
        emit_void(
            &mut m,
            b_ret,
            Op::Return {
                value: Some(ret_inst),
            },
        );
    }

    // Unrelated module `LrecB;` probes `unknownArr[dynIdx].isFromLockedScreen` AND sets a dynamic
    // global property (`has_dyn_global_store = true`, matching real `modules.abc`).
    let (probe_b_fid, b_main_b, _, _) = add_static_fn(
        &mut m,
        cid_b,
        "probeSingletonLeak",
        FunctionKind::Function,
        0,
    );
    let unk_singleton_sink = {
        let g_obj = emit(&mut m, b_main_b, Op::LoadGlobalObject);
        let dyn_k = try_get_global(&mut m, b_main_b, "DYN_GLOBAL_KEY");
        let clean_v = load_string(&mut m, b_main_b, "ok");
        emit_void(
            &mut m,
            b_main_b,
            Op::StorePropDyn {
                object: g_obj,
                key: dyn_k,
                value: clean_v,
            },
        );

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
        let leaked_locked = emit(
            &mut m,
            b_main_b,
            Op::LoadProp {
                object: elem,
                name: locked_sym,
            },
        );
        let print_fn = try_get_global(&mut m, b_main_b, "print");
        let s = emit_inst(
            &mut m,
            b_main_b,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![leaked_locked],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b_main_b, Op::Return { value: None });
        s
    };

    let (real_mgr_sink, direct_bool_sink, direct_pfloat_sink, pure_pred_sink);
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
        let items = vec![
            push_const(&mut m, Const::String(mgr_method_sym)),
            push_const(
                &mut m,
                Const::MethodRef {
                    func: mgr_get_fid,
                    kind: LitMethodKind::Method,
                },
            ),
            push_const(&mut m, Const::Int32(0)),
        ];
        let members = push_const(&mut m, Const::ArrayLiteral(items));
        let mgr_cls = emit(
            &mut m,
            b_main_a,
            Op::DefineClass(Box::new(DefineClassData {
                ctor: ctor_fid,
                heritage: None,
                members,
                member_attrs: vec![MemberAttrs {
                    is_static: true,
                    kind: FunctionKind::Function,
                }],
                count: 0,
            })),
        );
        emit_void(
            &mut m,
            b_main_a,
            Op::PutLexVar {
                env: erek_ir::EnvBase::Current,
                level: 0,
                slot: 0,
                value: mgr_cls,
                kind: LexEnvKind::Plain,
            },
        );

        let taint = try_get_global(&mut m, b_main_a, "TAINT");
        let get_mgr_fn = emit(
            &mut m,
            b_main_a,
            Op::LoadProp {
                object: mgr_cls,
                name: mgr_method_sym,
            },
        );
        let mgr = emit(
            &mut m,
            b_main_a,
            Op::Call {
                callee: get_mgr_fn,
                this: Some(mgr_cls),
                args: vec![],
                kind: CallKind::Dynamic,
            },
        );
        store_prop(&mut m, b_main_a, mgr, locked_sym, taint);

        // Also pass `mgr` through `Number.isFinite(mgr)`, `isFinite(mgr)`, `isNaN(mgr)`,
        // and `Object.hasOwn(mgr, "isFromLockedScreen")` — none may escape `mgr`!
        let num_ctor = try_get_global(&mut m, b_main_a, "Number");
        let is_finite_sym = intern(&mut m, "isFinite");
        let num_is_finite = emit(
            &mut m,
            b_main_a,
            Op::LoadProp {
                object: num_ctor,
                name: is_finite_sym,
            },
        );
        let _ = emit(
            &mut m,
            b_main_a,
            Op::Call {
                callee: num_is_finite,
                this: Some(num_ctor),
                args: vec![mgr],
                kind: CallKind::Dynamic,
            },
        );
        for gname in ["isFinite", "isNaN"] {
            let gfn = try_get_global(&mut m, b_main_a, gname);
            let _ = emit(
                &mut m,
                b_main_a,
                Op::Call {
                    callee: gfn,
                    this: None,
                    args: vec![mgr],
                    kind: CallKind::Direct,
                },
            );
        }
        let obj_ctor = try_get_global(&mut m, b_main_a, "Object");
        let has_own_sym = intern(&mut m, "hasOwn");
        let has_own_fn = emit(
            &mut m,
            b_main_a,
            Op::LoadProp {
                object: obj_ctor,
                name: has_own_sym,
            },
        );
        let prop_name_v = load_string(&mut m, b_main_a, "isFromLockedScreen");
        let _ = emit(
            &mut m,
            b_main_a,
            Op::Call {
                callee: has_own_fn,
                this: Some(obj_ctor),
                args: vec![mgr, prop_name_v],
                kind: CallKind::Dynamic,
            },
        );

        // Real read on `Mgr.lockedScreenMgr().isFromLockedScreen` MUST still hit!
        let mgr2 = emit(
            &mut m,
            b_main_a,
            Op::Call {
                callee: get_mgr_fn,
                this: Some(mgr_cls),
                args: vec![],
                kind: CallKind::Dynamic,
            },
        );
        let real_val = emit(
            &mut m,
            b_main_a,
            Op::LoadProp {
                object: mgr2,
                name: locked_sym,
            },
        );
        let print_fn = try_get_global(&mut m, b_main_a, "print");
        real_mgr_sink = emit_inst(
            &mut m,
            b_main_a,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![real_val],
                kind: CallKind::Direct,
            },
        );

        // Direct primitive coercion `Boolean(TAINT)` and `parseFloat(TAINT)` MUST propagate taint!
        let bool_fn = try_get_global(&mut m, b_main_a, "Boolean");
        let b_taint = emit(
            &mut m,
            b_main_a,
            Op::Call {
                callee: bool_fn,
                this: None,
                args: vec![taint],
                kind: CallKind::Direct,
            },
        );
        direct_bool_sink = emit_inst(
            &mut m,
            b_main_a,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![b_taint],
                kind: CallKind::Direct,
            },
        );
        let pfloat_fn = try_get_global(&mut m, b_main_a, "parseFloat");
        let pf_taint = emit(
            &mut m,
            b_main_a,
            Op::Call {
                callee: pfloat_fn,
                this: None,
                args: vec![taint],
                kind: CallKind::Direct,
            },
        );
        direct_pfloat_sink = emit_inst(
            &mut m,
            b_main_a,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![pf_taint],
                kind: CallKind::Direct,
            },
        );

        // Pure predicate `Number.isFinite(TAINT)` produces a fresh boolean (does NOT taint)!
        let pure_res = emit(
            &mut m,
            b_main_a,
            Op::Call {
                callee: num_is_finite,
                this: Some(num_ctor),
                args: vec![taint],
                kind: CallKind::Dynamic,
            },
        );
        pure_pred_sink = emit_inst(
            &mut m,
            b_main_a,
            Op::Call {
                callee: print_fn,
                this: None,
                args: vec![pure_res],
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
        sinks: vec![SinkSpec::Call {
            name: "print".to_owned(),
        }],
        ..TaintConfig::default()
    };
    let prepared = PreparedModule::borrowed(&m, &cfg);
    let rep = run_taint_prepared(&prepared, &cfg);
    assert_eq!(rep.alias_rung_used, 2);

    assert!(
        rep.hits.iter().any(|h| h.call == real_mgr_sink),
        "`Mgr.lockedScreenMgr().isFromLockedScreen` MUST still carry taint: {:?}",
        rep.hits
    );
    assert!(
        rep.hits.iter().any(|h| h.call == direct_bool_sink),
        "`sink(Boolean(TAINT))` MUST propagate direct operand taint: {:?}",
        rep.hits
    );
    assert!(
        rep.hits.iter().any(|h| h.call == direct_pfloat_sink),
        "`sink(parseFloat(TAINT))` MUST propagate content-derived float taint: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.call == pure_pred_sink),
        "pure boolean predicate `Number.isFinite(TAINT)` must NOT propagate taint: {:?}",
        rep.hits
    );
    assert!(
        !rep.hits.iter().any(|h| h.call == unk_singleton_sink),
        "`if (!Boolean(Mgr.instance))` lazy singleton must NOT escape `Mgr.instance` into `unknownArr[dynIdx]`: {:?}",
        rep.hits
    );
}
