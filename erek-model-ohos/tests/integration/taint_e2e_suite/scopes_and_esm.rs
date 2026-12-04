//! Issue #94 regressions: `globalThis` (`R7`), `#private` fields, `export * as ns` (`R8`),
//! captured `LexVar` level shifts (`R10`), DAG sharing, steady-state OHOS lifecycle (`D3`),
//! `Endpoint::parse` (`L6`), and `FlowSink` zero-copy parity (`D6`).

use std::cell::RefCell;
use std::collections::HashMap;

use crate::taint_ohos_e2e::taint_common::*;
use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::Rung0AliasOracle;
use erek_ir::consts::Const;
use erek_ir::function::FunctionData;
use erek_ir::module::{ClassData, EsModule, ExportDecl, FunctionKind, ImportDecl, ModuleRequest};
use erek_ir::op::{DefineClassData, MemberAttrs, ModuleVarKind, SuperKey};
use erek_ir::{
    CallKind, ClassId, Edge, EdgeKind, FuncId, LexEnvKind, LitMethodKind, Modifiers, Module, Op,
};
use erek_taint::driver::run_taint;
use erek_taint::fact::Fact;
use erek_taint::names::{call_base_value, callee_name_candidates};
use erek_taint::summary::Endpoint;
use erek_taint::{
    Oracle, ProtoFamily, PrototypeResolver, SinkSpec, SourceSpec, SummaryRegistry, TaintConfig,
};

use crate::taint_ohos_e2e::i94_helpers::{emit_print, std_config_at};

/// `R7`: `globalThis` (`Op::LoadGlobalObject`) peeled through `Op::Mov` chains
/// writes `TaintBase::Global(name)`, passes the interprocedural global reader
/// cone when read ONLY via `globalThis.tok` (no `TryGetGlobal`), and reads back!
#[test]
fn r7_globalthis_load_store_mov_peel_and_interprocedural_reader_cone() {
    let mut m = mk_module();
    let tok_sym = intern(&mut m, "tok");
    let clean_sym = intern(&mut m, "cleanTok");

    let reader = add_func_named(&mut m, "readGlobalThisOnly");
    m.func_mut(reader).unwrap().modifiers = Modifiers::STATIC;
    let sink_hit_iid;
    let sink_clean_iid;
    {
        let b = entry_of(&m, reader);
        add_param(&mut m, reader, 0);
        add_param(&mut m, reader, 1);
        add_param(&mut m, reader, 2);
        let g0 = emit(&mut m, b, Op::LoadGlobalObject);
        let g1 = emit(&mut m, b, Op::Mov { src: g0 });
        let g2 = emit(&mut m, b, Op::Mov { src: g1 });
        let v = emit(
            &mut m,
            b,
            Op::LoadProp {
                object: g2,
                name: tok_sym,
            },
        );
        let vc = emit(
            &mut m,
            b,
            Op::LoadProp {
                object: g2,
                name: clean_sym,
            },
        );
        sink_hit_iid = emit_print(&mut m, b, v);
        sink_clean_iid = emit_print(&mut m, b, vc);
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let main_fn = add_func_named(&mut m, "func_main_0");
    let entry = entry_of(&m, main_fn);
    add_param(&mut m, main_fn, 0);
    let secret = add_param(&mut m, main_fn, 1);

    let g_raw = emit(&mut m, entry, Op::LoadGlobalObject);
    let g_mov = emit(&mut m, entry, Op::Mov { src: g_raw });
    emit_void(
        &mut m,
        entry,
        Op::StoreProp {
            object: g_mov,
            name: tok_sym,
            value: secret,
        },
    );
    let rref = load_method_ref(&mut m, entry, reader);
    let _ = emit(
        &mut m,
        entry,
        Op::Call {
            callee: rref,
            this: None,
            args: vec![],
            kind: CallKind::Direct,
        },
    );
    emit_void(&mut m, entry, Op::Return { value: None });

    for rung in [0u8, 1, 2] {
        let report = crate::taint_ohos_e2e::ohos_run_taint(&m, &std_config_at(rung));
        let hit_calls: Vec<_> = report.hits.iter().map(|h| h.call).collect();
        assert!(
            hit_calls.contains(&sink_hit_iid),
            "rung {rung}: `globalThis.tok` read across interprocedural call must hit: {hit_calls:?}"
        );
        assert!(
            !hit_calls.contains(&sink_clean_iid),
            "rung {rung}: `globalThis.cleanTok` must remain clean: {hit_calls:?}"
        );
    }
}

/// `#private` fields (`StorePrivate`, `DefinePrivate`, `LoadPrivate`):
/// `this.#secret = source(); sink(this.#secret)` propagates across methods at all
/// rungs without colliding with `#clean` (`slot: 1`) or dynamic `this[dynKey]`.
#[test]
fn private_fields_load_store_define_slot_isolation_and_interprocedural() {
    let mut m = mk_module();

    let getter_fn = add_func_named(&mut m, "readPrivates");
    m.func_mut(getter_fn).unwrap().modifiers = Modifiers::STATIC;
    let sink_secret;
    let sink_clean_slot;
    let sink_dyn;
    {
        let b = entry_of(&m, getter_fn);
        add_param(&mut m, getter_fn, 0);
        add_param(&mut m, getter_fn, 1);
        let this_v = add_param(&mut m, getter_fn, 2);

        let v_sec = emit(
            &mut m,
            b,
            Op::LoadPrivate {
                level: 0,
                slot: 0,
                obj: this_v,
            },
        );
        let v_clean = emit(
            &mut m,
            b,
            Op::LoadPrivate {
                level: 0,
                slot: 1,
                obj: this_v,
            },
        );
        let dyn_k = try_get_global(&mut m, b, "DYN_KEY");
        let v_dyn = emit(
            &mut m,
            b,
            Op::LoadPropDyn {
                object: this_v,
                key: dyn_k,
            },
        );
        sink_secret = emit_print(&mut m, b, v_sec);
        sink_clean_slot = emit_print(&mut m, b, v_clean);
        sink_dyn = emit_print(&mut m, b, v_dyn);
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let main_fn = add_func_named(&mut m, "func_main_0");
    let entry = entry_of(&m, main_fn);
    add_param(&mut m, main_fn, 0);
    let secret = add_param(&mut m, main_fn, 1);
    let clean = load_string(&mut m, entry, "clean");

    let inst = alloc_object(&mut m, entry);
    emit_void(
        &mut m,
        entry,
        Op::DefinePrivate {
            level: 0,
            slot: 0,
            obj: inst,
            value: secret,
        },
    );
    emit_void(
        &mut m,
        entry,
        Op::DefinePrivate {
            level: 0,
            slot: 1,
            obj: inst,
            value: clean,
        },
    );
    let gref = load_method_ref(&mut m, entry, getter_fn);
    let _ = emit(
        &mut m,
        entry,
        Op::Call {
            callee: gref,
            this: Some(inst),
            args: vec![],
            kind: CallKind::Direct,
        },
    );
    emit_void(&mut m, entry, Op::Return { value: None });

    for rung in [0u8, 1, 2] {
        let report = crate::taint_ohos_e2e::ohos_run_taint(&m, &std_config_at(rung));
        let hit_calls: Vec<_> = report.hits.iter().map(|h| h.call).collect();
        assert!(
            hit_calls.contains(&sink_secret),
            "rung {rung}: `this.#secret` (slot 0) must propagate across method call: {hit_calls:?}"
        );
        assert!(
            !hit_calls.contains(&sink_clean_slot),
            "rung {rung}: `this.#clean` (slot 1) must NOT collide with slot 0: {hit_calls:?}"
        );
        assert!(
            !hit_calls.contains(&sink_dyn),
            "rung {rung}: `this[dynKey]` must NOT read `#private` slot 0: {hit_calls:?}"
        );
    }
}

/// `R8`: Cross-module `export * as sub from './sub'` (`import { sub } from './barrel'`)
/// and `GetModuleNamespace` (`import * as ns from './sub'`) propagate `ModuleVar`
/// taint AND resolve sink callee names across module boundaries.
#[test]
fn r8_export_star_as_ns_and_get_module_namespace_taint_and_callee_names() {
    let mut m = Module::new();

    let add_esm_record = |m: &mut Module, desc: &str, esm: EsModule| -> ClassId {
        let cid = ClassId::new(m.classes.len() as u32);
        let dsym = m.sym.intern(desc);
        let mut cls = ClassData::new(dsym, dsym);
        cls.role = if desc == "L_GLOBAL;" {
            erek_ir::ClassRole::Global
        } else {
            erek_ir::ClassRole::ModuleRecord
        };
        m.classes.push(cls);
        m.add_module_record(erek_ir::ModuleRecord {
            name: dsym,
            owner_class: Some(cid),
            entry_func: None,
            kind: erek_ir::ModuleRecordKind::Esm(esm),
        });
        cid
    };
    let add_fn_in = |m: &mut Module, cid: ClassId, name: &str| -> FuncId {
        let nsym = m.sym.intern(name);
        let fid = FuncId::new(m.functions.len() as u32);
        let mut fd = FunctionData::new(cid, nsym, FunctionKind::Function);
        fd.modifiers = Modifiers::STATIC;
        if name == "func_main_0" {
            fd.role = erek_ir::FuncRole::ModuleInit;
        }
        m.functions.push(fd);
        m.classes[cid.index()].methods.push(fid);
        add_block(m, fid);
        fid
    };

    let sym_secret = m.sym.intern("secretVal");
    let sym_sink_fn = m.sym.intern("customSink");
    let sym_sub_req = m.sym.intern("./sub");
    let sym_barrel_req = m.sym.intern("./barrel");
    let sym_sub_ns = m.sym.intern("sub");
    let sym_star = m.sym.intern("*");

    // Record 0: `Lsub;` exports `secretVal` (slot 0) and `customSink` (slot 1).
    let sub_cid = add_esm_record(
        &mut m,
        "Lsub;",
        EsModule {
            imports: vec![],
            exports: vec![
                ExportDecl::Local {
                    export_name: sym_secret,
                    local_name: sym_secret,
                },
                ExportDecl::Local {
                    export_name: sym_sink_fn,
                    local_name: sym_sink_fn,
                },
            ],
            module_requests: vec![],
        },
    );
    // Record 1: `Lbarrel;` has `export * as sub from './sub'`.
    let barrel_cid = add_esm_record(
        &mut m,
        "Lbarrel;",
        EsModule {
            imports: vec![],
            exports: vec![ExportDecl::Indirect {
                export_name: sym_sub_ns,
                import_name: sym_star,
                module_request: sym_sub_req,
            }],
            module_requests: vec![ModuleRequest {
                specifier: sym_sub_req,
                lazy: false,
            }],
        },
    );
    // Record 2: `Lentry;` imports `{ sub } from './barrel'` AND `* as directNs from './sub'`.
    let entry_cid = add_esm_record(
        &mut m,
        "Lentry;",
        EsModule {
            imports: vec![ImportDecl::Regular {
                local_name: sym_sub_ns,
                import_name: sym_sub_ns,
                module_request: sym_barrel_req,
            }],
            exports: vec![],
            module_requests: vec![
                ModuleRequest {
                    specifier: sym_barrel_req,
                    lazy: false,
                },
                ModuleRequest {
                    specifier: sym_sub_req,
                    lazy: false,
                },
            ],
        },
    );

    // `Lsub::func_main_0`: stores tainted global into slot 0 and sink ref into slot 1.
    let sub_sink_fn = add_fn_in(&mut m, sub_cid, "realCustomSink");
    {
        let sb = entry_of(&m, sub_sink_fn);
        for i in 0..4 {
            add_param(&mut m, sub_sink_fn, i);
        }
        emit_void(&mut m, sb, Op::Return { value: None });
    }
    let sub_main = add_fn_in(&mut m, sub_cid, "func_main_0");
    {
        let b = entry_of(&m, sub_main);
        let src = try_get_global(&mut m, b, "ENV_SECRET");
        emit_void(
            &mut m,
            b,
            Op::StoreModuleVar {
                index: 0,
                value: src,
            },
        );
        let sref = load_method_ref(&mut m, b, sub_sink_fn);
        emit_void(
            &mut m,
            b,
            Op::StoreModuleVar {
                index: 1,
                value: sref,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let barrel_main = add_fn_in(&mut m, barrel_cid, "func_main_0");
    {
        let b = entry_of(&m, barrel_main);
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let entry_main = add_fn_in(&mut m, entry_cid, "func_main_0");
    let call_via_barrel;
    let call_via_ns;
    {
        let b = entry_of(&m, entry_main);
        // Via `import { sub } from './barrel'`: `sub.customSink(sub.secretVal)`
        let sub_obj = emit(
            &mut m,
            b,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let val1 = emit(
            &mut m,
            b,
            Op::LoadProp {
                object: sub_obj,
                name: sym_secret,
            },
        );
        let sink_callee1 = emit(
            &mut m,
            b,
            Op::LoadProp {
                object: sub_obj,
                name: sym_sink_fn,
            },
        );
        call_via_barrel = push_inst(
            &mut m,
            b,
            Op::Call {
                callee: sink_callee1,
                this: Some(sub_obj),
                args: vec![val1],
                kind: CallKind::Dynamic,
            },
        );

        // Via `GetModuleNamespace(1)` (`./sub`): `directNs.customSink(directNs.secretVal)`
        let ns_obj = emit(&mut m, b, Op::GetModuleNamespace { index: 1 });
        let val2 = emit(
            &mut m,
            b,
            Op::LoadProp {
                object: ns_obj,
                name: sym_secret,
            },
        );
        let sink_callee2 = emit(
            &mut m,
            b,
            Op::LoadProp {
                object: ns_obj,
                name: sym_sink_fn,
            },
        );
        call_via_ns = push_inst(
            &mut m,
            b,
            Op::Call {
                callee: sink_callee2,
                this: Some(ns_obj),
                args: vec![val2],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    for rung in [0u8, 1, 2] {
        let cfg = TaintConfig {
            sources: vec![SourceSpec::GlobalLoad {
                name: "ENV_SECRET".to_owned(),
            }],
            sinks: vec![SinkSpec::Call {
                name: "realCustomSink".to_owned(),
            }],
            builtin_summaries: false,
            alias_rung: rung,
            platform_model: Some(erek_model_ohos::ohos_platform_model()),
            ..TaintConfig::default()
        };
        let report = crate::taint_ohos_e2e::ohos_run_taint(&m, &cfg);
        let hit_calls: Vec<_> = report.hits.iter().map(|h| h.call).collect();
        assert!(
            hit_calls.contains(&call_via_barrel),
            "rung {rung}: `export * as sub` namespace re-export must propagate taint & callee name: {hit_calls:?}"
        );
        assert!(
            hit_calls.contains(&call_via_ns),
            "rung {rung}: `GetModuleNamespace` must propagate taint & callee name: {hit_calls:?}"
        );
    }
}

/// `R10`: At Rung 0 and Rung 1 (as well as Rung 2), `PutLexVar { level: 0, slot }`
/// in an outer function matches `GetLexVar { level: 1, slot }` inside a nested
/// closure that pushed its own `NewLexEnv` (and vice versa), without cross-slot
/// false positives.
#[test]
fn r10_rung0_and_rung1_captured_lexvar_level_shift_and_slot_isolation() {
    let mut m = mk_module();

    // `inner` pushes its own `NewLexEnv`, reads outer slot 2 (`level: 1, slot: 2`),
    // reads clean outer slot 9 (`level: 1, slot: 9`), and writes outer slot 3 (`level: 1, slot: 3`).
    let inner = add_func_named(&mut m, "innerClosure");
    m.func_mut(inner).unwrap().modifiers = Modifiers::STATIC;
    let sink_inner_hit;
    let sink_inner_clean;
    {
        let ib = entry_of(&m, inner);
        add_param(&mut m, inner, 0);
        add_param(&mut m, inner, 1);
        add_param(&mut m, inner, 2);
        let arg_sec = add_param(&mut m, inner, 3);
        let _ = emit(
            &mut m,
            ib,
            Op::NewLexEnv {
                parent: erek_ir::EnvBase::Current,
                num_vars: 2,
                kind: LexEnvKind::Plain,
            },
        );
        let from_outer = emit(
            &mut m,
            ib,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 1,
                slot: 2,
                kind: LexEnvKind::Plain,
            },
        );
        let clean_outer = emit(
            &mut m,
            ib,
            Op::GetLexVar {
                env: erek_ir::EnvBase::Current,
                level: 1,
                slot: 9,
                kind: LexEnvKind::Plain,
            },
        );
        sink_inner_hit = emit_print(&mut m, ib, from_outer);
        sink_inner_clean = emit_print(&mut m, ib, clean_outer);
        emit_void(
            &mut m,
            ib,
            Op::PutLexVar {
                env: erek_ir::EnvBase::Current,
                level: 1,
                slot: 3,
                value: arg_sec,
                kind: LexEnvKind::Plain,
            },
        );
        emit_void(&mut m, ib, Op::Return { value: None });
    }

    let main_fn = add_func_named(&mut m, "func_main_0");
    let entry = entry_of(&m, main_fn);
    add_param(&mut m, main_fn, 0);
    let secret = add_param(&mut m, main_fn, 1);
    let clean = load_string(&mut m, entry, "clean");

    let _ = emit(
        &mut m,
        entry,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 10,
            kind: LexEnvKind::Plain,
        },
    );
    emit_void(
        &mut m,
        entry,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 2,
            value: secret,
            kind: LexEnvKind::Plain,
        },
    );
    emit_void(
        &mut m,
        entry,
        Op::PutLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 9,
            value: clean,
            kind: LexEnvKind::Plain,
        },
    );
    let clo = closure_of(&mut m, entry, inner);
    let _ = emit(
        &mut m,
        entry,
        Op::Call {
            callee: clo,
            this: None,
            args: vec![secret],
            kind: CallKind::Dynamic,
        },
    );
    // Outer reads slot 3 (`level: 0, slot: 3`) written by `inner` at `level: 1, slot: 3`!
    let back_in_outer = emit(
        &mut m,
        entry,
        Op::GetLexVar {
            env: erek_ir::EnvBase::Current,
            level: 0,
            slot: 3,
            kind: LexEnvKind::Plain,
        },
    );
    let sink_outer_back = emit_print(&mut m, entry, back_in_outer);
    emit_void(&mut m, entry, Op::Return { value: None });

    for rung in [0u8, 1, 2] {
        let report = crate::taint_ohos_e2e::ohos_run_taint(&m, &std_config_at(rung));
        let hit_calls: Vec<_> = report.hits.iter().map(|h| h.call).collect();
        assert!(
            hit_calls.contains(&sink_inner_hit),
            "rung {rung}: outer PutLexVar(0, 2) -> inner GetLexVar(1, 2) must hit: {hit_calls:?}"
        );
        assert!(
            hit_calls.contains(&sink_outer_back),
            "rung {rung}: inner PutLexVar(1, 3) -> outer GetLexVar(0, 3) must hit: {hit_calls:?}"
        );
        assert!(
            !hit_calls.contains(&sink_inner_clean),
            "rung {rung}: clean slot 9 must NOT be tainted by slot 2/3: {hit_calls:?}"
        );
    }
}
