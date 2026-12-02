//! OHMUrl path normalization, `--split-modules` slot isolation, and streaming `split_each` tests.

use super::*;

#[test]
fn normalize_record_path_handles_ohmurls_traversal_and_reserved_names() {
    assert_eq!(
        ohos_normalize_record_path(
            "L@bundle:com.example.app/entry/ets/pages/Index;",
            false,
            "ets"
        ),
        Some("com.example.app/entry/ets/pages/Index.ets".to_string())
    );
    assert_eq!(
        ohos_normalize_record_path(
            "L@package:pkg_modules/.ohpm/foo@1.0.0/src/index;",
            false,
            "js"
        ),
        Some("pkg_modules/.ohpm/foo@1.0.0/src/index.js".to_string())
    );
    assert_eq!(
        ohos_normalize_record_path(
            "L@normalized:N&entry&com.example.app&ets/pages/Home&1.0.0;",
            false,
            "ts"
        ),
        Some("ets/pages/Home.ts".to_string())
    );
    // Traversal stripping (`..` and leading `/`)
    assert_eq!(
        ohos_normalize_record_path("L/../../etc/../secret/main.js;", false, "js"),
        Some("etc/secret/main.js".to_string())
    );
    // Windows reserved basenames (`CON`, `nul`, `com1`)
    assert_eq!(
        ohos_normalize_record_path("LCON;", false, "js"),
        Some("CON_.js".to_string())
    );
    assert_eq!(
        ohos_normalize_record_path("Ldir/nul/com1.ts;", false, "js"),
        Some("dir/nul_/com1_.js".to_string())
    );
    // JSON extension override
    assert_eq!(
        ohos_normalize_record_path("Lcom.example.app/entry/cfg;", true, "js"),
        Some("com.example.app/entry/cfg.json".to_string())
    );
    // Synthetic and external SDK records return `None`
    assert_eq!(
        ohos_normalize_record_path("L_ESModuleRecord;", false, "js"),
        None
    );
    assert_eq!(
        ohos_normalize_record_path("L_ESSlotNumberAnnotation;", false, "js"),
        None
    );
    assert_eq!(
        ohos_normalize_record_path("L@ohos.net.http;", false, "js"),
        None
    );
    assert_eq!(
        ohos_normalize_record_path("L@kit.ArkUI;", false, "ets"),
        None
    );
    assert_eq!(
        ohos_normalize_record_path(
            "L@normalized:Y&entry&com.demo&libentry.so&1.0.0;",
            false,
            "ets"
        ),
        None
    );
    // Dot-encoded internal class descriptors ending in `.so` are user records, not external SDK stubs
    assert_eq!(
        ohos_normalize_record_path("Llibrary.foo.so;", false, "ets"),
        Some("library.foo.so.ets".to_string())
    );
}

#[test]
fn split_modules_isolates_per_record_slots_and_rewrites_ohmurl_and_json() {
    let mut m = Module::new();

    // Synthetic metadata class (must be skipped)
    let _synth = add_record_class(&mut m, "L_ESModuleRecord;");

    // Record 1: `Lcom.demo/entry/ets/pages/Main;`
    // Imports `{ calc }` from `@bundle:com.demo/entry/ets/util/Math` (External slot 0),
    // default `cfg` from `./config` (External slot 1), and `* as mathNs` (Namespace req 0).
    // Exports local `run` (Local slot 0).
    let cid_main = add_record_class(&mut m, "Lcom.demo/entry/ets/pages/Main;");
    let req_math = m.sym.intern("@bundle:com.demo/entry/ets/util/Math");
    let req_cfg = m.sym.intern("./config");
    let s_calc = m.sym.intern("calc");
    let s_cfg = m.sym.intern("cfg");
    let s_def = m.sym.intern("default");
    let s_ns = m.sym.intern("mathNs");
    let s_run = m.sym.intern("run");
    let _ = m.add_module_record(erek_ir::ModuleRecord {
        name: m.classes[cid_main.index()].descriptor,
        owner_class: Some(cid_main),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            module_requests: vec![
                ModuleRequest {
                    specifier: req_math,
                    lazy: false,
                },
                ModuleRequest {
                    specifier: req_cfg,
                    lazy: false,
                },
            ],
            imports: vec![
                ImportDecl::Regular {
                    local_name: s_calc,
                    import_name: s_calc,
                    module_request: req_math,
                },
                ImportDecl::Regular {
                    local_name: s_cfg,
                    import_name: s_def,
                    module_request: req_cfg,
                },
                ImportDecl::Namespace {
                    local_name: s_ns,
                    module_request: req_math,
                },
            ],
            exports: vec![ExportDecl::Local {
                local_name: s_run,
                export_name: s_run,
            }],
        }),
    });
    let f_main = add_fn_in_class(&mut m, cid_main, "func_main_0", FunctionKind::Function);
    {
        let b = entry_of(&m, f_main);
        let ext_calc = emit_val(
            &mut m,
            b,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let ext_cfg = emit_val(
            &mut m,
            b,
            Op::LoadModuleVar {
                index: 1,
                kind: ModuleVarKind::External,
            },
        );
        let ns = emit_val(&mut m, b, Op::GetModuleNamespace { index: 0 });
        let port_sym = m.sym.intern("port");
        let port = emit_val(
            &mut m,
            b,
            Op::LoadProp {
                object: ext_cfg,
                name: port_sym,
            },
        );
        let sum = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: ext_calc,
                this: Some(ns),
                args: vec![port],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(
            &mut m,
            b,
            Op::StoreModuleVar {
                index: 0,
                value: sum,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    // Record 2: `Lcom.demo/entry/ets/util/Math;`
    // Also uses Local slot 0, but here Local slot 0 is `calc` (would collide
    // with `Main`'s slot 0 if module slots were not isolated per `ClassId`!).
    let cid_math = add_record_class(&mut m, "Lcom.demo/entry/ets/util/Math;");
    let _ = m.add_module_record(erek_ir::ModuleRecord {
        name: m.classes[cid_math.index()].descriptor,
        owner_class: Some(cid_math),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            module_requests: vec![],
            imports: vec![],
            exports: vec![ExportDecl::Local {
                local_name: s_calc,
                export_name: s_calc,
            }],
        }),
    });
    let f_calc_body = add_fn_in_class(&mut m, cid_math, "calc", FunctionKind::Function);
    {
        let x = add_param(&mut m, f_calc_body);
        let b = entry_of(&m, f_calc_body);
        emit_void(&mut m, b, Op::Return { value: Some(x) });
    }
    let f_math_main = add_fn_in_class(&mut m, cid_math, "func_main_0", FunctionKind::Function);
    {
        let b = entry_of(&m, f_math_main);
        let df = emit_val(
            &mut m,
            b,
            Op::DefineFunc {
                env: erek_ir::EnvBase::Current,
                body: f_calc_body,
                captures: vec![],
                length: 1,
            },
        );
        let cl = emit_val(&mut m, b, Op::AllocClosure { func: df });
        emit_void(
            &mut m,
            b,
            Op::StoreModuleVar {
                index: 0,
                value: cl,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    // Record 3: JSON asset `Lcom.demo/entry/ets/pages/config;`
    let cid_cfg = add_record_class(&mut m, "Lcom.demo/entry/ets/pages/config;");
    let json_name = m.sym.intern("jsonFileContent");
    let json_val = m.sym.intern("{\"port\":8080}");
    let json_const = m.consts.push(Const::String(json_val));
    m.classes[cid_cfg.index()].fields.push(FieldData {
        name: json_name,
        ty: Ty::Any,
        modifiers: erek_ir::Modifiers::NONE,
        initial_value: Some(json_const),
        annotations: Vec::new(),
    });

    let split = ohos_decompile_module_split(&m, &EmitOptions::default());
    assert_eq!(split.files.len(), 3);

    let f0 = &split.files[0];
    assert_eq!(f0.rel_path, "com.demo/entry/ets/pages/Main.js");
    assert_eq!(f0.kind, SplitFileKind::Module);
    assert!(
        f0.text.contains("import { calc } from \"../util/Math\";"),
        "expected rewritten OHMUrl import in Main.js:\n{}",
        f0.text
    );
    assert!(
        f0.text.contains("import cfg from \"./config.json\";"),
        "expected rewritten .json import in Main.js:\n{}",
        f0.text
    );
    assert!(
        f0.text
            .contains("import * as mathNs from \"../util/Math\";"),
        "expected namespace import in Main.js:\n{}",
        f0.text
    );
    assert!(
        f0.text.contains("const calc$1 = calc;")
            && f0.text.contains("const mathNs$1 = mathNs;")
            && f0.text.contains("calc$1.call(mathNs$1,"),
        "expected External slot 0 -> calc & Namespace 0 -> mathNs:\n{}",
        f0.text
    );
    assert!(
        f0.text.contains("run = ") && f0.text.contains("export { run };"),
        "expected Local slot 0 -> run in Main.js:\n{}",
        f0.text
    );

    let f1 = &split.files[1];
    assert_eq!(f1.rel_path, "com.demo/entry/ets/util/Math.js");
    assert_eq!(f1.kind, SplitFileKind::Module);
    assert!(
        f1.text.contains("calc = function calc(") && f1.text.contains("export { calc };"),
        "expected Local slot 0 -> calc in Math.js:\n{}",
        f1.text
    );

    let f2 = &split.files[2];
    assert_eq!(f2.rel_path, "com.demo/entry/ets/pages/config.json");
    assert_eq!(f2.kind, SplitFileKind::Json);
    assert_eq!(f2.text, "{\"port\":8080}\n");
}

// ── Phase 3: OpenHarmony ArkUI declarative sugar (`--arkui`) ──────────────

#[test]
fn split_each_multi_batch_matches_decompile_module_split_and_propagates_errors() {
    let mut m = Module::new();
    let _synth = add_record_class(&mut m, "L_ESModuleRecord;");

    // Build 150 records (> 2 * 64-record batches), mixing Module, Script, and Json
    // records with cross-batch OHMUrl imports and orphan lexenv slots.
    let total_records = 150usize;
    let target_math_req = m.sym.intern("@bundle:com.demo/app/ets/mod_145");
    let s_val = m.sym.intern("val");

    for idx in 0..total_records {
        let desc = format!("Lcom.demo/app/ets/mod_{idx};");
        let cid = add_record_class(&mut m, &desc);
        if idx % 17 == 5 {
            let json_name = m.sym.intern("jsonFileContent");
            let json_payload = m.sym.intern(&format!("{{\"idx\":{idx}}}"));
            let json_cid = m.consts.push(Const::String(json_payload));
            m.classes[cid.index()].fields.push(FieldData {
                name: json_name,
                ty: Ty::Any,
                modifiers: erek_ir::Modifiers::NONE,
                initial_value: Some(json_cid),
                annotations: Vec::new(),
            });
            continue;
        }

        if idx % 2 == 0 {
            let mut imports = Vec::new();
            let mut reqs = Vec::new();
            if idx < 70 {
                // Cross-batch import into batch 3 (`mod_145`).
                reqs.push(ModuleRequest {
                    specifier: target_math_req,
                    lazy: false,
                });
                imports.push(ImportDecl::Regular {
                    local_name: s_val,
                    import_name: s_val,
                    module_request: target_math_req,
                });
            }
            let _ = m.add_module_record(erek_ir::ModuleRecord {
                name: m.classes[cid.index()].descriptor,
                owner_class: Some(cid),
                entry_func: None,
                kind: erek_ir::ModuleRecordKind::Esm(EsModule {
                    module_requests: reqs,
                    imports,
                    exports: vec![ExportDecl::Local {
                        local_name: s_val,
                        export_name: s_val,
                    }],
                }),
            });
        }

        let helper = add_fn_in_class(&mut m, cid, &format!("helper_{idx}"), FunctionKind::Arrow);
        {
            let x = add_param(&mut m, helper);
            let b = entry_of(&m, helper);
            if idx % 13 == 0 {
                let lex = emit_val(
                    &mut m,
                    b,
                    Op::GetLexVar {
                        env: erek_ir::EnvBase::Current,
                        level: 2,
                        slot: 1,
                        kind: erek_ir::LexEnvKind::Plain,
                    },
                );
                let sum = emit_val(
                    &mut m,
                    b,
                    Op::BinaryOp {
                        op: erek_ir::op::BinOp::Add,
                        lhs: x,
                        rhs: lex,
                    },
                );
                emit_void(&mut m, b, Op::Return { value: Some(sum) });
            } else {
                emit_void(&mut m, b, Op::Return { value: Some(x) });
            }
        }

        let f_main = add_fn_in_class(&mut m, cid, "func_main_0", FunctionKind::Function);
        {
            let b = entry_of(&m, f_main);
            let df = emit_val(
                &mut m,
                b,
                Op::DefineFunc {
                    env: erek_ir::EnvBase::Current,
                    body: helper,
                    captures: vec![],
                    length: 1,
                },
            );
            let cl = emit_val(&mut m, b, Op::AllocClosure { func: df });
            if idx % 2 == 0 {
                emit_void(
                    &mut m,
                    b,
                    Op::StoreModuleVar {
                        index: 0,
                        value: cl,
                    },
                );
            }
            emit_void(&mut m, b, Op::Return { value: Some(cl) });
        }
    }

    let opts = EmitOptions::default();
    let expected = ohos_decompile_module_split(&m, &opts);
    assert_eq!(expected.files.len(), total_records);

    let mut streamed_files: Vec<SplitFile> = Vec::new();
    let streamed_stats =
        ohos_decompile_module_split_each(&m, &opts, |sf| -> Result<(), &'static str> {
            streamed_files.push(sf);
            Ok(())
        })
        .expect("infallible callback");

    assert_eq!(streamed_files, expected.files);
    assert_eq!(streamed_stats, expected.stats);
    // Verify cross-batch OHMUrl rewrite worked identically.
    assert!(
        streamed_files[0]
            .text
            .contains("import { val } from \"./mod_145\";"),
        "unexpected mod_0 text:\n{}",
        streamed_files[0].text
    );

    // Verify early callback error stops streaming cleanly without panicking.
    let mut seen = 0usize;
    let err = ohos_decompile_module_split_each(&m, &opts, |_sf| {
        seen += 1;
        if seen == 70 { Err("disk full") } else { Ok(()) }
    })
    .expect_err("must propagate callback error");
    assert_eq!(err, "disk full");
    assert_eq!(seen, 70);
}
