//! `taint` tests for alias rungs, PTA/IFDS step budgets, OpenHarmony lifecycle
//! symbol rendering (`#74`), and custom-config platform model attachment.

use crate::common;
use crate::taint::{TAINT_TO_PRINT, run};
use erek_abc_file::{AccessFlags, Builder, CodeEntity, SourceLang, Type};
use erek_abc_isa::{Bytecode, EntityId, Imm, Reg};
use erek_cli::input;
use erek_cli::{taint, taint_config};

/// Multi-step heap/closure fixture so Rung-2 PTA performs >1 worklist
/// activation before converging:
/// - `sink_cb(x) { print(x); }`
/// - `invoke(box, val) { let f = box.cb; f(val); }`
/// - `func_main_0() {
///       let box = {};
///       box.cb = sink_cb;
///       invoke(box, TAINT);
///   }`
fn pta_taint_abc() -> Vec<u8> {
    let mut b = Builder::new();
    b.set_api(12, "");
    let cls = b.add_global_class();
    let proto = b.create_proto(Type::Void, &[]);
    let placeholder = EntityId(u16::MAX as u32);

    // `sink_cb(x)`: num_vregs = 2, num_args = 4 => formal 0 (`x`) is Reg(5).
    let (sink_code, sink_offsets) = erek_abc_isa::encode(&[
        Bytecode::Lda(Reg(5)),                            // 0: acc = x
        Bytecode::Sta(Reg(0)),                            // 1: v0 = x
        Bytecode::Tryldglobalbyname(Imm(0), placeholder), // 2: acc = print
        Bytecode::Callarg1(Imm(1), Reg(0)),               // 3: print(v0)
        Bytecode::Returnundefined,                        // 4
    ])
    .unwrap();
    let sink_cb = b.class_add_method(cls, "sink_cb", proto, AccessFlags::STATIC, &sink_code, 2, 4);
    let s_print = b.add_string("print");
    b.relocate_code_id(sink_cb, sink_offsets[2], 0, CodeEntity::String(s_print))
        .unwrap();

    // `invoke(box, val)`: num_vregs = 2, num_args = 5 => formal 0 (`box`) is Reg(5), formal 1 (`val`) is Reg(6).
    let (inv_code, inv_offsets) = erek_abc_isa::encode(&[
        Bytecode::Lda(Reg(5)),                      // 0: acc = box
        Bytecode::Ldobjbyname(Imm(0), placeholder), // 1: acc = box.cb
        Bytecode::Sta(Reg(0)),                      // 2: v0 = f
        Bytecode::Lda(Reg(6)),                      // 3: acc = val
        Bytecode::Sta(Reg(1)),                      // 4: v1 = val
        Bytecode::Lda(Reg(0)),                      // 5: acc = f
        Bytecode::Callarg1(Imm(1), Reg(1)),         // 6: f(v1)
        Bytecode::Returnundefined,                  // 7
    ])
    .unwrap();
    let invoke = b.class_add_method(cls, "invoke", proto, AccessFlags::STATIC, &inv_code, 2, 5);
    let s_cb = b.add_string("cb");
    b.relocate_code_id(invoke, inv_offsets[1], 0, CodeEntity::String(s_cb))
        .unwrap();

    let (main_code, main_offsets) = erek_abc_isa::encode(&[
        Bytecode::Createemptyobject,                        // 0: acc = {}
        Bytecode::Sta(Reg(0)),                              // 1: v0 = box
        Bytecode::Definefunc(Imm(0), placeholder, Imm(1)),  // 2: acc = sink_cb
        Bytecode::Stobjbyname(Imm(1), placeholder, Reg(0)), // 3: box.cb = sink_cb
        Bytecode::Tryldglobalbyname(Imm(2), placeholder),   // 4: acc = TAINT
        Bytecode::Sta(Reg(1)),                              // 5: v1 = tainted
        Bytecode::Definefunc(Imm(3), placeholder, Imm(2)),  // 6: acc = invoke
        Bytecode::Sta(Reg(2)),                              // 7: v2 = invoke
        Bytecode::Lda(Reg(2)),                              // 8: acc = invoke
        Bytecode::Callargs2(Imm(4), Reg(0), Reg(1)),        // 9: invoke(box, v1)
        Bytecode::Returnundefined,                          // 10
    ])
    .unwrap();
    let main = b.class_add_method(
        cls,
        "func_main_0",
        proto,
        AccessFlags::STATIC,
        &main_code,
        4,
        3,
    );
    let s_taint = b.add_string("TAINT");
    b.relocate_code_id(main, main_offsets[2], 0, CodeEntity::Method(sink_cb))
        .unwrap();
    b.relocate_code_id(main, main_offsets[3], 0, CodeEntity::String(s_cb))
        .unwrap();
    b.relocate_code_id(main, main_offsets[4], 0, CodeEntity::String(s_taint))
        .unwrap();
    b.relocate_code_id(main, main_offsets[6], 0, CodeEntity::Method(invoke))
        .unwrap();
    b.deduplicate();
    b.finalize().expect("pta_taint_abc must finalize")
}

#[test]
fn taint_alias_rungs_and_pta_budget_cap_degradation() {
    let abc = pta_taint_abc();

    // Rung 2 with default budget: PTA converges at rung 2 and resolves `box.cb(TAINT)` -> `sink_cb` -> `print`.
    let r2 = run(&abc, &format!("alias_rung = 2\n{TAINT_TO_PRINT}"));
    assert_eq!(r2.config.alias_rung, 2);
    assert_eq!(r2.config.pta_step_budget, None);
    assert_eq!(r2.alias_rung_used, 2);
    assert_eq!(r2.hits.len(), 1, "{r2:?}");
    let r2_text = taint::render_text(&r2);
    assert!(
        r2_text.contains("alias rung:      2 (used 2)\n"),
        "{r2_text}"
    );
    assert!(!r2_text.contains("pta budget:"), "{r2_text}");
    let r2_json: serde_json::Value =
        serde_json::from_str(&taint::render(&[r2], true).unwrap()).unwrap();
    assert!(
        r2_json["config"].get("pta_step_budget").is_none(),
        "{r2_json}"
    );

    // Rung 0 and Rung 1 via TOML: alias_rung_used matches requested rung.
    let r0 = run(&abc, &format!("alias_rung = 0\n{TAINT_TO_PRINT}"));
    assert_eq!(r0.config.alias_rung, 0);
    assert_eq!(r0.alias_rung_used, 0);

    let r1 = run(&abc, &format!("alias_rung = 1\n{TAINT_TO_PRINT}"));
    assert_eq!(r1.config.alias_rung, 1);
    assert_eq!(r1.alias_rung_used, 1);

    // Rung 2 with `pta_step_budget = 1`: budget exhaustion degrades `alias_rung_used` to 1!
    let capped = run(
        &abc,
        &format!("alias_rung = 2\npta_step_budget = 1\n{TAINT_TO_PRINT}"),
    );
    assert_eq!(capped.config.alias_rung, 2);
    assert_eq!(capped.config.pta_step_budget, Some(1));
    assert_eq!(
        capped.alias_rung_used, 1,
        "pta_step_budget = 1 must degrade alias_rung_used to 1"
    );
    let capped_text = taint::render_text(&capped);
    assert!(
        capped_text.contains("alias rung:      2 (used 1)\npta budget:      1\n"),
        "{capped_text}"
    );
    let capped_json: serde_json::Value =
        serde_json::from_str(&taint::render(&[capped], true).unwrap()).unwrap();
    assert_eq!(capped_json["config"]["pta_step_budget"], 1);
    assert_eq!(capped_json["alias_rung_used"], 1);
}

#[test]
fn cli_taint_alias_rung_and_pta_budget_override_config() {
    use clap::Parser;
    use erek_cli::cli::Cli;

    let dir = common::tempdir("taint-pta-cli");
    let abc_path = dir.join("pta_taint.abc");
    std::fs::write(&abc_path, pta_taint_abc()).unwrap();
    let cfg_path = dir.join("taint.toml");
    std::fs::write(&cfg_path, format!("alias_rung = 2\n{TAINT_TO_PRINT}")).unwrap();

    let abc = abc_path.to_str().unwrap();
    let cfg = cfg_path.to_str().unwrap();

    for argv in [
        &["erek", "taint", abc, "--config", cfg, "--alias-rung", "0"][..],
        &["erek", "taint", abc, "--config", cfg, "--alias-rung", "1"][..],
        &[
            "erek",
            "taint",
            abc,
            "--config",
            cfg,
            "--alias-rung",
            "2",
            "--pta-budget",
            "1",
            "--json",
        ][..],
    ] {
        let cli = Cli::try_parse_from(argv).expect("argv must parse");
        erek_cli::run(cli).expect("taint dispatch must succeed");
    }
}

#[test]
fn taint_surfaces_pta_root_sliced_ohos_lifecycle_and_any_param_from_summaries() {
    // 1. Build a 513-function .abc (`func_main_0` + 512 unreferenced helpers)
    // so whole-module adaptive Rung-2 PTA (`#98`) runs across the entire module
    // (`pta_root_sliced == false`), while also exercising `ohos_lifecycle = false`
    // and `any_param_from:1` summary flows.
    let mut b = Builder::new();
    b.set_api(12, "");
    let cls = b.add_global_class();
    let proto = b.create_proto(Type::Void, &[]);
    let placeholder = EntityId(u16::MAX as u32);

    // `func_main_0() { let r = pick_tail("safe", TAINT); print(r); }`
    let (main_code, main_offsets) = erek_abc_isa::encode(&[
        Bytecode::Tryldglobalbyname(Imm(0), placeholder), // 0: acc = pick_tail
        Bytecode::Sta(Reg(0)),                            // 1: v0 = pick_tail
        Bytecode::LdaStr(placeholder),                    // 2: acc = "safe"
        Bytecode::Sta(Reg(1)),                            // 3: v1 = "safe" (arg 0)
        Bytecode::Tryldglobalbyname(Imm(1), placeholder), // 4: acc = TAINT
        Bytecode::Sta(Reg(2)),                            // 5: v2 = tainted (arg 1)
        Bytecode::Lda(Reg(0)),                            // 6: acc = pick_tail
        Bytecode::Callargs2(Imm(2), Reg(1), Reg(2)),      // 7: acc = pick_tail(v1, v2)
        Bytecode::Sta(Reg(3)),                            // 8: v3 = r
        Bytecode::Tryldglobalbyname(Imm(3), placeholder), // 9: acc = print
        Bytecode::Sta(Reg(4)),                            // 10: v4 = print
        Bytecode::Lda(Reg(4)),                            // 11: acc = print
        Bytecode::Callarg1(Imm(4), Reg(3)),               // 12: print(r)
        Bytecode::Returnundefined,                        // 13
    ])
    .unwrap();
    let main = b.class_add_method(
        cls,
        "func_main_0",
        proto,
        AccessFlags::STATIC,
        &main_code,
        6,
        3,
    );
    let s_pick = b.add_string("pick_tail");
    let s_safe = b.add_string("safe");
    let s_taint = b.add_string("TAINT");
    let s_print = b.add_string("print");
    b.relocate_code_id(main, main_offsets[0], 0, CodeEntity::String(s_pick))
        .unwrap();
    b.relocate_code_id(main, main_offsets[2], 0, CodeEntity::String(s_safe))
        .unwrap();
    b.relocate_code_id(main, main_offsets[4], 0, CodeEntity::String(s_taint))
        .unwrap();
    b.relocate_code_id(main, main_offsets[9], 0, CodeEntity::String(s_print))
        .unwrap();

    let (noop, _) = erek_abc_isa::encode(&[Bytecode::Returnundefined]).unwrap();
    for idx in 0..512 {
        b.class_add_method(
            cls,
            &format!("dead_helper_{idx}"),
            proto,
            AccessFlags::STATIC,
            &noop,
            1,
            3,
        );
    }
    b.deduplicate();
    let large_abc = b.finalize().expect("513-fn abc must finalize");

    // `any_param_from:1` propagates arg 1 (`TAINT`) -> `return`, with `native_identity = false`
    // and `ohos_lifecycle = false`.
    let cfg_hit = format!(
        "native_identity = false\nbuiltin_summaries = false\nohos_lifecycle = false\n\
         {TAINT_TO_PRINT}\n\
         [[extra_summaries]]\n\
         name = \"pick_tail\"\n\
         flows = [ {{ from = \"any_param_from:1\", to = \"return\" }} ]\n"
    );
    let rep = run(&large_abc, &cfg_hit);
    assert!(
        !rep.pta_root_sliced,
        "whole-module adaptive Rung-2 PTA (#98) must report pta_root_sliced == false"
    );
    assert!(!rep.config.ohos_lifecycle);
    assert_eq!(rep.hits.len(), 1, "{rep:?}");

    let text = taint::render_text(&rep);
    assert!(text.contains("pta root sliced: false\n"), "{text}");

    let json: serde_json::Value =
        serde_json::from_str(&taint::render(&[rep], true).unwrap()).unwrap();
    assert_eq!(json["pta_root_sliced"], false);
    assert_eq!(json["config"]["ohos_lifecycle"], false);

    // Starting at index 2 (`any_param_from:2`) skips arg 1 (`TAINT`), yielding 0 hits.
    let cfg_miss = cfg_hit.replace("any_param_from:1", "any_param_from:2");
    let rep_miss = run(&large_abc, &cfg_miss);
    assert!(!rep_miss.pta_root_sliced);
    assert_eq!(rep_miss.hits.len(), 0, "{rep_miss:?}");
}

/// `#74` CLI regression test: an OpenHarmony `UIAbility` `.abc` whose string
/// pool does NOT contain `"context"` (nor `"__erek_ohos_harness__"`) renders
/// `.context` and `__erek_ohos_harness__` cleanly — never `<sym N>` or
/// `<unnamed>` — under `erek taint --preset ohos`.
#[test]
fn issue74_ability_without_context_string_renders_dot_context_never_sym_placeholder() {
    use erek_abc_file::ModuleRecordDef;

    let placeholder = EntityId(u16::MAX as u32);
    let mut b = Builder::new();
    b.set_api(12, "");
    let cls = b.add_global_class();
    b.class_set_source_lang(cls, SourceLang::EcmaScript);

    // Import `@ohos.hilog` so `@ohos.hilog.info` from `--preset ohos` acts as sink.
    let es_rec = b.add_class("L_ESModuleRecord;");
    let es_field = b.class_add_field(es_rec, "entry", Type::U32, AccessFlags::PUBLIC);
    let req_hl = b.add_string("@ohos.hilog");
    let s_hl = b.add_string("hilog");
    let s_def = b.add_string("default");
    let mod_lit = b.add_literal_array("entry_mod");
    b.literal_array_add_module_data(
        mod_lit,
        &[req_hl],
        &[ModuleRecordDef::RegularImport {
            local_name: s_hl,
            import_name: s_def,
            module_request_idx: 0,
        }],
    )
    .unwrap();
    b.field_set_value_literalarray(es_field, mod_lit).unwrap();

    let proto = b.create_proto(Type::Void, &[]);

    // Constructor `EntryAbility(func, new.target, this)`: returns `this` (`Reg(2)`).
    let (ctor_code, _) = erek_abc_isa::encode(&[Bytecode::Lda(Reg(2)), Bytecode::Return]).unwrap();
    let ctor = b.class_add_method(
        cls,
        "EntryAbility",
        proto,
        AccessFlags::STATIC,
        &ctor_code,
        0,
        3,
    );

    // `onCreate(func, new.target, this, want, launchParam)`:
    // `num_vregs = 6, num_args = 5` => `Reg(8)` = `this`, `Reg(9)` = `want`.
    // Logs BOTH `this` (whose `.context` field is populated by `__erek_ohos_harness__`)
    // and `want` via `hilog.info(0, "TAG", ...)` WITHOUT mentioning `"context"`!
    let (oc_code, oc_offsets) = erek_abc_isa::encode(&[
        Bytecode::Ldexternalmodulevar(Imm(0)),      // 0: acc = hilog
        Bytecode::Sta(Reg(0)),                      // 1: v0 = hilog
        Bytecode::Ldobjbyname(Imm(0), placeholder), // 2: acc = hilog.info
        Bytecode::Sta(Reg(1)),                      // 3: v1 = info
        Bytecode::Ldai(Imm(0)),                     // 4: domain = 0
        Bytecode::Sta(Reg(2)),                      // 5: v2 = 0
        Bytecode::LdaStr(placeholder),              // 6: acc = "TAG"
        Bytecode::Sta(Reg(3)),                      // 7: v3 = "TAG"
        Bytecode::Lda(Reg(1)),                      // 8: acc = info
        Bytecode::Callthis3(Imm(2), Reg(0), Reg(2), Reg(3), Reg(8)), // 9: hilog.info(0, "TAG", this)
        Bytecode::Lda(Reg(1)),                                       // 10: acc = info
        Bytecode::Callthis3(Imm(4), Reg(0), Reg(2), Reg(3), Reg(9)), // 11: hilog.info(0, "TAG", want)
        Bytecode::Returnundefined,                                   // 12
    ])
    .unwrap();
    let on_create = b.class_add_method(cls, "onCreate", proto, AccessFlags::STATIC, &oc_code, 6, 5);
    let s_info = b.add_string("info");
    let s_tag = b.add_string("TAG");
    b.relocate_code_id(on_create, oc_offsets[2], 0, CodeEntity::String(s_info))
        .unwrap();
    b.relocate_code_id(on_create, oc_offsets[6], 0, CodeEntity::String(s_tag))
        .unwrap();

    // Class member buffer `[ "onCreate", on_create, affiliate=2, count=1 ]`.
    let members_lit = b.add_literal_array("ability_members");
    let s_oc = b.add_string("onCreate");
    b.literal_array_add_string(members_lit, s_oc);
    b.literal_array_add_method(members_lit, on_create);
    b.literal_array_add_method_affiliate(members_lit, 2);
    b.literal_array_add_integer(members_lit, 1);

    // `func_main_0`: `class EntryAbility extends UIAbility { onCreate(...) { ... } }`
    let (main_code, main_offsets) = erek_abc_isa::encode(&[
        Bytecode::Tryldglobalbyname(Imm(0), placeholder), // 0: acc = UIAbility
        Bytecode::Sta(Reg(0)),                            // 1: v0 = UIAbility
        Bytecode::Defineclasswithbuffer(Imm(1), placeholder, placeholder, Imm(0), Reg(0)), // 2
        Bytecode::Returnundefined,                        // 3
    ])
    .unwrap();
    let main = b.class_add_method(
        cls,
        "func_main_0",
        proto,
        AccessFlags::STATIC,
        &main_code,
        2,
        3,
    );
    let s_uiab = b.add_string("UIAbility");
    b.relocate_code_id(main, main_offsets[0], 0, CodeEntity::String(s_uiab))
        .unwrap();
    b.relocate_code_id(main, main_offsets[2], 0, CodeEntity::Method(ctor))
        .unwrap();
    b.relocate_code_id(
        main,
        main_offsets[2],
        1,
        CodeEntity::LiteralArray(members_lit),
    )
    .unwrap();

    b.deduplicate();
    let ability_abc = b.finalize().expect("ability fixture must finalize");

    // Precondition: `"context"` is NOT present anywhere in the `.abc` string pool!
    let decoded = erek_abc_file::decode(&ability_abc).expect("decode ability fixture");
    assert_eq!(
        decoded.strings.get("context"),
        None,
        "fixture must not contain \"context\" in user strings"
    );

    let dir = common::tempdir("issue74-ability-context");
    let abc_path = dir.join("ability.abc");
    std::fs::write(&abc_path, &ability_abc).unwrap();

    // 1. Pure `--preset ohos` subprocess run: `want` hit resolves cleanly on `onCreate`
    //    and emits zero `<sym N>` placeholders.
    let want_out = std::process::Command::new(env!("CARGO_BIN_EXE_erek"))
        .args(["taint", abc_path.to_str().unwrap(), "--preset", "ohos"])
        .output()
        .expect("spawn erek taint --preset ohos");
    assert!(
        want_out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&want_out.stderr)
    );
    let want_stdout = String::from_utf8(want_out.stdout).expect("utf8 stdout");
    assert!(want_stdout.contains("@ohos.hilog.info"), "{want_stdout}");
    assert!(want_stdout.contains("onCreate"), "{want_stdout}");
    assert!(!want_stdout.contains("<sym "), "{want_stdout}");
    assert!(!want_stdout.contains("<unnamed>"), "{want_stdout}");

    // 2. `--preset ohos` + `OHOS_CONTEXT_GLOBAL` source: `this` carries `.context`
    //    interned solely by `PreparedModule::owned`'s lifecycle harness, and the CLI
    //    renders `.context` (never `<sym N>`) in both text and `--json` modes!
    let ctx_cfg_path = dir.join("ctx.toml");
    std::fs::write(
        &ctx_cfg_path,
        format!(
            "[[sources]]\nkind = \"global_load\"\nname = {:?}\n",
            erek_model_ohos::OHOS_CONTEXT_GLOBAL,
        ),
    )
    .unwrap();

    for json_flag in [false, true] {
        let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_erek"));
        cmd.args([
            "taint",
            abc_path.to_str().unwrap(),
            "--preset",
            "ohos",
            "--config",
            ctx_cfg_path.to_str().unwrap(),
        ]);
        if json_flag {
            cmd.arg("--json");
        }
        let out = cmd.output().expect("spawn erek taint");
        assert!(
            out.status.success(),
            "json={json_flag}, stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8(out.stdout).expect("utf8 stdout");
        assert!(
            stdout.contains(".context"),
            "expected rendered `.context` field in json={json_flag}:\n{stdout}"
        );
        assert!(
            !stdout.contains("<sym "),
            "must never render `<sym N>` in json={json_flag}:\n{stdout}"
        );
    }
}

// ---- `--ifds-budget` & `ifds_step_budget` (#99) ----

#[test]
fn taint_ifds_step_budget_toml_and_cli_surface_loud_cap_telemetry() {
    let abc = pta_taint_abc();

    // 1. Uncapped run: `ifds_capped == false`, `ifds_step_budget == None`,
    //    `ifds steps:      <N>\n` without the CAPPED banner, and 1 sink hit.
    let uncapped = run(&abc, TAINT_TO_PRINT);
    assert!(!uncapped.ifds_capped, "{uncapped:?}");
    assert!(uncapped.ifds_steps > 1, "{uncapped:?}");
    assert_eq!(uncapped.config.ifds_step_budget, None);
    assert_eq!(uncapped.hits.len(), 1);
    let uncapped_text = taint::render_text(&uncapped);
    assert!(!uncapped_text.contains("ifds budget:"), "{uncapped_text}");
    assert!(
        uncapped_text.contains(&format!("ifds steps:      {}\n", uncapped.ifds_steps)),
        "{uncapped_text}"
    );
    assert!(!uncapped_text.contains("CAPPED"), "{uncapped_text}");
    let uncapped_json: serde_json::Value =
        serde_json::from_str(&taint::render(std::slice::from_ref(&uncapped), true).unwrap())
            .unwrap();
    assert_eq!(uncapped_json["ifds_steps"], uncapped.ifds_steps);
    assert_eq!(uncapped_json["ifds_capped"], false);
    assert!(uncapped_json["config"].get("ifds_step_budget").is_none());

    // 2. TOML `ifds_step_budget = 1`: `ifds_capped == true`, `ifds_steps == 1`,
    //    loud `(CAPPED — incomplete under-approximation)` banner in text, and JSON fields.
    let capped = run(&abc, &format!("ifds_step_budget = 1\n{TAINT_TO_PRINT}"));
    assert!(capped.ifds_capped, "{capped:?}");
    assert_eq!(capped.ifds_steps, 1);
    assert_eq!(capped.config.ifds_step_budget, Some(1));
    assert_eq!(capped.hits.len(), 0, "1 IFDS step stops before sink");
    let capped_text = taint::render_text(&capped);
    assert!(
        capped_text.contains("ifds budget:     1\n"),
        "{capped_text}"
    );
    assert!(
        capped_text.contains("ifds steps:      1 (CAPPED — incomplete under-approximation)\n"),
        "{capped_text}"
    );
    let capped_json: serde_json::Value =
        serde_json::from_str(&taint::render(&[capped], true).unwrap()).unwrap();
    assert_eq!(capped_json["config"]["ifds_step_budget"], 1);
    assert_eq!(capped_json["ifds_steps"], 1);
    assert_eq!(capped_json["ifds_capped"], true);

    // 3. Ordering check when BOTH `pta_step_budget` and `ifds_step_budget` are set:
    //    `ifds budget:` appears immediately after `pta budget:`.
    let both = run(
        &abc,
        &format!("pta_step_budget = 100000\nifds_step_budget = 1\n{TAINT_TO_PRINT}"),
    );
    let both_text = taint::render_text(&both);
    assert!(
        both_text.contains("pta budget:      100000\nifds budget:     1\n"),
        "{both_text}"
    );

    // 4. End-to-end CLI `--ifds-budget 1` subprocess (text + `--json` + override over TOML):
    let dir = common::tempdir("taint-ifds-budget-cli");
    let abc_path = dir.join("pta_taint.abc");
    std::fs::write(&abc_path, &abc).unwrap();
    let cfg_path = dir.join("taint.toml");
    std::fs::write(&cfg_path, TAINT_TO_PRINT).unwrap();

    let cli_text_out = std::process::Command::new(env!("CARGO_BIN_EXE_erek"))
        .args([
            "taint",
            abc_path.to_str().unwrap(),
            "--config",
            cfg_path.to_str().unwrap(),
            "--ifds-budget",
            "1",
        ])
        .output()
        .expect("spawn erek taint --ifds-budget 1");
    assert!(
        cli_text_out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&cli_text_out.stderr)
    );
    let cli_text = String::from_utf8(cli_text_out.stdout).expect("utf8 stdout");
    assert!(cli_text.contains("ifds budget:     1\n"), "{cli_text}");
    assert!(
        cli_text.contains("ifds steps:      1 (CAPPED — incomplete under-approximation)\n"),
        "{cli_text}"
    );

    let cli_json_out = std::process::Command::new(env!("CARGO_BIN_EXE_erek"))
        .args([
            "taint",
            abc_path.to_str().unwrap(),
            "--config",
            cfg_path.to_str().unwrap(),
            "--ifds-budget",
            "1",
            "--json",
        ])
        .output()
        .expect("spawn erek taint --ifds-budget 1 --json");
    assert!(
        cli_json_out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&cli_json_out.stderr)
    );
    let cli_json: serde_json::Value =
        serde_json::from_slice(&cli_json_out.stdout).expect("valid json stdout");
    assert_eq!(cli_json["config"]["ifds_step_budget"], 1);
    assert_eq!(cli_json["ifds_steps"], 1);
    assert_eq!(cli_json["ifds_capped"], true);
}

#[test]
fn custom_config_without_preset_attaches_ohos_model_and_links_ohmurl_modules() {
    use erek_abc_file::ModuleRecordDef;

    let placeholder = EntityId(u16::MAX as u32);

    // Module 1 (`shared/ets/sec`): imports `pasteboard` from `@kit.BasicServicesKit`
    // (which resolves `@ohos.pasteboard.getSystemPasteboard` only when `OhosPlatformModel`
    // is attached) and exports its return value in slot 0.
    let shared_abc = {
        let mut b = Builder::new();
        b.set_api(12, "");
        let cls = b.add_class("Lcom/example/app/shared/ets/sec;");
        b.class_set_source_lang(cls, SourceLang::EcmaScript);
        let es_field = b.class_add_field(
            cls,
            "moduleRecordIdx",
            Type::U32,
            AccessFlags::PUBLIC | AccessFlags::STATIC,
        );
        let req_kit = b.add_string("@kit.BasicServicesKit");
        let s_pb = b.add_string("pasteboard");
        let s_get = b.add_string("getSystemPasteboard");
        let s_tok = b.add_string("tok");
        let lit = b.add_literal_array("shared_mod");
        b.literal_array_add_module_data(
            lit,
            &[req_kit],
            &[
                ModuleRecordDef::RegularImport {
                    local_name: s_pb,
                    import_name: s_pb,
                    module_request_idx: 0,
                },
                ModuleRecordDef::LocalExport {
                    local_name: s_tok,
                    export_name: s_tok,
                },
            ],
        )
        .unwrap();
        b.field_set_value_literalarray(es_field, lit).unwrap();
        let proto = b.create_proto(Type::Void, &[]);
        let (code, offsets) = erek_abc_isa::encode(&[
            Bytecode::Ldexternalmodulevar(Imm(0)), // 0: acc = pasteboard
            Bytecode::Sta(Reg(0)),                 // 1: v0 = pasteboard
            Bytecode::Ldobjbyname(Imm(0), placeholder), // 2: acc = pasteboard.getSystemPasteboard
            Bytecode::Callthis0(Imm(2), Reg(0)),   // 3: acc = pasteboard.getSystemPasteboard()
            Bytecode::Stmodulevar(Imm(0)),         // 4: export tok = acc
            Bytecode::Sta(Reg(1)),                 // 5: v1 = tok
            Bytecode::Tryldglobalbyname(Imm(4), placeholder), // 6: acc = print
            Bytecode::Callarg1(Imm(5), Reg(1)),    // 7: print(tok)
            Bytecode::Returnundefined,             // 8
        ])
        .unwrap();
        let main = b.class_add_method(cls, "func_main_0", proto, AccessFlags::STATIC, &code, 3, 3);
        let s_print = b.add_string("print");
        b.relocate_code_id(main, offsets[2], 0, CodeEntity::String(s_get))
            .unwrap();
        b.relocate_code_id(main, offsets[6], 0, CodeEntity::String(s_print))
            .unwrap();
        b.deduplicate();
        b.finalize().unwrap()
    };

    // Module 2 (`entry/ets/index`): imports `tok` via OhmUrl
    // `@bundle:com.example.app/shared/ets/sec` and passes it to `sinkPrint(tok)`.
    let entry_abc = {
        let mut b = Builder::new();
        b.set_api(12, "");
        let cls = b.add_class("Lcom/example/app/entry/ets/index;");
        b.class_set_source_lang(cls, SourceLang::EcmaScript);
        let es_field = b.class_add_field(
            cls,
            "moduleRecordIdx",
            Type::U32,
            AccessFlags::PUBLIC | AccessFlags::STATIC,
        );
        let req_ohm = b.add_string("@bundle:com.example.app/shared/ets/sec");
        let s_tok = b.add_string("tok");
        let lit = b.add_literal_array("entry_mod");
        b.literal_array_add_module_data(
            lit,
            &[req_ohm],
            &[ModuleRecordDef::RegularImport {
                local_name: s_tok,
                import_name: s_tok,
                module_request_idx: 0,
            }],
        )
        .unwrap();
        b.field_set_value_literalarray(es_field, lit).unwrap();
        let proto = b.create_proto(Type::Void, &[]);
        let (code, offsets) = erek_abc_isa::encode(&[
            Bytecode::Ldexternalmodulevar(Imm(0)), // 0: acc = tok
            Bytecode::Sta(Reg(0)),                 // 1: v0 = tok
            Bytecode::Tryldglobalbyname(Imm(0), placeholder), // 2: acc = sinkPrint
            Bytecode::Callarg1(Imm(1), Reg(0)),    // 3: sinkPrint(tok)
            Bytecode::Returnundefined,             // 4
        ])
        .unwrap();
        let main = b.class_add_method(cls, "func_main_0", proto, AccessFlags::STATIC, &code, 2, 3);
        let s_sink = b.add_string("sinkPrint");
        b.relocate_code_id(main, offsets[2], 0, CodeEntity::String(s_sink))
            .unwrap();
        b.deduplicate();
        b.finalize().unwrap()
    };

    // Custom config WITHOUT `preset = "ohos"`: `@kit.BasicServicesKit` -> `@ohos.pasteboard.*`
    // must still resolve in single-module and OhmUrl-linked runs!
    let custom_cfg = taint_config::parse(
        r#"
        [[sources]]
        kind = "call_return"
        name = "@ohos.pasteboard.getSystemPasteboard"
        [[sinks]]
        kind = "call"
        name = "print"
        [[sinks]]
        kind = "call"
        name = "sinkPrint"
        "#,
    )
    .unwrap();
    assert!(
        custom_cfg.platform_model.is_none(),
        "parsed config without preset starts with platform_model == None"
    );

    let shared_mod = input::InputModule {
        name: "shared".to_string(),
        kind: erek_pkg::BytecodeKind::Abc,
        abc: shared_abc.into(),
        module_json: None,
        provenance: "shared.abc".to_string(),
    };
    let single_rep = taint::report(&shared_mod, &custom_cfg).unwrap();
    assert_eq!(single_rep.hits.len(), 1, "{single_rep:?}");
    assert_eq!(single_rep.hits[0].sink, "print");
    assert!(single_rep.config.ohos_lifecycle);

    let entry_mod = input::InputModule {
        name: "entry".to_string(),
        kind: erek_pkg::BytecodeKind::Abc,
        abc: entry_abc.into(),
        module_json: None,
        provenance: "entry.abc".to_string(),
    };
    let linked_rep = taint::report_linked(&[shared_mod, entry_mod], &custom_cfg).unwrap();
    assert_eq!(
        linked_rep.hits.len(),
        2,
        "expected both print and OhmUrl-linked sinkPrint hits: {linked_rep:?}"
    );
    assert!(linked_rep.hits.iter().any(|h| h.sink == "sinkPrint"));
}
