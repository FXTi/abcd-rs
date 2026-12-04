//! Bidirectional live differential oracle against Meta's official `hermesc`, `hbcdump`, and
//! `hermes` VM across all 5 CLIs (`v84`, `v89`, `v96`, `v98`, `v99`) (`#110`, `#111`, `#122`).
//! (Full `7,706`-fixture offline `.hbc` decode/footer/disassembly parity runs in `corpus_offline.rs`.)

use std::fs;
use std::process::Command;

use erek_hbc_file::{
    DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID, DebugFileRegion, DebugSourceLocation,
    FunctionDebugOffsets, FunctionId, FunctionSourceLocations, FunctionSpec, HbcBuilder,
    HbcDebugInfo, HbcFile, HbcOp, HbcString, HbcVersion, Label, LabelExceptionHandler, Reg,
    ShapeId, SldValue, V1_PROPERTY_CACHING_DISABLED, call_arg_reg_for, call_this_reg_for,
    disassemble_hbc,
};

use crate::{hermes_cli_root, require_fixtures_strict};

#[test]
#[ignore = "requires hydrated exports/hermes-cli/{v84,v89,v96,v98,v99} (./scripts/fetch-corpus.sh hbc-all)"]
fn bidirectional_live_hermes_cli_and_vm_execution_oracle() {
    let root = hermes_cli_root();
    if !root.join("v99/hermes").is_file() {
        assert!(
            !require_fixtures_strict(),
            "missing Hermes CLI under {} while EREK_REQUIRE_FIXTURES=1",
            root.display()
        );
        return;
    }
    let scratch = std::env::temp_dir().join(format!("erek_hbc_oracle_{}", std::process::id()));
    let _ = fs::remove_dir_all(&scratch);
    fs::create_dir_all(&scratch).unwrap();

    // -------------------------------------------------------------------------
    // Part 2: Direction A — Compile complex JS with all 5 real `hermesc` CLIs -> `HbcFile::decode`
    // -------------------------------------------------------------------------
    let params_130: String = (0..130)
        .map(|i| format!("p{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    for (dir_name, ver, has_bi) in [
        ("v84", HbcVersion::V84, false),
        ("v89", HbcVersion::V89, true),
        ("v96", HbcVersion::V96, true),
        ("v98", HbcVersion::V98, true),
        ("v99", HbcVersion::V99, true),
    ] {
        let hermesc = root.join(dir_name).join("hermesc");
        assert!(hermesc.exists(), "missing {}", hermesc.display());
        let bi_expr = if has_bi {
            "0x123456789abcdef0123456789abcdef0n"
        } else {
            "999"
        };
        let v1_extras = if ver.is_v1() {
            r#"
class Vault {
  #secret = 42;
  check(tag) {
    switch (tag) {
      case "alpha": return this.#secret;
      case "beta": return {x: undefined, y: 10};
      case "gamma": return {x: 1, y: 2};
      case "delta": return 99;
      default: return 0;
    }
  }
}
function* genFn(n) { yield n + 1; }
async function asyncFn(v) { return v; }
"#
        } else {
            ""
        };
        let long_lit = "L".repeat(280);
        let js_src = format!(
            r#"
"use strict";
{v1_extras}
function big({params_130}) {{
  let localSym = p0 + p129;
  try {{
    switch (p0) {{
      case 0: return [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20];
      case 1: return {{a: 1, b: "中文\uD800", c: "{long_lit}"}};
      case 2: return /^(foo|bar)+[0-9]{{1,3}}$/gi;
      case 3: return 33;
      case 4: return 44;
      case 5: return 55;
      default: return {bi_expr};
    }}
  }} catch (err) {{
    return localSym;
  }}
}}
print(big(3, 7));
"#
        );
        let js_path = scratch.join(format!("src_{dir_name}.js"));
        let hbc_path = scratch.join(format!("src_{dir_name}.hbc"));
        fs::write(&js_path, js_src).unwrap();

        for opt_flag in ["-O0", "-O"] {
            let status = Command::new(&hermesc)
                .args(["-emit-binary", opt_flag, "-g", "-out"])
                .arg(&hbc_path)
                .arg(&js_path)
                .status()
                .unwrap();
            assert!(status.success(), "{dir_name} hermesc {opt_flag} failed");

            let raw = fs::read(&hbc_path).unwrap();
            let file = HbcFile::decode(&raw).expect("Strict decode of real hermesc output");
            assert_eq!(file.version, ver);
            assert!(
                file.functions
                    .iter()
                    .any(|f| f.flags.overflowed && f.param_count_incl_this == 131)
            );
            assert!(file.header.overflow_string_count >= 1);
            assert!(!file.regexps.is_empty());
            assert!(file.debug_info.is_some());
            let hasm = disassemble_hbc(&file);
            assert!(hasm.contains("RegExp Bytecodes:"));
            if ver.is_v1() && opt_flag == "-O" {
                assert!(!file.obj_shape_table.is_empty());
                assert!(hasm.contains("Object Shape Table:"));
            }
        }
    }

    // -------------------------------------------------------------------------
    // Part 3: Direction B (Legacy `v84`, `v89`, `v96`) — `HbcBuilder` -> `hbcdump` + `hermes` VM
    // -------------------------------------------------------------------------
    for (dir_name, ver) in [
        ("v84", HbcVersion::V84),
        ("v89", HbcVersion::V89),
        ("v96", HbcVersion::V96),
    ] {
        let hbcdump = root.join(dir_name).join("hbcdump");
        let hermes_vm = root.join(dir_name).join("hermes");

        let mut b = HbcBuilder::new(ver);
        let s_global = b.add_string("global");
        let s_helper = b.add_string("compute");
        let s_utf16 = b.add_string("ok_中文");
        let id_print = b.add_identifier("print");
        let s_caught = b.add_string("caught_ok");
        let helper_id = FunctionId(1);

        let global_ops = vec![
            HbcOp::GetGlobalObject { dst: Reg(0) },
            HbcOp::TryGetById {
                dst: Reg(1),
                obj: Reg(0),
                cache_idx: 1,
                name_id: id_print,
            },
            HbcOp::LoadConstUndefined { dst: Reg(2) },
            HbcOp::Mov {
                dst: Reg(6),
                src: Reg(2),
            },
            HbcOp::LoadConstInt {
                dst: Reg(5),
                value: 1,
            },
            HbcOp::CallDirect {
                dst: Reg(3),
                argc: 2,
                func_id: helper_id,
            },
            HbcOp::LoadConstString {
                dst: Reg(4),
                str_id: s_utf16,
            },
            HbcOp::Call3 {
                dst: Reg(0),
                callee: Reg(1),
                arg0: Reg(2),
                arg1: Reg(3),
                arg2: Reg(4),
            },
            HbcOp::Ret { value: Reg(0) },
        ];
        let mut g_spec = FunctionSpec::new(s_global, 1, 13, global_ops);
        g_spec.highest_read_cache_index = 1;
        b.add_function(g_spec);

        let helper_ops = vec![
            HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 1,
            },
            HbcOp::SwitchImm {
                val: Reg(0),
                table_offset: 0,
                default_target: Label(6),
                min: 0,
                max: 1,
                cases: vec![(0, Label(2)), (1, Label(4))],
            },
            HbcOp::LoadConstInt {
                dst: Reg(1),
                value: 100,
            },
            HbcOp::Ret { value: Reg(1) },
            HbcOp::LoadConstString {
                dst: Reg(1),
                str_id: s_caught,
            },
            HbcOp::Throw { value: Reg(1) },
            HbcOp::LoadConstInt {
                dst: Reg(1),
                value: 42,
            },
            HbcOp::Ret { value: Reg(1) },
            HbcOp::Catch { dst: Reg(2) },
            HbcOp::Ret { value: Reg(2) },
        ];
        let mut h_spec = FunctionSpec::new(s_helper, 132, 4, helper_ops);
        h_spec.label_exception_handlers.push(LabelExceptionHandler {
            start: Label(0),
            end: Label(8),
            target: Label(8),
        });
        b.add_function(h_spec);

        let built_bytes = b.build().unwrap();
        let out_hbc = scratch.join(format!("built_{dir_name}.hbc"));
        fs::write(&out_hbc, &built_bytes).unwrap();

        let dump_out = Command::new(&hbcdump)
            .args(["-pretty-disassemble", "-c", "disassemble;quit"])
            .arg(&out_hbc)
            .output()
            .unwrap();
        assert!(
            dump_out.status.success(),
            "{dir_name} hbcdump rejected HbcBuilder output: {}",
            String::from_utf8_lossy(&dump_out.stderr)
        );

        let vm_out = Command::new(&hermes_vm).arg(&out_hbc).output().unwrap();
        if ver != HbcVersion::V84 {
            assert!(
                vm_out.status.success(),
                "{dir_name} hermes VM failed executing HbcBuilder output: {}",
                String::from_utf8_lossy(&vm_out.stderr)
            );
        }
        assert!(
            vm_out.stderr.is_empty(),
            "{dir_name} hermes VM stderr: {}",
            String::from_utf8_lossy(&vm_out.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&vm_out.stdout).trim(),
            "caught_ok ok_中文",
            "{dir_name} hermes VM stdout mismatch"
        );
    }

    // -------------------------------------------------------------------------
    // Part 4: Direction B (Hermes V1 `v98` & canonical `v99`) — `HbcBuilder` -> live `hbcdump` + `hermes -b` VM!
    // Exercises:
    // - Deduplicated `ShapeTable` + `NewObjectWithBufferV98` (including `SldValue::Undefined`)
    // - `NewArrayWithBuffer` (`literalValueBuffer`)
    // - Cached (`cache_idx: 0`) & uncached (`V1_PROPERTY_CACHING_DISABLED = 0xFF`) `GetById`
    // - Lexical environments & closures (`CreateTopLevelEnvironment`, `CreateClosure`, `GetParentEnvironment`, `LoadFromEnvironment`)
    // - `UIntSwitchImm` jump table + multi-function `StringSwitchImm` (`table_id` normalization & `numStringSwitchImms`)
    // - `37B` (`v98`) / `36B` (`v99`) overflow `FunctionHeader` with `Try/Catch` exception table
    // - `BigInt` arithmetic + V1 `DebugInfo` (`16B` header + 4-header SLEB128 `sourceLocations`)
    // -------------------------------------------------------------------------
    for (dir_name, ver) in [("v98", HbcVersion::V98), ("v99", HbcVersion::V99)] {
        let hbcdump = root.join(dir_name).join("hbcdump");
        let hermes_vm = root.join(dir_name).join("hermes");
        assert!(hbcdump.exists(), "missing {}", hbcdump.display());
        assert!(hermes_vm.exists(), "missing {}", hermes_vm.display());

        let mut b = HbcBuilder::new(ver);
        let s_global = b.add_string("global");
        let s_closure = b.add_string("closureSwitch");
        let s_try_fn = b.add_string("uintSwitchAndCatch");
        let s_alpha = b.add_string("alpha");
        let s_beta = b.add_string("beta");
        let s_caught = b.add_string("caught_v1");
        let id_print = b.add_identifier("print");
        let id_val = b.add_identifier("val");
        let id_opt = b.add_identifier("opt");

        // Two V1 object literals sharing deduplicated `ShapeId(0)` (`[val, opt]`):
        let keys = [SldValue::String(id_val), SldValue::String(id_opt)];
        let (sh0, obj_val_off0) = b
            .add_v1_object_literal(&keys, &[SldValue::Integer(77), SldValue::Undefined])
            .unwrap();
        let (sh0_dup, obj_val_off1) = b
            .add_v1_object_literal(&keys, &[SldValue::Integer(88), SldValue::Integer(1)])
            .unwrap();
        assert_eq!(sh0, ShapeId(0));
        assert_eq!(sh0_dup, ShapeId(0));

        let (arr_off, arr_cnt) = b
            .add_array_literal(&[
                SldValue::Integer(10),
                SldValue::Integer(20),
                SldValue::Integer(30),
            ])
            .unwrap();
        let bi_100 = b.add_bigint(100).unwrap();
        let bi_23 = b.add_bigint(23).unwrap();

        // Frame size = 20 for `global`:
        // V1 reserves 7 caller extra regs at frame end (`r13..r19`):
        // - `this` = `call_this_reg_for(ver, 20)` = `r12`
        // - `arg1` = `call_arg_reg_for(ver, 20, 1)` = `r11`
        // - `arg2..arg6` = `r10, r9, r8, r7, r6`!
        let frame_sz = 20u32;
        let r_this = call_this_reg_for(ver, frame_sz).unwrap();
        let r_arg1 = call_arg_reg_for(ver, frame_sz, 1).unwrap();
        let r_arg2 = call_arg_reg_for(ver, frame_sz, 2).unwrap();
        let r_arg3 = call_arg_reg_for(ver, frame_sz, 3).unwrap();
        let r_arg4 = call_arg_reg_for(ver, frame_sz, 4).unwrap();
        let r_arg5 = call_arg_reg_for(ver, frame_sz, 5).unwrap();
        let r_arg6 = call_arg_reg_for(ver, frame_sz, 6).unwrap();

        let global_ops = vec![
            // r0 = globalThis, r1 = print, r2 = undefined
            HbcOp::GetGlobalObject { dst: Reg(0) },
            HbcOp::TryGetById {
                dst: Reg(1),
                obj: Reg(0),
                cache_idx: 0,
                name_id: id_print,
            },
            HbcOp::LoadConstUndefined { dst: Reg(2) },
            // Create top-level env with slot[0] = 500, create closure fn1, call fn1("beta") -> r3 = 520
            HbcOp::CreateTopLevelEnvironment {
                dst: Reg(3),
                size: 1,
            },
            HbcOp::LoadConstInt {
                dst: Reg(4),
                value: 500,
            },
            HbcOp::StoreToEnvironment {
                env: Reg(3),
                slot: 0,
                value: Reg(4),
            },
            HbcOp::CreateClosure {
                dst: Reg(4),
                env: Reg(3),
                func_id: FunctionId(1),
            },
            HbcOp::LoadConstString {
                dst: Reg(5),
                str_id: s_beta,
            },
            HbcOp::Call2 {
                dst: Reg(3),
                callee: Reg(4),
                arg0: Reg(2),
                arg1: Reg(5),
            },
            // Call fn2(1) via `CreateClosure` + `Call` using V1 7-extra-reg StackFrameLayout -> r4 = "caught_v1"
            HbcOp::CreateClosure {
                dst: Reg(4),
                env: Reg(3),
                func_id: FunctionId(2),
            },
            HbcOp::Mov {
                dst: r_this,
                src: Reg(2),
            },
            HbcOp::LoadConstInt {
                dst: r_arg1,
                value: 1,
            },
            HbcOp::Call {
                dst: Reg(4),
                callee: Reg(4),
                argc: 2,
            },
            // Allocate V1 shape object 0 (`{val: 77, opt: undefined}`) & shape object 1 (`{val: 88, opt: 1}`)
            HbcOp::NewObjectWithBufferV98 {
                dst: Reg(5),
                shape_id: sh0_dup,
                val_buf_idx: obj_val_off1,
            },
            HbcOp::NewObjectWithBufferV98 {
                dst: Reg(5),
                shape_id: sh0,
                val_buf_idx: obj_val_off0,
            },
            // Cached read (`cache_idx: 1`) for `.val` (77) + uncached read (`0xFF`) for `.opt` (undefined)
            HbcOp::GetById {
                dst: r_arg3,
                obj: Reg(5),
                cache_idx: 1,
                name_id: id_val,
            },
            HbcOp::GetById {
                dst: r_arg4,
                obj: Reg(5),
                cache_idx: V1_PROPERTY_CACHING_DISABLED,
                name_id: id_opt,
            },
            // Array literal `[10, 20, 30]` -> read index 2 (`30`) into `r_arg5`
            HbcOp::NewArrayWithBuffer {
                dst: Reg(5),
                size_hint: arr_cnt as u16,
                static_elements: arr_cnt as u16,
                array_buf_idx: arr_off,
            },
            HbcOp::GetByIndex {
                dst: r_arg5,
                obj: Reg(5),
                index: 2,
            },
            // BigInt `100n + 23n = 123n` into `r_arg6`
            HbcOp::LoadConstBigInt {
                dst: Reg(5),
                bigint_id: bi_100,
            },
            HbcOp::LoadConstBigInt {
                dst: r_arg6,
                bigint_id: bi_23,
            },
            HbcOp::Add {
                dst: r_arg6,
                lhs: Reg(5),
                rhs: r_arg6,
            },
            // Call `print(r3=520, r4="caught_v1", r_arg3=77, r_arg4=undefined, r_arg5=30, r_arg6=123n)`
            // via `Call { dst: r0, callee: r1, argc: 7 }` (`this` + 6 args in `r12..r6`)!
            HbcOp::Mov {
                dst: r_this,
                src: Reg(2),
            },
            HbcOp::Mov {
                dst: r_arg1,
                src: Reg(3),
            },
            HbcOp::Mov {
                dst: r_arg2,
                src: Reg(4),
            },
            HbcOp::Call {
                dst: Reg(0),
                callee: Reg(1),
                argc: 7,
            },
            HbcOp::Ret { value: Reg(0) },
        ];
        let mut g_spec = FunctionSpec::new(s_global, 1, frame_sz, global_ops);
        g_spec.debug_offsets = Some(FunctionDebugOffsets::source_only(0));
        b.add_function(g_spec);

        // Function 1 (`closureSwitch(tag)`): Small 12B V1 header (no debug/eh),
        // `GetParentEnvironment` + `LoadFromEnvironment` + `StringSwitchImm` #0!
        let closure_ops = vec![
            HbcOp::GetParentEnvironment {
                dst: Reg(0),
                level: 0,
            },
            HbcOp::LoadFromEnvironment {
                dst: Reg(0),
                env: Reg(0),
                slot: 0,
            },
            HbcOp::LoadParam {
                dst: Reg(1),
                param_idx: 1,
            },
            HbcOp::StringSwitchImm {
                val: Reg(1),
                table_id: 0,
                default_target: Label(8),
                cases: vec![(s_alpha, Label(4)), (s_beta, Label(6))],
            },
            HbcOp::LoadConstInt {
                dst: Reg(2),
                value: 10,
            },
            HbcOp::Jmp { target: Label(9) },
            HbcOp::LoadConstInt {
                dst: Reg(2),
                value: 20,
            },
            HbcOp::Jmp { target: Label(9) },
            HbcOp::LoadConstZero { dst: Reg(2) },
            HbcOp::Add {
                dst: Reg(0),
                lhs: Reg(0),
                rhs: Reg(2),
            },
            HbcOp::Ret { value: Reg(0) },
        ];
        b.add_function(FunctionSpec::new(s_closure, 2, 4, closure_ops));

        // Function 2 (`uintSwitchAndCatch(x)`): Overflow `37B`/`36B` V1 header (`40` params + `try/catch` + debug),
        // `UIntSwitchImm` + second `StringSwitchImm` (also initialized with `table_id: 0` to test auto-normalization)!
        let try_ops = vec![
            HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 1,
            },
            HbcOp::UIntSwitchImm {
                val: Reg(0),
                default_target: Label(6),
                min: 0,
                max: 1,
                cases: vec![(0, Label(2)), (1, Label(4))],
            },
            HbcOp::LoadConstInt {
                dst: Reg(1),
                value: 111,
            },
            HbcOp::Ret { value: Reg(1) },
            HbcOp::LoadConstString {
                dst: Reg(1),
                str_id: s_caught,
            },
            HbcOp::Throw { value: Reg(1) },
            HbcOp::StringSwitchImm {
                val: Reg(0),
                table_id: 0,
                default_target: Label(7),
                cases: vec![(s_alpha, Label(7))],
            },
            HbcOp::LoadConstZero { dst: Reg(1) },
            HbcOp::Ret { value: Reg(1) },
            HbcOp::Catch { dst: Reg(2) },
            HbcOp::Ret { value: Reg(2) },
        ];
        let mut try_spec = FunctionSpec::new(s_try_fn, 40, 4, try_ops);
        try_spec
            .label_exception_handlers
            .push(LabelExceptionHandler {
                start: Label(0),
                end: Label(9),
                target: Label(9),
            });
        try_spec.debug_offsets = Some(FunctionDebugOffsets::source_only(0));
        b.add_function(try_spec);

        b.set_debug_info(HbcDebugInfo {
            filenames: vec![HbcString::from_latin1(b"built_v1.js", false, None)],
            file_regions: vec![DebugFileRegion {
                from_address: 0,
                filename_id: 0,
                source_mapping_url_id: DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID,
            }],
            function_locations: vec![
                FunctionSourceLocations {
                    offset: 0,
                    function_id: 0,
                    filename_id: 0,
                    start_line: 1,
                    start_column: 1,
                    start_env_idx: 0,
                    locations: vec![DebugSourceLocation {
                        address: 0,
                        filename_id: 0,
                        line: 1,
                        column: 1,
                        statement: 1,
                        scope_address: None,
                        env_reg: None,
                        env_idx: 0,
                    }],
                },
                FunctionSourceLocations {
                    offset: 0,
                    function_id: 2,
                    filename_id: 0,
                    start_line: 20,
                    start_column: 1,
                    start_env_idx: 0,
                    locations: vec![DebugSourceLocation {
                        address: 0,
                        filename_id: 0,
                        line: 21,
                        column: 3,
                        statement: 1,
                        scope_address: None,
                        env_reg: None,
                        env_idx: 0,
                    }],
                },
            ],
            lexical_entries: Vec::new(),
            scope_descriptors: Vec::new(),
            textified_callees: Vec::new(),
        });

        let built_v1 = b.build().expect("HbcBuilder V1 build");
        let self_dec = HbcFile::decode(&built_v1).expect("HbcFile::decode of built V1 container");
        assert_eq!(self_dec.header.num_string_switch_imms, 2);
        assert_eq!(self_dec.obj_shape_table.len(), 1);
        assert!(!self_dec.functions[1].flags.overflowed);
        assert!(self_dec.functions[2].flags.overflowed);
        // `read_cache_size == 2` (`cache_idx: 0` and `cache_idx: 1`; `0xFF` ignored!)
        assert_eq!(self_dec.functions[0].highest_read_cache_index, 2);

        let out_v1_hbc = scratch.join(format!("built_{dir_name}_v1.hbc"));
        fs::write(&out_v1_hbc, &built_v1).unwrap();

        let dump_out = Command::new(&hbcdump)
            .args(["-pretty-disassemble", "-c", "disassemble;quit"])
            .arg(&out_v1_hbc)
            .output()
            .unwrap();
        assert!(
            dump_out.status.success(),
            "{dir_name} hbcdump rejected HbcBuilder V1 output:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&dump_out.stdout),
            String::from_utf8_lossy(&dump_out.stderr)
        );
        let dump_stdout = String::from_utf8_lossy(&dump_out.stdout);
        assert!(dump_stdout.contains("Object Shape Table:"));
        assert!(dump_stdout.contains("StringSwitchImm"));
        assert!(dump_stdout.contains("UIntSwitchImm"));
        assert!(dump_stdout.contains("Debug source table:"));
        assert!(dump_stdout.contains("built_v1.js"));

        let vm_out = Command::new(&hermes_vm)
            .arg("-b")
            .arg(&out_v1_hbc)
            .output()
            .unwrap();
        assert!(
            vm_out.status.success(),
            "{dir_name} hermes -b failed executing HbcBuilder V1 output:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&vm_out.stdout),
            String::from_utf8_lossy(&vm_out.stderr)
        );
        assert!(
            vm_out.stderr.is_empty(),
            "{dir_name} hermes -b unexpected stderr: {}",
            String::from_utf8_lossy(&vm_out.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&vm_out.stdout).trim(),
            "520 caught_v1 77 undefined 30 123",
            "{dir_name} hermes -b stdout mismatch"
        );
        println!(
            "[hermes_cli_oracle] {dir_name} HbcBuilder -> hbcdump + hermes -b VM execution PASSED (`520 caught_v1 77 undefined 30 123`)"
        );
    }

    let _ = fs::remove_dir_all(&scratch);
}
