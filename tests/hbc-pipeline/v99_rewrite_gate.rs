//! End-to-end Hermes V1 (`v99`) bytecode rewriting & cross-engine (`.abc` -> `v99` `.hbc`)
//! parity gates (`#111`, `ADR-26` §2.2).

use std::process::Command;

use erek_abc::pandasm::parse_file;
use erek_hbc::{FunctionSpec, HbcBuilder, HbcFile, HbcOp, HbcVersion, Reg};
use erek_hbc_ir::lower::lower_to_hbc_v99;
use erek_ir::verify::verify_module;

use crate::{hermes_cli_root, require_fixtures_strict};

#[test]
fn l1_cross_engine_abc_and_legacy_hbc_to_v99_opt_rewrite_roundtrip() {
    // 1. Legacy v96 .hbc -> lift -> optimize_module -> lower_to_hbc_v99 -> decode -> lift -> verify
    let mut b96 = HbcBuilder::new(HbcVersion::V96);
    let g = b96.add_string("global");
    let fn_add = b96.add_string("computeSum");
    let prop_res = b96.add_string("answer");

    b96.add_function(FunctionSpec::new(
        g,
        1,
        8,
        vec![
            HbcOp::CreateEnvironment { dst: Reg(0) },
            HbcOp::CreateClosure {
                dst: Reg(1),
                env: Reg(0),
                func_id: erek_hbc::isa::FunctionId(1),
            },
            HbcOp::LoadConstUndefined { dst: Reg(2) },
            HbcOp::LoadConstInt {
                dst: Reg(3),
                value: 19,
            },
            HbcOp::LoadConstInt {
                dst: Reg(4),
                value: 23,
            },
            HbcOp::Call3 {
                dst: Reg(5),
                callee: Reg(1),
                arg0: Reg(2),
                arg1: Reg(3),
                arg2: Reg(4),
            },
            HbcOp::NewObject { dst: Reg(6) },
            HbcOp::PutNewOwnById {
                obj: Reg(6),
                value: Reg(5),
                name_id: prop_res,
            },
            HbcOp::Ret { value: Reg(6) },
        ],
    ));
    b96.add_function(FunctionSpec::new(
        fn_add,
        3,
        4,
        vec![
            HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 1,
            },
            HbcOp::LoadParam {
                dst: Reg(1),
                param_idx: 2,
            },
            HbcOp::Add {
                dst: Reg(2),
                lhs: Reg(0),
                rhs: Reg(1),
            },
            HbcOp::Ret { value: Reg(2) },
        ],
    ));
    let v96_bytes = b96.build().expect("build v96 hbc");
    let decoded96 = HbcFile::decode(&v96_bytes).expect("decode v96");
    let mut ir_hbc = erek_hbc_ir::lift::lift_hbc(&decoded96).expect("lift v96");
    assert!(verify_module(&ir_hbc).is_ok());
    erek_opt::optimize_module(&mut ir_hbc);
    assert!(verify_module(&ir_hbc).is_ok());

    let out_v99 = lower_to_hbc_v99(&ir_hbc).expect("lower v96->v99");
    let out_v99_2 = lower_to_hbc_v99(&ir_hbc).expect("lower deterministic");
    assert_eq!(out_v99, out_v99_2, "N20 bit-exact v99 lowering determinism");

    let redecoded = HbcFile::decode(&out_v99).expect("decode emitted v99");
    assert_eq!(redecoded.header.version, HbcVersion::V99);
    let relifted = erek_hbc_ir::lift::lift_hbc(&redecoded).expect("relift v99");
    assert!(verify_module(&relifted).is_ok());

    // 2. Cross-engine ArkCompiler .abc -> lift_file -> optimize_module -> lower_to_hbc_v99!
    let pa = br#"# source binary: cross.abc

# ====================
# LITERALS

# ====================
# RECORDS

# ====================
# METHODS

.language ECMAScript
.function any func_main_0(any a0, any a1, any a2) <static> {
	ldai 40
	sta v0
	ldai 2
	add2 0x0, v0
	return
}

# ====================
# STRING

"#;
    let abc_parsed = parse_file(pa).expect("parse pandasm");
    let abc_bytes = erek_abc::encode(&abc_parsed).expect("encode abc");
    let abc_decoded = erek_abc::decode(&abc_bytes).expect("decode abc");
    let mut ir_abc = erek_abc_ir::lift::lift_file(&abc_decoded).expect("lift abc");
    assert!(verify_module(&ir_abc).is_ok());
    erek_opt::optimize_module(&mut ir_abc);
    assert!(verify_module(&ir_abc).is_ok());

    let cross_v99 = lower_to_hbc_v99(&ir_abc).expect("cross-lower abc->v99");
    let cross_decoded = HbcFile::decode(&cross_v99).expect("decode cross-lowered v99");
    assert_eq!(cross_decoded.header.version, HbcVersion::V99);
    let cross_relifted =
        erek_hbc_ir::lift::lift_hbc(&cross_decoded).expect("relift cross-lowered v99");
    assert!(verify_module(&cross_relifted).is_ok());
}

#[test]
#[ignore = "requires hydrated exports/hermes-cli/v99/hermes (./scripts/test-local.sh hbc-oracle)"]
fn hbc_v99_rewrite_vm_gate() {
    let hermes_v99 = hermes_cli_root().join("v99/hermes");
    let hermesc_v99 = hermes_cli_root().join("v99/hermesc");
    if !hermes_v99.is_file() || !hermesc_v99.is_file() {
        assert!(
            !require_fixtures_strict(),
            "missing Hermes v99 CLI under {}",
            hermes_cli_root().display()
        );
        return;
    }

    let tmp_dir = std::env::temp_dir().join(format!("erek-v99-rw-gate-{}", std::process::id()));
    std::fs::create_dir_all(&tmp_dir).expect("create temp dir");

    let js_src = r#"
function* rangeGen(n) {
  for (var i = 1; i <= n; i++) {
    yield i * i;
  }
}
var total = 0;
for (var x of rangeGen(5)) {
  total += x;
}
var obj = { tag: "v99-opt", sum: total };
switch (obj.tag) {
  case "other": print("bad"); break;
  case "v99-opt": print(obj.tag + ":" + obj.sum); break;
}
"#;
    let src_path = tmp_dir.join("probe.js");
    let orig_hbc = tmp_dir.join("orig.hbc");
    let rw_hbc = tmp_dir.join("rewritten.hbc");
    std::fs::write(&src_path, js_src).expect("write probe.js");

    let comp = Command::new(&hermesc_v99)
        .arg("-emit-binary")
        .arg("-O")
        .arg("-out")
        .arg(&orig_hbc)
        .arg(&src_path)
        .output()
        .expect("run hermesc v99");
    assert!(
        comp.status.success(),
        "hermesc failed: {}",
        String::from_utf8_lossy(&comp.stderr)
    );

    let orig_bytes = std::fs::read(&orig_hbc).expect("read orig.hbc");
    let hbc = HbcFile::decode(&orig_bytes).expect("decode v99 hbc");
    let mut ir = erek_hbc_ir::lift::lift_hbc(&hbc).expect("lift v99 hbc");
    assert!(verify_module(&ir).is_ok());
    erek_opt::optimize_module(&mut ir);
    assert!(verify_module(&ir).is_ok());

    let out_bytes = lower_to_hbc_v99(&ir).expect("lower opt IR to v99");
    std::fs::write(&rw_hbc, &out_bytes).expect("write rewritten.hbc");

    let run = Command::new(&hermes_v99)
        .arg("-b")
        .arg(&rw_hbc)
        .output()
        .expect("run hermes v99");
    let _ = std::fs::remove_dir_all(&tmp_dir);
    assert!(
        run.status.success(),
        "hermes v99 execution failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "v99-opt:55");
}
