//! `erek asm` tests: pandasm text → .abc assembly. The parser's corpus-level
//! fidelity is gated by tests/file-isa/pandasm_asm.rs; here we pin the CLI
//! plumbing: dis→asm round-trip shape, --check, version flag, error mapping.

use crate::common;
use erek_cli::asm;

#[test]
fn dis_asm_roundtrip_preserves_shape() {
    let abc = common::tiny_abc();
    let file = erek_abc_file::decode(&abc).expect("decode fixture");
    let pa = erek_abc_file::pandasm::emit_file(&file, "tiny.abc");

    let reassembled = asm::assemble(&pa, "tiny.pa", None, true).expect("assemble");
    let reparsed = erek_abc_file::decode(&reassembled).expect("decode assembled");

    let shape = |f: &erek_abc_file::File| {
        f.all_methods()
            .map(|(_, m)| {
                (
                    m.body.as_ref().map(|b| b.insn_count()),
                    m.body.as_ref().map(|b| {
                        b.bytecodes()
                            .iter()
                            .map(|bc| bc.mnemonic())
                            .collect::<Vec<_>>()
                    }),
                )
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(shape(&file), shape(&reparsed));
}

#[test]
fn assemble_with_explicit_version() {
    let abc = common::tiny_abc();
    let file = erek_abc_file::decode(&abc).expect("decode fixture");
    let pa = erek_abc_file::pandasm::emit_file(&file, "tiny.abc");
    let out = asm::assemble(
        &pa,
        "tiny.pa",
        Some(erek_abc_file::Version::new(12, 0, 6, 0)),
        true,
    )
    .expect("assemble with version");
    let f = erek_abc_file::decode(&out).expect("decode");
    assert_eq!(f.version.major(), 12);
}

#[test]
fn unparsable_text_is_a_user_error() {
    let err = asm::assemble(b"this is not pandasm at all", "junk.pa", None, false).unwrap_err();
    assert_eq!(err.exit_code(), 1, "parse failures are user errors");
}

#[test]
fn unsupported_output_version_is_a_user_error() {
    let abc = common::tiny_abc();
    let file = erek_abc_file::decode(&abc).expect("decode fixture");
    let pa = erek_abc_file::pandasm::emit_file(&file, "tiny.abc");

    let err = asm::assemble(
        &pa,
        "tiny.pa",
        Some(erek_abc_file::Version::new(0, 0, 0, 2)),
        false,
    )
    .expect_err("0.0.0.2 output version must be rejected");
    assert_eq!(
        err.exit_code(),
        1,
        "UnsupportedOutputVersion must map to CliError::User (exit 1): {err}"
    );
    assert!(err.to_string().contains("0.0.0.2"), "{err}");
}
