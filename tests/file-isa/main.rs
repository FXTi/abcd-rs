//! file → isa cross-crate corpus & container round-trip gates.
//!
//! Covers:
//! - Group J (`modules_abc_decodes_fully_with_v24_table`): full-opcode decode
//!   against a local-only production `modules.abc` when present;
//! - ISA round-trip (`exported_corpus_method_bytecodes_roundtrip_through_isa`):
//!   `erek_abc_isa::encode` → `erek_abc_isa::decode` over every method of all 5,517
//!   corpus fixtures;
//! - Group K (`pandasm_dis`): byte-for-byte `erek dis` identity against
//!   upstream `ark_disasm` (`reference.pa`) across all 5,517 fixtures;
//! - Group L (`pandasm_asm`): text and binary `erek asm` round-trips across all
//!   5,517 fixtures;
//! - Entity & `--merge-abc` metadata identity rewrites (`arithmetic`,
//!   `moduleRecordIdx`, `scopeNames`, `moduleRequestPhaseIdx`).

use erek_abc_file::{FileSummary, LiteralValue, VerifySummary, decode, encode, inspect_summary};
use erek_abc_isa::{Version, decode as decode_isa, encode as encode_isa};
use rayon::prelude::*;
use std::collections::{BTreeSet, HashSet};
use std::io::{BufRead, BufReader};

mod pandasm_asm;
mod pandasm_dis;

pub(crate) fn exported_corpus_root() -> std::path::PathBuf {
    std::env::var_os("EREK_CORPUS_ROOT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("exports/corpus"))
}

fn corpus_path() -> std::path::PathBuf {
    if let Some(dir) = std::env::var_os("EREK_PRIVATE_FIXTURES_DIR") {
        return std::path::PathBuf::from(dir).join("modules.abc");
    }
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("modules.abc")
}

fn assert_private_fixture_optional(path: &std::path::Path) {
    assert!(
        std::env::var_os("EREK_REQUIRE_PRIVATE_FIXTURES").is_none_or(|v| v != "1"),
        "EREK_REQUIRE_PRIVATE_FIXTURES=1 but modules.abc is absent at {}",
        path.display()
    );
}

#[derive(serde::Deserialize)]
struct ManifestEntry {
    abc: String,
    pandasm: String,
    case: String,
}

fn read_manifest_entries(root: &std::path::Path) -> Vec<ManifestEntry> {
    let index_path = root.join("index.jsonl");
    let file = std::fs::File::open(&index_path)
        .unwrap_or_else(|e| panic!("missing {}: {e}", index_path.display()));
    let mut out = Vec::new();
    for (lineno, line_res) in BufReader::new(file).lines().enumerate() {
        let line = line_res.expect("UTF-8 line in index.jsonl");
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let entry: ManifestEntry = serde_json::from_str(trimmed)
            .unwrap_or_else(|e| panic!("invalid JSON at index.jsonl:{}: {e}", lineno + 1));
        assert!(
            !entry.abc.contains('\n')
                && !entry.abc.contains('\t')
                && !entry.pandasm.contains('\n')
                && !entry.pandasm.contains('\t'),
            "unexpected control character in manifest paths: {:?}",
            entry.abc
        );
        out.push(entry);
    }
    out
}

pub(crate) fn manifest_abc_paths(root: &std::path::Path) -> Vec<String> {
    read_manifest_entries(root)
        .into_iter()
        .map(|e| e.abc)
        .collect()
}

pub(crate) fn manifest_abc_pandasm_rows(root: &std::path::Path) -> Vec<(String, String)> {
    read_manifest_entries(root)
        .into_iter()
        .map(|e| (e.abc, e.pandasm))
        .collect()
}

fn summary_from_decoded(
    file: &erek_abc_file::File,
    entity_index_entries: usize,
    verify: bool,
) -> FileSummary {
    let methods: Vec<_> = file.all_methods().collect();
    let methods_with_body = methods.iter().filter(|(_, m)| m.body.is_some()).count();
    let debug_infos = methods.iter().filter(|(_, m)| m.debug.is_some()).count();
    let verify_summary = verify.then(|| {
        let instructions_decoded = methods
            .iter()
            .filter_map(|(_, m)| m.body.as_ref())
            .map(|b| b.insn_count())
            .sum();
        VerifySummary {
            methods_checked: methods_with_body,
            instructions_decoded,
        }
    });
    FileSummary {
        version: file.version,
        checksum: file.checksum,
        size: file.size,
        file_type: file.file_type,
        strings: file.strings.len(),
        lossy_strings: file.strings.lossy_count(),
        classes: file.classes.len(),
        external_classes: file.classes.values().filter(|c| c.is_external).count(),
        methods: methods.len(),
        methods_with_body,
        fields: file.classes.values().map(|c| c.fields.len()).sum(),
        literal_arrays: file.literal_arrays.len(),
        entity_index_entries,
        debug_infos,
        verify: verify_summary,
    }
}

fn assert_summary_matches_decoded(bytes: &[u8], file: &erek_abc_file::File, ctx: &str) {
    let fast = inspect_summary(bytes, false)
        .unwrap_or_else(|e| panic!("inspect_summary(false) failed on {ctx}: {e}"));
    let verified = inspect_summary(bytes, true)
        .unwrap_or_else(|e| panic!("inspect_summary(true) failed on {ctx}: {e}"));
    assert_eq!(
        fast.entity_index_entries, verified.entity_index_entries,
        "{ctx}"
    );
    assert_eq!(
        fast,
        summary_from_decoded(file, fast.entity_index_entries, false),
        "fast summary mismatch on {ctx}"
    );
    assert_eq!(
        verified,
        summary_from_decoded(file, verified.entity_index_entries, true),
        "verified summary mismatch on {ctx}"
    );
}

/// The whole production file decodes with the vendored 24.0.0.0 opcode
/// table (see `design/isa-compat.md`: 12.0.6.0 is a strict subset of 24).
#[test]
#[ignore = "requires local-only modules.abc (gitignored)"]
fn modules_abc_decodes_fully_with_v24_table() {
    let path = corpus_path();
    let Ok(data) = std::fs::read(&path) else {
        assert_private_fixture_optional(&path);
        eprintln!("modules.abc absent at {} — skipped", path.display());
        return;
    };

    let file = decode(&data).expect("decode modules.abc without errors");
    assert_eq!(file.version, Version::new(12, 0, 6, 0));

    let mut classes = 0usize;
    let mut methods = 0usize;
    let mut instructions = 0usize;
    let mut proto_shorty = 0usize;
    let mut multi_row_debug = 0usize;
    for c in file.classes.values() {
        classes += 1;
        for m in &c.methods {
            methods += 1;
            if m.return_type.is_some() {
                proto_shorty += 1;
            }
            if let Some(body) = &m.body {
                instructions += body.insn_count();
            }
            if m.debug.as_ref().is_some_and(|d| d.line_table.len() > 1) {
                multi_row_debug += 1;
            }
        }
    }

    assert_eq!(proto_shorty, 0, "12.0.6.0 protos must have no return types");
    assert!(classes >= 2000, "expected >=2000 classes, got {classes}");
    assert!(methods >= 12000, "expected >=12000 methods, got {methods}");
    assert!(
        multi_row_debug > 0,
        "expected multi-row DWARF/LNP line_table methods in modules.abc"
    );
    assert!(
        instructions > 2_000_000,
        "expected >2,000,000 decoded instructions, got {instructions}"
    );
    assert_summary_matches_decoded(&data, &file, "modules.abc");
}

/// Exercise the ISA encode/decode layer, nested literal-array resolution, and
/// `inspect_summary(false/true)` parity across all `7,435` corpus fixtures.
#[test]
#[ignore = "requires exported GHCR corpus"]
fn exported_corpus_method_bytecodes_roundtrip_through_isa() {
    let root = exported_corpus_root();
    let rows = manifest_abc_paths(&root);
    assert_eq!(rows.len(), 7435, "expected the full 7435-fixture corpus");
    let methods: usize = rows
        .par_iter()
        .map(|rel| {
            let path = root.join(rel);
            let data = std::fs::read(&path)
                .unwrap_or_else(|e| panic!("fixture missing at {}: {e}", path.display()));
            let file = decode(&data)
                .unwrap_or_else(|e| panic!("decode failed at {}: {e:?}", path.display()));
            let expected_version = rel
                .split('/')
                .next()
                .and_then(|v| {
                    v.split('.')
                        .map(|n| n.parse::<u8>().ok())
                        .collect::<Option<Vec<_>>>()
                })
                .and_then(|v| (v.len() == 4).then(|| Version::new(v[0], v[1], v[2], v[3])))
                .unwrap_or_else(|| panic!("invalid version path in manifest row: {rel}"));
            assert_eq!(
                file.version,
                expected_version,
                "version mismatch at {}",
                path.display()
            );

            // Guard against unresolved raw file-offset slots in nested literal arrays (`v2-P1a`).
            let num_la = file.literal_arrays.len() as u32;
            for array in &file.literal_arrays {
                for val in &array.values {
                    if let LiteralValue::LiteralArray(la_idx) = val {
                        assert!(
                            la_idx.0 < num_la,
                            "{rel}: unresolved nested literal-array reference {:#x} (table len {num_la})",
                            la_idx.0
                        );
                    }
                }
            }

            // Verify `inspect_summary(false/true)` parity across all 7,435 fixtures.
            assert_summary_matches_decoded(&data, &file, rel);

            let mut methods = 0usize;
            for class in file.classes.values() {
                for method in &class.methods {
                    let Some(body) = &method.body else { continue };
                    let bcs = body.bytecodes();
                    let encoded = encode_isa(&bcs).expect("encode method bytecodes");
                    let decoded = decode_isa(&encoded.0).expect("decode encoded method bytecodes");
                    assert_eq!(decoded.len(), bcs.len());
                    methods += 1;
                }
            }
            methods
        })
        .sum();
    assert!(methods > 10_000, "unexpected method count: {methods}");
}

#[test]
#[ignore = "requires exported GHCR corpus"]
fn rewritten_corpus_preserves_arithmetic_entities() {
    let root = exported_corpus_root();
    let rows: Vec<serde_json::Value> = std::fs::read_to_string(root.join("index.jsonl"))
        .expect("corpus index")
        .lines()
        .map(|line| serde_json::from_str(line).expect("valid index JSON"))
        .collect();
    let relatives: Vec<&str> = rows
        .iter()
        .filter(|row| row["case"] == "local/arithmetic")
        .map(|row| row["abc"].as_str().expect("abc path"))
        .collect();
    let outputs: Vec<Vec<u8>> = relatives
        .par_iter()
        .map(|relative| {
            let file = decode(&std::fs::read(root.join(relative)).expect("fixture"))
                .unwrap_or_else(|error| panic!("decode {relative}: {error}"));
            let output = encode(&file).unwrap_or_else(|error| panic!("encode {relative}: {error}"));
            let rewritten = decode(&output).expect("decode rewritten fixture");
            let snapshot = |f: &erek_abc_file::File| {
                f.all_methods()
                    .map(|(_, method)| {
                        let name = f.strings.resolve(method.name).unwrap().to_owned();
                        let body = method.body.as_ref().unwrap();
                        let bcs = body.bytecodes();
                        let operands = bcs
                            .iter()
                            .flat_map(|bc| {
                                bc.entity_operands().into_iter().map(|(kind, id)| {
                                    let resolved = match body.entities[&(kind, id.0)] {
                                        erek_abc_file::EntityRef::String { id: sid, .. } => {
                                            f.strings.resolve(sid).unwrap().to_owned()
                                        }
                                        erek_abc_file::EntityRef::Method(midx) => {
                                            let (_, _, m) = f.method_by_idx(midx).unwrap();
                                            f.strings.resolve(m.name).unwrap().to_owned()
                                        }
                                        erek_abc_file::EntityRef::ExternalMethod {
                                            name, ..
                                        } => f.strings.resolve(name).unwrap().to_owned(),
                                        erek_abc_file::EntityRef::LiteralArray(lidx) => format!(
                                            "lit_len={}",
                                            f.literal_arrays[lidx.index()].values.len()
                                        ),
                                    };
                                    (bc.mnemonic(), kind, resolved)
                                })
                            })
                            .collect::<Vec<_>>();
                        (name, bcs.len(), operands)
                    })
                    .collect::<Vec<_>>()
            };
            assert_eq!(rewritten.version, file.version, "{relative}");
            assert_eq!(snapshot(&rewritten), snapshot(&file), "{relative}");
            output
        })
        .collect();
    let mut checked = 0;
    for (relative, output) in relatives.iter().zip(&outputs) {
        if let Some(directory) = std::env::var_os("EREK_REWRITTEN_DIR") {
            let target = std::path::PathBuf::from(directory).join(relative);
            std::fs::create_dir_all(target.parent().unwrap()).unwrap();
            std::fs::write(target, output).expect("write oracle candidate");
        }
        checked += 1;
    }
    assert_eq!(checked, 18, "arithmetic version/profile matrix");
}

/// Render a module/scope record field value into comparable strings.
fn module_field_snapshots(f: &erek_abc_file::File) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for (desc, cls) in &f.classes {
        for field in &cls.fields {
            let key = format!(
                "{}.{}",
                f.strings.resolve(*desc).unwrap_or("?"),
                f.strings.resolve(field.name).unwrap_or("?")
            );
            let value = match &field.initial_value {
                Some(erek_abc_file::FieldValue::ModuleData(md)) => {
                    let requests: Vec<&str> = md
                        .requests
                        .iter()
                        .map(|&sid| f.strings.resolve(sid).expect("request string"))
                        .collect();
                    let records: Vec<String> = md
                        .records
                        .iter()
                        .map(|rec| {
                            use erek_abc_file::ModuleRecord::*;
                            let r = |sid: erek_abc_file::StringId| {
                                f.strings.resolve(sid).unwrap_or("?").to_owned()
                            };
                            match rec {
                                RegularImport {
                                    local_name,
                                    import_name,
                                    module_request_idx,
                                } => format!(
                                    "regular({},{},{module_request_idx})",
                                    r(*local_name),
                                    r(*import_name)
                                ),
                                NamespaceImport {
                                    local_name,
                                    module_request_idx,
                                } => format!("namespace({},{module_request_idx})", r(*local_name)),
                                LocalExport {
                                    local_name,
                                    export_name,
                                } => format!("local({},{})", r(*local_name), r(*export_name)),
                                IndirectExport {
                                    export_name,
                                    import_name,
                                    module_request_idx,
                                } => format!(
                                    "indirect({},{},{module_request_idx})",
                                    r(*export_name),
                                    r(*import_name)
                                ),
                                StarExport { module_request_idx } => {
                                    format!("star({module_request_idx})")
                                }
                            }
                        })
                        .collect();
                    format!("module({requests:?};{})", records.join(","))
                }
                Some(erek_abc_file::FieldValue::ModuleRequestPhase(p)) => {
                    format!("phase({:?})", p.flags)
                }
                Some(erek_abc_file::FieldValue::LiteralArrayRef { index, .. }) => {
                    let values: Vec<String> = f.literal_arrays[index.index()]
                        .values
                        .iter()
                        .map(|v| match v {
                            erek_abc_file::LiteralValue::String(sid) => {
                                f.strings.resolve(*sid).unwrap_or("?").to_owned()
                            }
                            other => format!("{other:?}"),
                        })
                        .collect();
                    format!("scope({})", values.join(","))
                }
                Some(erek_abc_file::FieldValue::JsonFileContent { content, .. }) => {
                    format!("json({:?})", f.strings.resolve(*content).unwrap_or("?"))
                }
                other => format!("{other:?}"),
            };
            out.push((key, value));
        }
    }
    out
}

/// Identity rewrite of module-record-bearing corpus fixtures.
#[test]
#[ignore = "requires exported GHCR corpus"]
fn rewritten_corpus_module_cases() {
    const CASES: &[&str] = &[
        "local/module-exports",
        "local/module-imports",
        "upstream/bytecode/ts/cases/test-namespace",
        "upstream/optimizer/js/branch-elimination/test-constant-propagation",
    ];
    let root = exported_corpus_root();
    let rows: Vec<serde_json::Value> = std::fs::read_to_string(root.join("index.jsonl"))
        .expect("corpus index")
        .lines()
        .map(|line| serde_json::from_str(line).expect("valid index JSON"))
        .collect();
    let relatives: Vec<&str> = rows
        .iter()
        .filter(|row| {
            row["case"]
                .as_str()
                .is_some_and(|case| CASES.contains(&case))
        })
        .map(|row| row["abc"].as_str().expect("abc path"))
        .collect();
    let outputs: Vec<Vec<u8>> = relatives
        .par_iter()
        .map(|relative| {
            let file = decode(&std::fs::read(root.join(relative)).expect("fixture"))
                .unwrap_or_else(|error| panic!("decode {relative}: {error}"));
            let expected = module_field_snapshots(&file);
            assert!(
                expected.iter().any(|(_, v)| v.starts_with("module(")),
                "{relative}: fixture must carry module-record data"
            );
            let output = encode(&file).unwrap_or_else(|error| panic!("encode {relative}: {error}"));
            let rewritten = decode(&output)
                .unwrap_or_else(|error| panic!("decode rewritten {relative}: {error}"));
            assert_eq!(
                module_field_snapshots(&rewritten),
                expected,
                "{relative}: module/scope data must survive the identity rewrite"
            );
            output
        })
        .collect();
    let mut checked = 0;
    for (relative, output) in relatives.iter().zip(&outputs) {
        if let Some(directory) = std::env::var_os("EREK_REWRITTEN_DIR") {
            let target = std::path::PathBuf::from(directory).join(relative);
            std::fs::create_dir_all(target.parent().unwrap()).unwrap();
            std::fs::write(target, output).expect("write oracle candidate");
        }
        checked += 1;
    }
    assert_eq!(checked, 72, "4 module cases x 6 versions x 3 profiles");
}

/// Identity rewrite of fixtures carrying `moduleRequestPhaseIdx` fields (N7).
#[test]
#[ignore = "requires exported GHCR corpus"]
fn rewritten_corpus_module_request_phase_cases() {
    const CASES: &[&str] = &[
        "upstream/version_control/API12beta3/syntax_feature/lazy_import",
        "upstream/version_control/API12beta3/bytecode_feature/lazy_import_bytecode",
        "upstream/version_control/API12beta3/bytecode_feature/wide_lazy_import_bytecode",
    ];
    let root = exported_corpus_root();
    let rows: Vec<serde_json::Value> = std::fs::read_to_string(root.join("index.jsonl"))
        .expect("corpus index")
        .lines()
        .map(|line| serde_json::from_str(line).expect("valid index JSON"))
        .collect();
    let relatives: Vec<&str> = rows
        .iter()
        .filter(|row| {
            row["case"]
                .as_str()
                .is_some_and(|case| CASES.contains(&case))
        })
        .map(|row| row["abc"].as_str().expect("abc path"))
        .collect();
    let outputs: Vec<Vec<u8>> = relatives
        .par_iter()
        .map(|relative| {
            let file = decode(&std::fs::read(root.join(relative)).expect("fixture"))
                .unwrap_or_else(|error| panic!("decode {relative}: {error}"));
            let phase_flags: Vec<Vec<u8>> = file
                .classes
                .values()
                .flat_map(|c| c.fields.iter())
                .filter_map(|f| match &f.initial_value {
                    Some(erek_abc_file::FieldValue::ModuleRequestPhase(p)) => Some(p.flags.clone()),
                    _ => None,
                })
                .collect();
            assert!(
                !phase_flags.is_empty(),
                "{relative}: fixture must carry module-request-phase data"
            );

            let expected = module_field_snapshots(&file);
            let output = encode(&file).unwrap_or_else(|error| panic!("encode {relative}: {error}"));
            let rewritten = decode(&output)
                .unwrap_or_else(|error| panic!("decode rewritten {relative}: {error}"));
            assert_eq!(
                module_field_snapshots(&rewritten),
                expected,
                "{relative}: module/scope/phase data must survive the identity rewrite"
            );
            let rewritten_flags: Vec<Vec<u8>> = rewritten
                .classes
                .values()
                .flat_map(|c| c.fields.iter())
                .filter_map(|f| match &f.initial_value {
                    Some(erek_abc_file::FieldValue::ModuleRequestPhase(p)) => Some(p.flags.clone()),
                    _ => None,
                })
                .collect();
            assert_eq!(
                rewritten_flags, phase_flags,
                "{relative}: lazy-import flags must survive the rewrite"
            );
            output
        })
        .collect();
    let mut checked = 0;
    for (relative, output) in relatives.iter().zip(&outputs) {
        if let Some(directory) = std::env::var_os("EREK_REWRITTEN_DIR") {
            let target = std::path::PathBuf::from(directory).join(relative);
            std::fs::create_dir_all(target.parent().unwrap()).unwrap();
            std::fs::write(target, output).expect("write disasm candidate");
        }
        checked += 1;
    }
    assert_eq!(
        checked, 9,
        "3 lazy-import cases x 3 profiles (12.0.6.0 only)"
    );
}

/// Across all `7,435` exported corpus fixtures, verify that lazy zero-copy
/// decoding (`erek_abc_file::decode_lazy`, `#49`) produces byte-identical `pandasm`
/// disassembly to eager `erek_abc_file::decode` and keeps every method body in
/// `MethodCode::Span` form without upfront `Vec<Bytecode>` materialization.
#[test]
#[ignore = "requires exported GHCR corpus"]
fn exported_corpus_decode_lazy_matches_eager_pandasm() {
    let root = exported_corpus_root();
    let rows = manifest_abc_paths(&root);
    assert_eq!(rows.len(), 7435, "expected the full 7435-fixture corpus");
    rows.par_iter().for_each(|rel| {
        let path = root.join(rel);
        let data = std::fs::read(&path)
            .unwrap_or_else(|e| panic!("fixture missing at {}: {e}", path.display()));
        let eager =
            decode(&data).unwrap_or_else(|e| panic!("decode failed at {}: {e:?}", path.display()));
        let lazy = erek_abc_file::decode_lazy(std::sync::Arc::from(data.as_slice()))
            .unwrap_or_else(|e| panic!("decode_lazy failed at {}: {e:?}", path.display()));
        for (_, m) in lazy.all_methods() {
            if let Some(body) = &m.body {
                assert!(
                    matches!(body.code, erek_abc_file::MethodCode::Span(_)),
                    "{rel}: decode_lazy must retain MethodCode::Span"
                );
            }
        }
        let pa_eager = erek_abc_file::pandasm::emit_file(&eager, "corpus.abc");
        let pa_lazy = erek_abc_file::pandasm::emit_file(&lazy, "corpus.abc");
        assert_eq!(pa_eager, pa_lazy, "{rel}: lazy vs eager pandasm mismatch");
    });
}

/// Across all `7,435` exported corpus fixtures, verify that parallel lifting
/// (`LiftOptions { parallel: true }`, `#84`) produces a 100% structurally
/// identical `erek_ir::Module` to sequential lifting (`parallel: false`).
#[test]
#[ignore = "requires exported GHCR corpus"]
fn exported_corpus_parallel_lift_matches_sequential_structurally() {
    let root = exported_corpus_root();
    let rows = manifest_abc_paths(&root);
    assert_eq!(rows.len(), 7435, "expected the full 7435-fixture corpus");
    rows.par_iter().for_each(|rel| {
        let path = root.join(rel);
        let data = std::fs::read(&path)
            .unwrap_or_else(|e| panic!("fixture missing at {}: {e}", path.display()));
        let file = erek_abc_file::decode_lazy(std::sync::Arc::from(data))
            .unwrap_or_else(|e| panic!("decode_lazy failed at {}: {e:?}", path.display()));
        let seq = erek_abc_lift::lift_file_with_options(
            &file,
            &erek_abc_lift::LiftOptions {
                retain_tail_capacity: false,
                parallel: false,
            },
        );
        let par = erek_abc_lift::lift_file_with_options(
            &file,
            &erek_abc_lift::LiftOptions {
                retain_tail_capacity: false,
                parallel: true,
            },
        );
        match (seq, par) {
            (Ok(m_seq), Ok(m_par)) => {
                if let Err(diff) = erek_ir::modules_structurally_eq(&m_seq, &m_par) {
                    panic!("{rel}: parallel vs sequential lift mismatch: {diff}");
                }
            }
            (Err(e_seq), Err(e_par)) => {
                assert_eq!(
                    e_seq.to_string(),
                    e_par.to_string(),
                    "{rel}: parallel vs sequential error mismatch"
                );
            }
            (res_seq, res_par) => {
                panic!(
                    "{rel}: parallel vs sequential outcome mismatch: seq={:?}, par={:?}",
                    res_seq.err(),
                    res_par.err()
                );
            }
        }
    });
}

/// Render one literal array offset-independently using an explicit workstack.
fn render_literal_array_structural(file: &erek_abc_file::File, root_index: u32) -> String {
    enum Step<'a> {
        EnterArray(u32),
        ExitArray(u32),
        Slice(&'a [LiteralValue], usize),
        Val(&'a LiteralValue),
    }
    let mut visiting = HashSet::new();
    let mut out = String::new();
    let mut stack = vec![Step::EnterArray(root_index)];
    while let Some(step) = stack.pop() {
        match step {
            Step::EnterArray(index) => {
                if !visiting.insert(index) {
                    out.push_str("cycle");
                    continue;
                }
                let Some(array) = file.literal_arrays.get(index as usize) else {
                    visiting.remove(&index);
                    out.push_str(&format!("oob:{index}"));
                    continue;
                };
                out.push('[');
                stack.push(Step::ExitArray(index));
                stack.push(Step::Slice(&array.values, 0));
            }
            Step::ExitArray(index) => {
                visiting.remove(&index);
                out.push(']');
            }
            Step::Slice(slice, idx) => {
                if idx < slice.len() {
                    if idx > 0 {
                        out.push(',');
                    }
                    stack.push(Step::Slice(slice, idx + 1));
                    stack.push(Step::Val(&slice[idx]));
                }
            }
            Step::Val(value) => match value {
                LiteralValue::String(sid) | LiteralValue::EtsImplements(sid) => {
                    out.push_str(&format!("s:{}", file.strings.resolve(*sid).unwrap_or("?")));
                }
                LiteralValue::Method(midx)
                | LiteralValue::GeneratorMethod(midx)
                | LiteralValue::AsyncGeneratorMethod(midx)
                | LiteralValue::Getter(midx)
                | LiteralValue::Setter(midx) => {
                    let name = file
                        .method_by_idx(*midx)
                        .and_then(|(_, _, m)| file.strings.resolve(m.name))
                        .unwrap_or("?");
                    out.push_str(&format!("m:{name}"));
                }
                LiteralValue::LiteralArray(idx) => stack.push(Step::EnterArray(idx.0)),
                LiteralValue::ArrayF32(v) => out.push_str(&format!(
                    "typed:f32:n{}:{:?}",
                    v.len(),
                    v.iter().map(|x| x.to_bits()).collect::<Vec<_>>()
                )),
                LiteralValue::ArrayF64(v) => out.push_str(&format!(
                    "typed:f64:n{}:{:?}",
                    v.len(),
                    v.iter().map(|x| x.to_bits()).collect::<Vec<_>>()
                )),
                LiteralValue::ArrayString(v) => out.push_str(&format!(
                    "typed:string:n{}:{:?}",
                    v.len(),
                    v.iter()
                        .map(|&s| file.strings.resolve(s).unwrap_or("?"))
                        .collect::<Vec<_>>()
                )),
                other => out.push_str(&format!("{other:?}")),
            },
        }
    }
    out
}

fn literal_snapshot(file: &erek_abc_file::File) -> BTreeSet<String> {
    (0..file.literal_arrays.len() as u32)
        .map(|i| render_literal_array_structural(file, i))
        .collect()
}

/// Identity rewrite of every sendable-case fixture (`v2-P1a`): decode -> encode ->
/// decode must succeed and preserve nested literal-array content (including
/// `sendable-class-export-1`'s unregistered `[i32:0]` field-type array).
#[test]
#[ignore = "requires exported GHCR corpus"]
fn rewritten_sendable_fixtures_preserve_literal_content() {
    let root = exported_corpus_root();
    let entries = read_manifest_entries(&root);
    let sendables: Vec<&ManifestEntry> = entries
        .iter()
        .filter(|e| e.case.contains("sendable"))
        .collect();
    assert_eq!(
        sendables.len(),
        229,
        "expected all 229 sendable corpus fixtures"
    );

    sendables.par_iter().for_each(|entry| {
        let rel = entry.abc.as_str();
        let data = std::fs::read(root.join(rel)).expect("fixture");
        let file = decode(&data).unwrap_or_else(|e| panic!("decode {rel}: {e:?}"));
        if entry.case == "upstream/bytecode/ts/api18/sendable-class-export-1" {
            let version = rel.split('/').next().expect("version path");
            if matches!(version, "13.0.1.0" | "24.0.0.0") {
                let found = file.literal_arrays.iter().any(|array| {
                    array.values.iter().any(|value| {
                        matches!(
                            value,
                            LiteralValue::LiteralArray(idx)
                                if file
                                    .literal_arrays
                                    .get(idx.0 as usize)
                                    .is_some_and(|target| target.values == vec![LiteralValue::Integer(0)])
                        )
                    })
                });
                assert!(found, "{rel}: nested [i32:0] array must be decoded");
            }
        }
        let expected = literal_snapshot(&file);
        let output = encode(&file).unwrap_or_else(|e| panic!("encode {rel}: {e:?}"));
        let rewritten = decode(&output).unwrap_or_else(|e| panic!("decode rewritten {rel}: {e:?}"));
        assert_eq!(
            literal_snapshot(&rewritten),
            expected,
            "{rel}: literal content must survive identity rewrite"
        );
    });
}

/// On local `modules.abc` (when present), verify that parallel lifting over a
/// lazy-decoded container is 100% structurally identical to sequential lifting,
/// `verify_module` reports zero errors across all `58,699` functions, offset-0
/// back-edge pre-entries hold, and `DefineSendableClass` `member_attrs` match.
#[test]
#[ignore = "requires local-only modules.abc (gitignored)"]
fn modules_abc_parallel_lift_matches_sequential_structurally() {
    let path = corpus_path();
    let Ok(data) = std::fs::read(&path) else {
        assert_private_fixture_optional(&path);
        eprintln!("modules.abc absent at {} — skipped", path.display());
        return;
    };
    let file =
        erek_abc_file::decode_lazy(std::sync::Arc::from(data)).expect("decode_lazy modules.abc");
    let m_seq = erek_abc_lift::lift_file_with_options(
        &file,
        &erek_abc_lift::LiftOptions {
            retain_tail_capacity: false,
            parallel: false,
        },
    )
    .expect("sequential lift modules.abc");
    let m_par = erek_abc_lift::lift_file_with_options(
        &file,
        &erek_abc_lift::LiftOptions {
            retain_tail_capacity: true,
            parallel: true,
        },
    )
    .expect("parallel lift modules.abc");
    erek_ir::modules_structurally_eq(&m_seq, &m_par)
        .expect("modules.abc parallel vs sequential Module must be 100% structurally identical");

    assert_eq!(m_seq.functions.len(), 58_699, "commercial function count");
    let report = erek_ir::verify_module(&m_seq);
    assert!(
        report.errors.is_empty(),
        "modules.abc verify_module errors: {:?}",
        &report.errors[..report.errors.len().min(10)]
    );

    for raw_fid in [27_285u32, 46_771, 55_058, 55_421, 56_759] {
        let f = &m_seq.functions[erek_ir::FuncId::new(raw_fid).index()];
        let pre_entry = f.blocks[0];
        let header0 = f.blocks[1];
        assert!(m_seq.blocks[pre_entry.index()].preds.is_empty());
        assert!(matches!(
            m_seq.insts[m_seq.blocks[pre_entry.index()].insts[0].index()].op,
            erek_ir::Op::Branch { dest } if dest == header0
        ));
        assert!(m_seq.blocks[header0.index()].preds.len() >= 2);
    }

    let sendable_attrs: Vec<usize> = m_seq
        .insts
        .iter()
        .filter_map(|i| match &i.op {
            erek_ir::Op::DefineSendableClass(d) => Some(d.member_attrs.len()),
            _ => None,
        })
        .collect();
    assert_eq!(sendable_attrs, vec![4, 0, 16, 8, 1, 0]);
}

/// Across all 128 exported upstream `.pa` assembly & verifier-tests inputs
/// (`runtime_core/tests/{checked,regression}`, `disassembler/tests`, and
/// `tests/verifier-tests` — including malformed/boundary verifier `.pa`
/// programs from `#113`), verify that `erek_abc_file::pandasm::parse_file`
/// and binary `encode`/`decode` handle every input honestly with zero panics.
#[test]
#[ignore = "requires exported GHCR corpus"]
fn exported_corpus_pandasm_and_verifier_suites_zero_panic() {
    let root = exported_corpus_root();
    let pa_root = root.join("pandasm");
    let index_path = pa_root.join("index.json");
    let index_text = std::fs::read_to_string(&index_path)
        .unwrap_or_else(|e| panic!("missing {}: {e}", index_path.display()));
    let index_json: serde_json::Value =
        serde_json::from_str(&index_text).expect("valid pandasm/index.json");
    let files = index_json["files"]
        .as_array()
        .expect("pandasm/index.json files array");
    assert_eq!(
        files.len(),
        128,
        "expected 128 upstream pandasm + verifier-tests .pa files"
    );

    let mut raw_parsed_ok = 0usize;
    let mut wrapped_parsed_ok = 0usize;
    let mut wrapped_encoded_ok = 0usize;
    let mut verifier_count = 0usize;
    for entry in files {
        let rel = entry["path"].as_str().expect("pandasm relative path");
        let category = entry["category"].as_str().unwrap_or("unknown");
        if category == "verifier-tests" {
            verifier_count += 1;
        }
        let path = pa_root.join(rel);
        let bytes =
            std::fs::read(&path).unwrap_or_else(|e| panic!("missing {}: {e}", path.display()));
        match erek_abc_file::pandasm::parse_file(&bytes) {
            Ok(parsed) => {
                raw_parsed_ok += 1;
                if let Ok(enc) = encode(&parsed) {
                    let decoded = decode(&enc).unwrap_or_else(|e| {
                        panic!("{rel}: encoded bytes failed decode round-trip: {e:?}")
                    });
                    let _ = erek_abc_lift::lift_file(&decoded);
                }
            }
            Err(err) => {
                assert!(
                    !err.message.is_empty(),
                    "{rel}: typed ParseError must carry a non-empty message"
                );
            }
        }

        // 118 of the 128 static-core / verifier-tests `.pa` files omit
        // `ark_disasm`'s 4 section banners (`# LITERALS` / `# RECORDS` /
        // `# METHODS` / `# STRING`). Wrap bannerless files into a synthetic
        // 4-banner `ark_disasm` frame so `parse_records` + `parse_methods` +
        // `encode` + `decode` + `lift_file` are exercised deeply past
        // `scan_sections` with zero panics.
        let text = String::from_utf8_lossy(&bytes);
        if !text.contains("# ====================\n# LITERALS") {
            let mut rec_section = String::new();
            let mut fn_section = String::new();
            let mut in_fn = false;
            for line in text.lines() {
                let trimmed = line.trim_start();
                if trimmed.starts_with('#') || trimmed.starts_with("//!") {
                    continue;
                }
                if trimmed.starts_with(".function ") {
                    in_fn = true;
                    fn_section.push_str(".language ECMAScript\n");
                } else if trimmed.starts_with(".record ") {
                    in_fn = false;
                    rec_section.push_str(".language ECMAScript\n");
                }
                let dst = if in_fn {
                    &mut fn_section
                } else {
                    &mut rec_section
                };
                dst.push_str(line);
                dst.push('\n');
            }
            let wrapped = format!(
                "# source binary: synthetic.abc\n\n\
                 # ====================\n# LITERALS\n\n\
                 # ====================\n# RECORDS\n\n\
                 {rec_section}\n\
                 # ====================\n# METHODS\n\n\
                 {fn_section}\n\
                 # ====================\n# STRING\n"
            );
            if let Ok(parsed) = erek_abc_file::pandasm::parse_file(wrapped.as_bytes()) {
                wrapped_parsed_ok += 1;
                if let Ok(enc) = encode(&parsed) {
                    wrapped_encoded_ok += 1;
                    let decoded = decode(&enc).unwrap_or_else(|e| {
                        panic!("{rel} (wrapped): encoded bytes failed decode round-trip: {e:?}")
                    });
                    let _ = erek_abc_lift::lift_file(&decoded);
                }
            }
        }
    }
    assert_eq!(
        verifier_count, 62,
        "expected all 62 runtime_core/tests/verifier-tests/*.pa files"
    );
    assert_eq!(
        wrapped_parsed_ok, 10,
        "expected 10 ECMAScript-compatible static-core .pa files to parse cleanly under 4-banner wrapper"
    );
    assert_eq!(
        wrapped_encoded_ok, 9,
        "expected 9 parsed static-core .pa files to encode + decode round-trip cleanly (1 negative verifier-test hits typed EncodeError)"
    );
    eprintln!(
        "pandasm+verifier-tests gate: total={} verifier={} raw_parsed_ok={} wrapped_parsed_ok={} wrapped_encoded_ok={}",
        files.len(),
        verifier_count,
        raw_parsed_ok,
        wrapped_parsed_ok,
        wrapped_encoded_ok
    );
}
