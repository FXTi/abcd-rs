//! Opt-in corpus test (requires the exported GHCR corpus): for every
//! manifest row with `runtime.status == "passed"` (1149 fixtures) plus
//! the three runtime-not-applicable N73 `call_this_range_with_name`
//! fixtures (the rewrite is their only gate; 1152 candidates),
//! decode → `erek_abc_lift::lift_file` (v0.2 lift) → ir2 verify → lower →
//! encode, writing the result to `$EREK_LOWERED_DIR/<variant>/` for the
//! black-box VM oracle (`scripts/compare-rewritten-corpus.py`).
//!
//! Two variants are produced per fixture (mirroring the v0.1 driver's
//! `lift`/`opt` pair):
//!
//! - `v2lift`: decode → lift → verify → `erek_abc_lower::lower_function` +
//!   `to_method_body` every function → splice → `erek_abc_file::encode` —
//!   also the byte-identity faithfulness baseline against the v0.1
//!   pipeline's `lift` tree.
//! - `v2opt`: decode → lift → verify → `erek_opt::optimize_module` →
//!   RE-VERIFY (post-optimize; N27/N28 hygiene gate) → lower → encode —
//!   the byte-identity comparison target for the v0.1 pipeline's `opt`
//!   tree.
//! - `v2inline` (v2-P3b, D2): decode → lift → verify →
//!   `erek_opt::inline::inline_module` (OPT-IN — never part of
//!   `optimize_module`, so the v2lift/v2opt gates are untouched) →
//!   RE-VERIFY → lower → encode. Byte output WILL differ from v2lift
//!   (that is the point); the gate is the VM oracle (inlining must not
//!   change observable behavior) plus determinism. Aggregate inline
//!   statistics (sites inlined, instructions cloned, skip-reason
//!   histogram) are printed at the end as `INLINE-STATS`/`INLINE-SKIP`
//!   lines. The v2inline determinism double-run (re-run the whole rewrite
//!   per fixture from a fresh front-end, assert byte-identical encodes)
//!   is ON by default (W6, q-P2); `EREK_INLINE_DETERMINISM=0` opts out.
//!
//! ## Gate 2 (v2opt vs v0.1 opt byte-identity) — ACCEPTED form
//!
//! Maintainer ruling (2026-09-21, v2-P3): the accepted divergence set is
//! **1149/1149 minus the 53 N62 files minus 90 v2-P3 files**, all
//! attributed (mechanisms documented in `erek-opt/src/lib.rs`):
//!
//! - **P3-M1 (72 files)**: v0.1's fold engines re-materialize a folded
//!   NaN/+∞ as `LiteralNumber` → isel `fldai`; v0.2's pooled
//!   `Const::Number` keeps the canonical bits → `ldnan`/`ldinfinity`.
//!   v0.2 preserves the opcode identity v0.1 degrades; VM-identical.
//! - **P3-M2 (12 files)**: v0.1's ADCE hand-list marked `DefineFunc`
//!   essential; the v0.2 effects table derives honest effects
//!   (vendor `RuntimeDefinefunc` runs no user code,
//!   runtime_stubs-inl.h:2459-2505), so ADCE deletes dead
//!   definefunc+closure chains. Sound dead-code removal.
//! - **N63 (6 files)**: v0.1's SCCP lattice left exception-param values
//!   at Top (the lattice identity), folding phis that mix a constant
//!   with the exception object to the constant; v0.2 resolves
//!   `ValueDef::ExceptionParam` to Bottom and keeps the phi — strictly
//!   more sound (v0.1 frozen; superseded).
//!
//! All three are VM-neutral: the v2opt tree passes the VM oracle
//! 1149/1149 (image sha256:5e7627…).
//!
//! Per fixture and variant this is all-or-nothing: if ANY function fails
//! to lower/relocate (`LowerError`, including `UnsupportedInstruction` /
//! `UntraceableEntity`) or encode fails, that variant is not written and
//! the skip is reported as:
//!
//! ```text
//! SKIP <variant> <path> | <category> | <reason>
//! ```
//!
//! with the SAME fixed category vocabulary as the v0.1 driver: `lift`
//! (front-end: read/decode/lift), `verify` (ir2 structural verifier,
//! pre- or post-optimize), `lower-unsupported:<instruction>`
//! (`LowerError::UnsupportedInstruction`),
//! `lower-untraceable:<EntityKind>` (`LowerError::UntraceableEntity`),
//! `lower-other` (any other lower/to_method_body error), `encode`, and
//! `panic` (caught by `catch_unwind`). Successful rewrites are reported
//! as `WROTE <variant> <path> (N functions)`. At the end a sorted
//! category → count histogram is printed per variant.
//!
//! Selection: by default ALL passed rows are processed. Setting
//! `EREK_LOWERED_CASE` to a comma-separated case list (e.g.
//! `EREK_LOWERED_CASE=local/arithmetic`) restricts the run to those
//! cases.
//!
//! Fresh output tree per run: a full run (no `EREK_LOWERED_CASE`) wipes
//! `$EREK_LOWERED_DIR/{v2lift,v2opt}` entirely; a filtered run deletes
//! only the selected fixtures' target files, so stale files from an
//! earlier run never survive a fixture that now skips.
//!
//! The test asserts the expected fixture count was processed; it does NOT
//! assert that all fixtures lowered — skips are data for the oracle run.
//!
//! Run:
//!
//! ```text
//! EREK_LOWERED_DIR=/tmp/erek-lowered-full \
//!   cargo test -p erek-workspace --test lift-lower -- --ignored --nocapture corpus_lower_oracle
//! python3 scripts/compare-rewritten-corpus.py \
//!   exports/corpus/index.jsonl /tmp/erek-lowered-full/v2opt --allow-missing
//! ```
//!
//! Migrated from `erek-abc-lower/tests/corpus_lower_oracle.rs` to the root
//! package's `tests/lift-lower/` target; the root package's manifest dir
//! IS the repo root, so the corpus path resolves without the crate-local
//! `..`.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, BufReader};
use std::path::PathBuf;

use erek_abc_lower::LowerOptions;
use erek_ir::verify_module;
use erek_opt::inline::{InlinePolicy, InlineReport, inline_module};
use erek_opt::optimize_module;
use rayon::prelude::*;

// Shared front-end + rewrite pipeline (verbatim extraction; the test262
// suite runs the same path).
use super::rewrite_pipeline::{Skip, SkipCategory, front_end, guarded, rewrite_fixture};

/// The three rewrite variants, in driver order.
const VARIANTS: [&str; 3] = ["v2lift", "v2opt", "v2inline"];

#[test]
#[ignore = "requires exported GHCR corpus and docker"]
fn passed_corpus_lowered_bodies_written_for_vm_oracle() {
    let root = std::env::var_os("EREK_CORPUS_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|| std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("exports/corpus"));

    // Selection: every row with runtime.status == "passed" plus the three
    // N73 call_this_range_with_name rows (not-applicable; see below),
    // optionally restricted to the comma-separated cases in EREK_LOWERED_CASE.
    // Paths are sorted so reports are deterministic (parsed natively in Rust).
    const N73_CASE: &str =
        "upstream/version_control/API24/bytecode_feature/call_this_range_with_name";
    let case_filter = std::env::var("EREK_LOWERED_CASE").unwrap_or_default();
    let cases_set: BTreeSet<&str> = case_filter
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect();
    let index_file = std::fs::File::open(root.join("index.jsonl")).expect("open index.jsonl");
    let mut selected_paths: Vec<String> = Vec::new();
    for line_res in BufReader::new(index_file).lines() {
        let line = line_res.expect("UTF-8 line in index.jsonl");
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let row: serde_json::Value = serde_json::from_str(trimmed).expect("valid index JSON");
        let status = row["runtime"]["status"].as_str().unwrap_or("");
        let case = row["case"].as_str().unwrap_or("");
        if status != "passed" && case != N73_CASE {
            continue;
        }
        if !cases_set.is_empty() && !cases_set.contains(case) {
            continue;
        }
        let abc = row["abc"].as_str().expect("abc path").to_owned();
        assert!(!abc.contains('\n') && !abc.contains('\t'));
        selected_paths.push(abc);
    }
    selected_paths.sort();
    let paths = selected_paths.join("\n");

    let full_run = case_filter.trim().is_empty();

    // Fresh output tree per run: stale files from an earlier run must not
    // survive a fixture that now skips (the oracle script would otherwise
    // compare outdated bytes). A full run wipes both variant trees; a
    // filtered run deletes only the selected fixtures' target files.
    let out_root = std::env::var_os("EREK_LOWERED_DIR").map(PathBuf::from);
    if let Some(dir) = &out_root {
        if full_run {
            for variant in VARIANTS {
                let sub = dir.join(variant);
                if sub.exists() {
                    std::fs::remove_dir_all(&sub).expect("clear previous oracle output");
                }
            }
        } else {
            for relative in paths.lines() {
                for variant in VARIANTS {
                    let target = dir.join(variant).join(relative);
                    if target.exists() {
                        std::fs::remove_file(&target).expect("clear stale oracle output");
                    }
                }
            }
        }
    }

    let determinism = std::env::var("EREK_INLINE_DETERMINISM").as_deref() != Ok("0")
        && std::env::var_os("CARGO_LLVM_COV").is_none();

    /// One fixture's full three-variant outcome: the exact report lines
    /// the serial loop emitted (replayed in row order), per-variant
    /// skip (category, reason) pairs for the histograms, the encoded
    /// bytes to write per variant, and the inline report (merged even
    /// when the v2inline rewrite then fails, as before).
    struct RowOut {
        lines: Vec<String>,
        wrote: [bool; 3],
        skips: [Option<(String, String)>; 3],
        outputs: [Option<Vec<u8>>; 3],
        inline: Option<InlineReport>,
    }

    fn record(out: &mut RowOut, relative: &str, variant: usize, (category, reason): Skip) {
        let key = category.to_string();
        out.lines.push(format!(
            "SKIP {} {relative} | {key} | {reason}",
            VARIANTS[variant]
        ));
        out.skips[variant] = Some((key, reason));
    }

    // Parallel per-fixture rewrite pipeline (rayon). Each fixture is
    // independent; the indexed collect keeps row order, and the serial
    // fold below replays SKIP/WROTE lines and writes the oracle
    // candidates exactly where the serial loop did.
    let rows_out: Vec<RowOut> = paths
        .par_lines()
        .map(|relative| {
            let mut out = RowOut {
                lines: Vec::new(),
                wrote: [false; 3],
                skips: [None, None, None],
                outputs: [None, None, None],
                inline: None,
            };
            // Front-end stage shared by all variants.
            let (file, module) = match guarded(|| front_end(&root.join(relative))) {
                Ok(pair) => pair,
                Err((category, reason)) => {
                    let key = category.to_string();
                    for (variant, name) in VARIANTS.iter().enumerate() {
                        out.lines
                            .push(format!("SKIP {name} {relative} | {key} | {reason}"));
                        out.skips[variant] = Some((key.clone(), reason.clone()));
                    }
                    return out;
                }
            };

            // Variant: lift-only.
            match guarded(|| rewrite_fixture(&module, &file, LowerOptions::default())) {
                Ok((encoded, functions)) => {
                    out.lines
                        .push(format!("WROTE v2lift {relative} ({functions} functions)"));
                    out.outputs[0] = Some(encoded);
                    out.wrote[0] = true;
                }
                Err(s) => record(&mut out, relative, 0, s),
            }

            // Variant: lift + optimize (optimize mutates the module;
            // re-verify before lowering — the N27/N28 post-opt hygiene
            // gate).
            let opt_result = guarded(|| {
                let mut optimized = module.clone();
                optimize_module(&mut optimized);
                let report = verify_module(&optimized);
                if !report.is_ok() {
                    return Err((
                        SkipCategory::Verify,
                        format!("post-optimize verify: {:?}", report.errors),
                    ));
                }
                Ok(optimized)
            });
            let optimized = match opt_result {
                Ok(optimized) => optimized,
                Err(s) => {
                    record(&mut out, relative, 1, s);
                    return out;
                }
            };
            match guarded(|| rewrite_fixture(&optimized, &file, LowerOptions::default())) {
                Ok((encoded, functions)) => {
                    out.lines
                        .push(format!("WROTE v2opt {relative} ({functions} functions)"));
                    out.outputs[1] = Some(encoded);
                    out.wrote[1] = true;
                }
                Err(s) => record(&mut out, relative, 1, s),
            }

            // Variant: lift + inline (OPT-IN — the D2 inline pass, never
            // part of optimize_module; re-verify after inlining — zero
            // verifier errors is the hard gate). LowerOptions::default():
            // inline does not optimize, so no frame-init pruning.
            let inline_result = guarded(|| {
                let mut inlined = module.clone();
                let report = inline_module(&mut inlined, &InlinePolicy::default());
                let verify = verify_module(&inlined);
                if !verify.is_ok() {
                    return Err((
                        SkipCategory::Verify,
                        format!("post-inline verify: {:?}", verify.errors),
                    ));
                }
                Ok((inlined, report))
            });
            let (inlined, report) = match inline_result {
                Ok(pair) => pair,
                Err(s) => {
                    record(&mut out, relative, 2, s);
                    return out;
                }
            };
            out.inline = Some(report);
            match guarded(|| rewrite_fixture(&inlined, &file, LowerOptions::default())) {
                Ok((encoded, functions)) => {
                    out.lines
                        .push(format!("WROTE v2inline {relative} ({functions} functions)"));
                    if determinism {
                        // Two inline-on rewrites of the same fixture must be
                        // byte-identical (fresh front-end: decode → lift →
                        // inline → lower → encode again).
                        let second = guarded(|| {
                            let (file2, module2) = front_end(&root.join(relative))?;
                            let mut inlined2 = module2;
                            inline_module(&mut inlined2, &InlinePolicy::default());
                            let verify2 = verify_module(&inlined2);
                            if !verify2.is_ok() {
                                return Err((
                                    SkipCategory::Verify,
                                    format!("post-inline re-verify: {:?}", verify2.errors),
                                ));
                            }
                            rewrite_fixture(&inlined2, &file2, LowerOptions::default())
                        });
                        match second {
                            Ok((encoded2, _)) => assert_eq!(
                                encoded, encoded2,
                                "inline-on rewrite must be deterministic: {relative}"
                            ),
                            Err((category, reason)) => panic!(
                                "determinism re-run failed for {relative}: {category} | {reason}"
                            ),
                        }
                    }
                    out.outputs[2] = Some(encoded);
                    out.wrote[2] = true;
                }
                Err(s) => record(&mut out, relative, 2, s),
            }
            out
        })
        .collect();

    // Serial fold in row order: replay the report lines, write the
    // oracle candidates, fold the histograms and inline stats.
    let mut fixtures = 0usize;
    let mut wrote = [0usize; 3];
    let mut histograms: [BTreeMap<String, usize>; 3] =
        [BTreeMap::new(), BTreeMap::new(), BTreeMap::new()];
    let mut inline_stats = InlineReport::default();

    for (relative, row) in paths.lines().zip(&rows_out) {
        fixtures += 1;
        for line in &row.lines {
            eprintln!("{line}");
        }
        for variant in 0..3 {
            if row.wrote[variant] {
                wrote[variant] += 1;
            }
            if let Some((key, _)) = &row.skips[variant] {
                *histograms[variant].entry(key.clone()).or_insert(0) += 1;
            }
            if let (Some(dir), Some(encoded)) = (&out_root, &row.outputs[variant]) {
                let target = dir.join(VARIANTS[variant]).join(relative);
                std::fs::create_dir_all(target.parent().unwrap()).unwrap();
                std::fs::write(target, encoded).expect("write oracle candidate");
            }
        }
        if let Some(report) = &row.inline {
            inline_stats.merge(report);
        }
    }

    if full_run {
        // 1536 runtime-passed fixtures (1149 v1 + 387 official moduletest /
        // compiler interpreter & sendable fixtures from #113) + 3 N73
        // call_this_range_with_name fixtures (runtime not-applicable,
        // rewrite-covered since the N73 fix).
        assert_eq!(fixtures, 1539, "expected 1539 rewrite-covered fixtures");
    }
    assert!(fixtures > 0, "no fixtures selected");
    eprintln!(
        "corpus lower oracle rewrite: v2lift wrote {} skipped {}; \
         v2opt wrote {} skipped {}; v2inline wrote {} skipped {} (fixtures: {})",
        wrote[0],
        histograms[0].values().sum::<usize>(),
        wrote[1],
        histograms[1].values().sum::<usize>(),
        wrote[2],
        histograms[2].values().sum::<usize>(),
        fixtures
    );
    for (variant, name) in VARIANTS.iter().enumerate() {
        eprintln!("HISTOGRAM {name}:");
        for (category, count) in &histograms[variant] {
            eprintln!("  {category}: {count}");
        }
    }
    eprintln!(
        "INLINE-STATS sites_inlined={} insts_inlined={} (fixtures: {})",
        inline_stats.sites_inlined, inline_stats.insts_inlined, fixtures
    );
    eprintln!("INLINE-SKIP-HISTOGRAM:");
    for (reason, count) in &inline_stats.skips {
        eprintln!("  {}: {count}", reason.label());
    }
    if full_run {
        // W8 (q-P2, maintainer-approved 2026-09-25): a lowering regression
        // that starts SKIPPING fixtures must fail here — not only two steps
        // later in the python VM oracle (missing-candidate). The skip
        // histograms stay printed above for forensics; zero is now gated.
        for (variant, name) in VARIANTS.iter().enumerate() {
            let skipped: usize = histograms[variant].values().sum();
            assert_eq!(
                skipped, 0,
                "{name}: {skipped} fixture(s) skipped lowering — a skip is a regression, not data"
            );
        }
    }
}

fn max_ic_slot_end(body: &erek_abc_file::MethodBody) -> u32 {
    use erek_abc_isa::{BytecodeFlags, Operand};
    let mut max_end = 0u32;
    for bc in body.bytecodes().iter() {
        if !bc.has_flag(BytecodeFlags::IC_SLOT) && !bc.has_flag(BytecodeFlags::JIT_IC_SLOT) {
            continue;
        }
        let width = if bc.has_flag(BytecodeFlags::TWO_SLOT) {
            2
        } else {
            1
        };
        if let Some(&Operand::Imm(slot)) = bc.operands().first() {
            max_end = max_end.max((slot as u32) + width);
        }
    }
    max_end
}

fn slot_number_annotation(
    file: &erek_abc_file::File,
    method: &erek_abc_file::Method,
) -> Option<u32> {
    method
        .annotations
        .compile_time
        .iter()
        .chain(method.annotations.runtime.iter())
        .chain(method.annotations.compile_time_type.iter())
        .chain(method.annotations.runtime_type.iter())
        .filter(|ann| {
            file.strings.resolve(ann.class_descriptor) == Some("L_ESSlotNumberAnnotation;")
        })
        .flat_map(|ann| &ann.elements)
        .filter(|e| file.strings.resolve(e.name) == Some("SlotNumber"))
        .find_map(|e| match e.value {
            erek_abc_file::AnnotationValue::U32(v) => Some(v),
            _ => None,
        })
}

fn assert_ic_slots_covered(encoded: &[u8], context: &str) {
    let file = erek_abc_file::decode(encoded).expect("re-decode rewritten output");
    for class in file.classes.values() {
        for method in &class.methods {
            let Some(body) = &method.body else { continue };
            let max_end = max_ic_slot_end(body);
            if max_end == 0 {
                continue;
            }
            let ann = slot_number_annotation(&file, method).unwrap_or_else(|| {
                panic!("{context}: method with IC slots (max end {max_end}) has no SlotNumber annotation")
            });
            assert!(
                ann >= max_end,
                "{context}: SlotNumber annotation {ann} < max IC slot end {max_end}"
            );
        }
    }
}

/// Closes the `runtime.status == "not-applicable"` corpus rewrite holes (`#122`):
/// 1. `local/async-await` (`18` rows) + `local/async-generator` (`3` rows):
///    `v2lift` + `v2opt` rewrite with zero skips and `N20` byte-exact determinism.
/// 2. `call_this_range_with_name` (`3` rows) + `ic-slot-16-overflow` (`18` wide-register
///    rows): `v2lift` + `v2opt` rewrite without nontermination and with synced
///    `_ESSlotNumberAnnotation` (`SlotNumber >= max_ic_slot_end`, preventing `N73` VM SIGSEGV).
#[test]
#[ignore = "requires exported GHCR corpus"]
fn not_applicable_async_ic_slot_and_wide_reg_corpus_gates() {
    let root = std::env::var_os("EREK_CORPUS_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|| std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("exports/corpus"));

    const N73_CASE: &str =
        "upstream/version_control/API24/bytecode_feature/call_this_range_with_name";
    const WIDE_REG_CASE: &str = "upstream/bytecode/ts/ic/ic-slot-16-overflow";

    let index_file = std::fs::File::open(root.join("index.jsonl")).expect("open index.jsonl");
    let mut async_paths = Vec::new();
    let mut ic_and_wide_paths = Vec::new();
    for line_res in BufReader::new(index_file).lines() {
        let line = line_res.expect("UTF-8 line in index.jsonl");
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let row: serde_json::Value = serde_json::from_str(trimmed).expect("valid index JSON");
        let case = row["case"].as_str().unwrap_or("");
        let abc = row["abc"].as_str().expect("abc path").to_owned();
        match case {
            "local/async-await" | "local/async-generator" => async_paths.push(abc),
            N73_CASE | WIDE_REG_CASE => ic_and_wide_paths.push(abc),
            _ => {}
        }
    }
    async_paths.sort();
    ic_and_wide_paths.sort();
    assert_eq!(
        async_paths.len(),
        21,
        "expected 18 async-await + 3 async-generator fixtures"
    );
    assert_eq!(
        ic_and_wide_paths.len(),
        21,
        "expected 3 call_this_range_with_name + 18 ic-slot-16-overflow fixtures"
    );

    async_paths.par_iter().for_each(|relative| {
        let (file, module) = front_end(&root.join(relative))
            .unwrap_or_else(|(cat, reason)| panic!("{relative}: front-end {cat} | {reason}"));
        let (enc_a, fns) = rewrite_fixture(&module, &file, LowerOptions::default())
            .unwrap_or_else(|(cat, reason)| panic!("{relative}: v2lift {cat} | {reason}"));
        assert!(fns > 0);
        let (enc_b, _) = rewrite_fixture(&module, &file, LowerOptions::default())
            .unwrap_or_else(|(cat, reason)| panic!("{relative}: v2lift repeat {cat} | {reason}"));
        assert_eq!(enc_a, enc_b, "N20 determinism on {relative}");
        assert_ic_slots_covered(&enc_a, relative);
    });

    ic_and_wide_paths.par_iter().for_each(|relative| {
        let (file, module) = front_end(&root.join(relative))
            .unwrap_or_else(|(cat, reason)| panic!("{relative}: front-end {cat} | {reason}"));
        let (enc_lift, fns) = rewrite_fixture(&module, &file, LowerOptions::default())
            .unwrap_or_else(|(cat, reason)| panic!("{relative}: v2lift {cat} | {reason}"));
        assert!(fns > 0);
        assert_ic_slots_covered(&enc_lift, &format!("{relative} v2lift"));

        let mut opt_mod = module;
        optimize_module(&mut opt_mod);
        let rep = verify_module(&opt_mod);
        assert!(rep.is_ok(), "{relative}: post-opt verify: {:?}", rep.errors);
        let (enc_opt, _) = rewrite_fixture(&opt_mod, &file, LowerOptions::default())
            .unwrap_or_else(|(cat, reason)| panic!("{relative}: v2opt {cat} | {reason}"));
        assert_ic_slots_covered(&enc_opt, &format!("{relative} v2opt"));
    });
}
