//! The test262 dream gate (test262 P3): decompile → es2abc recompile →
//! ark_js_vm RECORDED-behavior comparison over the test262 corpus rows
//! (`origin.kind == "test262"`, `runtime.status == "recorded"` — raw
//! behavior records: exit_code/stdout/stderr/timeout, never pass/fail
//! judgments; all 24.0.0.0/baseline, script mode).
//!
//! This suite is the generator + determinism/panic assertion, mirroring
//! `dream_gate.rs` (the 1149-row project-corpus gate) with three
//! deliberate differences:
//!
//! - Row source: the 2685 test262 rows, NOT the runtime-passed project
//!   set. `corpus_decompile`/`corpus_stage_a` stay scoped to the 2832
//!   non-test262 rows — THIS module is the test262 first contact.
//! - Gate root: `target/dream-gate-t262/` (never committed), so the
//!   two gates never clobber each other's artifacts. A FILTERED index
//!   (test262 rows only) is written to
//!   `target/dream-gate-t262/index.jsonl` for
//!   `scripts/compare-rewritten-corpus.py --recorded` — comparing the
//!   full index would drag in the 1149 passed rows, whose candidates
//!   do not exist under this gate root.
//! - Oracle semantics: `compare-rewritten-corpus.py --recorded
//!   --recorded-stderr error-name` (the upstream test262 runner's
//!   stderr rule; see tests/lift-lower/test262_vm.rs for the empirical
//!   justification — 2659/2685 rows exit 0 with empty stderr, the 26
//!   throwing rows embed unreproducible baked paths in stderr).
//!
//! Panics: decode/lift/decompile run under `catch_unwind`; ANY panic is
//! a real decompiler bug (a corpus row must never crash the pipeline)
//! and fails the generate step with the offending rows listed.
//!
//! Run:
//!
//! ```text
//! cargo test -p erek-workspace --test lift-decompile --release -- --ignored --nocapture dream_gate_t262
//! python3 scripts/dream-gate.py --gate-dir target/dream-gate-t262 \
//!   --index target/dream-gate-t262/index.jsonl \
//!   --recorded --recorded-stderr error-name \
//!   --expect-divergences scripts/test262-dream-divergences.json --jobs 8
//! ```

use crate::common;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

use erek_decompile::emit::{EmitOptions, decompile_module};
use rayon::prelude::*;

/// The gate root inside `target/` (never committed).
fn gate_root() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join("dream-gate-t262")
}

/// The test262 manifest rows parsed directly in Rust (`abc, case, version, profile, compile_mode`),
/// writing the filtered verbatim `test262` rows to `<gate>/index.jsonl` for the compare script.
fn t262_rows(root: &Path, gate: &Path) -> Vec<(String, String, String, String, String)> {
    use std::io::{BufRead, BufReader};
    std::fs::create_dir_all(gate).expect("create gate root");
    let index_file = std::fs::File::open(root.join("index.jsonl")).expect("open index.jsonl");
    let mut selected_jsonl = String::new();
    let mut out = Vec::new();
    for line_res in BufReader::new(index_file).lines() {
        let line = line_res.expect("UTF-8 line in index.jsonl");
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let row: serde_json::Value = serde_json::from_str(trimmed).expect("valid index JSON");
        if row["origin"]["kind"].as_str() == Some("test262")
            && row["runtime"]["status"].as_str() == Some("recorded")
        {
            selected_jsonl.push_str(trimmed);
            selected_jsonl.push('\n');
            let is_mod = row["compile"]["command"]
                .as_array()
                .is_some_and(|arr| arr.iter().any(|v| v.as_str() == Some("--module")));
            let cmode = if is_mod { "module" } else { "script" };
            out.push((
                row["abc"].as_str().expect("abc").to_owned(),
                row["case"].as_str().expect("case").to_owned(),
                row["version"].as_str().expect("version").to_owned(),
                row["profile"].as_str().expect("profile").to_owned(),
                cmode.to_owned(),
            ));
        }
    }
    std::fs::write(gate.join("index.jsonl"), selected_jsonl).expect("write filtered t262 index");
    out
}

/// The hard-fallback ops relevant to the EXPECTED-FALLBACK triage
/// bucket (same list as the project-corpus dream gate).
const HARD7: &[&str] = &[
    "IteratorReturn",
    "IteratorThrow",
    "DefineSendableClass",
    "ResumeGenerator",
    "GetResumeMode",
    "AsyncResolve",
    "AsyncReject",
    "SuspendGenerator(async-machinery)",
    "AsyncFunctionEnter",
    "GetTemplateObject",
];

fn json_escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

#[test]
#[ignore = "requires exported GHCR corpus and python3"]
fn dream_gate_t262_generate() {
    generate();
}

/// Generate the decompiled tree + manifest + filtered index; returns
/// the row count. Asserts the 2685-row shape and ZERO panics.
fn generate() -> usize {
    let root = common::corpus_root();
    let gate = gate_root();
    let rows = t262_rows(&root, &gate);
    assert_eq!(rows.len(), 3533, "the recorded test262 corpus");
    assert!(
        rows.iter()
            .all(|(_, _, v, p, _)| v == "24.0.0.0" && p == "baseline"),
        "test262 rows are all 24.0.0.0/baseline"
    );

    let src_root = gate.join("src");
    std::fs::create_dir_all(&src_root).expect("create gate src root");

    enum RowOutcome {
        Ok {
            is_module: bool,
            js_bytes: usize,
            fallback_comments: BTreeMap<&'static str, usize>,
            manifest_line: String,
        },
        Panic {
            abc: String,
            msg: String,
        },
    }

    let check_determinism = std::env::var_os("CARGO_LLVM_COV").is_none();
    let outcomes: Vec<RowOutcome> = rows
        .par_iter()
        .map(|(abc, case, version, profile, cmode)| {
            let data = std::fs::read(root.join(abc)).expect("read fixture");
            let opts = EmitOptions {
                call_entry: true,
                ..EmitOptions::default()
            };
            let attempt = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let file = erek_abc_file::decode(&data).expect("decode fixture");
                let module = erek_abc_lift::lift_file(&file).expect("lift fixture");
                let d1 = decompile_module(&module, &opts);
                if check_determinism {
                    let d2 = decompile_module(&module, &opts);
                    assert_eq!(d1.text, d2.text, "non-deterministic output in {abc}");
                }
                let is_module = cmode == "module"
                    || !module.imports.is_empty()
                    || !module.exports.is_empty()
                    || !module.module_requests.is_empty();
                (d1, is_module)
            }));
            let (d1, is_module) = match attempt {
                Ok(pair) => pair,
                Err(payload) => {
                    let msg = payload
                        .downcast::<String>()
                        .map(|s| *s)
                        .or_else(|e| e.downcast::<&str>().map(|s| s.to_string()))
                        .unwrap_or_else(|_| "non-string panic".to_string());
                    return RowOutcome::Panic {
                        abc: abc.clone(),
                        msg,
                    };
                }
            };

            let js_path = src_root.join(format!("{abc}.js"));
            std::fs::create_dir_all(js_path.parent().expect("parent")).expect("mkdirs");
            std::fs::write(&js_path, &d1.text).expect("write js");

            let hard: Vec<&str> = HARD7
                .iter()
                .copied()
                .filter(|op| d1.stats.fallback_comments.contains_key(op))
                .collect();
            let hard_json = hard
                .iter()
                .map(|op| format!("\"{}\"", json_escape(op)))
                .collect::<Vec<_>>()
                .join(", ");
            let mut row = String::new();
            write!(
                row,
                "{{\"abc\": \"{}\", \"case\": \"{}\", \"version\": \"{}\", \"profile\": \"{}\", \"module\": {}, \"hard_fallbacks\": [{}], \"cross_arm_residual\": {}, \"functions_with_fallbacks\": {}, \"js_bytes\": {}}}",
                json_escape(abc),
                json_escape(case),
                version,
                profile,
                is_module,
                hard_json,
                d1.stats.structure.cross_arm_notes,
                d1.stats.functions_with_fallbacks,
                d1.text.len(),
            )
            .expect("write row");
            RowOutcome::Ok {
                is_module,
                js_bytes: d1.text.len(),
                fallback_comments: d1.stats.fallback_comments,
                manifest_line: row,
            }
        })
        .collect();

    let mut manifest = String::new();
    let mut total_bytes = 0usize;
    let mut module_fixtures = 0usize;
    let mut panics: Vec<(String, String)> = Vec::new();
    let mut fallback_ops: BTreeMap<&'static str, usize> = BTreeMap::new();
    for outcome in outcomes {
        match outcome {
            RowOutcome::Ok {
                is_module,
                js_bytes,
                fallback_comments,
                manifest_line,
            } => {
                if is_module {
                    module_fixtures += 1;
                }
                total_bytes += js_bytes;
                for (op, count) in fallback_comments {
                    *fallback_ops.entry(op).or_default() += count;
                }
                manifest.push_str(&manifest_line);
                manifest.push('\n');
            }
            RowOutcome::Panic { abc, msg } => {
                panics.push((abc, msg));
            }
        }
    }
    std::fs::write(gate.join("decompile-manifest.jsonl"), manifest).expect("write manifest");
    eprintln!(
        "DREAM-GATE-T262-GEN rows={} decompiled={} modules={} js_bytes={} -> {}",
        rows.len(),
        rows.len() - panics.len(),
        module_fixtures,
        total_bytes,
        gate.display()
    );
    eprintln!("DREAM-GATE-T262-FALLBACKS {fallback_ops:?}");
    if !panics.is_empty() {
        eprintln!("DREAM-GATE-T262-PANICS ({}):", panics.len());
        for (abc, msg) in &panics {
            eprintln!("  {abc}: {}", msg.lines().next().unwrap_or(""));
        }
    }
    assert!(
        panics.is_empty(),
        "decompile panicked on {} test262 rows (real bugs — see above)",
        panics.len()
    );
    rows.len()
}

/// The full test262 gate: generate, then run `scripts/dream-gate.py`
/// pointed at THIS gate root (es2abc recompile at 24.0.0.0/baseline,
/// script mode; ark_js_vm recorded-behavior compare; triage in CI per `design/ci.md`).
///
/// GATE FORM (test262 P3, decided from the first-contact measurement
/// 2026-09-27, image sha256:45f4daf6): the compare gate is the B-plan
/// hard-error discipline (`--expect-divergences
/// scripts/test262-dream-divergences.json`): every missing/failing row
/// must be listed in the ledger and every listed row must still be
/// missing/failing, so the ledger self-cleans (a fixed row that was not
/// delisted fails the run). On top of that this test asserts the
/// first-contact pass floor below. Rationale: decompile-bug is NOT
/// zero (225 rows), so a hard zero-bucket gate is impossible — but the
/// bugs are REAL findings, registered per-row in the ledger under named
/// classes, never silently absorbed.
///
/// FIRST-CONTACT MEASUREMENT (full 2685 rows, local qemu/docker,
/// --jobs 8; image sha256:45f4daf6):
///
/// - decompile/generate: 6.1s (remote x86_64 release; 2685 decompiled,
///   ZERO panics, 0 modules, 39.8 MB JS; fallback ops: GetResumeMode
///   ×15, ResumeGenerator ×15, Param(funcobj) ×51).
/// - es2abc recompile: ~3m46s (2673/2685 recompiled; 12 SyntaxError
///   rejects — all ours: super/yield out of context, one invalid LHS).
/// - VM compare: ~8m6s (inflated by the 86 hang rows' VM timeouts).
///
/// Histogram: pass 2451 / decompile-bug 225 / es2abc-cant 0 /
/// expected-fallback 9 / fixture-unsupported 0. The 225 decompile-bug
/// rows cluster into 15 named classes (see the ledger's $comment); the
/// three largest with verified minimal repros:
///
/// - decompile-bug-for-in-iterator-stalls (85): the for-in loop
///   reconstruction emits a SELF-assigning back-edge (`v309 = v309`) —
///   the GetPropIterator/NextPropName plumbing never advances, the loop
///   hangs (VM timeout). SILENT bug: only "plumbing" comments, no
///   counted fallback.
/// - decompile-bug-readonly-global-name-collision (26): the emitter
///   names a local temp after the property it loads (`const NaN =
///   Number.NaN`); es2abc compiles a local named NaN/undefined as an
///   ASSIGNMENT TO THE READ-ONLY GLOBAL → TypeError. Minimal repro
///   verified against the image (`function f(){ const NaN = 5; ... }`).
/// - decompile-bug-top-level-this-undefined (9): FIXED (N74-W3,
///   delisted). The call_entry wrapper rebound script-level `this`
///   from globalThis to undefined under es2abc/ark_js_vm (a plain
///   function call has an undefined receiver under es2abc's strict
///   functions; Node's sloppy mode masked it). The entry call now
///   emits `func_main_0.call(this)` — the emitted file's own top-level
///   receiver is exactly what the VM bound for the original entry:
///   globalThis for a script main, undefined for a module.
///
/// The pass floor below guards regressions; raise it as ledger classes
/// are fixed and delisted.
#[test]
#[ignore = "requires exported GHCR corpus, python3, and LOCAL docker"]
fn dream_gate_t262_oracle() {
    generate();
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let script = manifest_dir.join("scripts").join("dream-gate.py");
    let out = std::process::Command::new("python3")
        .arg(&script)
        .arg("--gate-dir")
        .arg(gate_root())
        .arg("--index")
        .arg(gate_root().join("index.jsonl"))
        .arg("--recorded")
        .arg("--recorded-stderr")
        .arg("error-name")
        .arg("--expect-divergences")
        .arg(manifest_dir.join("scripts/test262-dream-divergences.json"))
        .arg("--jobs")
        .arg("8")
        .output()
        .expect("run dream-gate.py (docker, local only)");
    let text =
        String::from_utf8_lossy(&out.stdout).to_string() + &String::from_utf8_lossy(&out.stderr);
    eprintln!("{text}");
    // The ledger gate: dream-gate.py propagates the compare script's
    // --expect-divergences failure (undocumented or stale divergence).
    assert!(
        out.status.success(),
        "dream-gate.py failed (ledger gate or script error) — see output above"
    );
    let report = gate_root().join("dream-gate-report.json");
    let report: crate::dream_gate::serde_jsonless::Report =
        crate::dream_gate::serde_jsonless::parse(
            &std::fs::read_to_string(&report).expect("report"),
        );
    eprintln!(
        "DREAM-GATE-T262-ASSERT pass={} decompile-bug={} es2abc-cant={} expected-fallback={} fixture-unsupported={}",
        report.pass,
        report.decompile_bug,
        report.es2abc_cant,
        report.expected_fallback,
        report.fixture_unsupported
    );
    // The first-contact acceptance floor (see the header comment). The
    // hard gate proper is the ledger inside the compare script; this
    // assert only guards regressions below the measured floor.
    assert!(
        report.pass >= T262_PASS_FLOOR,
        "test262 dream gate regression: pass {} < {}",
        report.pass,
        T262_PASS_FLOOR
    );
}

/// The measured first-contact pass floor (test262 P3, 2026-09-27):
/// N74 wave (2026-09-27): pass 2666 / decompile-bug 10 / expected-fallback 9
/// (the misc-assertion class holds the 10 documented residuals; the
/// expected-fallback class is the generator-machinery loud fallbacks).
/// N74 residual (2026-09-28): the labeled for-in row
/// (statements/labeled/S12.12_A1_T1) fixed + delisted — 2667.
/// N77 (2026-09-28): A7_T2 re-included after the continuation
/// de-absorption (its emission dropped ~12MB -> ~29KB) — the gate is
/// back to the full 2685 rows; the floor pins the post-wave state and
/// the ledger gates the rest.
/// N78 (2026-09-28): try/S12.14_A9_T5 fixed (the loop-cut do-while
/// driver, `Ctx::try_loop_cut_do_while`) and delisted — the
/// decompile-bug ledger bucket is EMPTY — 2676.
/// Round 5 (#86 D1, 2026-11-27): pre-throw exceptional PhiAssign hoisting
/// fixed GeneratorPrototype/throw/try-catch-within-catch (delisted) — 2677.
/// #113 (`corpus-abc-v2`, 2026-12-04): widened `test262` via upstream
/// `es2panda/test/test262harness.js` + `includes:` + `async` + `module`
/// (`2,685` -> `3,533` rows): `3,500 / 3,533` pass; `33` documented rows
/// in `scripts/test262-dream-divergences.json`.
const T262_PASS_FLOOR: usize = 3500;
