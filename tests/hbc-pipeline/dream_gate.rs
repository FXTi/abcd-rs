//! Live `hermesc` + `hermes` VM Dream Gate (`hbc_dream_gate`) across `project`, `upstream`,
//! and `test262` `.hbc` fixtures (`v84`, `v89`, `v96`, `v98`, `v99`).
//!
//! Pipeline for each of the `6,833` runnable rows (`runtime.status == "recorded"`):
//! 1. `HbcFile::decode` → `lift_hbc` → `verify_module` → `decompile_module(call_entry: true)`.
//! 2. Recompile emitted JavaScript with that row's exact `hermesc` (`v84`, `v89`, `v96`, `v98`, or `v99`)
//!    and verify the recompiled `.hbc` decodes cleanly.
//! 3. Execute on Meta's `hermes` VM (`v89`/`v96`/`v98`/`v99` directly; `v84` via `v96` VM matching the
//!    recorded `runtime.vm` ground truth) and compare `(exit_code == 0, stdout, stderr_error_name)`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use erek_decompile::{EmitOptions, decompile_module};
use erek_hbc_file::HbcFile;
use erek_hbc_lift::{LiftOptions, lift_hbc_with_options};
use erek_ir::verify_module;
use rayon::prelude::*;
use serde::{Deserialize, Serialize};

use crate::{extract_hermes_error_tag, hbc_corpus_root, hermes_cli_root, require_fixtures_strict};

#[derive(Deserialize)]
struct DreamRow {
    hbc: String,
    case: String,
    version: String,
    bytecode_version: u32,
    profile: String,
    origin: OriginInfo,
    runtime: RuntimeTruth,
}

#[derive(Deserialize)]
struct OriginInfo {
    kind: String,
}

#[derive(Deserialize)]
struct RuntimeTruth {
    vm: String,
    status: String,
    exit_code: i32,
    stdout: String,
    stderr_error_name: String,
    timeout: bool,
}

#[derive(Deserialize, Default)]
struct DivergenceLedger {
    #[serde(default)]
    entries: Vec<LedgerEntry>,
}

#[derive(Deserialize)]
struct LedgerEntry {
    hbc: String,
    class: String,
    reason: String,
}

#[derive(Serialize)]
struct GateReport {
    total_runnable: usize,
    passed: usize,
    documented_divergences: usize,
    by_version: BTreeMap<String, usize>,
    by_origin: BTreeMap<String, usize>,
    divergence_classes: BTreeMap<String, usize>,
}

fn scratch_dir() -> PathBuf {
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("erek-hbc-dream-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create scratch dir");
    dir
}

fn load_ledger(repo_root: &Path) -> BTreeMap<String, (String, String)> {
    let p = repo_root.join("scripts/hbc-dream-divergences.json");
    if !p.is_file() {
        return BTreeMap::new();
    }
    let raw = fs::read_to_string(&p).expect("read hbc-dream-divergences.json");
    let parsed: DivergenceLedger =
        serde_json::from_str(&raw).expect("parse hbc-dream-divergences.json");
    let mut map = BTreeMap::new();
    for e in parsed.entries {
        assert!(!e.reason.trim().is_empty(), "empty reason for {}", e.hbc);
        let prev = map.insert(e.hbc.clone(), (e.class, e.reason));
        assert!(prev.is_none(), "duplicate ledger entry for {}", e.hbc);
    }
    map
}

enum RowVerdict {
    Passed,
    Diverged { class: String, detail: String },
}

fn evaluate_row(corpus_root: &Path, cli_root: &Path, row: &DreamRow) -> RowVerdict {
    let p = corpus_root.join(&row.hbc);
    let decomp_res = catch_unwind(AssertUnwindSafe(|| -> Result<(String, bool), String> {
        let raw = fs::read(&p).map_err(|e| format!("read: {e}"))?;
        let file = HbcFile::decode(&raw).map_err(|e| format!("decode: {e}"))?;
        let module = lift_hbc_with_options(
            &file,
            LiftOptions {
                retain_tail_capacity: false,
                parallel: false,
                ..LiftOptions::default()
            },
        )
        .map_err(|e| format!("lift: {e}"))?;
        let vr = verify_module(&module);
        if !vr.is_ok() {
            return Err(format!("verify_module: {:?}", vr.errors));
        }
        let opts = EmitOptions {
            call_entry: true,
            ..EmitOptions::default()
        };
        let d = decompile_module(&module, &opts);
        let has_fallback = !d.stats.fallback_comments.is_empty();
        Ok((d.text, has_fallback))
    }));

    let (js_text, has_fallback) = match decomp_res {
        Ok(Ok(pair)) => pair,
        Ok(Err(e)) => {
            return RowVerdict::Diverged {
                class: "pipeline-error".to_owned(),
                detail: e,
            };
        }
        Err(payload) => {
            let msg = payload
                .downcast::<String>()
                .map(|s| *s)
                .or_else(|e| e.downcast::<&str>().map(|s| (*s).to_owned()))
                .unwrap_or_else(|_| "non-string panic".to_owned());
            return RowVerdict::Diverged {
                class: "decompile-panic".to_owned(),
                detail: msg,
            };
        }
    };

    let td = scratch_dir();
    let js_path = td.join("decompiled.js");
    let hbc_path = td.join("recompiled.hbc");
    fs::write(&js_path, &js_text).expect("write decompiled.js");

    // 1. Recompile with the row's own version's `hermesc` (`v84`, `v89`, or `v96`).
    let hermesc = cli_root.join(&row.version).join("hermesc");
    let mut cmd_rc = Command::new(&hermesc);
    cmd_rc
        .args(["-emit-binary", "-O0", "-w", "-out"])
        .arg(&hbc_path)
        .arg(&js_path);
    let Some(rc) = run_capped_cmd(&mut cmd_rc, &td, "rc", Duration::from_secs(5)) else {
        let _ = fs::remove_dir_all(&td);
        return RowVerdict::Diverged {
            class: "hermesc-timeout".to_owned(),
            detail: format!("hermesc timed out (>5s) on {}", row.hbc),
        };
    };
    if rc.code != Some(0) {
        let _ = fs::remove_dir_all(&td);
        let first_err = rc
            .stderr
            .lines()
            .next()
            .unwrap_or("hermesc failed")
            .to_owned();
        let class = if has_fallback {
            "expected-fallback"
        } else {
            "hermesc-cant"
        };
        return RowVerdict::Diverged {
            class: class.to_owned(),
            detail: first_err,
        };
    }

    // Verify our reader decodes the recompiled `.hbc` at the target version.
    if let Ok(re_bytes) = fs::read(&hbc_path)
        && let Err(e) = HbcFile::decode(&re_bytes).and_then(|f| {
            if f.header.version.as_u32() != row.bytecode_version {
                Err(erek_hbc_file::Error::UnsupportedVersion(
                    f.header.version.as_u32(),
                ))
            } else {
                Ok(())
            }
        })
    {
        let _ = fs::remove_dir_all(&td);
        return RowVerdict::Diverged {
            class: "recompiled-decode-error".to_owned(),
            detail: e.to_string(),
        };
    }

    // 2. Execute on the recorded ground-truth Hermes VM (`v89` or `v96`).
    let exec_hbc = if row.version == row.runtime.vm {
        hbc_path.clone()
    } else {
        let vm_hbc = td.join("vm.hbc");
        let vm_hermesc = cli_root.join(&row.runtime.vm).join("hermesc");
        let mut cmd_vrc = Command::new(&vm_hermesc);
        cmd_vrc
            .args(["-emit-binary", "-O0", "-w", "-out"])
            .arg(&vm_hbc)
            .arg(&js_path);
        let Some(vrc) = run_capped_cmd(&mut cmd_vrc, &td, "vrc", Duration::from_secs(5)) else {
            let _ = fs::remove_dir_all(&td);
            return RowVerdict::Diverged {
                class: "hermesc-timeout".to_owned(),
                detail: format!("vm hermesc timed out (>5s) on {}", row.hbc),
            };
        };
        if vrc.code != Some(0) {
            let _ = fs::remove_dir_all(&td);
            return RowVerdict::Diverged {
                class: "hermesc-cant".to_owned(),
                detail: vrc
                    .stderr
                    .lines()
                    .next()
                    .unwrap_or("vm hermesc failed")
                    .to_owned(),
            };
        }
        vm_hbc
    };

    let hermes_vm = cli_root.join(&row.runtime.vm).join("hermes");
    let mut cmd_vm = Command::new(&hermes_vm);
    cmd_vm.arg("-b").arg(&exec_hbc);
    let Some(rv) = run_capped_cmd(&mut cmd_vm, &td, "vm", Duration::from_secs(4)) else {
        let _ = fs::remove_dir_all(&td);
        return RowVerdict::Diverged {
            class: "vm-timeout".to_owned(),
            detail: format!("hermes VM timed out (>4s) on {}", row.hbc),
        };
    };
    let _ = fs::remove_dir_all(&td);

    let got_code = rv.code.unwrap_or(-1);
    let got_stdout = rv.stdout.as_str();
    let got_stderr = rv.stderr.as_str();
    let got_err_tag = extract_hermes_error_tag(got_stderr);

    let ok_exit = (got_code == 0) == (row.runtime.exit_code == 0);
    let ok_stdout = got_stdout == row.runtime.stdout;
    let ok_err = if row.runtime.exit_code == 0 {
        true
    } else {
        got_err_tag == row.runtime.stderr_error_name
    };

    if ok_exit && ok_stdout && ok_err && !row.runtime.timeout {
        RowVerdict::Passed
    } else {
        let class = if has_fallback {
            "expected-fallback"
        } else {
            "behavior-mismatch"
        };
        RowVerdict::Diverged {
            class: class.to_owned(),
            detail: format!(
                "case={} ({}/{}) expected(rc={}, stdout={:?}, err={:?}) got(rc={}, stdout={:?}, err={:?})",
                row.case,
                row.version,
                row.profile,
                row.runtime.exit_code,
                row.runtime.stdout,
                row.runtime.stderr_error_name,
                got_code,
                got_stdout,
                got_err_tag
            ),
        }
    }
}

struct CmdOut {
    code: Option<i32>,
    stdout: String,
    stderr: String,
}

fn run_capped_cmd(cmd: &mut Command, td: &Path, tag: &str, timeout: Duration) -> Option<CmdOut> {
    let out_path = td.join(format!("{tag}.out"));
    let err_path = td.join(format!("{tag}.err"));
    let out_f = File::create(&out_path).expect("create stdout temp");
    let err_f = File::create(&err_path).expect("create stderr temp");
    cmd.stdin(Stdio::null())
        .stdout(Stdio::from(out_f))
        .stderr(Stdio::from(err_f));
    let mut child = cmd.spawn().expect("spawn oracle binary");
    let deadline = Instant::now() + timeout;
    loop {
        if let Some(status) = child.try_wait().expect("try_wait") {
            let stdout =
                String::from_utf8_lossy(&fs::read(&out_path).unwrap_or_default()).into_owned();
            let stderr =
                String::from_utf8_lossy(&fs::read(&err_path).unwrap_or_default()).into_owned();
            return Some(CmdOut {
                code: status.code(),
                stdout,
                stderr,
            });
        }
        if Instant::now() >= deadline {
            let _ = child.kill();
            let _ = child.wait();
            return None;
        }
        std::thread::sleep(Duration::from_millis(2));
    }
}

#[test]
#[ignore = "requires hydrated exports/hbc-corpus and exports/hermes-cli (./scripts/fetch-corpus.sh hbc-all)"]
fn hbc_dream_gate() {
    let corpus_root = hbc_corpus_root();
    let cli_root = hermes_cli_root();
    if !corpus_root.join("index.jsonl").is_file() || !cli_root.join("v99/hermes").is_file() {
        assert!(
            !require_fixtures_strict(),
            "missing {} or {} while EREK_REQUIRE_FIXTURES=1",
            corpus_root.display(),
            cli_root.display()
        );
        eprintln!(
            "skipping hbc_dream_gate: fixtures or hermes-cli absent ({} / {})",
            corpus_root.display(),
            cli_root.display()
        );
        return;
    }

    let index_text =
        fs::read_to_string(corpus_root.join("index.jsonl")).expect("read hbc index.jsonl");
    let runnable: Vec<DreamRow> = index_text
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str::<DreamRow>(l).expect("parse DreamRow"))
        .filter(|r| r.runtime.status == "recorded")
        .collect();
    assert!(
        runnable.len() >= 6800,
        "expected >= 6,800 runnable Dream Gate rows, found {}",
        runnable.len()
    );

    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let ledger = load_ledger(repo_root);

    let verdicts: Vec<RowVerdict> = runnable
        .par_iter()
        .map(|row| evaluate_row(&corpus_root, &cli_root, row))
        .collect();

    let mut passed = 0usize;
    let mut documented = 0usize;
    let mut by_version: BTreeMap<String, usize> = BTreeMap::new();
    let mut by_origin: BTreeMap<String, usize> = BTreeMap::new();
    let mut div_classes: BTreeMap<String, usize> = BTreeMap::new();
    let mut seen_diverged: BTreeSet<String> = BTreeSet::new();
    let mut undocumented: Vec<String> = Vec::new();
    let mut all_diverged_jsonl: Vec<String> = Vec::new();

    for (row, verdict) in runnable.iter().zip(verdicts) {
        *by_version.entry(row.version.clone()).or_insert(0) += 1;
        *by_origin.entry(row.origin.kind.clone()).or_insert(0) += 1;
        match verdict {
            RowVerdict::Passed => {
                passed += 1;
            }
            RowVerdict::Diverged { class, detail } => {
                *div_classes.entry(class.clone()).or_insert(0) += 1;
                seen_diverged.insert(row.hbc.clone());
                all_diverged_jsonl.push(
                    serde_json::to_string(&serde_json::json!({
                        "hbc": row.hbc,
                        "origin": row.origin.kind,
                        "version": row.version,
                        "profile": row.profile,
                        "class": class,
                        "detail": detail,
                    }))
                    .expect("serialize diverged jsonl"),
                );
                if let Some((expected_class, _reason)) = ledger.get(&row.hbc) {
                    if expected_class == &class {
                        documented += 1;
                    } else {
                        undocumented.push(format!(
                            "{}: ledger class {:?} != actual {:?} ({detail})",
                            row.hbc, expected_class, class
                        ));
                    }
                } else {
                    undocumented.push(format!("{}: [{class}] {detail}", row.hbc));
                }
            }
        }
    }

    let stale: Vec<String> = ledger
        .keys()
        .filter(|k| !seen_diverged.contains(*k))
        .cloned()
        .collect();

    let report_dir = repo_root.join("target/hbc-dream-gate");
    fs::create_dir_all(&report_dir).expect("mkdir target/hbc-dream-gate");
    fs::write(
        report_dir.join("divergences.jsonl"),
        all_diverged_jsonl.join("\n")
            + if all_diverged_jsonl.is_empty() {
                ""
            } else {
                "\n"
            },
    )
    .expect("write divergences.jsonl");
    let report = GateReport {
        total_runnable: runnable.len(),
        passed,
        documented_divergences: documented,
        by_version,
        by_origin,
        divergence_classes: div_classes.clone(),
    };
    fs::write(
        report_dir.join("report.json"),
        serde_json::to_string_pretty(&report).expect("serialize GateReport") + "\n",
    )
    .expect("write report.json");

    eprintln!(
        "HBC-DREAM-GATE total={} passed={} documented={} undocumented={} stale={} classes={:?}",
        runnable.len(),
        passed,
        documented,
        undocumented.len(),
        stale.len(),
        div_classes
    );

    assert!(
        undocumented.is_empty() && stale.is_empty(),
        "hbc_dream_gate failed (undocumented={}, stale={}):\nUndocumented (first 40):\n  {}\nStale:\n  {}",
        undocumented.len(),
        stale.len(),
        undocumented
            .iter()
            .take(40)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n  "),
        stale.join("\n  ")
    );
}
