//! Mechanical Workspace Dependency-Ring Conformance Gate (`#107`, `ADR-25.3`).
//!
//! Enforces the `AGENTS.md` §2 and `ADR-25` crate dependency ring across every
//! member of the root Cargo workspace via `cargo metadata`:
//! 1. Every workspace member's `normal` and `build` internal workspace
//!    dependencies must be a subset of its layer allowlist (any unknown new
//!    workspace crate fails closed until added explicitly here).
//! 2. Zero-dependency leaf crates (`erek-ir`, `erek-abc`, `erek-hbc`,
//!    `erek-pkg`) carry zero internal workspace dependencies across `normal`,
//!    `build`, AND `dev` edges (`erek-opt` enforces its strict `normal` +
//!    `build` allowlist `&["erek-ir"]` while permitting container / pipeline
//!    `[dev-dependencies]`).
//! 3. Zero `erek-abc*` <-> `erek-hbc*` cross-pillar dependencies.
//! 4. Zero upward edges from core crates into `erek-model-*` or `erek-cli`.
//! 5. Only `erek-cli` may depend on `mimalloc` (`ADR-12`).

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).to_path_buf()
}

fn cargo_bin() -> String {
    std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_owned())
}

fn allowed_runtime_workspace_deps(pkg: &str) -> Option<&'static [&'static str]> {
    Some(match pkg {
        // Layer 1: Container & ISA Base (Zero-Dep Leaves)
        "erek-abc" | "erek-hbc" | "erek-pkg" => &[],

        // Layer 2: Semantic SSA IR (Zero-Dep Leaf)
        "erek-ir" => &[],

        // Layer 3: IR Passes & Analysis
        "erek-opt" => &["erek-ir"],
        "erek-analysis" => &["erek-ir"],
        "erek-taint" => &["erek-ir", "erek-analysis"],
        "erek-decompile" => &["erek-ir"],

        // Layer 4: Bidirectional Format <-> IR Bridges
        "erek-abc-ir" => &["erek-abc", "erek-ir"],
        "erek-hbc-ir" => &["erek-hbc", "erek-ir"],

        // Layer 4b: Platform Model Packs (Stages 1B / 2 / 3)
        "erek-model-ohos" => &["erek-ir", "erek-analysis", "erek-taint", "erek-decompile"],
        "erek-model-rn" => &["erek-ir", "erek-analysis", "erek-taint"],
        "erek-model-rnoh" => &[
            "erek-ir",
            "erek-analysis",
            "erek-taint",
            "erek-model-ohos",
            "erek-model-rn",
            "erek-pkg",
        ],

        // Layer 5: Pure-Rust Top-Level Facade & Root Integration Harness
        "erek" => &["erek-pkg", "erek-abc", "erek-hbc", "erek-ir"],
        "erek-workspace" => &[],

        _ => return None,
    })
}

#[test]
fn workspace_crates_obey_layered_dependency_ring_and_allocator_policy() {
    let root = workspace_root();
    let out = Command::new(cargo_bin())
        .current_dir(&root)
        .args(["metadata", "--no-deps", "--locked", "--format-version", "1"])
        .output()
        .expect("run cargo metadata --no-deps --locked");
    assert!(
        out.status.success(),
        "cargo metadata failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );

    let meta: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse cargo metadata JSON");
    let packages = meta["packages"]
        .as_array()
        .expect("metadata.packages array");

    let mut workspace_names = BTreeSet::new();
    for pkg in packages {
        let name = pkg["name"].as_str().expect("package name");
        workspace_names.insert(name.to_owned());
    }

    let mut violations: Vec<String> = Vec::new();
    let mut seen_pkgs: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();

    for pkg in packages {
        let name = pkg["name"].as_str().expect("package name");
        let deps = pkg["dependencies"]
            .as_array()
            .expect("package.dependencies array");

        let allowed_opt = allowed_runtime_workspace_deps(name);
        if name != "erek-cli" && allowed_opt.is_none() {
            violations.push(format!(
                "[{name}] unlisted workspace crate; register its dependency ring in tests/dependency_ring_gate.rs"
            ));
        }

        let mut internal_edges: Vec<(String, String)> = Vec::new();
        for dep in deps {
            let dep_name = dep["name"].as_str().expect("dep name");
            let kind = dep["kind"].as_str().unwrap_or("normal");

            // ADR-12: Only `erek-cli` may depend on `mimalloc`.
            if (dep_name == "mimalloc" || dep_name == "libmimalloc-sys") && name != "erek-cli" {
                violations.push(format!(
                    "[{name}] forbidden allocator dependency `{dep_name}` ({kind}); only `erek-cli` may set #[global_allocator]"
                ));
            }

            // ADR-27: Layer-0 foundational leaves must stay `rayon`-free.
            if matches!(name, "erek-ir" | "erek-abc" | "erek-hbc" | "erek-pkg")
                && (dep_name == "rayon" || dep_name == "rayon-core")
            {
                violations.push(format!(
                    "[{name}] zero-dependency leaf crate must not depend on `{dep_name}` ({kind})"
                ));
            }

            if !workspace_names.contains(dep_name) {
                continue;
            }
            internal_edges.push((dep_name.to_owned(), kind.to_owned()));

            // Zero `erek-abc*` <-> `erek-hbc*` cross-pillar edges across ALL dependency kinds.
            let is_abc = name == "erek-abc" || name.starts_with("erek-abc-");
            let is_hbc = name == "erek-hbc" || name.starts_with("erek-hbc-");
            let dep_abc = dep_name == "erek-abc" || dep_name.starts_with("erek-abc-");
            let dep_hbc = dep_name == "erek-hbc" || dep_name.starts_with("erek-hbc-");
            if (is_abc && dep_hbc) || (is_hbc && dep_abc) {
                violations.push(format!(
                    "[{name}] forbidden cross-pillar dependency on `{dep_name}` ({kind})"
                ));
            }

            // Zero upward edges into `erek-cli` or `erek-workspace`.
            if (dep_name == "erek-cli" || dep_name == "erek-workspace") && name != "erek-workspace"
            {
                violations.push(format!(
                    "[{name}] forbidden upward dependency on `{dep_name}` ({kind})"
                ));
            }

            // Core crates must never depend on `erek-model-*` across any edge kind.
            if matches!(
                name,
                "erek-ir" | "erek-opt" | "erek-analysis" | "erek-taint" | "erek-decompile"
            ) && dep_name.starts_with("erek-model-")
            {
                violations.push(format!(
                    "[{name}] core crate must not depend on model pack `{dep_name}` ({kind})"
                ));
            }

            // Strict dev-dependency purity for foundational leaf crates (`erek-ir`, `erek-abc`, `erek-hbc`, `erek-pkg`).
            if matches!(name, "erek-ir" | "erek-abc" | "erek-hbc" | "erek-pkg") {
                violations.push(format!(
                    "[{name}] zero-dependency leaf crate must not depend on workspace crate `{dep_name}` ({kind})"
                ));
            }

            if kind == "dev" {
                continue;
            }

            // Normal + Build ring check.
            if name == "erek-cli" {
                if dep_name == "erek-workspace" {
                    violations.push(
                        "[erek-cli] must not depend on root harness `erek-workspace`".to_owned(),
                    );
                }
            } else if let Some(allowed) = allowed_opt
                && !allowed.contains(&dep_name)
            {
                violations.push(format!(
                    "[{name}] forbidden {kind} dependency `{dep_name}` (allowed: {allowed:?})"
                ));
            }
        }
        seen_pkgs.insert(name.to_owned(), internal_edges);
    }

    assert!(
        seen_pkgs.contains_key("erek-ir") && seen_pkgs.contains_key("erek-cli"),
        "expected core workspace members in cargo metadata, got: {:?}",
        seen_pkgs.keys().collect::<Vec<_>>()
    );
    assert!(
        violations.is_empty(),
        "Workspace dependency-ring violations ({}):\n  {}",
        violations.len(),
        violations.join("\n  ")
    );
}

fn is_all_ascii_digits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

fn has_historical_ticket_filename(stem: &str) -> bool {
    if stem.contains("blind_review") {
        return true;
    }
    let tokens: Vec<&str> = stem.split('_').filter(|t| !t.is_empty()).collect();
    for (idx, &tok) in tokens.iter().enumerate() {
        // Standalone chronological / ticket tokens (`issue`, `round`, `wave`),
        // or `<prefix>_<digits>` (`phase_05`, `pass_3`, `stage_3`), without
        // false-positiving on domain words like `module_record_phase_field`
        // or `two_phase_tests` or `known_issues`.
        if matches!(tok, "issue" | "round" | "wave") {
            return true;
        }
        if matches!(tok, "pass" | "phase" | "stage" | "r" | "w" | "n")
            && tokens
                .get(idx + 1)
                .copied()
                .is_some_and(is_all_ascii_digits)
        {
            return true;
        }
        // Prefix + numeric suffix tokens (`issue94`, `round5`, `wave42`, `pass3`,
        // `phase05`, `stage3`, `r3`, `w8`, `n55`, `n71`, `n100`, `v02`).
        for prefix in [
            "issue", "round", "wave", "pass", "phase", "stage", "r", "w", "n", "v0",
        ] {
            if let Some(rest) = tok.strip_prefix(prefix)
                && is_all_ascii_digits(rest)
            {
                return true;
            }
        }
    }
    false
}

/// Mechanical Workspace Test Hygiene Gate (`#122`):
/// 1. Every member crate (`erek`, `erek-*`) has **at most one** integration test
///    target (`tests/integration/main.rs`) — zero extra top-level `tests/*.rs` binaries.
/// 2. Member crates contain **zero** `#[ignore` attributes — all disk-corpus and
///    external-CLI oracle suites live exclusively in `erek-workspace` (`tests/**`)
///    or `oracles/abc-cpp/**`.
/// 3. Zero chronological / ticket / wave / round `.rs` filenames across member
///    crates and root `tests/`.
#[test]
fn workspace_crates_obey_test_hygiene_and_domain_naming_policy() {
    let root = workspace_root();
    let out = Command::new(cargo_bin())
        .current_dir(&root)
        .args(["metadata", "--no-deps", "--locked", "--format-version", "1"])
        .output()
        .expect("run cargo metadata --no-deps --locked");
    assert!(out.status.success(), "cargo metadata failed");
    let meta: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse cargo metadata JSON");
    let packages = meta["packages"].as_array().expect("packages array");

    let mut violations: Vec<String> = Vec::new();

    for pkg in packages {
        let name = pkg["name"].as_str().expect("package name");
        let manifest_path = Path::new(pkg["manifest_path"].as_str().expect("manifest_path"));
        let crate_dir = manifest_path.parent().expect("crate dir");

        if name != "erek-workspace" {
            // 1. At most 1 `test` target (`integration`) in `cargo metadata`.
            let test_targets: Vec<&str> = pkg["targets"]
                .as_array()
                .expect("targets array")
                .iter()
                .filter(|t| {
                    t["kind"]
                        .as_array()
                        .is_some_and(|kinds| kinds.iter().any(|k| k.as_str() == Some("test")))
                })
                .map(|t| t["name"].as_str().unwrap_or("?"))
                .collect();
            if test_targets.len() > 1
                || (test_targets.len() == 1 && test_targets[0] != "integration")
            {
                violations.push(format!(
                    "[{name}] member crate must have at most 1 integration test binary named `integration` (`tests/integration/main.rs`), found: {test_targets:?}"
                ));
            }
        }

        // Iterative walk of `src/` and `tests/` for this package.
        let mut workstack: Vec<PathBuf> = Vec::new();
        if name == "erek-workspace" {
            workstack.push(crate_dir.join("tests"));
        } else {
            for sub in ["src", "tests"] {
                let p = crate_dir.join(sub);
                if p.is_dir() {
                    workstack.push(p);
                }
            }
        }

        while let Some(dir) = workstack.pop() {
            let Ok(rd) = std::fs::read_dir(&dir) else {
                continue;
            };
            let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|e| e.path())).collect();
            entries.sort();
            for path in entries {
                if path.is_dir() {
                    if let Some(dir_name) = path.file_name().and_then(|s| s.to_str())
                        && has_historical_ticket_filename(dir_name)
                    {
                        violations.push(format!(
                            "[{name}] historical/ticket directory name forbidden: {}",
                            path.strip_prefix(&root).unwrap_or(&path).display()
                        ));
                    }
                    workstack.push(path);
                    continue;
                }
                if path.extension().and_then(|s| s.to_str()) != Some("rs") {
                    continue;
                }
                let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("");
                if has_historical_ticket_filename(stem) {
                    violations.push(format!(
                        "[{name}] historical/ticket test/module filename forbidden: {}",
                        path.strip_prefix(&root).unwrap_or(&path).display()
                    ));
                }

                // 2. Zero `#[ignore` inside member crates (`erek`, `erek-*`).
                if name != "erek-workspace" {
                    let content = std::fs::read_to_string(&path).expect("read .rs file");
                    for (lineno, line) in content.lines().enumerate() {
                        let code = line.split("//").next().unwrap_or("");
                        let has_ignore = code.contains("#[ignore")
                            || (code.contains("cfg_attr(") && code.contains("ignore"));
                        if has_ignore {
                            violations.push(format!(
                                "[{name}] forbidden `#[ignore]` in member crate at {}:{} (move corpus/CLI suites to root `tests/`)",
                                path.strip_prefix(&root).unwrap_or(&path).display(),
                                lineno + 1
                            ));
                        }
                    }
                }
            }
        }
    }

    assert!(
        violations.is_empty(),
        "Workspace test-hygiene violations ({}):\n  {}",
        violations.len(),
        violations.join("\n  ")
    );
}
