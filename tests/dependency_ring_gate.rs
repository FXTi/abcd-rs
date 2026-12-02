//! Mechanical Workspace Dependency-Ring Conformance Gate (`#107`, `ADR-25.3`).
//!
//! Enforces the `AGENTS.md` §2 and `ADR-25` crate dependency ring across every
//! member of the root Cargo workspace via `cargo metadata`:
//! 1. Every workspace member's `normal` and `build` internal workspace
//!    dependencies must be a subset of its layer allowlist (any unknown new
//!    workspace crate fails closed until added explicitly here).
//! 2. Zero-dependency leaf crates (`erek-ir`, `erek-abc-isa`, `erek-hbc-isa`)
//!    carry zero internal workspace dependencies across `normal`, `build`, AND
//!    `dev` edges (`erek-pkg` and `erek-opt` enforce their strict `normal` +
//!    `build` allowlists `&[]` / `&["erek-ir"]` while permitting container /
//!    pipeline `[dev-dependencies]`).
//! 3. Zero `erek-abc-*` <-> `erek-hbc-*` cross-pillar dependencies.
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
        // Layer 1: Container & ISA Base
        "erek-abc-isa" | "erek-hbc-isa" | "erek-pkg" => &[],
        "erek-abc-file" => &["erek-abc-isa"],
        "erek-hbc-file" => &["erek-hbc-isa"],

        // Layer 2: Semantic SSA IR
        "erek-ir" => &[],
        "erek-lift-core" => &["erek-ir"],

        // Layer 3: IR Passes & Analysis
        "erek-opt" => &["erek-ir"],
        "erek-analysis" => &["erek-ir"],
        "erek-taint" => &["erek-ir", "erek-analysis"],
        "erek-decompile" => &["erek-ir", "erek-analysis"],

        // Layer 4: Format Converters
        "erek-abc-lift" => &["erek-abc-file", "erek-abc-isa", "erek-ir", "erek-lift-core"],
        "erek-abc-lower" => &["erek-ir", "erek-abc-file", "erek-abc-isa"],
        "erek-hbc-lift" => &["erek-hbc-file", "erek-hbc-isa", "erek-ir", "erek-lift-core"],
        "erek-hbc-lower" => &["erek-ir", "erek-hbc-file", "erek-hbc-isa"],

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
        "erek" => &["erek-pkg", "erek-abc-isa", "erek-hbc-isa", "erek-ir"],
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

            if !workspace_names.contains(dep_name) {
                continue;
            }
            internal_edges.push((dep_name.to_owned(), kind.to_owned()));

            // Zero `erek-abc-*` <-> `erek-hbc-*` cross-pillar edges across ALL dependency kinds.
            if (name.starts_with("erek-abc-") && dep_name.starts_with("erek-hbc-"))
                || (name.starts_with("erek-hbc-") && dep_name.starts_with("erek-abc-"))
            {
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
                "erek-ir"
                    | "erek-opt"
                    | "erek-analysis"
                    | "erek-taint"
                    | "erek-decompile"
                    | "erek-lift-core"
            ) && dep_name.starts_with("erek-model-")
            {
                violations.push(format!(
                    "[{name}] core crate must not depend on model pack `{dep_name}` ({kind})"
                ));
            }

            // Strict dev-dependency purity for foundational leaf crates (`erek-ir`, `*-isa`).
            if matches!(name, "erek-ir" | "erek-abc-isa" | "erek-hbc-isa") {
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
