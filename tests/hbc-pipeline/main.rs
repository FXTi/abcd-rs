//! End-to-end Hermes (`.hbc` `v84`–`v99`) + React Native (`erek-model-rn`) +
//! RNOH (`erek-model-rnoh`) cross-crate integration, offline corpus, `v99`
//! rewrite parity, and `test262` Dream Gate suite (`#110`, `#111`).
//!
//! Targets:
//! - `e2e_synthetic`: hermetic L1 tests (synthesized `.apk`/`.ipa`/RNOH `.hap` + Metro `.hbc`
//!   through `erek-pkg` → `erek-hbc-file` → `erek-hbc-lift` → `erek-ir::verify_module` →
//!   `erek-model-rn` → `erek-opt` → `erek-analysis` → `erek-taint` → `erek-decompile`).
//! - `rnoh_e2e`: hermetic L1 hybrid RNOH `.hap` cross-bridge taint, decompile, and dual-engine
//!   (`.abc` + `v99` `.hbc`) rewrite gate.
//! - `v99_rewrite_gate`: hermetic L1 cross-engine `.abc`/`v96` → `v99` rewrite gate + `#[ignore]`
//!   live `hermesc`/`hermes` `v99` VM execution gate.
//! - `corpus_offline` (`#[ignore]`): sweeps all `7,706` `.hbc` fixtures + RN containers in
//!   `exports/hbc-corpus/` through decode, `.hasm` disassembly, SSA lift + verify, decompile
//!   determinism, and `erek-opt::optimize_module` + post-opt verify.
//! - `dream_gate` (`#[ignore]`): sweeps all `6,833` runnable `project`, `upstream`, and
//!   `test262` `.hbc` rows (`v84`, `v89`, `v96`, `v98`, `v99`) through `decode → lift →
//!   decompile → hermesc recompile → hermes VM execution` behavioral equivalence.

use std::path::PathBuf;

mod corpus_offline;
mod dream_gate;
mod e2e_synthetic;
mod hermes_file_oracle;
mod hermes_lift_oracle;
mod hermes_lower_oracle;
mod rnoh_e2e;
mod v99_rewrite_gate;

pub(crate) fn hbc_corpus_root() -> PathBuf {
    std::env::var_os("EREK_HBC_CORPUS_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("exports/hbc-corpus")
        })
}

pub(crate) fn hermes_cli_root() -> PathBuf {
    std::env::var_os("EREK_HERMES_CLI_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("exports/hermes-cli")
        })
}

pub(crate) fn require_fixtures_strict() -> bool {
    std::env::var("EREK_REQUIRE_FIXTURES").as_deref() == Ok("1")
}

pub(crate) fn extract_hermes_error_tag(stderr: &str) -> String {
    let Some(first_raw) = stderr.lines().next() else {
        return String::new();
    };
    let first = first_raw.trim();
    if let Some(rest) = first.strip_prefix("Uncaught ") {
        let head = rest.split(':').next().unwrap_or("").trim();
        if !head.is_empty()
            && head
                .chars()
                .all(|c| c == '_' || c == '$' || c.is_ascii_alphanumeric())
        {
            return head.to_owned();
        }
        return rest.chars().take(120).collect();
    }
    first.chars().take(120).collect()
}
