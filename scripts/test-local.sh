#!/usr/bin/env bash
# test-local.sh — fast, zero-Docker / zero-OrbStack local test runner (#37, #108).
#
# Policy:
#   - Local OrbStack / Docker is strictly prohibited on dev hosts; all
#     container-backed (`es2abc` / `ark_js_vm`) and cross-OS/arch gates run in CI.
#   - On shared Linux / PVE hosts (such as `refmon3`), every invocation self-wraps
#     into `erek.slice` (`MemoryHigh=28G`, `MemoryMax=32G`, `MemorySwapMax=0`) via
#     `scripts/run-capped.sh` so EREK never starves co-located CI runners.
#
# Usage:
#   scripts/test-local.sh                 # L1: fast workspace unit + synthetic integration tests
#   scripts/test-local.sh fast|quick      # fmt + clippy + L1 fast workspace tests
#   scripts/test-local.sh full            # fmt + clippy + rustdoc + vendor-verify + L1 workspace tests
#   scripts/test-local.sh crate <pkg>     # targeted single-crate unit + integration + clippy
#   scripts/test-local.sh oracle          # Optional C++17 differential oracle workspace (oracles/abc-cpp)
#   scripts/test-local.sh corpus          # L2: offline 5,517 corpus + 156 wild .hap + modules.abc rewrite
#   scripts/test-local.sh all             # full + L2 offline corpus
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "${ROOT}"

# Enforce shared 32 GiB cgroup v2 ceiling (`erek.slice`) before spawning `cargo`/`rustc`.
if [ "${GITHUB_ACTIONS:-}" != "true" ] && [ "${CI:-}" != "true" ] \
    && [ "$(uname -s)" = "Linux" ] && command -v systemd-run >/dev/null 2>&1 \
    && [ -r /proc/self/cgroup ] && ! grep -q '/erek\.slice/' /proc/self/cgroup; then
    exec "${ROOT}/scripts/run-capped.sh" "${ROOT}/scripts/test-local.sh" "$@"
fi

# Hard-block accidental local Docker / OrbStack invocations during local runs.
export DOCKER_HOST="unix:///nonexistent/orbstack-disabled-by-local-policy.sock"
export RUSTFLAGS="${RUSTFLAGS:--D warnings}"

mode="${1:-fast}"

run_fast() {
    echo "==> [L1] Workspace unit & synthetic integration tests (zero ArkCompiler C++, zero external fixtures)"
    EREK_CORPUS_ROOT="/nonexistent/erek-l1-hermetic" \
    EREK_CORPUS_WILD_ROOT="/nonexistent/erek-l1-hermetic" \
        cargo test --workspace
}

run_crate() {
    local pkg="${1:?usage: scripts/test-local.sh crate <crate-name>}"
    echo "==> [Crate] ${pkg}: unit + integration + clippy"
    EREK_CORPUS_ROOT="/nonexistent/erek-l1-hermetic" \
    EREK_CORPUS_WILD_ROOT="/nonexistent/erek-l1-hermetic" \
        cargo test -p "${pkg}" --lib --tests
    cargo clippy -p "${pkg}" --no-deps --all-targets -- -D warnings
}

run_oracle() {
    echo "==> [Oracle] C++17 differential oracle workspace (oracles/abc-cpp)"
    cargo fmt --manifest-path oracles/abc-cpp/Cargo.toml --all -- --check
    cargo clippy --manifest-path oracles/abc-cpp/Cargo.toml --workspace --all-targets -- -D warnings
    EREK_CORPUS_ROOT="/nonexistent/erek-l1-hermetic" \
    EREK_CORPUS_WILD_ROOT="/nonexistent/erek-l1-hermetic" \
        cargo test --manifest-path oracles/abc-cpp/Cargo.toml --workspace
    if [ -f "exports/corpus/index.jsonl" ]; then
        echo "==> [Oracle] Corpus-wide Pure-Rust vs. C++ reader/writer differential sweep"
        cargo test --manifest-path oracles/abc-cpp/Cargo.toml -p abc-cpp-oracle --release -- --ignored \
            --skip ancient_opcode_probe \
            --skip ancient_files_decode_green
    fi
}

run_corpus() {
    if [ ! -f "exports/corpus/index.jsonl" ]; then
        echo "error: exports/corpus/index.jsonl not found; L2 offline corpus requires exported fixtures on disk" >&2
        exit 1
    fi
    echo "==> [L2] Offline corpus + wild .hap + Node gates (--release, zero Docker/OrbStack)"
    cargo test -p erek-decompile --test integration --release -- --ignored
    cargo test -p erek-workspace \
        --test file-isa \
        --test hap-file \
        --test file-lift \
        --test lift-analysis \
        --release -- --ignored

    # Public + prepared PTA taint gates (uncapped private 58k-func IFDS sweep requires
    # explicit EREK_RUN_PRIVATE_TAINT=1 while #97-#100 180s convergence is in progress).
    if [ "${EREK_RUN_PRIVATE_TAINT:-0}" = "1" ]; then
        cargo test -p erek-workspace --test lift-taint --release -- --ignored
    else
        cargo test -p erek-workspace --test lift-taint --release -- --ignored \
            --skip modules_abc_ohos_taint_full_ifds_gate
    fi

    # Commercial --merge-abc bundle rewrite gate (runs against local modules.abc when present; skips Docker oracle)
    cargo test -p erek-workspace --test merge-abc --release -- --ignored \
        --skip merge_abc_docker_oracle

    # Offline rewrite + opt + inline determinism + N53 sendable class (skipping Docker VM compare tests)
    cargo test -p erek-workspace --test lift-lower --release -- --ignored \
        --skip test262_vm \
        --skip n72_args_array \
        --skip n73_segv

    # Offline Stage A/B/C decompile + core-25 wild ledger + --split-modules/--arkui + test262 generate + Node checks
    cargo test -p erek-workspace --test lift-decompile --release -- --ignored \
        --skip dream_gate_oracle \
        --skip dream_gate_t262_oracle \
        --skip wild_gate_full \
        --skip wild_gate_red_proof_es2abc_rejection
}

run_full() {
    echo "==> [Lint] fmt + clippy + zero-C/C++ check + rustdoc + vendor-verify"
    cargo fmt --all -- --check
    cargo clippy --workspace --all-targets -- -D warnings
    cargo clippy -p erek-model-ohos --all-targets --no-default-features -- -D warnings
    cargo check --workspace --all-targets --no-default-features
    RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps
    python3 scripts/vendor-gen.py verify
    EREK_CORPUS_ROOT="/nonexistent/erek-l1-hermetic" \
    EREK_CORPUS_WILD_ROOT="/nonexistent/erek-l1-hermetic" \
        cargo test -p erek-model-ohos --no-default-features
    run_fast
}

case "${mode}" in
    fast)
        run_fast
        ;;
    quick)
        cargo fmt --all -- --check
        cargo clippy --workspace --all-targets -- -D warnings
        run_fast
        ;;
    full)
        run_full
        ;;
    crate)
        shift
        run_crate "$@"
        ;;
    oracle)
        run_oracle
        ;;
    corpus)
        run_corpus
        ;;
    all)
        run_full
        if [ -f "exports/corpus/index.jsonl" ]; then
            run_corpus
        else
            echo "==> [L2] exports/corpus absent; skipping offline corpus tier"
        fi
        ;;
    *)
        echo "unknown mode '${mode}' (expected: fast | quick | full | crate <pkg> | oracle | corpus | all)" >&2
        exit 1
        ;;
esac
