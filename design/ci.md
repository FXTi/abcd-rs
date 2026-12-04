# Continuous Integration & Verification Architecture

`erek` combines fast, zero-container local/cloud workspace verification (`scripts/test-local.sh` + `scripts/fetch-corpus.sh`) with a tiered GitHub Actions CI pipeline (`.github/workflows/ci.yml`), external automated oracle artifacts ([`erek-rs/erek-oracles`](https://github.com/erek-rs/erek-oracles)), and isolated private scale benchmarks (`erek-rs/erek-private-bench`).

---

## 1. Local & Cloud-Dev Zero-Container Workflow

Local and cloud developer machines **never** require or invoke Docker / OrbStack:

| Mode | Command | What Runs |
| :--- | :--- | :--- |
| **Hydrate** | `./scripts/fetch-corpus.sh {corpus\|wild\|both\|hbc\|hermes-cli\|hbc-all\|private}` | Downloads SHA-256-locked Release tarballs defined in [`oracles.lock.toml`](../oracles.lock.toml) directly over HTTPS with zero Docker |
| **Capped Exec** | `./scripts/run-capped.sh <cmd...>` | Enforces shared `erek.slice` (`MemoryHigh=28G`, `MemoryMax=32G`, `MemorySwapMax=0`) on shared Linux/PVE dev hosts |
| **Quick** | `./scripts/test-local.sh quick` | `cargo fmt --check`, `cargo clippy --workspace --all-targets`, and hermetic L1 workspace tests (`< 5s` incremental) |
| **Full (L1)** | `./scripts/test-local.sh full` | `fmt`, `clippy --all-targets`, `cargo doc -D warnings`, `vendor-gen.py verify` + `hermes_codegen.py --check` (pure Python, zero Ruby), and all synthetic workspace tests (`< 15s`) |
| **Oracle (`.abc`)** | `./scripts/test-local.sh oracle` | Optional C++17 differential reader/writer/ISA oracle workspace (`oracles/abc-cpp`) + corpus-wide C++ validation |
| **Oracle (`.hbc`)** | `./scripts/test-local.sh hbc-oracle` | Host-native Hermes CLI (`v84`/`v89`/`v96`/`v98`/`v99` `hermesc`, `hermes`, `hbcdump`) reader, lifter, `6,833`-row Dream Gate, and `v99` VM rewrite oracle (`7,706` `.hbc` fixtures, zero Docker) |
| **Corpus (L2)** | `./scripts/test-local.sh corpus` | Host-native `#[ignore]` corpus suites (`file-isa`, `hap-file`, `file-lift`, `lift-analysis`, `lift-taint`, `merge-abc`, `lift-lower`, `lift-decompile`, and `hbc-pipeline` offline gates) |
| **All** | `./scripts/test-local.sh all` | `full` + `corpus` |

---

## 2. External Oracles & Lock Discipline

- **`oracles.lock.toml`**: Single root lockfile pinning the `ghcr.io/erek-rs/oracle-abc@sha256:...` container digest and SHA-256 checksums of `corpus-abc-*.tar.zst`, `wild-haps-*.tar.zst`, `hermes-cli-linux-x64-*.tar.zst` (`toolchain-hermes-v2`), and `corpus-hbc-*.tar.zst` (`corpus-hbc-v2`) published on `erek-rs/erek-oracles` GitHub Releases. Unpinned `:latest` tags are banned.
- **Co-located Probe Sources**: Taint probe JS sources (`tests/lift-taint/probes_src/`) and `yield*` fixtures (`tests/lift-decompile/yield_star_src/`) live in-repo alongside `probes_annotations.json`, verified in L1 by `probe_sources_match_annotations_lines`.
- **Private Commercial Benchmarks (`erek-rs/erek-private-bench`)**: Closed-source commercial bundles (`modules.abc`) live strictly in private Release assets and execute in private scheduled/dispatched workflows so proprietary symbols never appear in public CI logs, while `wild_haps_public_ohos_taint_scale_gate` enforces multi-megabyte `--merge-abc` PTA/IFDS scale on every public PR.

---

## 3. GitHub Actions CI Topology (`.github/workflows/ci.yml`)

### Tier 1 — Parallel Static, Packaging & MSRV Gates (`3` jobs, every PR)
1. **`lint`**: `cargo fmt`, `cargo clippy --workspace --all-targets --locked -D warnings`, `cargo doc -D warnings`, `python3 scripts/vendor-gen.py verify`, and `python3 scripts/hermes_codegen.py --check`.
2. **`deny`**: `cargo-deny` license & advisory audit.
3. **`release-readiness`**: MSRV `1.88` check (`cargo +1.88 check --workspace --locked`), `cargo package --locked` on publishable crates (`erek-pkg`, `erek-abc-isa`, `erek-hbc-isa`, `erek-ir`, `erek`), and `bindings/erek-py` `abi3-py39` wheel build + Python `.abc`/`.hbc` smoke test.

### Tier 2 — Cross-OS & 32-Bit Compatibility (`5` PR core lanes + `4` extended lanes)
- **PR Core (`build`)**: `ubuntu-22.04` (`x86_64`), `ubuntu-22.04-arm` (`aarch64`), `macos-latest` (`arm64`), `windows-2022` (`x86_64` MSVC), and `i686-unknown-linux-gnu` (32-bit pointer-width guard).
- **Extended (`build-extended`, on `main` / nightly / FFI-path PRs / `ci:full` label)**: `macos-15-intel`, `windows-11-arm`, `i686-pc-windows-msvc`, and `armv7-unknown-linux-gnueabihf` (`qemu-arm`).

### Tier 3 — Compile-Once Corpus & VM Oracle Shards (`1` builder + `5` shards, every PR)
- **`corpus-build`**: Compiles all release integration binaries **once** into `tier3.tar.zst` via `cargo nextest archive --release --locked`.
- **`abc-offline`** *(HTTPS tarballs, zero Docker)*: `file-isa`, `file-lift`, `hap-file`, and `erek-decompile` integration gates (`EREK_REQUIRE_FIXTURES=1`).
- **`abc-analysis`** *(HTTPS tarballs, zero Docker)*: `lift-analysis`, `lift-taint` compiled & OHOS probes, and `wild_haps_public_ohos_taint_scale_gate`.
- **`abc-vm`** *(Docker `oracle-abc`)*: `--merge-abc` e2e oracle (`12.0.6.0`–`24.0.0.0`), `v2lift`/`v2opt`/`v2inline` `ark_js_vm` behavioral equivalence (`1,536/1,536`), and `test262` VM rewrite oracle (`3,533` rows).
- **`abc-dream`** *(Docker `oracle-abc` + `.config/nextest.toml` group isolation)*: Core-25 `wild-gate`, `1,475/1,536` corpus dream gate, `3,500/3,533` `test262` dream gate, Stage A/B gates, and Node runtime evidence.
- **`hbc-oracle`** *(HTTPS `toolchain-hermes-v2` + `corpus-hbc-v2`, zero Docker)*: `hermes_cli_oracle`, `hermes_cli_lift_oracle`, `hermes_v99_vm_oracle`, `7,706`-fixture `hbc_corpus_offline_gate`, `hbc_v99_rewrite_vm_gate`, and `6,833`-row live `hermesc`/`hermes` `hbc_dream_gate` across `v84`, `v89`, `v96`, `v98`, and `v99`.

### Tier 4 — 3-Way Parallel Coverage & Sanitizers (`main` / nightly / FFI-path PRs / `ci:full` label)
- **`coverage` (`3` parallel Codecov-flagged lanes)**: `front` (`pkg` + `abc/hbc isa` + `abc/hbc file` + `lift-core` + `abc/hbc lift` + `abc/hbc lower`), `middle` (`ir` + `opt` + `analysis` + `taint` + `model-ohos` + `model-rn` + `model-rnoh`), and `decompile-cli` (`decompile` + `cli` + `erek`), compiling and running concurrently in ~4 minutes and merging automatically via Codecov `flags`.
- **`asan-ubsan` & `tsan`**: Nightly Clang + Rust `-Zbuild-std` Address/UB sanitizers across FFI/codec/corpus surfaces, and ThreadSanitizer focused on FFI boundaries and multi-threaded Rayon pipelines.

### Dependency Caching Policy
- `Swatinem/rust-cache@v2` is enabled on standard build lanes with **`save-if: ${{ github.ref == 'refs/heads/main' }}`** so `main` warms clean dependency caches while PRs read without evicting the 10 GB cache quota. Coverage and sanitizer jobs remain uncached.

---

## 4. Self-Cleaning Divergence Ledgers

The JSON ledgers in `scripts/` (`pandasm-dis-divergences.json`, `pandasm-asm-divergences.json`, `test262-vm-divergences.json`, `dream-gate-divergences.json`, `test262-dream-divergences.json`, `wild-dream-divergences.json`, `hbc-dream-divergences.json`) fail CI in **both** directions: regressions fail as undocumented divergences, and fixed entries fail as stale rows until deleted.
