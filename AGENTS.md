# Agent & Contributor Guide (`erek`)

This file defines the day-to-day workflow, crate ownership boundaries, and verification rules for contributors and coding agents working in `erek`.

For binding architectural rules and historical design rulings, read:
- [`design/standards.md`](design/standards.md) — Project-wide engineering & architectural standards
- [`design/decisions.md`](design/decisions.md) — Canonical design decisions & `N*` invariant registry
- [`design/README.md`](design/README.md) — Subsystem architecture specifications

---

## 1. Repository, Cloud Persistence & Org Topology

- **Stateless Cloud Host & GitHub-Only Persistence**: Development hosts (such as `refmon3`) are **stateless compute**. Never leave architectural decisions, investigation context, benchmark baselines, or custom test fixtures only in local files, stashes, unpushed branches, or session memory. Every persistent artifact belongs in one of the three `erek-rs` GitHub repositories:
  - **`erek-rs/erek`** *(public monorepo)* — All Rust crates, Python bindings (`bindings/erek-py`), active specifications (`design/*.md`), `AGENTS.md`, `oracles.lock.toml`, and GitHub Issues / PRs.
  - **`erek-rs/erek-oracles`** *(public oracle & corpus factory)* — Reproducible OpenHarmony/ArkCompiler & Hermes toolchains, public `.abc`/`.hap` Release tarballs (`corpus-abc-v2`), and `ghcr.io/erek-rs/oracle-abc` CI images.
  - **`erek-rs/erek-private-bench`** *(private commercial scale gate)* — Proprietary large-bundle regression fixtures (`modules.abc` `fixtures-v1`) and isolated cloud scale benchmarks.
- **Design & Guidance Only**: Only active architecture specifications (`design/*.md`), engineering standards (`AGENTS.md`, `design/standards.md`, `design/decisions.md`), and concise crate guides (`*/README.md`) belong in `erek-rs/erek`.
- **No Dev Diaries or External Notes**: Never commit phase logs, investigation scratchpads, or third-party engine study notes into the repository. Record investigation context, alternatives considered, and benchmark deltas in **GitHub Issues** and **Commit Messages**.
- **Zero Binary Test Blobs in Git**: Never commit `.abc`, `.hap`, `.hsp`, `.app`, `.apk`, `.ipa`, or `.hbc` binary fixtures into Git history. Synthesize L1 fixtures programmatically (`erek_abc_file::Builder`, IR builders, in-memory ZIP builders) and hydrate large corpora via `./scripts/fetch-corpus.sh`.
- **GitHub Identity Isolation on Shared Hosts**: Commits pushed to `erek-rs/*` must use the configured GitHub contributor identity (enforced locally via `.git/hooks/pre-commit` installed by `./scripts/bootstrap-cloud.sh`), never leaking host-local or internal GitLab emails.

---

## 2. Crate Ownership & Dependency Ring

| Layer | Crates | Allowed Workspace Dependencies |
| :--- | :--- | :--- |
| **Container & ISA Base** | `erek-abc-isa`, `erek-abc-file`, `erek-hbc-isa`, `erek-hbc-file`, `erek-pkg` | `erek-abc-isa`, `erek-hbc-isa`, `erek-pkg` → *(none)*; `erek-abc-file` → `erek-abc-isa`; `erek-hbc-file` → `erek-hbc-isa` (all `#![forbid(unsafe_code)]`, zero `*-sys`) |
| **Semantic SSA IR** | `erek-ir` | `erek-ir` → *(none — zero internal workspace dependencies; owns `ssa_build`, `regalloc`, `dom`/`graph`/`scc`/`usedef`, `collections`, `FuncBuilder`, and `query`)* |
| **IR Passes & Analysis** | `erek-opt`, `erek-analysis`, `erek-taint`, `erek-decompile` | `erek-opt`, `erek-analysis`, `erek-decompile` → `erek-ir`; `erek-taint` → `erek-ir`, `erek-analysis` |
| **Format Converters** | `erek-abc-lift`, `erek-abc-lower`, `erek-hbc-lift`, `erek-hbc-lower` | `erek-abc-lift` → `erek-abc-file`, `erek-abc-isa`, `erek-ir`; `erek-abc-lower` → `erek-ir`, `erek-abc-file`, `erek-abc-isa`; `erek-hbc-lift` → `erek-hbc-file`, `erek-hbc-isa`, `erek-ir`; `erek-hbc-lower` → `erek-ir`, `erek-hbc-file`, `erek-hbc-isa` |
| **Platform Model Packs** | `erek-model-ohos`, `erek-model-rn`, `erek-model-rnoh` | `erek-model-ohos` → `erek-ir`, `erek-analysis`, `erek-taint`, optional `erek-decompile` (`feature = "decompile"`); `erek-model-rn` → `erek-ir`, `erek-analysis`, `erek-taint`; `erek-model-rnoh` → `erek-ir`, `erek-analysis`, `erek-taint`, `erek-model-ohos`, `erek-model-rn`, `erek-pkg` |
| **Facade, Bindings & CLI** | `erek`, `bindings/erek-py`, `erek-cli`, `erek-workspace` (`tests/*`) | `erek` → 100% pure-Rust foundation (`erek-pkg`, `erek-abc-isa`, `erek-hbc-isa`, `erek-ir`); `erek-cli` is the **only** crate permitted to set `#[global_allocator]` (gated behind optional default feature `mimalloc`) |
| **Excluded C++ Oracles** | `oracles/abc-cpp` (`erek-abc-isa-sys`, `erek-abc-file-sys`, `abc-cpp-oracle`) | Excluded from default Cargo workspace (`./scripts/test-local.sh oracle`); zero impact on default `cargo build/test --workspace` |

### Multi-Agent Coordination Rule
- **Sub-crate threads (`EREK · erek-<name>`)** own code, unit/integration tests, and `README.md` strictly inside their assigned crate directory (`erek-<name>/**`). Sub-crate threads must **never** run mutating `git` commands (`commit`, `checkout`, `restore`, `clean`, `push`).
- **Coordinator thread (`EREK 主线程`)** exclusively owns root files (`Cargo.toml`, `README.md`, `AGENTS.md`, `design/**`, `tests/**`, `scripts/**`, `.github/**`, `oracles/abc-cpp/**`) and serializes all Git/GitHub operations and CI checks.
- **Fix at the Right Architectural Layer (Coordinator Cross-Crate Routing Duty)**: Because sub-crate threads are strictly confined to `erek-<name>/**`, pushing a cross-cutting bug, precision gap, or scaling bottleneck solely onto a downstream consumer (`erek-taint`, `erek-decompile`, `erek-cli`) structurally pressures that worker into building local workarounds or shadow analyses. Whenever diagnosis shows a symptom originates in an upstream layer (`erek-abc-file`, `erek-abc-lift`, `erek-ir`, `erek-opt`, `erek-analysis`), the Coordinator (`EREK 主线程`) **must** intercept immediately and route the fix—or file a dedicated issue—in the canonical owning upstream crate (`design/standards.md` §2.5). Sub-crate threads that uncover an upstream root cause must stop and report the boundary mismatch to the Coordinator rather than papering over it locally.
- **T3 Code Dispatch Protocol**:
  - **Crate implementation waves**: Always dispatch per-crate tasks to the persistent `EREK · erek-<name>` threads via `t3_thread_list` → `t3_thread_send` (pass `freshContext: true` across major milestone boundaries when accumulated thread history is stale/heavy) followed by `t3_thread_wait` + `t3_thread_read`, and immediately settle completed subthreads via `t3_thread_organize(action: "settle")`. This preserves a clean 1-thread-per-crate sidebar, live `running` status in T3 Code, and `full-access` command permissions.
  - **Cross-provider / multi-model blind reviews (read-only audit only)**: Dispatch strictly read-only review agents (`role: "review"`) via `delegate_task` (`orchestrator_capabilities` → `delegate_task`). External audit models (including Claude-family models) may **only** audit/review and must **never** write or modify code in the repository.
  - **Ban on provider-internal `invoke_subagent` under T3 Code**: Never spawn ACP `invoke_subagent` workers in T3 Code — `creationSource: "provider"` subagents neither expose a T3 `latestRunId` (rendering as `idle` in the UI) nor inherit T3 `full-access` command permissions.

---

## 3. Mandatory Engineering Invariants

1. **Absolute Ban on Recursion (Zero Direct, Mutual, or Derived-Trait Recursion)**: Never write direct call-stack recursion, mutual function-call cycles, or compiler-derived recursive traits (`Drop`, `Clone`, `PartialEq`, `Eq`, `PartialOrd`, `Ord`, `Hash`, `Debug`) on recursive types anywhere in `erek` (Rust crates, C/C++ bridges/shims, and `scripts/*.py`). Always use explicit heap workstacks with cycle guards, enforced by `unconditional_recursion = "deny"`, `tests/zero_recursion_gate.rs`, and `256 KiB`-stack regression tests.
2. **Bit-Exact Determinism (`N20`)**: Never iterate `HashMap` or `HashSet` directly to assign IDs, emit bytecodes/constants/relocations, or order reports. Use dense index order, bitsets, insertion-ordered tables, or explicit sorting.
3. **Error Honesty & Zero Panics**:
   - Non-test library code enforces `#![cfg_attr(not(test), deny(clippy::unwrap_used))]`. Malformed untrusted inputs must return typed `Result::Err`, never panic or abort.
   - Never introduce an `Unsupported*` error variant to paper over an unimplemented or buggy internal path unless upstream `arkcompiler_runtime_core` / `ets_runtime` / `es2panda` itself leaves the construct unimplemented or invalid.
   - Library crates (including C++ bridges and `vendor/shim/`) must **never** write to `stdout` or `stderr`.
4. **Read-Only Vendor Snapshot**: Never hand-edit `vendor/arkcompiler_runtime_core/` or `**/generated/*`. Manage upstream updates and FFI/ISA code generation solely via `python3 scripts/vendor-gen.py {sync|codegen|verify}`.
5. **Module Cohesion, Case-by-Case File Granularity & Test Hygiene (`design/standards.md` §1.4)**:
   - There are **no fixed numeric file line-count caps or targets**. Evaluate module boundaries and whether to split a file **case-by-case** based on concrete domain cohesion, shared state invariants, and pass ownership—never split mechanically (`part1.rs` / `part2.rs`) merely to hit a line count, and keep tightly coupled core algorithms or exhaustive opcode `match` tables (`op.rs`, `verify.rs`, `translate.rs`, `isel.rs`) together when splitting would fragment invariants.
   - Place concise, foundational unit tests inline (`#[cfg(test)] mod tests`) when co-location aids local invariant reasoning, consolidate each member crate's integration tests under **at most one** `tests/integration/main.rs` binary with domain-named submodules (never `issue*` / `round*` / `wave*` / `pass[0-9]*` / `phase*` / `stage[0-9]*` / `r[0-9]*` / `w[0-9]*` / `n[0-9]*` / `v0[0-9]*` / `blind_review*` filenames, enforced by `tests/dependency_ring_gate.rs`), and keep member crates 100% hermetic L1 (zero `#[ignore]` or disk-corpus tests inside `erek-*`; all L2 corpus/oracle harnesses live in root `tests/*` or `oracles/abc-cpp`).

---

## 4. Host Verification, 32 GiB Shared-Host Memory Ceiling & Cloud CI Policy

- **Hard 32 GiB Physical-RAM Ceiling on Shared PVE Hosts (`refmon3`)**: Shared hosts such as `refmon3` run co-located team services (including GitLab CI runners) on shared physical memory. Every `erek` build, test, or CLI command on Linux dev hosts **must** run inside the shared systemd user cgroup slice `erek.slice` (`MemoryHigh=28G`, `MemoryMax=32G`, `MemorySwapMax=0`, plus polite `CARGO_BUILD_JOBS=8` / `RUST_TEST_THREADS=8` / `RAYON_NUM_THREADS=8`). `./scripts/run-capped.sh`, `./scripts/test-local.sh`, and `./scripts/bootstrap-cloud.sh` wrap the entire `cargo` / `rustc` / linker process tree in `erek.slice`, whereas `.cargo/config.toml` (`target.*.runner = "./scripts/run-capped.sh"`) wraps executed test/CLI binaries only — **never** run bare `cargo build|test|clippy` outside `./scripts/run-capped.sh` on `refmon3`.
- **Zero Host Docker / C++ / Ruby Default Requirement**: Never invoke `docker` or `orbctl` during interactive development on local or cloud dev hosts (`refmon3`). Feature-free workspace builds (`cargo test --workspace --no-default-features`) compile **zero C and zero C++ crates** (requiring only `cargo`, the standard host linker `cc`, and `python3`); default workspace builds (`./scripts/test-local.sh full`) add only `erek-cli`'s optional default `mimalloc` allocator (`0` ArkCompiler C++, `0` Ruby, `0` Docker), while vendored C++17 differential oracles live in the excluded `oracles/abc-cpp/` workspace (`./scripts/test-local.sh oracle`). Public corpora hydrate over HTTPS `.tar.zst` via `./scripts/fetch-corpus.sh`; cross-OS builds, 32-bit targets, automatic FFI-path `ASan` / `UBSan` / `TSan` sanitizers, 3-way parallel `Coverage`, and containerized `ark_js_vm` / `es2abc` oracle comparisons run automatically on GitHub Actions CI (`24` jobs across 4 tiers + `erek-private-bench`, zero PR labels).
- **Standard Cloud Bootstrap & Gate Runners**:
  ```sh
  ./scripts/bootstrap-cloud.sh         # idempotent cloud host check + 32G erek.slice + pre-commit guard + corpus hydration + full L1 gate
  ./scripts/fetch-corpus.sh both       # hydrate 7,435 .abc + 128 .pa + 156 wild .hap fixtures over HTTPS (or `private` for modules.abc)
  ./scripts/fetch-corpus.sh hbc-all    # hydrate 4,016 .hbc/RN fixtures + Hermes v84/v89/v96 CLI over HTTPS
  ./scripts/run-capped.sh <cmd...>     # run any ad-hoc cargo/python/CLI command inside shared 32 GiB erek.slice
  ./scripts/test-local.sh quick        # fmt + clippy + fast unit tests (<5s incremental)
  ./scripts/test-local.sh full         # fmt + clippy + rustdoc (-D warnings) + vendor-verify + workspace L1 tests (<15s)
  ./scripts/test-local.sh oracle       # optional C++17 differential oracle workspace (oracles/abc-cpp)
  ./scripts/test-local.sh hbc-oracle   # Hermes v84/v89/v96 offline corpus + hermesc/hermes test262 Dream Gate
  ./scripts/test-local.sh corpus       # host-native #[ignore] corpus suites against hydrated exports/
  ./scripts/test-local.sh all          # full + corpus (zero Docker)
  ```
