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
  - **`erek-rs/erek-oracles`** *(public oracle & corpus factory)* — Reproducible OpenHarmony/ArkCompiler & Hermes toolchains, public `.abc`/`.hap` Release tarballs (`corpus-abc-v1`), and `ghcr.io/erek-rs/oracle-abc` CI images.
  - **`erek-rs/erek-private-bench`** *(private commercial scale gate)* — Proprietary large-bundle regression fixtures (`modules.abc` `fixtures-v1`) and isolated cloud scale benchmarks.
- **Design & Guidance Only**: Only active architecture specifications (`design/*.md`), engineering standards (`AGENTS.md`, `design/standards.md`, `design/decisions.md`), and concise crate guides (`*/README.md`) belong in `erek-rs/erek`.
- **No Dev Diaries or External Notes**: Never commit phase logs, investigation scratchpads, or third-party engine study notes into the repository. Record investigation context, alternatives considered, and benchmark deltas in **GitHub Issues** and **Commit Messages**.
- **Zero Binary Test Blobs in Git**: Never commit `.abc`, `.hap`, `.hsp`, `.app`, `.apk`, `.ipa`, or `.hbc` binary fixtures into Git history. Synthesize L1 fixtures programmatically (`erek_abc_file::Builder`, IR builders, in-memory ZIP builders) and hydrate large corpora via `./scripts/fetch-corpus.sh`.
- **GitHub Identity Isolation on Shared Hosts**: Commits pushed to `erek-rs/*` must use the configured GitHub contributor identity (enforced locally via `.git/hooks/pre-commit` installed by `./scripts/bootstrap-cloud.sh`), never leaking host-local or internal GitLab emails.

---

## 2. Crate Ownership & Dependency Ring

| Layer | Crates | Allowed Workspace Dependencies |
| :--- | :--- | :--- |
| **FFI & Container Base** | `erek-abc-isa-sys`, `erek-abc-isa`, `erek-abc-file-sys`, `erek-abc-file`, `erek-pkg` | `erek-abc-isa` → *(none — `erek-abc-isa-sys` in `[dev-dependencies]` only)*; `erek-abc-file` → `erek-abc-file-sys`, `erek-abc-isa`; `erek-pkg` → *(none)* |
| **Semantic SSA IR** | `erek-ir` | *(none — zero internal workspace dependencies)* |
| **IR Passes & Analysis** | `erek-opt`, `erek-analysis`, `erek-taint`, `erek-decompile` | `erek-opt`, `erek-analysis` → `erek-ir`; `erek-taint`, `erek-decompile` → `erek-ir`, `erek-analysis` |
| **Format Converters** | `erek-abc-lift`, `erek-abc-lower` | `erek-abc-lift` → `erek-abc-file`, `erek-ir`, `erek-abc-isa`; `erek-abc-lower` → `erek-ir`, `erek-abc-file`, `erek-abc-isa` |
| **Facade, Bindings & CLI** | `erek`, `bindings/erek-py`, `erek-cli`, `erek-workspace` (`tests/*`) | `erek` → 100% pure-Rust foundation (`erek-pkg`, `erek-abc-isa`, `erek-ir`); `erek-cli` is the **only** crate permitted to set `#[global_allocator]` |

### Multi-Agent Coordination Rule
- **Sub-crate threads (`EREK · erek-<name>`)** own code, unit/integration tests, and `README.md` strictly inside their assigned crate directory (`erek-<name>/**`). Sub-crate threads must **never** run mutating `git` commands (`commit`, `checkout`, `restore`, `clean`, `push`).
- **Coordinator thread (`EREK 主线程`)** exclusively owns root files (`Cargo.toml`, `README.md`, `AGENTS.md`, `design/**`, `tests/**`, `scripts/**`, `.github/**`) and serializes all Git/GitHub operations and CI checks.
- **Fix at the Right Architectural Layer (Coordinator Cross-Crate Routing Duty)**: Because sub-crate threads are strictly confined to `erek-<name>/**`, pushing a cross-cutting bug, precision gap, or scaling bottleneck solely onto a downstream consumer (`erek-taint`, `erek-decompile`, `erek-cli`) structurally pressures that worker into building local workarounds or shadow analyses. Whenever diagnosis shows a symptom originates in an upstream layer (`erek-abc-file`, `erek-abc-lift`, `erek-ir`, `erek-opt`, `erek-analysis`), the Coordinator (`EREK 主线程`) **must** intercept immediately and route the fix—or file a dedicated issue—in the canonical owning upstream crate (`design/standards.md` §2.5). Sub-crate threads that uncover an upstream root cause must stop and report the boundary mismatch to the Coordinator rather than papering over it locally.
- **T3 Code Dispatch Protocol**:
  - **Crate implementation waves**: Always dispatch per-crate tasks to the persistent `EREK · erek-<name>` threads via `t3_thread_list` → `t3_thread_send` (pass `freshContext: true` across major milestone boundaries when accumulated thread history is stale/heavy) followed by `t3_thread_wait` + `t3_thread_read`. This preserves a clean 1-thread-per-crate sidebar, live `running` status in T3 Code, and `full-access` command permissions.
  - **Cross-provider / multi-model blind reviews**: Dispatch read-only review agents via `delegate_task` (`orchestrator_capabilities` → `delegate_task`).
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
5. **Module Cohesion, Case-by-Case File Granularity & Test Placement (`design/standards.md` §1.4)**:
   - There are **no fixed numeric file line-count caps or targets**. Evaluate module boundaries and whether to split a file **case-by-case** based on concrete domain cohesion, shared state invariants, and pass ownership—never split mechanically (`part1.rs` / `part2.rs`) merely to hit a line count, and keep tightly coupled core algorithms or exhaustive opcode `match` tables (`op.rs`, `verify.rs`, `translate.rs`, `isel.rs`) together when splitting would fragment invariants.
   - Place concise, foundational unit tests inline (`#[cfg(test)] mod tests`) when co-location aids local invariant reasoning, and extract multi-theme or subsystem-level test suites **by topic** (`foo/tests/<topic>.rs` or `tests/integration/<topic>.rs`) on a case-by-case basis rather than accumulating catch-all `tests.rs` files. Put genuinely distinct new subsystems in dedicated submodules when their responsibilities are self-contained.

---

## 4. Host Verification & Cloud CI Policy

- **Zero Host Docker Requirement**: Never invoke `docker` or `orbctl` during interactive development on local or cloud dev hosts (`refmon3`). Public corpora hydrate over HTTPS `.tar.zst` via `./scripts/fetch-corpus.sh`; cross-OS builds, 32-bit targets, `ASan` / `UBSan` / `TSan` sanitizers, 3-way parallel `Coverage`, and containerized `ark_js_vm` / `es2abc` oracle comparisons run on GitHub Actions CI (`22` jobs across 4 tiers + `erek-private-bench`).
- **Standard Cloud Bootstrap & Gate Runners**:
  ```sh
  ./scripts/bootstrap-cloud.sh         # idempotent cloud host check + pre-commit identity guard + corpus hydration + full L1 gate
  ./scripts/fetch-corpus.sh both       # hydrate 5,517 .abc + 156 wild .hap fixtures over HTTPS (or `private` for modules.abc)
  ./scripts/test-local.sh quick        # fmt + clippy + fast unit tests (<5s incremental)
  ./scripts/test-local.sh full         # fmt + clippy + rustdoc (-D warnings) + vendor-verify + workspace L1 tests (<15s)
  ./scripts/test-local.sh corpus       # host-native #[ignore] corpus suites against hydrated exports/
  ./scripts/test-local.sh all          # full + corpus (zero Docker)
  ```
