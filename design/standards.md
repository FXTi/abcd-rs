# Project-Wide Engineering & Architectural Standards

This document establishes the binding architectural, algorithmic, safety, and testing standards across all workspace and oracle crates of `erek`. Every pull request, issue implementation, and automated agent change must comply with these rules.

---

## 1. Repository, Module & Documentation Hygiene

1. **Evergreen Design & Guidance Only**:
   - Tracked Markdown files consist solely of root `README.md`, `AGENTS.md`, subsystem specifications and policies under `design/*.md`, and concise crate `README.md`s.
   - External competitor/prior-art reading notes, pre-implementation brainstorms, and chronological phase diaries (`MEMORY.md`, `d-P*`/`t-P*` campaign logs) are **strictly excluded** from the repository.
   - Design rationale for individual changes, benchmark tables, and debugging timelines belong in **GitHub Issues** and **Commit Messages**.
2. **Crate `README.md` Standard**:
   - Each crate `README.md` stays concise (~50–140 lines) and follows five sections: **(1) Purpose & Layering Contract**, **(2) Architecture / Module Map**, **(3) Key Invariants** (linking to [`decisions.md`](decisions.md)), **(4) Compiling Quick Start**, and **(5) Verification** (`./scripts/test-local.sh`).
3. **Rustdoc Zero-Warning Gate**:
   - Public items in enforced crates carry doc comments (`#![deny(missing_docs)]`), and `RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps` must pass with zero broken intra-doc links.
4. **Module Cohesion, Case-by-Case File Granularity & Test Organization**:
   - **No Rigid Line-Count Limits**: Repository standards impose **zero hard numeric file line-count caps or targets** on production or test `.rs` files. Whether a file should remain unified or be decomposed is judged **case-by-case** from its concrete domain structure, shared state invariants, and coupling—never from arbitrary line thresholds.
   - **Cohesion-First Decomposition**: Organize source files around cohesive passes, data structures, or subsystems. Never split mechanically (`part1.rs`, `part2.rs`) or carve tightly coupled deep-solver / transfer / opcode-dispatch logic (`erek-ir/src/op.rs`, `erek-ir/src/verify.rs`, `erek-abc-ir/src/lift/translate.rs`, `erek-abc-ir/src/lower/isel.rs`, core fixed-point engines) across artificial file boundaries when keeping the state transitions together preserves auditability and invariant clarity. Conversely, extract genuinely independent sub-passes or auxiliary indexes into dedicated submodules when their contracts are clean.
   - **Topic-Driven Test Placement & Crate Test Hygiene**:
     - **Foundational local unit tests stay inline**: Tests exercising local data-structure invariants or internal helpers may stay inline (`#[cfg(test)] mod tests`) next to the implementation whenever co-location aids reasoning.
     - **Single Integration Binary & Domain-Named Modules**: Each member crate (`erek`, `erek-*`) compiles **at most one** integration test binary (`tests/integration/main.rs`) organized into domain-named submodules (`tests/integration/<domain>.rs`), with `[lib] doctest = false` on crates without public doctests. Chronological/ticket/wave filenames (`issue*`, `round*`, `wave*`, `pass[0-9]*`, `phase*`, `stage[0-9]*`, `r[0-9]*`, `w[0-9]*`, `n[0-9]*`, `v0[0-9]*`, `blind_review*`) are banned across both `tests/` and `src/` (`tests/dependency_ring_gate.rs`).
     - **Hermetic Member Crates vs. Root Corpus/Oracle Harnesses**: Member crates contain **zero** `#[ignore]` tests and **zero** external disk-corpus or toolchain sweeps; all L2 corpus, live CLI/VM, and Dream Gate harnesses live exclusively in `erek-workspace` (`tests/*`) and `oracles/abc-cpp`.

---

## 2. Layering & Library Purity

1. **Strict One-Way Dependency Ring**:
   - `erek-abc`, `erek-hbc`, and `erek-pkg` run in **100% Safe Rust (`#![forbid(unsafe_code)]`)** with zero workspace or C/C++ dependencies (enforced by `tests/dependency_ring_gate.rs` and `tests/zero_cpp_workspace_gate.rs`; C++17 differential oracles live in the excluded `oracles/abc-cpp/` nested workspace).
   - `erek-ir` has **zero** internal workspace dependencies and **zero** container/ISA concepts (no file byte offsets, no ULEB/register width encodings, no raw pool indices), owning canonical CFG traversal (`block_succs`, `inst_succs`, `compute_rpo`, `ExceptionHandlerMap`), Semi-NCA `DomTree`, `ssa_build`, and `regalloc`.
   - `erek-opt`, `erek-analysis`, and `erek-decompile` depend **only** on `erek-ir` in `[dependencies]` (decompiler region/try structuring lives in `erek-decompile::structure::regions`); `erek-taint` depends **only** on `erek-ir` and `erek-analysis` in `[dependencies]`; `erek-abc-ir` depends **only** on `erek-abc` and `erek-ir`, and `erek-hbc-ir` depends **only** on `erek-hbc` and `erek-ir` (never `erek-analysis`).
   - Container/bridge crates (`erek-abc`, `erek-abc-ir`, `erek-hbc`, `erek-hbc-ir`, `erek-pkg`) may be pulled by IR/analysis crates **only** under `[dev-dependencies]` for integration tests.
2. **Global Allocator Isolation**:
   - Library crates (`erek-abc`, `erek-hbc`, `erek-pkg`, `erek-ir`, `erek-abc-ir`, `erek-hbc-ir`, `erek-opt`, `erek-analysis`, `erek-taint`, `erek-decompile`) **never** declare `#[global_allocator]`.
   - Only final binary crates (`erek-cli`) configure a global allocator in `main.rs`.
3. **Silent Library Stdio**:
   - No library crate—and no C/C++ translation unit or shim linked into `erek-abc-isa-sys` or `erek-abc-file-sys`—may write to `stdout` or `stderr`. Only `erek-cli` owns terminal and `--json` output streams (`0` = success, `1` = CLI/user error, `2` = input/processing error).
4. **Single-Point IR Queries**:
   - Passes, analyses, verifiers, and emitters must query instruction semantics through canonical single-point methods on [`erek_ir::Op`] (`operands`, `operands_mut`, `effects`, `has_result`, `is_terminator`, `arity`) rather than maintaining ad-hoc opcode match lists that silently drift when `Op` evolves.
5. **Fix at the Canonical Owning Layer (No Downstream Shadow Workarounds)**:
   - Every invariant, semantic recovery pass, and program-wide index must live in the lowest crate in the dependency ring that owns its domain: container decoding in `erek-abc` / `erek-hbc`, bytecode-to-SSA CFG/exception lifting in `erek-abc-ir` / `erek-hbc-ir`, SSA/CFG/dominator/regalloc queries in `erek-ir`, general IR simplifications in `erek-opt`, and reusable call-graph / class-hierarchy / points-to / IFDS engines in `erek-analysis`.
   - Downstream consumers (`erek-taint`, `erek-decompile`, `erek-cli`) must **never** accumulate shadow re-implementations, local CFG repair heuristics, or ad-hoc type/alias workarounds to compensate for an upstream gap. When a downstream symptom traces to an upstream crate, fix it in the owning upstream crate (or track it as an explicit upstream issue).

---

## 3. Algorithmic Complexity, Stack Safety & Memory Discipline

1. **Absolute Workspace-Wide Ban on Recursion**:
   - Real-world obfuscated/bundled `.abc` files and `test262` fixtures exceed 500+ levels of CFG, expression, literal-array, annotation, and try/catch nesting; thread stacks on Windows, musl, and worker pools can be as small as 256 KiB–1 MiB.
   - **Rule**: Zero direct call-stack recursion, zero mutual function-call cycles, and zero compiler-derived recursive traits (`Drop`, `Clone`, `PartialEq`, `Eq`, `PartialOrd`, `Ord`, `Hash`, `Debug`) on recursive types are permitted anywhere in `erek` (`erek*/src/**/*.rs`, `oracles/abc-cpp/**`, `vendor/shim/**`, and `scripts/*.py`).
   - Use explicit heap-allocated workstacks (`Vec<Frame>`) paired with visited/active cycle guards, enforced statically by `[workspace.lints.rust] unconditional_recursion = "deny"` and `tests/zero_recursion_gate.rs` (iterative Tarjan SCC over intra-crate call and type-containment graphs), plus `256 KiB` small-stack regression tests (`std::thread::Builder::new().stack_size(256 * 1024)`).
2. **Linear / Near-Linear Scaling**:
   - Commercial `--merge-abc` bundles exceed `20+ MB`, `58,000+` functions, and `94,000+` symbols.
   - **Rule**: Never scan module-wide tables (`O(|Module|)`) inside per-function, per-block, or per-instruction loops. Pre-index module tables once (`O(|Module|)`), and use dense `Vec` / flat `BitSet` storage indexed by newtype IDs (`BlockId`, `ValueId`, `InstId`, `FuncId`) on hot paths.
3. **Bounded Memory Amplification & Streaming Emission**:
   - Avoid cloning whole `File` or `Module` structures unnecessarily; prefer borrowing slices, compact `u32` arena IDs, and streaming large outputs (`pandasm`, JS/TS emission, JSON reports) directly to `impl std::io::Write` or pre-sized buffers.

---

## 4. Bit-Exact Determinism (`N20` Standard)

1. **Deterministic Byte & Text Output**:
   - Given identical input bytes, every crate entrypoint (`decode`, `encode`, `dis`, `asm`, `lift`, `optimize`, `lower`, `decompile`, `analyze`, `taint`) must produce **bit-for-bit identical** output across repeated runs, operating systems, architectures, and random `RandomState` seeds.
2. **No Unordered Map Iteration in Output Paths**:
   - Never iterate over `std::collections::{HashMap, HashSet}` to assign `Sym`/`ConstId`/`FuncId`/`BlockId`/`ValueId` indices, emit instructions or literal arrays, schedule worklists, or order user-visible diagnostics.
   - When hash lookups are used for deduplication, maintain an accompanying `Vec` in insertion order, use `BTreeMap`/`BTreeSet`, or sort keys explicitly (`sort_unstable`) before emission.

---

## 5. Error Honesty & Untrusted-Input Safety

1. **Anti-Workaround Rule (No Fake `Unsupported*` Rulings)**:
   - Never turn an uninvestigated format detail or a fixable implementation bug into a hard `Error::Unsupported*` variant.
   - A hard `Unsupported*` rejection is permitted **only** when grounded in concrete upstream citations (`arkcompiler_runtime_core`, `arkcompiler_ets_runtime`, `es2panda`/`ets2panda`) proving that the construct is unimplemented, fatal, or unencodable upstream (e.g., dead fused compare-branch opcodes or `0.0.0.2` binary writer output).
2. **Zero Panics on Untrusted Data**:
   - Every `.abc`, `.pa`, `.hap`, `.hsp`, `.app`, and `.hqf` input is treated as potentially adversarial.
   - Non-test code enforces `#![cfg_attr(not(test), deny(clippy::unwrap_used))]`. Integer narrowing (`u32` → `u16`, `usize` → `u32`), slice indexing on wire offsets, and ULEB128 reads must be checked and return typed `thiserror` errors on overflow or truncation.
3. **Explicit Fallback & Soundness Floor**:
   - **`erek-decompile`**: Any IR construct that cannot be faithfully rendered as source syntax must produce an explicit `Expr::Fallback` / `Stmt::Fallback` marker counted in `DecompileStats` and gated by self-cleaning corpus ledgers—never silently dropped or miscompiled.
   - **`erek-analysis` / `erek-taint`**: Unresolved dynamic calls (`CallTargets::UnknownCallees`), recursion-depth cuts, or PTA step-budget exhaustion must degrade loudly to a sound conservative floor (`Rung0` local def-chain / over-approximate flow), never silently dropping taint or call edges.

---

## 6. Vendor Snapshot & C++ FFI Firewall

1. **Immutable Upstream Snapshot**:
   - `vendor/arkcompiler_runtime_core/` pins an exact upstream release (`vendor/UPSTREAM.toml`) verified by per-file SHA-256 in Tier-1 CI (`python3 scripts/vendor-gen.py verify`).
   - Rust FFI declarations (`bindings.rs`), ISA tables, vendor enum constants, and the `109` C++17 `static_assert` enum checks (`file_bridge_enum_checks.h`) are generated deterministically in pure Python by `scripts/vendor-gen.py codegen` + `scripts/panda_codegen.py`—zero `bindgen`/`libclang` and zero Ruby anywhere.
2. **C99 Exception & Bounds Firewall**:
   - Every `extern "C"` entrypoint in `erek-abc-file-sys` (and allocating/STL entrypoints in `erek-abc-isa-sys`, while pure `noexcept` lookup queries validate opcodes directly) catches all C++ exceptions (`SUPPORT_KNOWN_EXCEPTION` + `LogVoidify::operator&` throw conversion in `vendor/shim/utils/logger.h`, never throwing from a destructor, plus silent `ABORT_AND_UNREACHABLE`/`CHECK` shims) before crossing into Rust.
   - Header table spans (`file_size`, `foreign`, `classes`, `lnps`, `literalarrays`, `indexes`) and 4-byte index-table alignments are validated in 64-bit arithmetic before constructing `panda_file::File`.
   - Never call raw `strlen` or `strcmp` on `.abc` string bytes; bound every string read by both its declared MUTF-8 length prefix and the file payload span (`bounded_cstr_len`).
   - Clamp every wire-declared element count against remaining payload bytes before allocating buffers (`>= 1` byte per element) to prevent crafted multi-gigabyte OOM panics.

---

## 7. Testing Tiers & Zero-Container Local Workflow

1. **Local vs. CI Responsibility Split**:
   - **Local hosts never run OrbStack or Docker.** Developers and agents run `./scripts/test-local.sh {quick|full|oracle|hbc-oracle|corpus|all}` natively inside `./scripts/run-capped.sh`.
   - **GitHub Actions CI (`24` jobs across 4 tiers, zero PR labels)** launches Tier 1 (`lint`, `deny`, `release-readiness`), Tier 2 (`5` fast PR `build` lanes via `cargo nextest`, plus `4` `build-extended` lanes on `main`/nightly/`workflow_dispatch`), and Tier 3 (`corpus-build` + `5` corpus/VM/Hermes oracle shards) concurrently from `t = 0`, while automatic path detection (`changes`) gates `ASan + UBSan` and `TSan` on PRs and `main`/nightly runs 3-way `llvm-cov` coverage.
   - Cross-platform CI lanes compile and test the entire workspace (`cargo nextest run --workspace`), ensuring `erek-cli` and `mimalloc` stay green across Linux, macOS, Windows MSVC/ARM64, and 32-bit targets.
2. **Self-Cleaning Divergence Ledgers**:
   - Every ledger under `scripts/*-divergences.json` enforces **two-way assertions**: an unlisted failure breaks CI, and a listed entry that starts passing **also** breaks CI until removed from the ledger.
