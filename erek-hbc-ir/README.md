# `erek-hbc-ir`

Pure Safe Rust (`#![forbid(unsafe_code)]`), zero-recursion bidirectional Meta Hermes Bytecode (`.hbc` `v84`–`v99`) ↔ [`erek_ir::Module`](../erek-ir/README.md) SSA lifter and `v99` V1 bytecode lowerer (`ADR-26`, `ADR-27` / `#125`).

## Purpose & Layering Contract

`erek-hbc-ir` bridges Meta Hermes `.hbc` containers ([`erek-hbc`](../erek-hbc/README.md)) and the container-independent SSA IR ([`erek-ir`](../erek-ir/README.md)) in both directions:

- **Workspace dependencies**: strictly `erek-hbc` and `erek-ir` (`rayon` + `thiserror` external; `erek-decompile` in `[dev-dependencies]` only; zero `erek-abc*` cross-pillar dependencies).
- **Root re-exports ([`src/lib.rs`](src/lib.rs))**:
  - **Lifter (`pub mod lift`)**: `lift_hbc`, `lift_hbc_with_options`, `LiftOptions`, `DEFAULT_MAX_SLD_ELEMENTS`, `LiftError`.
  - **Lowerer (`pub mod lower`)**: `lower_to_hbc_v99`, `lower_to_hbc_v99_with_options`, `lower_to_hbc_builder_v99`, `LowerOptions`, `LowerStats`, `LowerError`.

## Architecture

### `.hbc` (`v84`–`v99`) → `erek_ir::Module` Lifter (`src/lift/`)

| Module | Responsibility |
| :--- | :--- |
| [`src/lift/mod.rs`](src/lift/mod.rs) | Public lifting entrypoints (`lift_hbc`, `lift_hbc_with_options`, `LiftOptions`, `DEFAULT_MAX_SLD_ELEMENTS`) and Pass 1–3 orchestration |
| [`src/lift/error.rs`](src/lift/error.rs) | Typed `LiftError` taxonomy (`ADR-07` — zero `Unsupported*` variants) |
| [`src/lift/prescan.rs`](src/lift/prescan.rs) | `ModuleRecord` (`Cjs` / `Metro`) setup, deterministic `SLD` & V1 `ShapeTable` budget enforcement, coroutine (`Generator` vs `Async`) classification, and helper reservation |
| [`src/lift/backend.rs`](src/lift/backend.rs) | `ADR-09` string/`BigInt` pool pre-interning, `SeqBackend`, and Rayon `ParBackend` with `N20` deterministic `FuncEvent` replay |
| [`src/lift/cfg.rs`](src/lift/cfg.rs) | `erek_ir::ssa_build` `CfgInsn` adapter, version-aware outgoing frame-tail validation (`CallerExtraRegistersAtEnd = 6` on `v84`–`v96`, `7` on `v98`–`v99`), `NoReturn` builtin handling, reified V1 generator scope detection, and `try`-protected post-throw block splitting (`R2-D1`) |
| [`src/lift/debug.rs`](src/lift/debug.rs) | `HbcDebugInfo` (`v84`–`v90` `lexicalData`, `v94`–`v96` `scopeDescData`, and `v98`–`v99` source locations) |
| [`src/lift/diamond/`](src/lift/diamond/mod.rs) | Iterative post-SSA micro-diamond expansion (`IteratorNext`, `IteratorClose`, `CreateThis`, `SelectObject`, `CoerceThisNS`, `getMethod`, V1 `TypeOfIs`) |
| [`src/lift/helpers.rs`](src/lift/helpers.rs) | Pure-IR runtime helper synthesis (`spawnAsync` multi-step `Promise` driver, `exportAll`, 3-arg `copyDataProperties`, V1 `CreateGenerator`, `CreateDerivedClass`, `#private` `WeakMap` brand checks, `setFunctionName`, `makeAsyncIterator`, and V1 TDZ/`super()` guards) |
| [`src/lift/translate/`](src/lift/translate/mod.rs) | Exhaustive 202-variant `HbcOp` and 66-variant `HbcBuiltin` SSA translation (`arith_cmp`, `prop_env`, `calls_builtins`, `class_private`, `iter_coro`) |

### `erek_ir::Module` → Hermes V1 (`v99`) Lowerer (`src/lower/`)

| Module | Responsibility |
| :--- | :--- |
| [`src/lower/mod.rs`](src/lower/mod.rs) | Public lowering surface re-exporting `module_lower` and `error` |
| [`src/lower/module_lower.rs`](src/lower/module_lower.rs) | Whole-module orchestration, `FuncKind` / `ProhibitInvoke` classification, `CjsModuleEntry` (`Static` Metro & `Dynamic` filename) and `FunctionSourceEntry` tables, V1 SLEB128 `HbcDebugInfo` encoding, and `LowerStats` aggregation |
| [`src/lower/coroutine_lower.rs`](src/lower/coroutine_lower.rs) | Pre-regalloc transformation of Legacy/standalone IR `Generator` and `Async` functions into Hermes V1 state machines (`CreateGenerator` + `HermesBuiltin.spawnAsync`), preserving V1-lifted coroutines zero-copy (`Cow::Borrowed`) |
| [`src/lower/regalloc.rs`](src/lower/regalloc.rs) | HBC scratch/environment slot reservation (`r0` copy temp, `r1..=r5` `Reg8` scratches, optional `r6..=r8` env/args trackers), delegation to `erek_ir::regalloc` (`ColorConfig::register_vm` + `verify_coloring`), and `SHLocals` call-tail frame sizing (`num_local_regs + max_call_argc + 7`) |
| [`src/lower/copy_resolve.rs`](src/lower/copy_resolve.rs) | Physical `Reg` parallel-copy sequentialization (`erek_ir::parallel_copy::resolve_parallel_copies`) with deterministic `r0` cycle breaking and `Mov` emission (`N20`) |
| [`src/lower/pool.rs`](src/lower/pool.rs) | Deterministic (`N20`) identifier vs. literal string pre-classification, lone-surrogate UTF-16 preservation (`ADR-09`), `BigInt` / `RegExp` compilation, and iterative V1 `ShapeTable` + `SLD` literal pooling |
| [`src/lower/isel/`](src/lower/isel/mod.rs) | Exhaustive 97-variant `erek_ir::Op` → `v99` `HbcOp` instruction selection across `compute`, `prop_env`, `calls_cls`, and `control_iter` |
| [`src/lower/layout.rs`](src/lower/layout.rs) | RPO basic-block flattening, fallthrough `Jmp` elision, deduplicated parallel-copy trampolines, and inner-first `LabelExceptionHandler` interval coalescing (`N21`) |
| [`src/lower/error.rs`](src/lower/error.rs) | `LowerOptions`, `LowerStats`, and typed `LowerError` variants |

## Key Invariants

1. **Zero Recursion & `N20` Bit-Exact Determinism**: Every CFG partitioner, micro-diamond expander, literal/shape walker, dominance-tree register allocator, parallel-copy resolver, and Rayon fragment merger runs on explicit heap workstacks (`256 KiB`-stack verified) with deterministic dense-ID / `BTreeMap` ordering.
2. **Zero Exception-Edge Copies (`N21`)**: `try`-protected register writes split cleanly during lifting (`R2-D1`), and `lower` isolates catch-handler `Op::Phi` webs via write-through CSSA stores (`HandlerStorePlan`) without emitting exception-edge trampolines.
3. **Exhaustive Opcode & IR Coverage (`ADR-07`, `ADR-26`)**: `lift` handles all `202` `HbcOp` and `66` `HbcBuiltin` variants across `v84`–`v99`; `lower` matches all `97` `erek_ir::Op` variants without wildcard arms, returning typed `LowerError::UnsupportedInstruction` only for non-ECMAScript static ops or `AsyncGenerator` constructs unsupported by upstream Hermes V1.

## Quick Start

```rust,no_run
use erek_hbc::HbcFile;
use erek_hbc_ir::{lift_hbc, lower_to_hbc_v99};

fn rewrite_hbc_to_v99(input_bytes: &[u8]) -> Result<Vec<u8>, Box<dyn std::error::Error>> {
    let decoded = HbcFile::decode(input_bytes)?;
    let module = lift_hbc(&decoded)?;
    Ok(lower_to_hbc_v99(&module)?)
}
```

## Verification

Domain-organized L1 integration and `256 KiB`-stack roundtrip tests live in [`tests/integration/main.rs`](tests/integration/main.rs) (`lift_suite` + `lower_suite`); live `hermesc` / `hermes` VM differential and offline corpus gates reside in the workspace `hbc-pipeline` suite:

```sh
./scripts/run-capped.sh cargo fmt -p erek-hbc-ir -- --check
./scripts/run-capped.sh cargo clippy -p erek-hbc-ir --all-targets -- -D warnings
./scripts/run-capped.sh env RUSTDOCFLAGS="-D warnings" cargo doc -p erek-hbc-ir --no-deps
./scripts/run-capped.sh cargo test -p erek-hbc-ir
```
