# `erek-hbc-lift`

Pure Safe Rust (`#![forbid(unsafe_code)]`), zero-recursion Meta Hermes Bytecode (`.hbc` `v84`–`v99`) to `erek_ir::Module` SSA lifter (`ADR-26` §2, `#110`, `#111`).

## Architecture

| Module | Responsibility |
| :--- | :--- |
| `src/lib.rs` | Public API (`lift_hbc`, `lift_hbc_with_options`, `LiftOptions`, `DEFAULT_MAX_SLD_ELEMENTS`, `LiftError`) and Pass 1–3 orchestration |
| `src/error.rs` | Typed `LiftError` taxonomy (`ADR-07` — zero `Unsupported*` variants) |
| `src/prescan.rs` | `ModuleRecord` (`Cjs` / `Metro`) setup, deterministic `SLD` & V1 `ShapeTable` budget enforcement, coroutine (`Generator` vs `Async`) classification, and helper reservation |
| `src/backend.rs` | `ADR-09` string/BigInt pool pre-interning, `SeqBackend`, and Rayon `ParBackend` with `N20` deterministic `FuncEvent` replay |
| `src/cfg.rs` | `erek_ir::ssa_build` `CfgInsn` adapter, version-aware outgoing frame-tail validation (`CallerExtraRegistersAtEnd = 6` on `v84`–`v96`, `7` on `v98`–`v99`), `NoReturn` builtin handling, reified V1 generator scope detection, and `try`-protected post-throw block splitting (`R2-D1`) |
| `src/debug.rs` | `HbcDebugInfo` (`v84`–`v90` `lexicalData`, `v94`–`v96` `scopeDescData`, and `v98`–`v99` source locations) |
| `src/diamond/` | Iterative post-SSA micro-diamond expansion (`IteratorNext`, `IteratorClose`, `CreateThis`, `SelectObject`, `CoerceThisNS`, `getMethod`, V1 `TypeOfIs`) |
| `src/helpers.rs` | Pure-IR runtime helper synthesis (`spawnAsync` multi-step Promise driver, `exportAll`, 3-arg `copyDataProperties`, V1 `CreateGenerator`, `CreateDerivedClass`, `#private` `WeakMap` brand checks, `setFunctionName`, `makeAsyncIterator`, and V1 TDZ/`super()` guards) |
| `src/translate/` | Exhaustive 202-variant `HbcOp` and 66-variant `HbcBuiltin` SSA translation (`arith_cmp`, `prop_env`, `calls_builtins`, `class_private`, `iter_coro`) |

Domain-organized L1 integration and 256 KiB-stack scale tests live in [`tests/integration/`](tests/integration/main.rs) (`lift_compute_and_cfg`, `lift_coro_scale_and_errors`, `lift_env_and_builtins`, `lift_semantic_refinements`, `lift_try_escape_and_debug`, `v1_lift`), while live `hermesc` / `hermes` VM differential and offline corpus gates reside in the workspace `hbc-pipeline` suite.
