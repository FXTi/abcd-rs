# `erek-hbc-lift`

Pure Safe Rust (`#![forbid(unsafe_code)]`), zero-recursion Meta Hermes Bytecode (`.hbc` `v84`–`v96`) to `erek_ir::Module` SSA lifter (`ADR-26` §2, `#110`).

## Architecture

| Module | Responsibility |
| :--- | :--- |
| `src/lib.rs` | Public API (`lift_hbc`, `lift_hbc_with_options`, `LiftOptions`, `DEFAULT_MAX_SLD_ELEMENTS`, `LiftError`) and Pass 1–3 orchestration |
| `src/error.rs` | Typed `LiftError` taxonomy (`ADR-07` — zero `Unsupported*` variants) |
| `src/prescan.rs` | `ModuleRecord` (`Cjs` / `Metro`) setup, deterministic `SLD` literal budget enforcement, `FunctionKind` (`Generator` vs `Async`) coroutine classification, and helper reservation |
| `src/backend.rs` | `ADR-09` string/BigInt pool pre-interning, `SeqBackend`, and Rayon `ParBackend` with `N20` deterministic `FuncEvent` replay |
| `src/cfg.rs` | `erek-lift-core` `CfgInsn` adapter, outgoing frame-tail call validation, and `try`-protected post-throw block splitting (`R2-D1`) |
| `src/debug.rs` | `HbcDebugInfo` (`v84`–`v90` `lexicalData` & `v94`–`v96` `scopeDescData`) source locations and scope variable names |
| `src/diamond.rs` | Iterative post-SSA micro-diamond expansion (`IteratorNext`, `IteratorClose`, `SelectObject`, `CoerceThisNS`, `getMethod`) |
| `src/helpers.rs` | Pure-IR runtime helper synthesis (`spawnAsync`, `exportAll`, 3-arg `copyDataProperties`) |
| `src/translate/` | Exhaustive 139-variant `HbcOp` and 56-variant `HbcBuiltin` SSA translation (`arith_cmp`, `prop_env`, `calls_builtins`, `iter_coro`) |
