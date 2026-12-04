# `erek-lift-core`

Shared, 100% frontend-neutral CFG partitioning, exceptional-edge pruning, dead-island sweeping, and iterative Braun SSA construction for EREK bytecode lifters (`ADR-26` §2, `#110`).

## Scope & Boundaries

`erek-lift-core` depends strictly on `erek-ir` and `thiserror` (`#![forbid(unsafe_code)]`, `#![deny(missing_docs)]`, zero container/ISA dependencies, zero frontend or framework string literals). Both accumulator+register frontends and pure-register frontends implement the monomorphic [`CfgInsn`](src/cfg.rs) trait and drive [`SsaBuilder`](src/ssa/mod.rs) over [`IrArenas`](src/arenas.rs).

## Module Layout

| Responsibility | File | Key Types & Entry Points |
| :--- | :--- | :--- |
| Arena abstraction & emission | [`src/arenas.rs`](src/arenas.rs) | `IrArenas` (`impl` for `erek_ir::Module` and worker-local `LocalArenas`), leading-phi `emit_inst`, `shrink_function_data` |
| Generic raw CFG & splitting | [`src/cfg.rs`](src/cfg.rs) | `RegOrAcc`, `InsnControl` (`Fallthrough`, `Jump`, `Switch`, `Terminal`), `CfgInsn`, `RawCatch`, `RawTryBlock`, `CfgError`, `RawBlock`, `RawCfg`, `build_raw_cfg` |
| Iterative Braun SSA | [`src/ssa/mod.rs`](src/ssa/mod.rs), [`src/ssa/collapse.rs`](src/ssa/collapse.rs) | `SsaBuilder` (`with_blocks`, `new`, `write_variable`, `read_variable`, `seal_block`, `seal_ready_successors`, `seal_lexical_dom_children`, `seal_remaining_blocks`, `finalize_function_data`) |
| Post-translation passes | [`src/post.rs`](src/post.rs) | `compute_lexical_augmented_idom`, `prune_non_throwing_exceptional_edges` (`#100`), `sweep_dead_blocks` (`N18`, `ADR-24` `X5`) |

Domain-organized integration and 256 KiB-stack scale tests live in [`tests/integration/`](tests/integration/main.rs) (`cfg.rs`, `ssa_and_post.rs`).

## Core Invariants

- **Bounds Honesty (`R3-M3`)**: `build_raw_cfg` validates empty streams, jump/switch targets, fall-through past end-of-stream, `try` ranges, and `catch` entries/lengths (`RawCatch::len: Option<u32>`) upfront via typed `CfgError` variants.
- **Deduplicated Encounter-Order Successors (`N20`)**: `RawBlock::succs` and `RawBlock::catch_succs` preserve deterministic encounter order without duplicate block indices, including multi-arm `InsnControl::Switch` tables with shared targets.
- **Throwing-Aware `try` Splitting (`R2-C2`) & Handler-Liveness Pre-Write Splitting (`R2-C1`, `N13`)**: Mid-block `try_start`/`try_end` boundaries split when adjacent instructions may throw, and protected register writes after a throwing instruction split iff the written location is live-in across at least one covering handler (`RegOrAcc::Acc` is cleared across exceptional edges; `CfgInsn::is_handler_exc_seed_write` kills explicit `Catch` destination registers at handler entry).
- **Zero Recursion & `O(1)` Call Stack**: Every SSA read, phi-operand fill, union-find path compression, trivial-phi cascade, and CFG reachability pass runs iteratively on explicit heap workstacks.
