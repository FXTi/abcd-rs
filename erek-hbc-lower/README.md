# `erek-hbc-lower`

Pure Safe Rust (`#![forbid(unsafe_code)]`), zero-recursion SSA [`erek_ir::Module`](../erek-ir/README.md) → Meta Hermes V1 (`HbcVersion::V99`) `.hbc` bytecode lowerer and rewriter (`ADR-26` §2.2 & §6, `#111`).

## Purpose & Layering Contract

`erek-hbc-lower` is the outbound converter from container-independent `erek-ir` SSA modules—lifted from Hermes `.hbc` (`v84`–`v99`), OpenHarmony/ArkCompiler `.abc`, or constructed programmatically—into deterministic (`N20`) Hermes V1 (`v99`) `.hbc` binaries accepted by upstream `hermes` and `hbcdump`:

- **Allowed workspace dependencies**: `erek-ir` (semantic SSA IR, `DomTree`, `ExceptionHandlerMap`, shared `regalloc` & `parallel_copy`), `erek-hbc-file` (`.hbc` container model & `HbcBuilder`), and `erek-hbc-isa` (`v99` bytecode encoding, switch tables, and `SHLocals` call-frame ABI).
- **Strict non-dependencies**: `erek-hbc-lower` **never** depends on `erek-analysis`, `erek-hbc-lift`, or `erek-opt` in `[dependencies]` (`erek-hbc-lift` appears only in `[dev-dependencies]` for L1 `v99` roundtrip tests; cross-crate and live-VM corpus oracle suites live in `erek-workspace`'s `hbc-pipeline` target).
- **Three lowering entrypoints**:
  - `lower_to_hbc_v99(&Module) -> Result<Vec<u8>, LowerError>`: one-call `v99` `.hbc` synthesis with default options.
  - `lower_to_hbc_v99_with_options(&Module, &LowerOptions) -> Result<(Vec<u8>, LowerStats), LowerError>`: configurable `DebugInfo` emission plus lowering telemetry (`LowerStats`).
  - `lower_to_hbc_builder_v99(&Module, &LowerOptions) -> Result<(HbcBuilder, LowerStats), LowerError>`: returns a pre-populated [`erek_hbc_file::HbcBuilder`] for container inspection or custom post-processing before serialization.

## 3-Pass `v99` Lowering Pipeline

1. **Pass 1 — Pre-Regalloc Coroutine Lowering (`coroutine_lower`)**: Inspects the input `Module` and rewrites Legacy HBC (`v84`–`v96`) or standalone IR `Generator` / `Async` functions into Hermes V1 lexical-environment state machines (`Cow::Owned`), while returning `Cow::Borrowed` zero-copy when no Legacy/standalone coroutines are present.
2. **Pass 2 — Dominance-Tree SSA Register Allocation & Copy Resolution (`regalloc` + `copy_resolve`)**: Reserves HBC scratch/environment slots (`r0`..`r5` + optional `cur_env_reg` / `lazy_args_reg` / `cls_env_reg`), delegates exception-augmented `[u64]` liveness, `N21` catch-handler `Op::Phi` CSSA isolation (`HandlerStorePlan`), `DomTree` coloring (`ColorConfig::register_vm`), and debug/test interference verification (`verify_coloring`) to `erek_ir::regalloc`, and sequentializes normal-edge parallel copies via `erek_ir::parallel_copy::resolve_parallel_copies`.
3. **Pass 3 — Exhaustive `v99` Instruction Selection, Layout & Container Assembly (`isel` + `layout` + `pool` + `module_lower`)**: Lowers all `97` `erek_ir::Op` variants without wildcard arms, flattens RPO basic blocks with fallthrough `Jmp` elision and inner-first `HBCExceptionHandlerInfo` intervals, interns string / `BigInt` / `RegExp` / V1 `ShapeTable` + SLD pools, encodes V1 SLEB128 `HbcDebugInfo`, and emits the SHA-1-footer `.hbc` image via `HbcBuilder`.

| Stage / API | Module | Responsibility |
| :--- | :--- | :--- |
| `lower_to_hbc_v99`, `lower_to_hbc_v99_with_options`, `lower_to_hbc_builder_v99` | [`module_lower`](src/module_lower.rs) | Whole-module orchestration, `FuncKind` / `ProhibitInvoke` classification, `CjsModuleEntry` (`Static` Metro & `Dynamic` filename) and `FunctionSourceEntry` tables, V1 SLEB128 `HbcDebugInfo` encoding, and `LowerStats` aggregation |
| `lower_coroutines` | [`coroutine_lower`](src/coroutine_lower.rs) | Pre-regalloc transformation of Legacy/standalone IR `Generator` and `Async` functions into Hermes V1 state machines (`CreateGenerator` + `HermesBuiltin.spawnAsync`), preserving V1-lifted coroutines zero-copy (`Cow::Borrowed`) |
| `allocate_registers` | [`regalloc`](src/regalloc.rs) | HBC scratch/environment slot reservation, delegation to `erek_ir::regalloc` (`ColorConfig::register_vm` + `verify_coloring`), and `SHLocals` call-tail frame sizing |
| `resolve_reg_copies` | [`copy_resolve`](src/copy_resolve.rs) | Physical `Reg` parallel-copy sequentialization (`erek_ir::parallel_copy::resolve_parallel_copies`) with deterministic `r0` cycle breaking and `Mov` emission (`N20`) |
| `PoolInterner` | [`pool`](src/pool.rs) | Deterministic (`N20`) identifier vs. literal string pre-classification, lone-surrogate UTF-16 preservation (`ADR-09`), `BigInt` / `RegExp` compilation, and iterative V1 `ShapeTable` + SLD literal pooling |
| `isel::lower_function` | [`isel`](src/isel/mod.rs) | Exhaustive `97`-variant `erek_ir::Op` → `v99` `HbcOp` instruction selection across [`compute`](src/isel/compute.rs), [`prop_env`](src/isel/prop_env.rs), [`calls_cls`](src/isel/calls_cls.rs), and [`control_iter`](src/isel/control_iter.rs); `HandlerStorePlan` write-through emission; `MovLong` staging; `SHLocals` tail marshaling; and dense IC-slot assignment (`0..=254`, saturating at `0xFF`) |
| `finalize_function_layout` | [`layout`](src/layout.rs) | RPO block flattening, normal-edge phi trampolines, fallthrough `Jmp` elision, symbolic `Label` resolution, and inner-first `LabelExceptionHandler` span coalescing |
| `LowerOptions`, `LowerStats`, `LowerError` | [`error`](src/error.rs) | Lowering options, telemetry counters, and typed error taxonomy |

## V1 `SHLocals` Register & Frame Layout

Every lowered `v99` function frame (`frame_size = num_local_regs + call_tail`) partitions registers deterministically:

- **`r0` (`COPY_TEMP_REG`)**: Reserved scratch register for breaking parallel-copy cycles on normal CFG edges.
- **`r1..=r5` (`ISEL_SCRATCH_REGS`)**: Reserved `Reg8` (`< 256`) temporaries for multi-op expansions and `MovLong` staging of `Reg32` (`> 255`) SSA values into `Reg8`-only opcodes.
- **Optional `cur_env_reg`, `lazy_args_reg` & `cls_env_reg` (`r6..=r8`)**: Reserved `Reg8` trackers allocated on demand when the function mutates stack-scoped `EnvBase::Current` (`PopLexEnv` / `#private`), reifies lazy `arguments` (`ReifyArgumentsLoose` / `ReifyArgumentsStrict`), or binds a 2-slot synthetic `[self, home_object]` closure environment.
- **`r_base..num_local_regs`**: Dominance-tree-colored SSA values (up to `65,536` local virtual registers).
- **Outgoing `SHLocals` Call Tail (`num_local_regs..frame_size`)**: When the function contains calls (`max_call_argc > 0`, including `this`), reserves `call_tail = max_call_argc + 7` (`CallerExtraRegistersAtEnd = 7` on `v98`–`v99`) and stages outgoing `this` and arguments downward from `frame_size` via `erek_hbc_isa::{call_this_reg_for, call_arg_reg_for}`.

## V1 Coroutine Lowering (`ADR-26` §6)

- **V1-Lifted Fast Path (`Cow::Borrowed`)**: Functions already structured around `__erek_hbc_create_generator` or `__erek_hbc_spawn_async` bypass `coroutine_lower` without cloning the `Module`; `isel` folds single-use closure wrappers directly into `HbcOp::CreateGenerator` and `HbcBuiltin::HermesBuiltinSpawnAsync`.
- **Legacy (`v84`–`v96`) & Standalone IR State Machine (`Cow::Owned`)**: Rewrites `SuspendGenerator` / `ResumeGenerator` / `GetResumeMode` and `AsyncFunctionEnter` / `Await` / `AwaitUncaught` / `AsyncResolve` / `AsyncReject` into:
  1. An **outer wrapper** (`FuncKind::Generator` or `FuncKind::Async`, `ProhibitConstruct`) that allocates a coroutine lexical environment (`7` fixed control slots: `exec_state`, `pc_state`, `last_resumed`, `resume_mode`, `async_resolved`, `saved_this`, `saved_args`, followed by live-across-suspension SSA slots) and invokes `CreateGenerator` (or `HermesBuiltin.spawnAsync` for `async` functions).
  2. An **inner stepper** `(this, action, value)` (`FuncKind::Normal`) that dispatches on `pc_state` and `action` (`0 = next`, `1 = throw`, `2 = return`), restores/persists live SSA values in the coroutine environment across yields/awaits, routes abrupt completions through enclosing `TryRegion` handlers, and boxes `{ value, done }` iterator results.

## Key Invariants

1. **Exhaustive 97-Variant `Op` Coverage & Honest Dynamic Boundaries (`ADR-07`, `ADR-26`)**: `isel` matches every `erek_ir::Op` variant explicitly without `_ =>` wildcards. Non-ECMAScript static-only ops or `AsyncGenerator` constructs unsupported by upstream Hermes V1 return typed `LowerError::UnsupportedInstruction` rather than panicking or silently dropping semantics.
2. **Zero Exception-Edge Copies (`N21`)**: Hermes VM exception unwinding jumps directly to `Catch` handler PCs without executing edge trampolines. `regalloc` isolates catch-handler `Op::Phi` webs and lowers exceptional incoming operands via interference-guarded write-through stores in protected predecessors (`LowerError::ExceptionEdgeCopy` if any residual copy ever reaches an exceptional edge).
3. **Unbounded Virtual Frames with `Reg8` & `SHLocals` Staging**: Functions with `> 256` simultaneously live SSA values or `> 255` call arguments color cleanly into `u32` virtual registers, staging `Reg8`-constrained operands through reserved `r1..=r5` via `MovLong` and marshaling outgoing arguments into the `v99` `SHLocals` call tail (`num_local_regs + max_call_argc + 7`).
4. **Bit-Exact Determinism & Zero Recursion (`N20`)**: Every pool interner, register allocator pass, parallel-copy schedule, literal-shape walk, and switch/exception layout uses dense index order or sorted `BTreeMap`/`BTreeSet` structures and explicit heap workstacks—verified under `256 KiB` thread stacks and multi-run byte-identity gates.

## Quick Start

```rust,no_run
use erek_hbc_lower::{LowerError, LowerOptions, lower_to_hbc_v99_with_options};
use erek_ir::Module;

fn emit_v99_bundle(module: &Module) -> Result<Vec<u8>, LowerError> {
    let (hbc_bytes, _stats) = lower_to_hbc_v99_with_options(module, &LowerOptions::default())?;
    Ok(hbc_bytes)
}
```

## Verification

```sh
./scripts/run-capped.sh cargo fmt -p erek-hbc-lower -- --check
./scripts/run-capped.sh cargo clippy -p erek-hbc-lower --all-targets -- -D warnings
./scripts/run-capped.sh env RUSTDOCFLAGS="-D warnings" cargo doc -p erek-hbc-lower --no-deps
./scripts/run-capped.sh cargo test -p erek-hbc-lower
./scripts/run-capped.sh cargo test -p erek-workspace --test hbc-pipeline hermes_lower_oracle --release -- --ignored --nocapture
```
