# `erek-abc-ir`

Pure Safe Rust (`#![forbid(unsafe_code)]`), zero-recursion bidirectional ArkCompiler / OpenHarmony (`.abc`) ↔ [`erek_ir::Module`](../erek-ir/README.md) SSA lifter, container-preserving binary rewriter, and bytecode lowerer (`ADR-26`, `ADR-27` / `#125`).

## Purpose & Layering Contract

`erek-abc-ir` bridges Panda / ArkCompiler `.abc` containers ([`erek-abc`](../erek-abc/README.md)) and the container-independent SSA IR ([`erek-ir`](../erek-ir/README.md)) in both directions:

- **Workspace dependencies**: strictly `erek-abc` and `erek-ir` (`hashbrown`, `rayon`, and `thiserror` external; zero `erek-hbc*` cross-pillar dependencies, zero upward analysis/pass dependencies).
- **Root re-exports ([`src/lib.rs`](src/lib.rs))**:
  - **Lifter (`pub mod lift`)**: `lift_file`, `lift_file_with_options`, `LiftOptions`, `LiftError`, `SuperKeyForm`, `super_key`.
  - **Lowerer (`pub mod lower`)**: `rewrite_file`, `rewrite_file_owned`, `lower_module`, `lower_module_with_options`, `lower_module_bodies`, `lower_function`, `lower_function_with_options`, `to_method_body`, `rebuild_method_debug`, `EntityResolver`, `LayoutResult`, `LoweredTryBlock`, `LoweredCatchBlock`, `RegAlloc`, `LowerOptions`, `LowerError`.

## Architecture

### `.abc` → `erek_ir::Module` Lifter (`src/lift/`)

| Module | Responsibility |
| :--- | :--- |
| [`src/lift/mod.rs`](src/lift/mod.rs) | Public lifting entrypoints (`lift_file`, `lift_file_with_options`, `LiftOptions`, `LiftError`), two-pass `ClassData` / `ModuleRecord` / `MethodIdx` → `FuncId` reservation, and `erek_ir::ssa_build` Braun SSA, exceptional-edge pruning (`#100`), and dead-island sweeping (`N18`) |
| [`src/lift/parallel.rs`](src/lift/parallel.rs) | Deterministic (`N20`) Rayon parallel method lifting over transient `MethodSpan` decoding with sequential symbol/class/constant/literal-array event replay (`#84`) |
| [`src/lift/resolve.rs`](src/lift/resolve.rs) | Compact `MethodEntities` (`MethodIdx` → `FuncId`, `#49`/`#50`), lossless MUTF-8 symbol interning (`ADR-09`), and iterative literal-array / `TypedArrayLiteral` / `MemberAttrs` pooling (`#57`) |
| [`src/lift/metadata.rs`](src/lift/metadata.rs) | `ClassRole`, `FuncRole`, `Modifiers::{NATIVE, CONCURRENT, SENDABLE}`, and `FrameAbi` (`#107`) classification, 4-bucket annotation merging, array-ranked `.record` field defaults (`#120`), standalone & `--merge-abc` `ModuleRecord` / `ModuleRequestPhase` / `scopeNames` recovery, `O(1)` legacy `0.0.0.2` module-var slot indexing (`#103`), and LNP debug mapping |
| [`src/lift/cfg.rs`](src/lift/cfg.rs) | `.abc` `CfgInsn` / `RawTryBlock` adapter over `erek_ir::ssa_build::build_raw_cfg`, `cannot_throw_ir` 1-for-1 `Op::effects().may_throw` synchronization, and `R2-C1`/`R2-C2` try/handler block splitting |
| [`src/lift/translate.rs`](src/lift/translate.rs) | Modern (`9.0.0.0`–`24.0.0.0`, static `0.1.0.7`) and legacy (`0.0.0.2` `deprecated.*`) bytecode translation into the 97-op IR taxonomy, normalizing Panda `vreg OP acc` to canonical `lhs OP rhs` (`#107`) and preserving `JumpEqz`/`JumpNez` branch predicates (`#61`) |

### `erek_ir::Module` → `.abc` Lowerer & Rewriter (`src/lower/`)

| Module | Responsibility |
| :--- | :--- |
| [`src/lower/mod.rs`](src/lower/mod.rs) | Single-function lowering pipeline (`lower_function`, `lower_function_with_options`), `LowerOptions`, and typed `LowerError` taxonomy |
| [`src/lower/fusion.rs`](src/lower/fusion.rs) | Pre-allocation `O(B + I)` suppression of single-use expansion chains (`DefineFunc`→`AllocClosure`→`DefineMethod`, `0..=u32::MAX` by-index `LoadConst`, `undefined` `TryGetGlobal` defaults, `JumpEqz`/`JumpNez` + `CondBranch`) |
| [`src/lower/regalloc.rs`](src/lower/regalloc.rs) | Panda `.abc` frame ABI wrapper over `erek_ir::regalloc` (`ColorConfig::accumulator_vm`): parameter pre-coloring, reserved `v0..v255` low scratch slots & `*range` call windows (`S2`), `Suppression` hooks, and `copy_temp` reservation |
| [`src/lower/copy_resolve.rs`](src/lower/copy_resolve.rs) | Panda `Mov` copy emitter and `RegSlot` adapter over `erek_ir::parallel_copy::resolve_parallel_copies` (`O(N)` Kahn peel + `copy_temp` cycle breaking, `N20`) |
| [`src/lower/isel.rs`](src/lower/isel.rs) | Physical `AccContent` (`acc`-as-cache, `B4`) instruction selection, `N21` write-through handler phi scheduling, canonical `lhs OP rhs` → Panda `vreg OP acc` operand mapping (`N36`), `Op::Switch` chains, narrow/wide opcode selection, and `0xFF`-safe `ReArrangeIc` IC-slot assignment (`N71`) |
| [`src/lower/layout.rs`](src/lower/layout.rs) | Zero-clone RPO block placement (`#103`), deduplicated critical-edge phi trampolines, fallthrough `jmp` elision / boolean `jnez`→`jeqz` inversion, label resolution, and `LoweredTryBlock` span reconstruction |
| [`src/lower/method_body.rs`](src/lower/method_body.rs) | Shared `O(1)` borrowed byte-keyed `HashTable<u32>` string lookup (`#72`), module-wide `O(|ConstPool|)` memoized `ConstId` shape resolution (`#103`), `CatchBlock::type_class` resolution, and per-method `u16` compaction into sorted `MethodEntities` |
| [`src/lower/module_lower.rs`](src/lower/module_lower.rs) | Streaming bounded-batch container rewrite (`rewrite_file`, `rewrite_file_owned`), standalone offsetless `File` synthesis (`lower_module`, `lower_module_with_options`), `.record` array field preservation (`#120`), `ModuleRecord` / `FrameAbi` / `_ESSlotNumberAnnotation` synchronization, and `MethodDebugInfo` reconstruction |

## Key Invariants

Full specification in [`../design/ir.md`](../design/ir.md) and canonical rulings in [`../design/decisions.md`](../design/decisions.md):

1. **Zero Input-Depth Recursion & `N20` Bit-Exact Determinism**: Nested literal arrays, annotation trees, Braun SSA predecessor chains, dominance-tree CSSA coloring, parallel-copy decomposition, and Rayon worker merges execute strictly on explicit heap workstacks (`256 KiB`-stack verified) with zero observable `HashMap`/`HashSet` iteration order.
2. **First-Class Exceptional CFG & Zero Exception-Edge Copies (`N11`, `N13`, `N18`, `N21`, `R2-D1`, `#100`)**: `lift` splits `try` boundaries and protected register writes after throwing bytecodes, seeding `acc` with `ExceptionParam` at handler entry; `lower` isolates catch-handler `Op::Phi` webs via write-through CSSA stores (`HandlerStorePlan`) so zero instructions execute on VM exception edges.
3. **Offset-Keyed Identity & Honest `ADR-07` Boundaries (`S1`/`N2`, `N66`/`N67`)**: Method references resolve via dense `MethodIdx` ↔ `FuncId` slots rather than names; only opcodes/constructs with zero upstream dynamic `.abc` VM representation (`UnsupportedFusedCompareBranch`, `UnsupportedSuperByIndex`, `ExplicitLexEnvValue`, `RequireModule`, `NonEsmModuleRecord`) return typed errors.

## Quick Start

```rust
use erek_abc::isa::{Bytecode, Imm, Reg, encode as encode_bytecodes};
use erek_abc::{AccessFlags, Builder, Type, decode, encode};
use erek_abc_ir::{LowerOptions, lift_file, rewrite_file_owned};
use erek_ir::verify_module;

let mut builder = Builder::new();
builder.set_api(12, "");
let global = builder.add_global_class();
let proto = builder.create_proto(Type::Void, &[]);
let (code, _) = encode_bytecodes(&[
    Bytecode::Lda(Reg(3)),
    Bytecode::Add2(Imm(0), Reg(4)),
    Bytecode::Return,
])
.unwrap();
builder.class_add_method(global, "add", proto, AccessFlags::STATIC, &code, 0, 5);

let file = decode(&builder.finalize().unwrap()).unwrap();
let module = lift_file(&file).unwrap();
assert!(verify_module(&module).is_ok());

let rewritten = rewrite_file_owned(&module, file, LowerOptions::default()).unwrap();
let reencoded = encode(&rewritten).unwrap();
assert!(!reencoded.is_empty());
```

## Verification

Domain-organized L1 integration tests live in [`tests/integration/main.rs`](tests/integration/main.rs) (`lift_suite` + `lower_suite`); corpus and `ark_js_vm` / `es2abc` oracle suites reside in root `tests/`:

```sh
./scripts/run-capped.sh cargo fmt -p erek-abc-ir -- --check
./scripts/run-capped.sh cargo clippy -p erek-abc-ir --all-targets -- -D warnings
./scripts/run-capped.sh env RUSTDOCFLAGS="-D warnings" cargo doc -p erek-abc-ir --no-deps
./scripts/run-capped.sh cargo test -p erek-abc-ir
```
