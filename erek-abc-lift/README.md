# erek-abc-lift

Format-aware lifter converting a decoded [`erek_abc_file::File`](../erek-abc-file/README.md) into the container-independent SSA IR [`erek_ir::Module`](../erek-ir/README.md) (`lift = decode → IR`).

## Purpose & Layering Contract

`erek-abc-lift` converts Panda/ArkCompiler `.abc` containers (`erek-abc-file`, `erek-abc-isa`) into [`erek_ir`](../erek-ir/README.md), layering its CFG partitioning, iterative Braun SSA construction, post-translation exceptional-edge pruning, dead-island sweeping, and worker arena helpers directly on [`erek_ir::ssa_build`](../erek-ir/README.md) (`ADR-26` §2, `#110`, `#125`):

- **Container-to-semantic boundary (`ADR-01`, `#50`)**: resolves typed `EntityRef` / `MethodIdx` / `FieldIdx` / `LiteralArrayIdx` slots, `CatchBlock::type_class` descriptors, literal-array buffers, register/accumulator bytecodes, and debug line-number programs into arena-indexed [`erek_ir::Module`] tables with zero container leaks.
- **Shared lifting backbone (`ADR-26` §2, `#110`, `#125`)**: delegates `RawCfg` basic-block leader partitioning, throwing-aware `try` boundary splitting (`R2-C2`), handler-liveness pre-write splitting (`R2-C1`), iterative Braun [`SsaBuilder`](../erek-ir/README.md) + trivial-phi cascade collapse (`#93`), `prune_non_throwing_exceptional_edges` (`#100`), `sweep_dead_blocks` (`N18`), and `IrArenas` / `LocalArenas` / `emit_inst` / `shrink_function_data` (`#84`, `#71`) to [`erek_ir::ssa_build`](../erek-ir/README.md).
- **Full format span (`ADR-08`, `#55`, `#61`)**: lifts modern dynamic/static `.abc` containers (`9.0.0.0`–`24.0.0.0` and ArkTS `0.1.0.7`) as well as legacy OpenHarmony 3.2/4.0 (`0.0.0.2`, `Bytecode::Deprecated*`) modules into one canonical SSA IR with lossless literal tags (`#57`) and exact raw `JumpEqz`/`JumpNez` branch predicates (`#61`).
- **Silent, non-panicking Safe Rust library (`#58`)**: enforces `#![forbid(unsafe_code)]`, `#![deny(missing_docs)]`, and `#![cfg_attr(not(test), deny(clippy::unwrap_used))]`, returning typed [`LiftError`] values on malformed bounds or upstream-unimplemented opcodes without writing to `stdout`/`stderr`.

## Lifting Pipeline

| Stage | Module | Responsibility |
| :--- | :--- | :--- |
| Two-pass orchestration & `LiftOptions` | [`lib.rs`](src/lib.rs) | Maps `erek_abc_file::Dialect` → `Module::dialect` & per-function `FunctionData::dialect` (`#107`), pre-reserves arenas from `MethodBody::insn_count()` (`#49`), caches `StringId → Sym` in `O(1)` (`#72`), publishes `ClassData` headers + `Module::module_records` (`D3`, `#107`), honors `LiftOptions::retain_tail_capacity` (`#71`), and drives `erek_ir::ssa_build` Braun SSA, exceptional-edge pruning (`#100`), and dead-island sweeping (`N18`) |
| Deterministic parallel method lifting | [`parallel.rs`](src/parallel.rs) | Lifts method bodies in parallel across Rayon workers (`MethodSpan` transient decode, CFG, translation, `erek_ir::ssa_build::LocalArenas` + `SsaBuilder`, debug mapping) and replays per-method symbol/class/constant/literal-array events sequentially for 100% bit-identical [`Module`] output (`#84`) |
| Entity & literal-array resolution | [`resolve.rs`](src/resolve.rs) | Maps compact `MethodEntities` (`MethodIdx` → `FuncId`, `#49`/`#50`), interns lossless MUTF-8 symbols (`ADR-09`), and iteratively converts literal buffers (`ArrayLiteral`, `LiteralBufferRef`, inline `TypedArrayLiteral` `R1-5`) and `MemberAttrs` into `ConstPool` entries (`#57`) |
| Metadata, module records, roles & debug info | [`metadata.rs`](src/metadata.rs) | Classifies `ClassRole`, `FuncRole`, `Modifiers::{NATIVE, CONCURRENT, SENDABLE}`, and `FrameAbi` (`#107`), merges 4 annotation buckets, lifts scalar, `FieldValue::String` / `JsonFileContent`, and array-ranked `LiteralArrayRef` (`#120`) field defaults, populates standalone and `--merge-abc` `ModuleRecord` (`owner_class`, `entry_func`) / `ModuleRequestPhase` / `scopeNames` tables while ignoring `typeSummaryOffset` refs (`ADR-10`), pre-indexes `O(1)` legacy `0.0.0.2` module-var slots (`#103`), and maps LNP debug scopes |
| `.abc` CFG adapter | [`cfg.rs`](src/cfg.rs) | Wraps decoded `Bytecode`s and `TryBlock`s into `erek_ir::ssa_build::{CfgInsn, RawTryBlock}`, synchronizes `cannot_throw_ir` 1-for-1 with `Op::effects().may_throw`, delegates leader partitioning and `R2-C1`/`R2-C2` try/handler splitting to `erek_ir::ssa_build::build_raw_cfg`, and maps `CfgError` bounds errors (`R3-M3`) onto `LiftError` |
| Shared CFG, Braun SSA & post-passes | [`erek_ir::ssa_build`](../erek-ir/README.md) | Frontend-neutral `build_raw_cfg`, iterative heap-stack Braun `SsaBuilder` (`RegOrAcc` → `ValueId`, `Edge`-keyed phis, union-find + user-cascade trivial-phi elimination `#93`, lazy `Undefined`/`Hole` frame-init constants), `prune_non_throwing_exceptional_edges`, and `sweep_dead_blocks` |
| Opcode translation | [`translate.rs`](src/translate.rs) | Translates dynamic, `wide.*`, `callruntime.*`, `throw.*`, `this-by-*` (`D8`), and `deprecated.*` (`0.0.0.2`) bytecodes into the 97-op IR taxonomy, normalizing Panda `vreg OP acc` to canonical `lhs OP rhs` (`#107`), attaching `EnvBase::Current` to lexical/closure ops, checking register bounds (`R3-M3`), and preserving exact `LexEnvKind`/`OwnStoreKind`/`CallKind` & `JumpEqz`/`JumpNez` semantics (`#55`, `#61`) |

## Key Invariants

Full specification in [`../design/ir.md`](../design/ir.md) and canonical rulings in [`../design/decisions.md`](../design/decisions.md):

1. **Offset-keyed identity & zero raw offsets (`ADR-01`, `S1`/`N2`, `N46`, `N52`)**:
   Method references resolve through source-file offsets into reserved `FuncId`s so identically named methods across classes never collide; all `Type::Reference`, annotation, and typed-array references become table-local IR IDs.
2. **First-class exceptional CFG, exact try boundaries & pre-write splitting (`ADR-04`, `ADR-24`, `N11`, `N13`, `N18`, `R2-D1`, `#100`)**:
   Try-region `[try_start, try_end)` boundaries and register writes following throwing bytecodes split protected blocks so pre-throw vs. post-normal-completion register definitions satisfy `SplitValueDom`; throwing `(protected block → catch handler)` pairs are materialized in `Block.preds` as `EdgeKind::Exceptional` before SSA construction while lexical `TryRegion`s and `Catch` handlers survive whenever any protected block is reachable (`X5`), catch entry seeds `acc` with `ValueDef::ExceptionParam(handler)` (or edge-specifically merges `acc` when `Normal` edges also enter the handler), and dead islands are swept.
3. **Per-function calling-convention ABI & left-to-right operand normalization (`ADR-05`, `ADR-26`, `N66`/`N67`, `D8`, `#107`)**:
   Each `FunctionData` carries its decoded `Dialect` and `FrameAbi` (`DYNAMIC_DEFAULT` `0xF`, `L_ESCallTypeAnnotation;` bitmask overrides, or `FrameAbi::for_static_arkts`), binding `Reg(num_vregs + i)` to `ValueDef::Param(i)` and resolving `ldthis` / `this-by-*` via `erek_ir::frame::this_param_index`. Panda's `vreg OP acc` binary/compare bytecodes normalize at lift into canonical `lhs OP rhs` (`lhs = vreg`, `rhs = acc`) while preserving `acc`-before-`vreg` SSA read order.
4. **Zero input-depth recursion & `N20` determinism**:
   Nested literal arrays, nested annotation arrays, Braun SSA predecessor chains, and union-find + user-cascade trivial-phi elimination execute on explicit heap stacks (`256 KiB`-stack verified) with zero observable `HashMap`/`HashSet` iteration order.
5. **Upstream-grounded `Unsupported*` boundary (`ADR-07`, `ADR-08`)**:
   Only opcodes with zero upstream VM implementation (`UnsupportedFusedCompareBranch`, `UnsupportedSuperByIndex`) return hard errors; legacy `0.0.0.2` opcodes (`deprecated.defineclasswithbuffer`, `deprecated.callrange`, `deprecated.ldmodulevar`, `deprecated.stmodulevar`, `deprecated.getmodulenamespace`, `deprecated.ldhomeobject`, `deprecated.ldlexenv`) lift cleanly into canonical IR.

## Quick Start

```rust
use erek_abc_file::{AccessFlags, Builder, Type, decode};
use erek_ir::verify_module;
use erek_abc_isa::{Bytecode, Imm, Reg, encode as encode_bytecodes};
use erek_abc_lift::lift_file;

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

let report = verify_module(&module);
assert!(report.is_ok(), "verifier errors: {:?}", report.errors);
assert_eq!(module.functions.len(), 1);
```

## Verification

```sh
./scripts/test-local.sh quick
./scripts/test-local.sh full
cargo test -p erek-abc-lift
cargo clippy -p erek-abc-lift --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc -p erek-abc-lift --no-deps
```
