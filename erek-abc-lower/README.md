# erek-abc-lower

Format-aware SSA lowering converter from [`erek_ir::Module`](../erek-ir/README.md) back to [`erek_abc_file::File`](../erek-abc-file/README.md) and [`erek_abc_file::MethodBody`](../erek-abc-file/README.md) (`lower = IR → file`).

## Purpose & Layering Contract

`erek-abc-lower` is the sole outbound bridge from the container-independent SSA IR back into ArkCompiler `.abc` bytecode and container records:

- **Allowed workspace dependencies**: `erek-ir` (semantic SSA IR, shared CFG / `DomTree` / `ExceptionHandlerMap`, `parallel_copy`, and VM-neutral `regalloc` infrastructure), `erek-abc-file` (`.abc` container model), and `erek-abc-isa` (bytecode instruction definitions).
- **Strict non-dependencies**: `erek-abc-lower` **never** depends on `erek-analysis`, `erek-abc-lift`, or `erek-opt` in `[dependencies]` (`erek-abc-lift` and `erek-opt` appear only in `[dev-dependencies]` for round-trip integration tests).
- **Three lowering entrypoints**:
  - `rewrite_file_owned` / `rewrite_file`: container-preserving binary rewrite on top of a decoded or `decode_lazy` (`MethodCode::Span`) `erek_abc_file::File`, dropping replaced `MethodBody`s upfront when owned, lowering functions in bounded Rayon batches (`#84`), and materializing newly synthesized strings, literal arrays, classes, and helper functions while keeping untouched container metadata intact.
  - `lower_module` / `lower_module_with_options`: standalone whole-module `.abc` synthesis directly from `&Module` + `Version` with zero source `File` dependency.
  - `lower_function` + `EntityResolver` (`into_method_body` / `to_method_body`) / `lower_module_bodies`: per-function bytecode lowering and borrowed byte-keyed `HashTable<u32>` `O(1)` entity relocation (`#72`) against an existing `File`.

## Architecture / Module Map

| Stage / API | Module | Responsibility |
| :--- | :--- | :--- |
| `fusion::analyze` | [`fusion`](src/fusion.rs) | Pre-allocation `O(B + I)` suppression of single-use expansion chains (`DefineFunc`→`AllocClosure`→`DefineMethod`, `0..=u32::MAX` by-index `LoadConst`, `undefined` `TryGetGlobal` defaults, `JumpEqz`/`JumpNez` + `CondBranch`) |
| `regalloc::allocate` | [`regalloc`](src/regalloc.rs) | Panda `.abc` frame ABI wrapper over [`erek_ir::regalloc`] (`ColorConfig::accumulator_vm`, `allocate_registers_with_skip` / `allocate_registers_with_hooks`, `verify_coloring_with_hooks`): parameter pre-coloring, reserved `v0..v255` low scratch slots & `*range` call windows, `Suppression` operand hooks, and `copy_temp` reservation |
| `resolve_slot_copies` | [`copy_resolve`](src/copy_resolve.rs) | Panda `Mov` copy emitter + `RegSlot` adapter over [`erek_ir::parallel_copy::resolve_parallel_copies`] (`O(N)` Kahn topological peel + `copy_temp` cycle breaking, `N20`) |
| `isel::select` | [`isel`](src/isel.rs) | Physical `AccContent` (`acc`-as-cache) emission, [`erek_ir::regalloc::partition_handler_phi_stores`] `N21` write-through scheduling, canonical `lhs OP rhs` → Panda `vreg OP acc` operand mapping (`N36`), `Op::Switch` `stricteq`+`jnez` chains, unfused conditional branches (`istrue` coercion on non-boolean conditions), narrow/wide opcode selection, honest `ExplicitLexEnvValue` / `RequireModule` error boundaries, and `0xFF`-safe `ReArrangeIc` IC-slot assignment (unit tests in [`isel/tests`](src/isel/tests.rs)) |
| `layout::layout_owned`, `layout::layout` | [`layout`](src/layout.rs) | Zero-clone RPO block placement (`#103`), shared per-`(pred, succ)` `CondBranch` & `Switch` critical-edge phi trampolines, fallthrough `jmp` elision / boolean `jnez`→`jeqz` inversion, label resolution, `inst_pcs` tracking, and [`erek_ir::regalloc::merge_try_block_ranges`] `LoweredTryBlock` span reconstruction |
| `EntityResolver`, `to_method_body`, `lower_module_bodies` | [`method_body`](src/method_body.rs) | Shared `O(1)` borrowed byte-keyed `HashTable<u32>` string lookup (`#72`), module-wide `O(|ConstPool|)` memoized `ConstId` shape resolution (`#103`), `CatchBlock::type_class` resolution, and in-place per-method `u16` compaction into sorted `MethodEntities` (`#49`, `#84`) |
| `rewrite_file_owned`, `rewrite_file`, `lower_module`, `rebuild_method_debug` | [`module_lower`](src/module_lower.rs) | Streaming bounded-batch container rewrite (`#84`), standalone offsetless `File` construction, array-ranked `.record` literal-array field default preservation & materialization (`#120`), `ModuleRecord` / `ClassRole::Global` & explicit dynamic `FrameAbi` (`L_ESCallTypeAnnotation;`) materialization, `MethodDebugInfo` reconstruction, dense `MethodIdx`/`FieldIdx` remapping, and `_ESSlotNumberAnnotation` synchronization (with [`module_lower/materialize`](src/module_lower/materialize.rs) for iterative literal-array/shape-tree & `TryBlock` materialization, [`module_lower/metadata`](src/module_lower/metadata.rs) for class/method/field/annotation/`ModuleData` builders, and [`module_lower/tests`](src/module_lower/tests.rs)) |
| `LowerOptions`, `LowerError` | [`lib`](src/lib.rs) | Top-level configuration and typed hard-error taxonomy (register/window/entity-index overflows, untraceable entities, unresolved labels, entity operand mismatches, exception-edge copy violations, explicit SSA lexical environments, CommonJS `RequireModule`, non-ESM or conflicting standalone `ModuleRecord`s) |

## Key Invariants

Full specification in [`../design/ir.md`](../design/ir.md) and canonical rulings in [`../design/decisions.md`](../design/decisions.md):

1. **Accumulator-as-Cache & Canonical `lhs OP rhs` → `vreg OP acc` (`ADR-03`, `B4`, `N36`, `#107`)**: Every live SSA value receives a virtual register home; `acc` is never a coloring class. Canonical IR `Op::BinaryOp { lhs, rhs, .. }` and `Op::Compare { lhs, rhs, .. }` materialize `lhs` into the register operand and `rhs` into `acc` (`vreg OP acc`). High registers (`>= 256`) route `op_v_8` `lda`/`sta` and operand traffic through up to 5 reserved low scratch slots (`v0..v255`), and `*range` calls use a reserved contiguous low-register argument window.
2. **Zero Exception-Edge Copies (`ADR-04`, `N13`, `N21`, `N43`, `N49`)**: VM exception dispatch jumps directly to handler offsets without running trampolines. Catch-handler phis lower to interference-guarded write-through stores in protected predecessors (`LowerError::HandlerEdgeCopies` on any residual exception-edge copy), `TryBlock` spans split around interleaved unprotected blocks (`N43`), and zero-bytecode blocks are rejected (`N49`).
3. **Unfused Conditional Branches & `Switch` Lowering (`ADR-07`, `#107`)**: `erek-abc-lower` never emits the 24 dead/unimplemented fused compare-and-branch opcodes (`jeq*`, `jne*`, `jstricteq*`, `jnstricteq*`, etc.); comparisons always emit unfused (`eq`/`noteq`/`stricteq`/`strictnoteq`/…) followed by `jnez`/`jeqz`, and `Op::Switch` lowers deterministically to `stricteq` + `jnez` chains with at most one shared critical-edge phi trampoline per `(pred, succ)` edge.
4. **Honest Dynamic `.abc` ISA & Container Boundaries (`ADR-26`, `#107`)**: Explicit SSA lexical-environment values (`EnvBase::Value(_)` / `Op::GetEnv`), CommonJS `Op::RequireModule`, non-ESM `ModuleRecordKind::{Cjs, Metro}`, and conflicting unowned standalone ESM records have no faithful dynamic Panda `.abc` representation and return typed `LowerError::{ExplicitLexEnvValue, RequireModule, NonEsmModuleRecord, ConflictingStandaloneEsm}` errors rather than silently dropping or fabricating records.
5. **IC-Slot Synchronization & Per-Method `u16` Entity Compaction (`ADR-10`, `N71`, `N73`, `#32`, `#49`)**: Methods exceeding `255` IC slots prioritize `EIGHT_BIT_IC` instructions in `0..0xFF` (degrading excess 8-bit sites to `0xFF`), propagate recomputed `MethodBody::ic_size` to `_ESSlotNumberAnnotation`, and compact module-wide `u32` `Sym`/`FuncId`/`ConstId` IDs in-place into deduplicated per-method `u16` slots inside `MethodCode::Decoded` and `MethodEntities` (`LowerError::EntityIndexOverflow` only above `65,536` distinct entities of one kind in a single method).
6. **Bit-Exact Determinism & Zero Input-Depth Recursion (`N20`)**: Edge copies, handler-phi stores, `MethodEntities`, and bounded parallel `rayon` lowering batches preserve deterministic `StringId`/`LiteralArrayIdx`/`MethodIdx` ordering across runs, literal-array shape walks use explicit heap stacks with flat hash-consed `ShapeId`s, and library code enforces `#![forbid(unsafe_code)]`, `#![deny(missing_docs)]`, and `#![cfg_attr(not(test), deny(clippy::unwrap_used))]`.

## Quick Start

```rust,no_run
use std::sync::Arc;
use erek_abc_file::{File, MethodBody, Version};
use erek_ir::{FuncId, Module};
use erek_abc_lower::{
    EntityResolver, LowerError, LowerOptions, lower_function, lower_module, rewrite_file_owned,
};

fn rewrite_existing(
    module: &Module,
    base_abc: Arc<[u8]>,
) -> Result<Vec<u8>, Box<dyn std::error::Error>> {
    let base_file = erek_abc_file::decode_lazy(base_abc)?;
    let rewritten = rewrite_file_owned(module, base_file, LowerOptions::default())?;
    Ok(erek_abc_file::encode(&rewritten)?)
}

fn build_standalone(module: &Module) -> Result<Vec<u8>, Box<dyn std::error::Error>> {
    let file = lower_module(module, Version::new(12, 0, 6, 0))?;
    Ok(erek_abc_file::encode(&file)?)
}

fn lower_one_method(module: &Module, file: &File, func_id: FuncId) -> Result<MethodBody, LowerError> {
    let resolver = EntityResolver::new(module, file);
    let layout = lower_function(module, func_id)?;
    resolver.into_method_body(func_id, layout)
}
```

## Verification

```sh
./scripts/test-local.sh quick
cargo test -p erek-abc-lower --lib --tests
cargo clippy -p erek-abc-lower --no-deps --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc -p erek-abc-lower --no-deps
```
