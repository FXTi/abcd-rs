# erek-ir

Format-independent Static Single Assignment (SSA) intermediate representation for dynamic ECMAScript/TypeScript and typed VM bytecode programs.

## Purpose & Layering Contract

`erek-ir` sits at the center of the `erek` compiler, analysis, and decompilation stack with **zero internal workspace dependencies** (`Cargo.toml` depends solely on `thiserror` and `hashbrown`). It is structurally incapable of importing any container or ISA crate:

- **Program semantics, never container layout**: models classes, functions, SSA value flow, first-class lexical environments (`EnvBase`), structured exception regions, types, annotations, standalone module records (`Esm | Cjs | Metro`), and line/column debug info — never file versions, raw 32-bit offsets, literal-array table indices, frontend-specific annotation names, or virtual register / accumulator numbers.
- **Per-function dialect & calling-convention ABI (`D6`, `ADR-26`)**: `FunctionData::{dialect, frame_abi, role}` and `ClassData::role` model execution ABI and semantic entity roles orthogonally to authoring provenance (`SourceLang`): dynamic frames default to `[func][new.target][this]` (`FrameAbi::DYNAMIC_DEFAULT`, `H = 3` + `has_extra_argc = true`), single-receiver dynamic frames use `FrameAbi::HERMES_DEFAULT` (`FrameSlots::THIS_ONLY`, `H = 1`), and static ArkTS frames use `FrameAbi::for_static_arkts` (`H = 0` on `static` methods, `H = 1` on instance methods and constructors).
- **Single bridge boundary**: only frontend lift/lower crates cross between bytecode encodings and `erek-ir`; `erek-opt`, `erek-analysis`, `erek-taint`, and `erek-decompile` consume `erek-ir` exclusively.

## Core Arena & Module Architecture

| Component | Module | Responsibility |
|-----------|--------|----------------|
| `Module`, `ClassData`, `ClassRole`, `FuncRole`, `ModuleRecord`, `ModuleRecordKind`, `Dialect`, `SourceLang`, `Annotation`, `AnnValue` | [`module`](src/module.rs) | Top-level program container, global arenas (`insts`, `blocks`, `values`), class/field metadata, semantic roles, and standalone `Esm` / `Cjs` / `Metro` module records |
| `FunctionData`, `Block`, `Edge`, `TryRegion` | [`function`](src/function.rs) | Per-function CFG, `dialect` / `frame_abi` / `role`, leading phi prefix, `EdgeKind::{Normal, Exceptional}` edges, `ValueDef::ExceptionParam`, debug tables |
| `FuncId`, `ClassId`, `FieldId`, `ModuleRecordId`, `BlockId`, `InstId`, `ValueId`, `Sym`, `ConstId` | [`id`](src/id.rs) | Typed `u32` append-only arena indices with module-wide uniqueness |
| `Op` (`97` variants), `EnvBase`, `SwitchData`, `DefineClassData`, `CallKind`, `LexEnvKind`, `OwnStoreKind`, `Arity`, `ResumeMode`, `CoroutinePayloadKind`, `AsyncSettlement` | [`op`](src/op.rs) | Closed left-to-right (`lhs OP rhs`) semantic op taxonomy (`<= 40 B`) with single-point `for_each_operand[_mut]()`, `for_each_block_target[_mut]()`, `for_each_{block_id,class_id,const_id,func_id,sym}[_mut]()`, `produces_bool[_in]()`, coroutine role helpers, `has_result()`, `is_terminator()`, and `arity()` |
| `Effects`, `MemClasses`, `CallEffect`, `AllocKind` | [`effects`](src/effects.rs) | Conservative `Op::effects()` baseline plus context-sensitive `Op::effects_in(module)` primitive/constant refinement (`lhs` dividend / `rhs` divisor) and `Effects::is_removable_if_unused()` |
| `DomTree`, `IndexedDom`, `ExceptionHandlerMap`, `NormalSuccs`, `normal_succs`, `compute_rpo[_with]`, `block_may_throw`, `block_succs`, `inst_succs`, `augmented_succs[_with_map\|_throwing]` | [`cfg`](src/cfg.rs) | Iterative Georgiadis–Tarjan–Werneck (*JGAA* 2006) Semi-NCA dominator trees over flat CSR buffers (`O(1)` stack, `O(1)` Euler-interval queries, `depth`, `dom_children`), stack-inline + spill `NormalSuccs`, shared `N10` RPO, and CSR `O(1)` exception-handler lookup |
| `Ty`, `DynPrim`, `StaticTy` | [`ty`](src/ty.rs) | Dynamic-first type lattice (`Any`, `Never`, `DynPrim`, canonical `Ty::union` -> `Union(Box<[Ty]>)`, `Unknown`) with iterative heap-workstack traits plus `ClassId`-indexed `StaticTy` |
| `SymbolTable`, `SymbolTableOverflow` | [`symbol`](src/symbol.rs) | Append-only `Arc`-backed flat UTF-8 arena (`text` + `offs` + sparse `cold` MUTF-8 table) with droppable `HashTable<u32>` deduplication index (`drop_index`, `lossy_syms`, `try_intern*`) |
| `ConstPool`, `Const`, `ConstPoolOverflow`, `LitMethodKind`, `TypedArrayTag` | [`consts`](src/consts.rs) | Append-only & deduplicating (`intern`) typed constant pool indexed via `HashTable<u32>` without duplicate key clones (`drop_index`, `lookup`, `try_push`, `try_intern`) |
| `IdRemapper`, `FragmentRemapper`, `remap_module_body`, `modules_structurally_eq` | [`remap`](src/remap.rs) | Exhaustive zero-recursion, zero-wildcard ID visitors across `Const`/`Ty`/`Signature`/`Op`/`ModuleRecord`/function/class arenas plus structural `Module` equivalence checking |
| `FrameAbi`, `FrameSlots`, `this_param_index` | [`frame`](src/frame.rs) | Per-function calling-convention descriptor (`DYNAMIC_DEFAULT`, `HERMES_DEFAULT`, `for_static_arkts`, `from_call_type_bits`) and implicit-slot helpers |
| `verify_module`, `verify_func`, `VerifyReport` | [`verify`](src/verify.rs) | Deterministic (`N20`) structural, class-method & `ModuleRecord` owner bijection, `Switch` scalar-const & CFG successor parity, `EnvBase` `Patch` rules, `ConstCycle`, and split SSA dominance verifier |

Large and multi-theme unit suites live in topic-organized sibling modules (`src/op/tests.rs`, `src/remap/tests.rs`, and `src/verify/tests/{structural,dominance,module_meta}.rs`), complemented by integration & 256 KiB-stack regression tests in `tests/round2_regressions.rs`.

## Key Semantic Invariants

Full specification in [`../design/ir.md`](../design/ir.md) and design rulings in [`../design/decisions.md`](../design/decisions.md):

1. **Stable append-only identity (`T1`, `T9`)**: arena ids and `SymbolTable` / `ConstPool` entries are never renumbered across pass pipelines, making `ValueId` and `InstId` stable keys for pointer/taint analyses.
2. **Single-point op & effect truth (`T2`, `T3`, `T7`)**: binary and comparison ops follow left-to-right `lhs OP rhs` evaluation; named/indexed/dynamic property ops, first-class lexical environment ops (`EnvBase`, `Op::GetEnv`), dynamic module loading (`Op::RequireModule`), multi-way dispatch (`Op::Switch`), and allocation sites stay distinct; `Op::effects()` and `Op::for_each_*` are exhaustive over all 97 variants.
3. **First-class exceptional control flow (`T5`, `N38`, `N45`, `N64`, `#100`)**: every throwing `TryRegion` protected block carries explicit `EdgeKind::Exceptional` edges to its catch handlers while non-throwing protected blocks may retain lexical `TryRegion` coverage without dead `Exceptional` edges (`X2`/`X3`); `verify_func` enforces split SSA dominance over actual reachable Normal and Exceptional edges (`N64`) and warns on imprecise exceptional handler joins (`N38`).
4. **Explicit per-function frame contract (`T4`, `T10`, `D6`, `ADR-26`)**: `FunctionData::params` layout follows `func.frame_abi` (`FrameSlots::of(module, func)`) — `params[0..H]` hold implicit slots (`H = 3` under `FrameAbi::DYNAMIC_DEFAULT` where `this` is `params[2]`, `H = 1` under `FrameAbi::HERMES_DEFAULT` or static ArkTS instance methods where `this` is `params[0]`, and `H = 0` on static ArkTS `static` methods) and `params[H..]` hold declared formals.
5. **No panics & zero input-depth recursion**: `#![forbid(unsafe_code)]`, `#![deny(missing_docs)]`, and `#![cfg_attr(not(test), deny(clippy::unwrap_used))]` are enforced crate-wide; all graph/CFG/type/literal walks run over explicit heap workstacks (`O(1)` call stack).

## Quick Start

```rust
use erek_ir::{
    BinOp, Block, BlockId, ClassData, ClassId, ClassRole, FuncId, FunctionData, FunctionKind, Inst,
    InstId, Module, Op, Ty, Value, ValueDef, ValueId, verify_module,
};

let mut module = Module::new();
let desc = module.sym.intern("LMain;");
let name = module.sym.intern("Main");
let mut cls = ClassData::new(desc, name);
cls.role = ClassRole::Global;
module.classes.push(cls);

let fname = module.sym.intern("add");
let entry = BlockId::new(0);
module.blocks.push(Block::default());

let mut func = FunctionData::new(ClassId::new(0), fname, FunctionKind::Function);
func.blocks.push(entry);
for idx in 0..5u16 {
    // Dynamic default H = 3 ([func, new.target, this]) + 2 formals (a, b)
    let vid = ValueId::new(module.values.len() as u32);
    module.values.push(Value { def: ValueDef::Param(idx), ty: Ty::Any });
    func.params.push(vid);
}
let (a, b) = (func.params[3], func.params[4]);
module.functions.push(func);
module.classes[0].methods.push(FuncId::new(0));

let sum_inst = InstId::new(0);
let sum_val = ValueId::new(module.values.len() as u32);
module.values.push(Value { def: ValueDef::Inst(sum_inst), ty: Ty::Any });
module.insts.push(Inst {
    op: Op::BinaryOp { op: BinOp::Add, lhs: a, rhs: b },
    result: Some(sum_val),
    block: entry,
    loc: None,
});
let ret_inst = InstId::new(1);
module.insts.push(Inst {
    op: Op::Return { value: Some(sum_val) },
    result: None,
    block: entry,
    loc: None,
});
module.blocks[entry.index()].insts.extend([sum_inst, ret_inst]);

assert!(verify_module(&module).is_ok());
```

## Verification

```sh
./scripts/run-capped.sh cargo fmt -p erek-ir -- --check
./scripts/run-capped.sh cargo clippy -p erek-ir --no-deps --all-targets -- -D warnings
./scripts/run-capped.sh cargo test -p erek-ir --lib --tests
./scripts/run-capped.sh env RUSTDOCFLAGS="-D warnings" cargo doc -p erek-ir --no-deps
```
