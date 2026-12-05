# erek-ir

Format-independent Static Single Assignment (SSA) intermediate representation, deterministic graph/dataflow primitives, bytecode-to-SSA construction kernel, and VM-neutral register-allocation engine for dynamic ECMAScript/TypeScript and typed VM bytecode programs.

## Purpose & Layering Contract

`erek-ir` sits at the center of the `erek` compiler, analysis, and decompilation stack with **zero internal workspace dependencies** (`Cargo.toml` depends solely on `thiserror` and `hashbrown`). It is structurally incapable of importing any container or ISA crate:

- **Program semantics, never container layout**: models classes, functions, SSA value flow, first-class lexical environments (`EnvBase`), structured exception regions, types, annotations, standalone module records (`Esm | Cjs | Metro`), and line/column debug info — never file versions, raw 32-bit offsets, literal-array table indices, frontend-specific annotation names, or container-specific opcode encodings.
- **Per-function dialect & calling-convention ABI (`D6`, `ADR-26`)**: `FunctionData::{dialect, frame_abi, role}` and `ClassData::role` model execution ABI and semantic entity roles orthogonally to authoring provenance (`SourceLang`): dynamic frames default to `[func][new.target][this]` (`FrameAbi::DYNAMIC_DEFAULT`, `H = 3` + `has_extra_argc = true`), single-receiver dynamic frames use `FrameAbi::HERMES_DEFAULT` (`FrameSlots::THIS_ONLY`, `H = 1`), and static ArkTS frames use `FrameAbi::for_static_arkts` (`H = 0` on `static` methods, `H = 1` on instance methods and constructors).
- **Shared compiler & analysis substrate**: provides deterministic `[u64]` / hybrid bitsets and Fx/Murmur3 fixed-seed hash maps (`collections`), Semi-NCA dominance & post-dominance (`cfg`, `dom`), reverse use-def chains (`usedef`), iterative Tarjan SCC (`scc`), parallel-copy cycle decomposition (`parallel_copy`), Braunwald–Buchholz–Hack SSA construction (`ssa_build`), ergonomic IR construction (`build::FuncBuilder`), zero-allocation value queries (`query`), and Hack–Grund–Goos dominance-tree SSA coloring + `N21` catch-handler phi lowering (`regalloc`).

## Core Arena & Module Architecture

| Component | Module | Responsibility |
|-----------|--------|----------------|
| `Module`, `ClassData`, `ClassRole`, `FuncRole`, `ModuleRecord`, `ModuleRecordKind`, `Dialect`, `SourceLang`, `Annotation`, `AnnValue` | [`module`](src/module.rs) | Top-level program container, global arenas (`insts`, `blocks`, `values`), class/field metadata, semantic roles, and standalone `Esm` / `Cjs` / `Metro` module records |
| `FunctionData`, `Block`, `Edge`, `TryRegion` | [`function`](src/function.rs) | Per-function CFG, `dialect` / `frame_abi` / `role`, leading phi prefix, `EdgeKind::{Normal, Exceptional}` edges, `ValueDef::ExceptionParam`, debug tables |
| `FuncId`, `ClassId`, `FieldId`, `ModuleRecordId`, `BlockId`, `InstId`, `ValueId`, `Sym`, `ConstId` | [`id`](src/id.rs) | Typed `u32` append-only arena indices with module-wide uniqueness |
| `Op` (`97` variants), `EnvBase`, `SwitchData`, `DefineClassData`, `CallKind`, `LexEnvKind`, `OwnStoreKind`, `Arity`, `ResumeMode`, `CoroutinePayloadKind`, `AsyncSettlement` | [`op`](src/op.rs) | Closed left-to-right (`lhs OP rhs`) semantic op taxonomy (`<= 40 B`) with single-point `for_each_operand[_mut]()`, `for_each_block_target[_mut]()`, `for_each_{block_id,class_id,const_id,func_id,sym}[_mut]()`, `produces_bool[_in]()`, coroutine role helpers, `has_result()`, `is_terminator()`, and `arity()` |
| `Effects`, `MemClasses`, `CallEffect`, `AllocKind` | [`effects`](src/effects.rs) | Conservative `Op::effects()` baseline plus context-sensitive `Op::effects_in(module)` primitive/constant refinement (`lhs` dividend / `rhs` divisor) and `Effects::is_removable_if_unused()` |
| `DomTree`, `IndexedDom`, `Dominators`, `PostDominators`, `ExceptionHandlerMap`, `NormalSuccs`, `normal_succs`, `compute_rpo[_with]`, `reachable_from`, `reachable_blocks`, `back_edges[_in_blocks]`, `natural_loop`, `block_may_throw`, `block_succs`, `inst_succs`, `augmented_succs[_with_map\|_throwing]` | [`cfg`](src/cfg.rs), [`dom`](src/dom.rs) | Iterative Georgiadis–Tarjan–Werneck (*JGAA* 2006) Semi-NCA forward dominator and reverse post-dominator trees (`virtual_exit` over `Return` / `Throw`), `O(1)` Euler-interval dominance queries, BFS reachability, back-edge / natural-loop detection, shared `N10` RPO, and CSR `O(1)` exception-handler lookup |
| `DetIntHasher`, `DetBuildHasher`, `DetHashMap`, `DetHashSet`, `BitSet`, `HybridBitSet`, `DeltaScratch`, `WordAcc` | [`collections`](src/collections/mod.rs) | Seed-free Fx/Murmur3 deterministic `hashbrown` aliases (`N20`), dense `64`-bit word `BitSet`, and 4-inline `[u32; 4]` -> `Spilled` sorted `(word_idx, u64)` -> `Dense` `HybridBitSet` + dense-ID `WordAcc` |
| `UseDefChains` | [`usedef`](src/usedef.rs) | Per-function deterministic `DetHashMap<ValueId, Vec<InstId>>` non-phi consumer index and edge-qualified `Op::Phi` user table |
| `tarjan_scc` | [`scc`](src/scc.rs) | Iterative `O(V + E)` Tarjan strongly connected components over explicit heap workstacks in reverse topological order |
| `resolve_parallel_copies`, `CopyResolveError` | [`parallel_copy`](src/parallel_copy.rs) | Generic `Slot: Copy + Eq + Ord` parallel-copy serializer decomposing leaf chains before breaking disjoint cycles via `temp_slot` (`N20`) |
| `graph` | [`graph`](src/graph.rs) | Consolidated re-export facade for `DomTree`, `IndexedDom`, `Dominators`, `PostDominators`, `UseDefChains`, `tarjan_scc`, and `resolve_parallel_copies` |
| `FuncBuilder` | [`build`](src/build.rs) | Panic-free programmatic IR function builder managing entry/basic blocks, parameters, `ExceptionParam`s, deduplicated `ConstPool` / `frame_init_consts`, leading `Op::Phi` insertion, terminators, and bidirectional `Block::preds` wiring |
| `peel_movs`, `peel_movs_and_hole_checks`, `peel_closure_func`, `const_id_of`, `const_string_sym`, `const_str` | [`query`](src/query.rs) | `O(1)`-stack, zero-allocation Floyd cycle-safe SSA value peeling (`Op::Mov`, `ThrowUndefinedIfHole` / `ThrowUndefinedIfHoleWithName`, `DefineFunc` / `AllocClosure`) and `Mov`-only constant string/ID lookup helpers |
| `IrArenas`, `LocalArenas`, `RawCfg`, `build_raw_cfg`, `SsaBuilder`, `compute_lexical_augmented_idom`, `prune_non_throwing_exceptional_edges`, `sweep_dead_blocks` | [`ssa_build`](src/ssa_build/mod.rs) | VM-neutral two-pass leader discovery (`build_raw_cfg`), lazy Braunwald–Buchholz–Hack (*CC* 2013) SSA construction over virtual registers + optional accumulator, parallel-thread `LocalArenas` merging, and post-lift dead-edge/block pruning (`N64`) |
| `DomColorer`, `ColorConfig`, `ColorResult`, `ColorError`, `RegAllocHooks`, `count_colorable_values_with_hooks`, `HandlerStorePlan`, `partition_handler_phi_stores`, `verify_coloring`, `merge_try_block_ranges` | [`regalloc`](src/regalloc/mod.rs) | Shared VM-neutral `[u64]` bitset exception-augmented liveness, Boissinot CSSA `N21` catch-handler phi pinning & post-def/block-entry store partitioning, iterative Hack–Grund–Goos dominance-tree coloring, soundness verification, and `N43` protected `TryRegion` span merging |
| `Ty`, `DynPrim`, `StaticTy` | [`ty`](src/ty.rs) | Dynamic-first type lattice (`Any`, `Never`, `DynPrim`, canonical `Ty::union` -> `Union(Box<[Ty]>)`, `Unknown`) with iterative heap-workstack traits plus `ClassId`-indexed `StaticTy` |
| `SymbolTable`, `SymbolTableOverflow` | [`symbol`](src/symbol.rs) | Append-only `Arc`-backed flat UTF-8 arena (`text` + `offs` + sparse `cold` MUTF-8 table) with droppable `HashTable<u32>` deduplication index (`drop_index`, `lossy_syms`, `try_intern*`) |
| `ConstPool`, `Const`, `ConstPoolOverflow`, `LitMethodKind`, `TypedArrayTag` | [`consts`](src/consts.rs) | Append-only & deduplicating (`intern`) typed constant pool indexed via `HashTable<u32>` without duplicate key clones (`drop_index`, `lookup`, `try_push`, `try_intern`) |
| `IdRemapper`, `FragmentRemapper`, `remap_module_body`, `modules_structurally_eq` | [`remap`](src/remap.rs) | Exhaustive zero-recursion, zero-wildcard ID visitors across `Const`/`Ty`/`Signature`/`Op`/`ModuleRecord`/function/class arenas plus structural `Module` equivalence checking |
| `FrameAbi`, `FrameSlots`, `this_param_index` | [`frame`](src/frame.rs) | Per-function calling-convention descriptor (`DYNAMIC_DEFAULT`, `HERMES_DEFAULT`, `for_static_arkts`, `from_call_type_bits`) and implicit-slot helpers |
| `verify_module`, `verify_func`, `VerifyReport` | [`verify`](src/verify.rs) | Deterministic (`N20`) structural, class-method & `ModuleRecord` owner bijection, `Switch` scalar-const & CFG successor parity, `EnvBase` `Patch` rules, `ConstCycle`, and split SSA dominance verifier |

Large and multi-theme unit suites live in topic-organized sibling modules (`src/op/tests.rs`, `src/remap/tests.rs`, and `src/verify/tests/{structural,dominance,module_meta}.rs`), complemented by domain-organized integration & 256 KiB-stack scale tests in `tests/integration/`.

## Key Semantic Invariants

Full specification in [`../design/ir.md`](../design/ir.md) and design rulings in [`../design/decisions.md`](../design/decisions.md):

1. **Stable append-only identity (`T1`, `T9`)**: arena ids and `SymbolTable` / `ConstPool` entries are never renumbered across pass pipelines, making `ValueId` and `InstId` stable keys for pointer/taint analyses.
2. **Single-point op & effect truth (`T2`, `T3`, `T7`)**: binary and comparison ops follow left-to-right `lhs OP rhs` evaluation; named/indexed/dynamic property ops, first-class lexical environment ops (`EnvBase`, `Op::GetEnv`), dynamic module loading (`Op::RequireModule`), multi-way dispatch (`Op::Switch`), and allocation sites stay distinct; `Op::effects()` and `Op::for_each_*` are exhaustive over all 97 variants.
3. **First-class exceptional control flow (`T5`, `N21`, `N38`, `N45`, `N64`, `#100`)**: every throwing `TryRegion` protected block carries explicit `EdgeKind::Exceptional` edges to its catch handlers while non-throwing protected blocks may retain lexical `TryRegion` coverage without dead `Exceptional` edges (`X2`/`X3`); `verify_func` enforces split SSA dominance over actual reachable Normal and Exceptional edges (`N64`), and `regalloc` isolates catch-handler `Op::Phi`s into dedicated `N21` write-through slots (`HandlerStorePlan`).
4. **Explicit per-function frame contract (`T4`, `T10`, `D6`, `ADR-26`)**: `FunctionData::params` layout follows `func.frame_abi` (`FrameSlots::of(module, func)`) — `params[0..H]` hold implicit slots (`H = 3` under `FrameAbi::DYNAMIC_DEFAULT` where `this` is `params[2]`, `H = 1` under `FrameAbi::HERMES_DEFAULT` or static ArkTS instance methods where `this` is `params[0]`, and `H = 0` on static ArkTS `static` methods) and `params[H..]` hold declared formals.
5. **No panics, `N20` determinism & zero input-depth recursion**: `#![forbid(unsafe_code)]`, `#![deny(missing_docs)]`, and `#![cfg_attr(not(test), deny(clippy::unwrap_used))]` are enforced crate-wide; hash tables use deterministic `DetIntHasher`, and all graph/CFG/SSA/coloring/type/literal walks run over explicit heap workstacks (`O(1)` call stack).

## Quick Start

```rust
use erek_ir::regalloc::{ColorConfig, DomColorer, verify_coloring};
use erek_ir::{BinOp, Dialect, FrameAbi, FuncBuilder, FunctionKind, Module, Op, Ty, verify_module};

let mut module = Module::new();
let fname = module.sym.intern("add");
// Dynamic default H = 3 ([func, new.target, this]) + 2 formals (a, b):
let mut b = FuncBuilder::new(
    &mut module,
    fname,
    FunctionKind::Function,
    Dialect::DynamicEcma,
    FrameAbi::DYNAMIC_DEFAULT,
    &[Ty::Any, Ty::Any, Ty::Any, Ty::Any, Ty::Any],
);
let lhs = b.param(3).expect("formal a");
let rhs = b.param(4).expect("formal b");
let sum = b.emit_val(Op::BinaryOp { op: BinOp::Add, lhs, rhs }, Ty::Any);
b.ret(Some(sum));
let fid = b.finish();

assert!(verify_module(&module).is_ok());

let cfg = ColorConfig::register_vm(0, 65_536);
let colored = DomColorer::allocate(&module, fid, &cfg).expect("register allocation");
assert_eq!(verify_coloring(&module, fid, &colored, &cfg), Ok(()));
```

## Verification

```sh
./scripts/run-capped.sh cargo fmt -p erek-ir -- --check
./scripts/run-capped.sh ./scripts/test-local.sh crate erek-ir
RUSTDOCFLAGS="-D warnings" ./scripts/run-capped.sh cargo doc -p erek-ir --no-deps
./scripts/run-capped.sh cargo test --test ir_neutrality_gate --test zero_recursion_gate --test dependency_ring_gate
```
