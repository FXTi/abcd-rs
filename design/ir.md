# SSA Intermediate Representation & Lift / Opt / Lower Pipeline

This document specifies the `erek-ir` semantic SSA representation (including its built-in `ssa_build` CFG + Braun SSA constructor and `regalloc` dominance-tree CSSA register allocator) and the crates that produce, transform, and lower it (`erek-abc-lift`, `erek-hbc-lift`, `erek-opt`, `erek-abc-lower`, `erek-hbc-lower`).

---

## 1. Core Architectural Boundary (`erek-ir`)

`erek-ir` has **zero** internal workspace dependencies and **zero** container/ISA leaks:
- No `.abc` byte offsets, entity pool indices, ULEB128 widths, or register-width opcode variants (`ADR-01`).
- Arena-indexed newtypes (`FuncId`, `BlockId`, `InstId`, `ValueId`, `ConstId`, `ClassId`, `Sym`) backed by contiguous `Vec` tables on [`erek_ir::Module`], keeping IDs `Copy` (`u32`), hashable, and deterministic (`N20`).

### Module & Arena Layout

| Arena / Table | Purpose |
| :--- | :--- |
| `SymbolTable` (`module.sym`) | Flat-arena (`Arc<Arena>` `text` + `offs` + sorted `cold` raw-MUTF-8 side table) string interner (`Sym`) with droppable `HashTable<u32>` index (`drop_index()`) and `< u32::MAX` bounds (`ADR-09`, `ADR-23`) |
| `ConstPool` (`module.consts`) | `HashTable<u32>`-indexed flat constant arena (`drop_index()`, zero duplicate key clones) covering scalars, `Int64`/`UInt64`, `ArrayLiteral`, `TypedArrayLiteral`, `ObjectLiteral`, `LiteralBufferRef`, and `MethodRef` (`ADR-17`, `ADR-18`, `ADR-23`) |
| `classes: Vec<ClassData>` | Records/classes with `ClassRole` (`Normal`, `Global`, `ModuleRecord`, `Metadata`), `SourceLang` (`EcmaScript`, `TypeScript`, `ArkTS`), fields, methods, annotations, optional `module_record: Option<ModuleRecordId>`, and `scope_names` |
| `module_records: Vec<ModuleRecord>` | Frontend-neutral module units (`ModuleRecordKind::{Esm(EsModule), Cjs { module_id }, Metro { module_id }}`) with optional `owner_class: Option<ClassId>` and `entry_func: Option<FuncId>` (`#107`, `ADR-26`) |
| `functions: Vec<FunctionData>` | Functions with per-function `Dialect`, frontend-populated `FrameAbi` (`slots`, `has_extra_argc`, `explicit`), `FuncRole` (`Normal`, `ModuleInit`, `ClassStaticInit`, `SyntheticHarness`), `FunctionKind`, `Signature`, `params`, `frame_init_consts`, `blocks`, `try_regions`, annotations, and `DebugData` |
| `blocks: Vec<Block>` | Basic blocks holding `preds: Vec<Edge>` (`EdgeKind::{Normal, Exceptional}`) and ordered `insts: Vec<InstId>` |
| `insts: Vec<Inst>` | Instructions (`op: Op`, `result: Option<ValueId>`, `block: BlockId`, `loc: Loc`) |
| `values: Vec<Value>` | SSA values (`ValueDef::{Inst(InstId), Param(u16), ExceptionParam(BlockId), Const(ConstId)}`, `ty: Ty`) |

---

## 2. Op Taxonomy, Effects, Types, CFG & Verifier

1. **Closed `97`-Variant Frontend-Neutral `Op` Enum (`src/op.rs`, `#107`, `ADR-26`)**:
   - Collapses register-width and call-arity bytecode variants into orthogonal semantic ops: canonical left-to-right compute (`BinaryOp { op, lhs, rhs }`, `UnaryOp`, `Compare { op, lhs, rhs }`, `Mov`, `LoadConst`), allocations (`AllocObject`, `AllocArray`, `AllocRegExp`, `AllocClosure`), property/own-property/super/private accesses, iterators, unified first-class lexical/global/module bindings (`EnvBase::{Current, Value(ValueId)}` across `NewLexEnv`, `NewLexEnvWithName`, `GetEnv`, `GetLexVar`, `PutLexVar`, `DefineFunc`; `LoadModuleVar` with `ModuleVarKind`; `RequireModule`; `StoreGlobal` vs. `TryStoreGlobal` vs. `StoreGlobalRecord`), calls (`Call` with `CallKind`), class/sendable-class definitions (`Box<DefineClassData>`, `MemberAttrs`), generator/async/async-generator suspension ops, guards, `Phi`, and terminators (`Branch`, `CondBranch`, `Switch(Box<SwitchData>)`, `Return`, `Throw`, `Unreachable`).
   - All consumers inspect and mutate instructions through single-point visitors and queries: `Op::for_each_operand`, `Op::for_each_operand_mut`, `Op::for_each_const_id`, `Op::for_each_func_id`, `Op::for_each_sym`, `Op::for_each_block_target`, `Op::effects`, `Op::effects_in`, `Op::has_result`, `Op::is_terminator`, `Op::arity`, and canonical coroutine/async settlement helpers (`ResumeMode`, `CoroutinePayloadKind`, `AsyncSettlement`, `Op::{coroutine_object, coroutine_payload, coroutine_transfer, async_settlement}`; `ADR-02`, `ADR-24`, `ADR-26`).
2. **Two-Tier First-Class Effects (`src/effects.rs`, `ADR-02`, `ADR-16`)**:
   - `Op::effects(&self)` provides a sound untyped baseline over-approximation (`reads`, `writes` over `MemClasses`, `allocs`, `may_throw`, `may_call`): only unconditionally pure JS ops (`UnOp::{LogicalNot, IsTrue, IsFalse, JumpEqz, JumpNez, TypeOf, Void}`, `CmpOp::{StrictEq, StrictNotEq}`) return `Effects::PURE` without type knowledge, while coercing arithmetic/relational/`in`/`instanceof` ops report `HEAP` (+ `PROTOTYPE`) / `may_throw` / `UnknownCallee`.
   - `Op::effects_in(&self, module: &Module)` refines dynamic `UnaryOp`, `BinaryOp`, and `Compare` back to `Effects::PURE` when operand `Value::ty` or `ConstPool` definitions prove coercion-free primitive types, and `Effects::is_removable_if_unused()` drives `erek-opt::Adce`.
3. **Type Lattice (`src/ty.rs`) & Per-Function `FrameAbi` (`src/frame.rs`, `#107`)**:
   - `Ty` bridges dynamic ECMAScript (`Ty::Any`, `DynPrim`) and statically typed ArkTS (`StaticTy` primitives, `Reference(ClassId)`, `Ty::Union(Box<[Ty]>)` with iterative `O(1)`-stack `Clone`/`Drop`/`Eq`/`Hash`/`Debug`).
   - `FunctionData` stores explicit per-function `Dialect` and `FrameAbi { slots: FrameSlots, has_extra_argc, explicit }` populated by the frontend lifter (e.g. Panda `[func][new.target][this]` `H = 3` / `L_ESCallTypeAnnotation;`, Hermes `THIS_ONLY` `H = 1`, or `Dialect::StaticArkTS` `H = 0` static / `H = 1` instance), keeping `erek-ir` and `erek-opt` 100% free of container annotation names (`tests/ir_neutrality_gate.rs`).
4. **Shared Linear-Memory Dominator Infrastructure & Verifier (`src/cfg.rs`, `src/verify.rs`, `ADR-04`, `ADR-17`, `ADR-22`, `ADR-24`, `ADR-26`)**:
   - `erek_ir::cfg::DomTree` computes iterative Reverse Post-Order (RPO) + **Georgiadis–Tarjan–Werneck Semi-NCA** `idom: Vec<u32>` (`O((V + E) log V)` worst-case time, `O(B)` memory) + iterative Euler `(tin, tout)` intervals (`O(1)` dominance & depth queries) over both Normal and Exception-Augmented CFGs, alongside dense `ExceptionHandlerMap` (exposing both lexical `handlers_of` / `augmented_succs` for lowering/decompilation and throwing-only `throwing_handlers_of` / `block_may_throw` / `augmented_succs_throwing` for dataflow/optimization) and inline-for-common-case `NormalSuccs` (`normal_succs` / `inst_succs` / `block_succs`, supporting arbitrary multi-way `Op::Switch` without heap allocation on `<= 2`-target terminators).
   - `verify_module` checks arena/symbol/entity/`ModuleRecord` bounds, iterative 3-color `ConstPool` acyclicity (`ConstCycle`), `Inst.result` ↔ `Op::has_result()` agreement, disjoint cross-function ownership, `CallKind` & `EnvBase` invariants, `Op::Switch` scalar case constants & target ownership, `TryRegion` ↔ throwing `EdgeKind::Exceptional` consistency (`X1`–`X4`), and **`O(1)` pre-throw / post-normal-exit augmented SSA dominance** (`R2-D1`, `ADR-04`, `ADR-24`).

---

## 3. Lifting (`erek-abc-lift`: `File → Module`)

1. **Two-Pass Entity Reservation & Bit-Identical Parallel Lifting (`#84`, `ADR-23`)**: Pre-reserves `ClassId` and `FuncId` slots plus `ClassData` headers (`D3`) and `sid_to_sym` (`#72`) before translating method bodies across Rayon workers (`LiftOptions { retain_tail_capacity, parallel }`), replaying per-method global symbol/class/constant/literal-array events sequentially via `erek_ir::remap::FragmentRemapper` to produce a `100%` `modules_structurally_eq` `Module`.
2. **CFG, Exact Try Boundaries & Pre-Throw Block Splitting (`R2-D1`)**: Splits decoded `Bytecode` streams at jump/fallthrough leaders, exact `[try_start, try_end)` boundaries, catch-handler entries, and before any register write (`sta` / `mov`) following a throwing bytecode inside a protected `try` range. If bytecode offset `0` has incoming jump or catch edges, `lift_method` synthesizes a pure zero-predecessor `pre_entry` trampoline so `blocks[0]` satisfies the entry invariant without disturbing standard functions.
3. **Braun SSA & Throwing-Only Exceptional Seeding (`ADR-24`)**:
   - Retains full lexical `[try_start, try_end)` `TryRegion.protected` coverage while wiring `EdgeKind::Exceptional` predecessor edges strictly from protected blocks containing throwing instructions (plus post-translation pruning of pure `Phi`/`Mov`/branch blocks).
   - Seeds catch handlers' `acc` with `ValueDef::ExceptionParam(handler)` (`N13`) and entry parameter registers `Reg(num_vregs + i)` with `ValueDef::Param(i)`.
   - Constructs minimal SSA via Braun–Buchwald–Hack–Leiß–Mallon–Zwinkau on-the-fly sealing (sealing remaining cyclic blocks in deterministic block order, `N20`), sweeps blocks unreachable over `Normal` + surviving `Exceptional` edges (`N18`), and attaches debug line/column/scope extents.

---

## 4. SSA Optimization (`erek-opt`: `Module → Module`)

`optimize_func` runs a fixed multi-pass pipeline (`Peephole → Sccp → Adce → CfgSimplify → CopyProp`, followed by `Peephole → Adce → CfgSimplify → CopyProp`), plus opt-in intra-module inlining (`inline::inline_module`, never run before `erek-decompile`):

- **`Peephole` & `Sccp`**: Evaluate canonical left-to-right `lhs OP rhs` (`#107`, confining Panda's `vreg OP acc` swap to `erek-abc-lift` and `erek-abc-lower`), fold constant-discriminant `Op::Switch` arms under IEEE-754 `===`, and preserve `-0.0` bits (`N37`, including `to_bits()` lattice meet in `Sccp`), canonical `0x7ff8_0000_0000_0000` `NaN` bit patterns across x86 and ARM (`#60`), pure-Rust FDLIBM `libm::pow`-backed ECMA-262 `ecma_pow` (`ADR-19`), nullish non-coercion (`N38`/`N41`), IEEE-754 `===` (`N40`), and modular `ToInt32`/`ToUint32` wrapping (`N42`). `Sccp` traverses exception-augmented CFG edges and forces multi-input catch-handler phis and `ExceptionParam`s to `Bottom` (`ADR-04`).
- **`Adce` & `CfgSimplify`**: Marks live roots from `Op::effects_in(module).is_removable_if_unused()`, sweeps dead `frame_init_consts` and dead `DebugData` instruction rows, collapses uniform-target `Op::Switch` terminators to `Op::Branch`, and contracts single-edge block chains in `O(B + I)` via union-find + `ExceptionHandlerMap` (`ADR-19`).
- **`inline`**: Pre-validates call sites (rejecting block-terminal calls, cross-class module ops, super calls, and `Modifiers::{CONCURRENT, SENDABLE}`-into-plain calls before mutating caller CFG, `N82`), snapshots pre-call handler-phi values prior to return-value replacement, binds `[func][new.target][this]` + formals via `FunctionData::frame_abi`, and splices callee blocks (including `Op::Switch`) while preserving enclosing caller `TryRegion` protection.

---

## 5. Lowering (`erek-abc-lower`: `Module → File`)

`erek-abc-lower` supports both in-place container rewriting (`rewrite_file`) and standalone synthesis (`lower_module`):

1. **Fusion Pre-Pass (`src/fusion.rs`)**: Suppresses single-use expansion intermediates (`DefineFunc`→`AllocClosure`, adjacent constant index loads, global-load defaults) before register coloring.
2. **Dominance-Tree SSA Coloring & CSSA Out-of-SSA (`erek-ir/src/regalloc/`, `erek-ir/src/parallel_copy.rs`, `src/regalloc.rs`, `ADR-22`, `ADR-27`)**:
   - Isolates `Phi` webs and entry parameters into Conventional SSA (Boissinot et al., *CGO* 2009) and computes backward liveness over `[u64]` bitsets with `ExceptionHandlerMap` (`ValueDef::ExceptionParam` included in handler kills).
   - Colors live ranges in iterative `DomTree` preorder (Hack–Grund–Goos, *CC* 2006) with zero materialized $O(V^2)$ interference graph, biased coalescing, low scratch registers (`v0..v255`) for `lda`/`sta`, and a contiguous low-register window for `*range` calls (`ADR-03`).
   - Schedules parallel phi copies with cycle-breaking temporaries on Normal edges (splitting critical edges via trampolines) while enforcing **zero copies on exception edges** (`N21`).
3. **Instruction Selection, Layout, Debug Replay & Compaction (`src/isel.rs`, `src/layout.rs`, `src/method_body.rs`)**:
   - Emits narrow and `wide.*` instructions using `AccContent` caching, unfused `cmp + jnez`/`jeqz` branches (`ADR-07`), and fallthrough `jmp` elision to the immediately-following RPO block (`ADR-19`).
   - Assigns 8-bit IC slots before 16-bit slots (`N71`), stores `MethodBody::ic_size` so `erek-abc-file::encode` synchronizes `_ESSlotNumberAnnotation` (`N73`), reconstructs `MethodDebugInfo` line/column tables from lowered instruction PCs (`ADR-18`), and compacts module-wide `u32` `Sym`/`FuncId`/`ConstId` references into typed per-method `u16` `EntityRef` slots (`ADR-10`, `ADR-18`).

---

## 6. Hermes V1 `v99` Lowering (`erek-hbc-lower`: `Module → v99 .hbc`)

`erek-hbc-lower` (`lower_to_hbc_v99`) lowers any valid `erek_ir::Module` (lifted from `.hbc` `v84`–`v99`, cross-engine `.abc`, or synthesized IR) into a deterministic (`N20`) Hermes V1 `v99` `.hbc` binary (`ADR-26` §2.2, `#111`):

1. **Coroutine-to-V1-State-Machine Pass (`src/coroutine_lower.rs`)**: Preserves already-lowered V1 coroutines (`Cow::Borrowed` fast path emitting `CreateGenerator`, `GetBuiltinClosure("HermesBuiltin.spawnAsync") + Call4`, and `ThrowIfThisInitialized` with `FuncKind::{Generator, Async}` / `ProhibitConstruct`), while transforming Legacy HBC (`v84`–`v96`) and `.abc` `FunctionKind::{Generator, Async}` suspension functions into V1 outer lexical wrappers + inner `(this, action, value)` state-machine steppers.
2. **Dominance-Tree CSSA Register Allocation & `SHLocals` Frame Layout (`erek-ir/src/regalloc/`, `erek-ir/src/parallel_copy.rs`, `src/regalloc.rs`, `ADR-27`)**: Colors SSA values in iterative `DomTree` preorder with Boissinot CSSA `N21` zero-copy exception edges, Kahn parallel-copy cycle breaking (`r0`), low `Reg8` staging (`r1..=r5` + `MovLong` auto-widening), and exact V1 `SHLocals` caller frame reservation (`max_call_argc + CALLER_EXTRA_REGISTERS_AT_END_V98`).
3. **Exhaustive `97`-Op V1 Instruction Selection & Pooling (`src/isel/`, `src/pool.rs`, `src/module_lower.rs`)**: Selects V1 opcodes across all `97` `erek_ir::Op` variants (`0` wildcards), emits `ShapeTable` + `SLD` buffers, `UIntSwitchImm` / `StringSwitchImm`, `0xFF` uncached IC indices, CJS/Metro module tables, and `v99` `HbcDebugInfo`.
