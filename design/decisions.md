# Architecture Decisions & Canonical Invariant Registry

This document is the single authoritative registry of `erek`'s architectural decisions (`ADR-01`–`ADR-26`), historical `N*` invariant tags referenced in source comments, and retired legacy rulings.

---

## 1. Active Architectural Decisions (`ADR-01` – `ADR-26`)

### ADR-01 — Container-Independent, Dialect-Aware SSA IR
- **Ruling**: `erek-ir` contains zero `.abc` file offsets, entity pool indices, ULEB immediates, or register-width opcode variants (`N46`, `N52`; `Catch::type_class: Option<ClassId>` in `#50`). At the same time, `Module` / `ClassData` / `FunctionData` explicitly model language dialect and calling-convention semantics (`SourceLang`, dynamic ECMAScript `0.0.0.2` & `9.0.0.0`–`24.0.0.0` vs. static ArkTS 1.2 `0.1.0.7`) so IR consumers never guess calling conventions from missing container annotations.
- **Crates**: `erek-ir`, `erek-abc-lift`, `erek-abc-lower`.

### ADR-02 — Single-Point `Op` Semantics & Two-Tier Derived Effects (`N48`, `N50`, `R2-D2`)
- **Ruling**: `erek_ir::Op` is a closed semantic enum (`94` variants, with cold `DefineClass` / `DefineSendableClass` payloads boxed in `DefineClassData`). Every pass, verifier rule, expression recoverer, and taint transfer function queries `Op::for_each_operand()`, `Op::for_each_operand_mut()`, `Op::effects()` / `Op::effects_in(module)`, `Op::has_result()`, and `Op::is_terminator()`. Baseline `Op::effects()` conservatively over-approximates untyped dynamic JS coercion/proxy traps (`BinaryOp`, coercing `UnaryOp`, relational/`In`/`InstanceOf` `Compare`, `TryGetGlobal`, `TryStoreGlobal`, `StoreGlobal`), while `Op::effects_in(module)` refines operations on proven primitive operands back to `Effects::PURE`, and `Effects::is_removable_if_unused()` drives `erek-opt::Adce`.
- **Crates**: `erek-ir`, `erek-opt`, `erek-analysis`, `erek-decompile`.

### ADR-03 — Accumulator-as-Cache Lowering (`B4`)
- **Ruling**: `erek-abc-lower`'s chordal register allocator assigns a virtual register home to every live SSA value and reserves up to 5 low scratch registers (`v0..v255`) for `lda`/`sta` (`op_v_8`) traffic plus a contiguous low-register call window for `*range` calls (`S2`). The physical accumulator (`acc`) is **never** a register-allocation color; `AccContent` tracks physical accumulator state purely during instruction selection to elide provably redundant `lda` loads.
- **Crates**: `erek-abc-lower`.

### ADR-04 — First-Class Exceptional CFG, Pre-Throw Split & Augmented Dominance (`N10`, `N11`, `N13`, `N21`, `N27`, `N38`, `N45`, `N64`, `R2-D1`)
- **Ruling**:
  1. Structured inner-first `TryRegion` tables preserve full lexical `[try_start, try_end)` block coverage (`N11`), while `(protected block → catch handler)` edges are materialized in `Block.preds` as `EdgeKind::Exceptional` strictly for potentially-throwing protected blocks (`block_may_throw`, refined by `ADR-24` `#100`). `erek-abc-lift` marks exact `[try_start, try_end)` block leaders (`R2-C2`) and splits protected blocks before any register write (`sta` / `mov`) following a throwing bytecode (`R2-C1`), ensuring `EdgeKind::Exceptional` edges carry exact pre-throw reaching definitions.
  2. Catch handler entry seeds `acc` with `ValueDef::ExceptionParam(handler)` (`N13`, matching VM `SET_ACC(exception)`).
  3. **Zero copies on exception edges (`N21`)**: VM exception dispatch jumps directly to the handler PC without executing edge trampolines; `erek-abc-lower` coalesces handler-phi incoming slots via pinned write-through stores and rejects any residual exception-edge copy with `LowerError::HandlerEdgeCopies`.
  4. **Exception-augmented SSA dominance & constant propagation (`N27`, `N38`, `N45`, `N64`, `R2-H2`)**: `verify_module` checks SSA value dominance over the `<= 2B`-point pre-throw / post-normal-exit augmented CFG (`Normal ∪ Exceptional`, exempting only dead islands unreachable from `entry`, `N64`), validates `ExceptionParam(h)` by augmented dominance from `h`, rejects reachable zero-predecessor phis (`N27`), and `SCCP` forces multi-value catch-handler phis to `Bottom` (`N38`).
- **Crates**: `erek-ir`, `erek-abc-lift`, `erek-opt`, `erek-abc-lower`, `erek-analysis`, `erek-decompile`.

### ADR-05 — Vendored Frame-Slot Calling Convention (`N66`, `N67`, `R4-D6`)
- **Ruling**: Dynamic ECMAScript functions receive leading implicit parameter slots `[func][new.target][this]` (`H = 3` under the `0xF` default, or the subset declared by `L_ESCallTypeAnnotation;`), followed by explicit source formals at `params[H..]`; unannotated non-static `DynamicEcma` callees return `None` in `erek_analysis::frame::frame_slots_of` (`OverApproxAll`). `ldthis` binds to the `this`-role parameter slot (`N67`). Static ArkTS methods (`Dialect::StaticArkTS` / `SourceLang::ArkTS`) carry `H = 0` implicit slots on `static` methods and explicit `this` at `params[0]` (`H = 1`) on instance methods and constructors (`erek_ir::frame::FrameSlots`). *(Scheduled in `ADR-26` `#107` to generalize into frontend-populated per-function `FrameAbi` + `Dialect` before onboarding Hermes `H = 1` `[this]`.)*
- **Crates**: `erek-ir`, `erek-abc-lift`, `erek-opt`, `erek-analysis`, `erek-taint`, `erek-decompile`.

### ADR-06 — Vendor Operand Order & ECMA-262 Numeric Semantics (`N36`–`N42`, `N65`, `N68`, `N72-C4`)
- **Ruling**:
  - `Op::BinaryOp` and `Op::Compare` currently store `left = acc, right = vreg`, whereas ArkCompiler `*2` opcodes evaluate `vreg OP acc` (`right OP left` in IR field names, `N36`); constant folders (`erek-opt`) and expression recovery (`erek-decompile`) swap accordingly. *(Scheduled in `ADR-26` `#107` to normalize IR `BinaryOp`/`Compare` to canonical left-to-right `lhs OP rhs`, confining the Panda `acc`/`vreg` swap to `erek-abc-lift` and `erek-abc-lower`.)*
  - Constant folding preserves `-0.0` sign bits (`N37`, never emitting `ldai 0` for `-0.0`), never coerces `null`/`undefined` to `0.0` in comparisons (`N38`/`N41`), maps `Bytecode::Not` to bitwise `~` (`UnOp::BitNot`, `N39`), evaluates `===` on `f64` via IEEE-754 equality (`NaN !== NaN`, `-0.0 === +0.0`, `N40`), and wraps bitwise/shift operands with ECMA-262 `ToInt32`/`ToUint32` (`N42`).
  - Opcode-distinct runtime semantics stay distinct in IR: `DeleteProp` (`v0=obj, acc=key`, `N65`), `StoreOwnProp*` vs. `StoreProp` (`N60`), `TryStoreGlobal` vs. `StoreGlobal` vs. lexical `StoreGlobalRecord` (`N61`, `N72-C4`), `DefineSendableClass` vs. `DefineClass` (`N53`), `CallKind::{Apply, SuperSpread, SuperForwardAllArgs}` (`N57`, `N58`), `AllocArray` vs. `AllocObject` (`N59`), and accumulator-carried `AwaitUncaught`/`AsyncResolve`/`AsyncReject` (`N68`).
- **Crates**: `erek-ir`, `erek-abc-lift`, `erek-opt`, `erek-abc-lower`, `erek-decompile`.

### ADR-07 — Hard-Error Boundary for Unimplemented Upstream Opcodes (Fused Branches)
- **Ruling**: Only opcodes that have **zero upstream VM semantics and zero compiler producers** are rejected with `LiftError`:
  1. The 14 fused compare-and-branch opcodes (`jeq*`, `jne*`, `jstricteq*`, `jnstricteq*`, `jeqnull*`, `jequndefined*`, `jstricteqz*` — `LiftError::UnsupportedFusedCompareBranch`; `isa.yaml` specifies `pc += imm` with no comparison, the C++ interpreter `FATAL`s all 24 widths, and the assembly interpreter `NOP`-skips them). `erek-abc-lower` exclusively emits unfused `cmp + jnez`/`jeqz`.
  2. Super-property access by integer index (`LiftError::UnsupportedSuperByIndex` — no opcode exists in `isa.yaml`).
  *(Note: historical `N51` `UnsupportedThisByAccess` was repealed in `#93`; `ldthisbyname`/`ldthisbyvalue`/`stthisbyname`/`stthisbyvalue` lift directly via `this_param_index` + `LoadProp`/`StoreProp`.)*
- **Crates**: `erek-abc-lift`, `erek-abc-lower`.

### ADR-08 — Full Read/Lift/Analyze/Decompile Support for Legacy `0.0.0.2` Bytecode
- **Ruling**: `erek-abc-isa::decode_legacy` translates OpenHarmony 3.2/4.0 (`0.0.0.2`, API 9 pre-freeze) opcodes into `Bytecode::Deprecated*` variants, and `erek-abc-lift` lifts every legacy opcode—including `deprecated.defineclasswithbuffer` (`v1 = lexenv`, `v2 = proto` per `interpreter_assembly.cpp:4624-4648`)—into canonical `erek-ir`, unlocking `erek info`, `dis`, `decompile`, `analyze`, and `taint` on 100% of wild legacy `.hap` packages. Because upstream `libpandafile`'s writer only targets modern format versions (`9.0.0.0`+), `erek_abc_file::encode` returns `Error::UnsupportedOutputVersion(0.0.0.2)` when asked to emit raw `0.0.0.2` bytes directly.
- **Crates**: `erek-abc-isa`, `erek-abc-file`, `erek-abc-lift`.

### ADR-09 — Dual-Bucket Lossless MUTF-8 Strings & Content-Keyed Literal Dedup (`N62`, `N72`, `N75`, `D3`)
- **Ruling**:
  - `erek_abc_file::StringPool` and `erek_ir::SymbolTable` normalize both 6-byte CESU-8 (`es2abc`/`ets2panda` surrogate pairs) and 4-byte UTF-8 astral sequences (plus `C0 80` NUL) into deduplicated `Arc<str>` UTF-8 entries, reserving the raw-bytes side bucket (`RawMutf8`, `N72`) strictly for unpaired UTF-16 lone surrogates or ill-formed wire sequences (rendered as `\uXXXX` escapes by `erek-decompile`, `N75`).
  - On emission (`encode` and `pandasm`), all lossless strings serialize through a single unified MUTF-8 encoder (`es2abc`-canonical 6-byte CESU-8 for `U+10000..=U+10FFFF`, `C0 80` for `U+0000`, and a zero-allocation `Cow::Borrowed` slice fast path for ASCII/BMP strings without `0x00`), achieving 100% byte-identity with `es2abc` and `ark_disasm`.
  - During IR lowering/rewriting, identical `LiteralArray` shapes deduplicate by structural content (`N62`), an intentional size-reducing equivalence verified by the `ark_js_vm` oracle.
- **Crates**: `erek-abc-file`, `erek-ir`, `erek-abc-lift`, `erek-abc-lower`, `erek-decompile`.

### ADR-10 — Structural Container Relocation & Per-Method `u16` Entity Compaction (`N55`, `N56`, `N71`, `N73`, `#32`, `#38`)
- **Ruling**:
  - Every offset-bearing `Type::U32` field emitted by `es2abc` (`_ESModuleRecord` / `moduleRecordIdx`, `moduleRequestPhaseIdx` `N56`, `_ESScopeNamesRecord` / `scopeNames`, `typeSummaryOffset`, and `jsonFileContent`), every nested `LiteralValue::LiteralArray` inside class/method/annotation literal arrays, and all 8/16/32/64-bit annotation scalar & array elements are decoded structurally and relocated via two-pass `Builder` handles on `encode`.
  - Corrupted debug-info line programs fail loudly with `Error::DebugInfoExtraction` (`N55`) rather than silently dropping a file's debug region.
  - `erek-abc-lower` assigns 8-bit IC slots before 16-bit slots (`N71`), records recomputed `MethodBody::ic_size` so `encode` updates `_ESSlotNumberAnnotation` (`N73`, preventing VM `SIGSEGV`), and compacts module-wide `u32` entity IDs into per-method `u16` index slots (`LowerError::EntityIndexOverflow` only if a single method exceeds `65,536` distinct entities of one kind).
- **Crates**: `erek-abc-file-sys`, `erek-abc-file`, `erek-abc-lower`.

### ADR-11 — `pandasm` Disassembly & Assembly Fidelity (`q-P8`, `N84`)
- **Ruling**: `erek dis` (`erek_abc_file::pandasm::emit_file`) is gated per-push to be **byte-for-byte identical** to upstream `ark_disasm` across all `5,517` corpus fixtures (`scripts/pandasm-dis-divergences.json` = 0 rows), faithfully reproducing upstream record ordering, float formatting (`N84`), and raw MUTF-8 bytes. `erek asm` (`pandasm::parse_file`) round-trips binary semantics across `5,517/5,517` fixtures.
- **Crates**: `erek-abc-file`, `erek-cli`.

### ADR-12 — Binary-Only Global Allocator Policy
- **Ruling**: `erek-cli` sets `mimalloc` (`#[global_allocator]`) across target platforms for fast multi-threaded arena allocation on macOS, Windows MSVC, and Linux; library crates never install a global allocator. Arena page-purge tuning or platform-specific allocator adjustments are governed by empirical multi-module RSS benchmarks (`#33`).
- **Crates**: `erek-cli`.

### ADR-13 — Pure-Rust Table-Driven Modern ISA Codec & Fenwick Branch Relaxation (`D1`, `#43`, `#47`, `#91`)
- **Ruling**: Modern `9.0.0.0`–`24.0.0.0` `erek_abc_isa::decode`, `decode_for`, `relocate_entity_id`, `Version`, and `encode` run in 100% Safe Rust (`#![forbid(unsafe_code)]`, zero runtime FFI dependencies) over `isa.yaml`-generated tables (`erek-abc-isa/src/generated/`), using deterministic (`N20`) `O(N + P * J log N)` Fenwick-tree branch relaxation and inverted-branch + `jmp.32` trampolines across all 17 jump mnemonics when displacements exceed `±32 KiB`. Vendored C++ `BytecodeInst` and `BytecodeEmitter` in `isa_bridge.cpp` (`erek-abc-isa-sys`, dev-dependency only) are retained strictly as automated differential test oracles.
- **Crates**: `erek-abc-isa-sys`, `erek-abc-isa`.

### ADR-14 — Pure-Rust Bounded LNP Decoder, Opt-In `EncodeOptions` Verification & Explicit `Dialect` (`D2`, `D4`, `D6`, `#44`, `#47`)
- **Ruling**:
  1. Both `erek_abc_file::decode` and `inspect_summary` extract method debug info and line/column/local-variable tables through a single bounded pure-Rust DWARF/LNP state machine over `&data[..size]` (retaining C++ `DebugInfoExtractor` solely as a differential test oracle), and `encode` commits every `line_table` row via `EmitSpecialOpcode` (`R1-H1`).
  2. `erek_abc_file::encode` defaults to `EncodeOptions { verify: false }` so production rewrites do not pay a redundant full re-decode pass, while `encode_with_options(file, EncodeOptions { verify: true })` provides built-in round-trip verification (`D4`).
  3. Container dialect is modeled explicitly via `Dialect::{DynamicModern, DynamicLegacy, Static}` (`D6`), preventing `0.1.0.x` static ArkTS 1.2 containers from falling into dynamic `24.0.0.0` ISA decoders or `version <= 12.0.6.0` header-literal heuristics; full pure-Rust `.abc` container reading (#49) and cross-layer `EntityRef` offset decoupling (#50) are tracked separately.
- **Crates**: `erek-abc-file-sys`, `erek-abc-file`.

### ADR-15 — Mandatory IEEE CRC-32 & Decompression-Bomb `Limits` in `erek-pkg` (`D5`, `#46`)
- **Ruling**: `erek-pkg` verifies pure-Rust IEEE 802.3 CRC-32 (`Error::CrcMismatch`) on every `STORED` and `DEFLATE` entry read, enforces configurable per-entry and cumulative decompression `Limits` (`512 MiB` / `2 GiB` defaults plus RFC 1951 `1032×` DEFLATE ratio pre-checks) prior to allocation, skips resource-only nested `.hap`/`.hsp` siblings inside `.app` bundles cleanly, and bounds EOCD candidate walks (`MAX_EOCD_CANDIDATES = 64`).
- **Crates**: `erek-pkg`.

### ADR-16 — Conservative Dynamic `Op::effects()` Baseline & Typed Primitive Refinement (`R2-D2`, `#52`)
- **Ruling**:
  1. Untyped `Op::effects(&self)` returns `Effects::PURE` solely for operators that cannot coerce, trap, or invoke Proxy/accessor hooks on any runtime JS value (`UnOp::{LogicalNot, IsTrue, IsFalse, TypeOf, Void}`, `CmpOp::{StrictEq, StrictNotEq}`); coercing arithmetic/bitwise/relational/`In`/`InstanceOf` ops and global stores (`TryStoreGlobal`, `StoreGlobal`) conservatively declare their `HEAP` / `PROTOTYPE` / `GLOBAL` reads/writes, `may_throw: true`, and `CallEffect::UnknownCallee`.
  2. `Op::effects_in(&self, module: &Module)` refines dynamic `UnaryOp`, `BinaryOp`, and `Compare` back to `Effects::PURE` when operand `Value::ty` or `ConstPool` definitions prove non-trapping primitive types, and `Effects::is_removable_if_unused()` governs dead-instruction removal in `erek-opt::Adce`.
- **Crates**: `erek-ir`, `erek-opt`.

### ADR-17 — Flat `ConstId` Arena Literals, Shared Georgiadis Semi-NCA `DomTree` & Boxed Cold `Op`s (`R2-D3`, `R2-D4`, `R2-D5`, `#53`, `#54`, `#92`)
- **Ruling**:
  1. `Const::ArrayLiteral(Vec<ConstId>)` and `Const::ObjectLiteral { keys: Vec<ConstId>, values: Vec<ConstId> }` reference `ConstPool` entries by `ConstId` (eliminating recursive `Const` trees and enabling structural sub-literal sharing and iterative 3-color `ConstCycle` verification), `Const::{Int64, UInt64}` preserve exact 64-bit integers for `#36`, and `Ty::Union(Box<[Ty]>)` uses iterative heap-workstack trait implementations.
  2. `erek_ir::cfg` provides the canonical iterative RPO + **Georgiadis–Tarjan–Werneck Semi-NCA** `idom` + Euler `(tin, tout)` `DomTree` (`O((V + E) log V)` worst-case time even on adversarial irreducible CFGs, `O(B)` memory, `O(1)` dominance & depth queries), and `Op::DefineClass` / `Op::DefineSendableClass` box `DefineClassData` so `size_of::<Op>() <= 40` bytes across module-wide instruction arenas.
- **Crates**: `erek-ir`, `erek-abc-lift`, `erek-opt`, `erek-abc-lower`, `erek-analysis`, `erek-taint`, `erek-decompile`.

### ADR-18 — Typed `EntityRef` Decoupling, Lossless `LiteralArray` Tagging & Reconstructed Debug PCs (`R3-D2`, `R3-D3`, `#50`, `#57`)
- **Ruling**:
  1. `erek_abc_file::File` and `MethodBody` decouple model identity from raw `.abc` source offsets via dense `MethodIdx` / `FieldIdx` / `LiteralArrayIdx` handles, `MethodBody::entities: HashMap<(EntityKind, u32), EntityRef>`, `CatchBlock::type_class: Option<StringId>`, and `Catch::type_class: Option<ClassId>`, retaining optional `source_offset` provenance strictly for `ark_disasm` byte-identical `.pa` emission.
  2. `erek_ir::Const` preserves exact `LiteralArray` element tags (`Int8`, `Int32`, `Float32`, `Accessor`, `MethodAffiliate`, `BuiltinTypeIndex`, `EtsImplements`, `LitNull`, `MethodRef { func, kind }`, `LiteralBufferRef`, `TypedArrayLiteral`), preventing cross-tag literal deduplication (`R3-H9`).
  3. On `rewrite_file` / `lower_module`, `erek-abc-lower` reconstructs `MethodDebugInfo` line/column tables against post-layout instruction PCs from `Inst::loc` (`DebugData`) and clears invalidated register-numbered `local_vars` rather than leaving stale pre-rewrite PCs/vregs (`R3-H8`).
- **Crates**: `erek-abc-file`, `erek-ir`, `erek-abc-lift`, `erek-abc-lower`, `erek-cli`.

### ADR-19 — First-Class Opcode Variant Fidelity, Pure-Rust FDLIBM `ecma_pow`, Canonical `NaN` & Linear/Bitset Lowering (`R3-D1`, `R3-D4`, `R3-D5`, `#55`, `#56`, `#58`, `#60`)
- **Ruling**:
  1. Semantically distinct bytecode families carry explicit first-class IR modifiers/ops (`CallKind::{NewSpread, SuperArrow, ClassInit}`, `LexEnvKind::{Plain, Sendable, Patch}`, `OwnStoreKind`, `UnOp::ToPropertyKey`, `Op::{LoadSymbol, NotifyConcurrentResult, CreateAsyncGenerator, AsyncGeneratorResolve, AsyncGeneratorReject, SetGeneratorState}`, `DefineGetterSetterByValue.set_name`), guarded by automated `Bytecode` `lift → lower` round-trip and `acc` parity tests (`R3-A8/A9`) plus full `wide.*` instruction selection (`R3-H7`).
  2. `erek-opt` evaluates `BinOp::Exp` (`**`) via `ecma_pow` backed by pure-Rust `libm = { version = "0.2", default-features = false }` (`0` C/transitive deps) + ECMA-262 §6.1.6.1.3 boundary rules, canonicalizes all folded `NaN` bit patterns to `0x7ff8_0000_0000_0000` across x86 and ARM (`#60`), compares `-0.0` via `to_bits()` in `SCCP::meet` (`R3-H5`), and runs `O(B + I)` union-find chain contraction in `CfgSimplify` (`R3-A1`).
  3. `erek-abc-lower::regalloc` computes backward liveness over dense `[u64]` bitsets with `ExceptionHandlerMap` and pre-grouped phi lists (`R3-A2`), and `isel` elides fallthrough `jmp`s to the immediately-following RPO block (`R3-A7`).
- **Crates**: `erek-ir`, `erek-abc-lift`, `erek-opt`, `erek-abc-lower`.

### ADR-20 — Sound Static-Analysis Floor, Multi-Frame IFDS Exceptions & Zero-Cliff Scaling (`R4-D1`–`R4-D6`, `#79`–`#83`)
- **Ruling**:
  1. **Zero silent `> 512` semantic cliffs (`R4-D1`, `#80`)**: `erek-taint` enforces uniform `TaintConfig::max_field_chain` depth, unknown-base `Heap(∅)` / `has_unknown` load-store soundness, and all-rung `heap_site_users` + unknown-deref cone gating regardless of module size, surfacing Rung-2 root-cone slicing explicitly via `PtaStats::root_sliced` and `TaintReport::pta_root_sliced`.
  2. **Multi-frame IFDS uncaught exceptions & multi-phi headers (`R4-D3`, `#79`)**: `IfdsSolver` excludes catch-all-protected `Op::Throw`s from procedure exits, propagates uncaught callee exceptions iteratively across arbitrary unprotected call chains via `IfdsProblem::call_uncaught_exit_flow` (`UNCAUGHT_EXCEPTION_VALUE`), evaluates all leading `Op::Phi` instructions on block-entry edges after predecessor transfers, and restricts strong-update kills to concrete `FieldKey::Named` properties.
  3. **Guaranteed-terminating dual-env PTA & `Obj::Unknown` completeness (`R4-D4`, `#81`, `#82`)**: `erek-analysis::pta` runs a finite-height monotonic `Plain` + `Sendable` lexical-environment prepass accounted against `step_budget`, seeds `Obj::Unknown` on unmodeled/escaped values and incomplete calls (`!resolution_complete`), retains `ctx == None` base-activation answers for externally-invocable functions, and models spread/rest/generator/super/global-object IR operations end-to-end.
  4. **Shared `DomTree` / `IndexedDom` & pruned K3 surface (`R4-D5`, `#83`)**: `erek-analysis` delegates dominance to `erek_ir::cfg::{DomTree, IndexedDom}` and removes dead unconsumed `MonotoneFramework` / `AnalysisStore` / `VecSet` / `EmptyCallGraph` / `inject_calling_context` scaffolding.
- **Crates**: `erek-ir`, `erek-analysis`, `erek-taint`.

### ADR-21 — Sound Decompiler Control/Evaluation Semantics, Iterative `256 KiB` AST Walkers & Portable CLI Contracts (`R5-D1`, `R5-D2`, `#86`–`#89`)
- **Ruling**:
  1. **Evaluation-order & control-flow fidelity (`#86`, `#87`)**: `erek-decompile` flushes exceptional-edge `PhiAssign`s before each block's first throwing statement, restricts `clean_while` header promotion to pure non-escaping temporaries, evaluates `do...while` conditions in outer scope prior to clobbering back-edge phi updates, wraps relational `<`/`<=`/`>`/`>=` negations in `!(...)` (`NaN`-sound), materializes unconditional `ThrowNotExists`/`ThrowPatternNonCoercible` throws, enforces `Op::effects_in(module)` + left-to-right JS operand monotonicity during Stage-A inlining, counts whole-function temp uses (including condition headers and `finally`) before literal/machine declaration elimination, emits `["__proto__"]` own properties as computed keys, derives parameter ABI roles from `erek_ir::frame::FrameSlots`, and keeps readable `+x` / `(+x ± 1)` for untyped JS (`R5-D1` Option B, emitting `± 1n` on known `BigInt`s).
  2. **Iterative `256 KiB` stack budget, linear helpers & library purity (`#88`)**: Expression recovery, region/try structuring, AST folds, JS/TS/ArkUI printers, and deep AST `Drop` teardown run on explicit heap workstacks with zero `stderr` / `std::env::var_os` side effects, `O(1)` `Legalizer::mint` cursors, `O(k)` phi-copy worklists, `Arc`-shared `NameScopes`, and bounded shared-literal DAG expansion.
  3. **CLI verification, telemetry & portable path containment (`#89`, `R5-D2`)**: `erek rewrite --check` runs full `decode + lift_file + verify_module`, `erek analyze` / `erek taint` surface `root_sliced` / `pta_root_sliced` / `ohos_lifecycle` and `"any_param_from:N"` summaries while rejecting contradictory `--pta` / `--alias-rung < 2` flags (`exit 1`), `stdout` `BrokenPipe` exits cleanly (`0`), `PK\x05\x06` empty ZIPs are sniffed as containers, and both `erek-cli` and `split.rs` enforce Windows device-stem rejection plus ASCII case-folded collision deduplication across all 13 Rust 2024 workspace crates (`[lints] workspace = true`, `#![forbid(unsafe_code)]` on pure-Rust crates).
- **Crates**: `erek-decompile`, `erek-cli`, root `erek`.

### ADR-22 — Pass-2 Full-Estate Algorithmic Upgrades, Ring Purification & Zero-Recursion Gate (`#90`–`#95`)
- **Ruling**:
  1. **Ring & Dependency Purification**: `erek-abc-isa` runs with `#![forbid(unsafe_code)]` and zero runtime `erek-*` dependencies (`erek-abc-isa-sys` in `[dev-dependencies]` only); `erek-abc-lower` drops `erek-analysis` and imports CFG/dominator primitives directly from `erek-ir`; `regions.rs` moves from `erek-analysis` into `erek-decompile::structure::regions` with single-pass iterative Tarjan SCC loop discovery; `erek_ir::Module` carries explicit `Dialect::{DynamicEcma, StaticArkTS}` (`D3`).
  2. **Dominance-Tree SSA Coloring + CSSA (`D7`, `#93`)**: `erek-abc-lower::regalloc` replaces $O(V^2)$ materialized interference graphs and MCS with **Hack–Grund–Goos (*CC* 2006)** dominance-tree preorder SSA coloring paired with **Boissinot et al. (*CGO* 2009)** Conventional SSA parallel-copy isolation & biased coalescing (`O(V + E)` memory, zero exception-edge copies).
  3. **Ramsey Forward Labeled-Block Merges (`D4`, `#95`)**: `erek-decompile::structure` resolves irreducible/cross-arm forward DAG merges via **Ramsey (*ICFP* 2022)** labeled blocks (`L$M: { ... break L$M; }`), preserving 100% of control-flow edges without exponential duplication or dispatch loops, and emits executable JS expressions for `for..in` iterator primitives (`GetPropIterator`, `NextPropName`).
  4. **Sound Taint Strong-Kill & Zero-Copy IFDS Identity (`D5`, `D6`, `#94`)**: `erek-taint` never strong-kills on `EdgeKind::Exceptional` edges and gates heap strong updates on `erek_analysis::heap::is_concrete_singleton_site` (non-loop, single-execution entry/module-init allocation sites only); `IfdsProblem` supports `FlowOut::PassThrough` (`FactId(u32)`) to bypass `D::Fact` cloning/hashing on identity edges.
  5. **Workspace-Wide Zero Recursion (`#95`)**: Direct recursion, mutual function-call cycles, and compiler-derived recursive traits on recursive types are banned across all 13 Rust crates, C/C++ bridges/shims, and `scripts/*.py`, enforced by `unconditional_recursion = "deny"` and `tests/zero_recursion_gate.rs`.
- **Crates**: All 13 workspace crates + root `erek`.

### ADR-23 — Pure-Rust Zero-Copy `.abc` Reader, Flat Arenas, Sub-3-GiB Taint Scaling & Parallel Lifting (`#49`, `#71`–`#78`, `#84`)
- **Ruling**:
  1. **100% Safe Rust `.abc` Container Reader (`#49`)**: `erek-abc-file` decodes all `.abc` headers (`60B` dynamic `0.0.0.2`/`0.0.0.3`/`9.0`–`24.0`, `64B` static `0.0.0.5`, `72B` static `0.0.0.6`/`0.1.0.7`), index regions, classes, methods, fields, protos, code items, annotations, literal arrays, module records, and LNP debug streams in `#![forbid(unsafe_code)]` Rust with `DecodeMode::{Strict, Forensic}`, owned `Arc<[u8]>` `MethodCode::Span` (`erek_pkg::EntryData::into_arc`), and binary-searched `MethodEntities`, relegating `erek-abc-file-sys` reader routines strictly to differential test oracles.
  2. **Flat String/Symbol Arenas & Droppable `HashTable<u32>` Indexes (`#72`, `#77`)**: `erek_abc_file::StringPool` and `erek_ir::SymbolTable` store contiguous `Arc<Arena>` (`text` + `offs` + sorted `cold` raw MUTF-8) with `RandomState`-seeded `hashbrown::HashTable<u32>` indexes (`drop_index()`), checked `< u32::MAX` bounds, `HashTable<u32>`-backed `ConstPool` and `SummaryStrings`, dense `StringId → Sym` memoization in `erek-abc-lift`, and borrowed byte-keyed `EntityResolver` lookup in `erek-abc-lower`.
  3. **Zero-Clone `PreparedModule` & IFDS/PTA Memory Compaction (`#71`, `#73`–`#76`, `#78`)**: `EntryPlan::append` + `ModuleLinkTable::extend_appended` + `PreparedModule::owned` synthesize the OHOS lifecycle harness in-place without cloning `Module` or dangling `"context"` symbols (`#74`), identify the harness strictly by `Option<FuncId>` (`#75`, `#76`), eliminate IFDS `reached`/`worklist` tables in favor of cursor-driven `ordered_edges` + shared `IfdsResult` CSR, stream sparse `Rung2Tables::answers` from `pta::Solver::into_solved`, and compact `TaintProblem` cones into `[u64]` bitsets with lazy `GlobalReaderIndex` and zero-upfront `LocalLiveness`.
  4. **Bit-Identical Parallel Lifting, Batched Lowering/Decompile & Inline Solver Keys (`#84`)**: `erek-abc-lift` translates method bodies in parallel across Rayon workers and replays global table events sequentially via `erek_ir::remap::FragmentRemapper` to guarantee `100%` `modules_structurally_eq` parity; `erek-decompile` and `erek-abc-lower` (`rewrite_file_owned`) bound peak memory via deduplicated instruction-weight batches; `AllocSiteSet` (`<= 4`), `FieldChain` (`<= 5`), and `PackedCtx` (`0 = None`, `x + 1 = Some(x)`) eliminate small-set heap churn; and `erek-cli` owns an explicit `8 MiB`-stack `rayon::ThreadPool` (`--jobs`, `--timings`, `--forensic`).
- **Crates**: `erek-pkg`, `erek-abc-file`, `erek-ir`, `erek-abc-lift`, `erek-abc-lower`, `erek-analysis`, `erek-taint`, `erek-decompile`, `erek-cli`.

### ADR-24 — Throwing-Only Exceptional CFG Edges, Coroutine Index, Adaptive PTA, ArkUI Closed Dispatch & Two-Phase Sink-Corridor IFDS (`#97`–`#100`)
- **Ruling**:
  1. **Lexical `TryRegion.protected` vs. Throwing-Only `EdgeKind::Exceptional` `Block.preds` (`#100`)**: `TryRegion.protected` preserves full lexical `[try_start, try_end)` block coverage for `erek-abc-lower` catch-table reconstruction (`X5`) and `erek-decompile` `try` region structuring, while `erek-abc-lift` and `erek-opt` (`CfgSimplify`, `inline`, `Sccp`) materialize `EdgeKind::Exceptional` predecessor edges and handler `Phi` arms strictly from blocks with `erek_ir::block_may_throw(module, block)` (`X1`–`X4`, `augmented_succs_throwing`). `erek-ir` exposes canonical coroutine/async settlement helpers (`ResumeMode`, `CoroutinePayloadKind`, `AsyncSettlement`) consumed by linear-time `erek_analysis::control::CoroutineIndex`.
  2. **Adaptive `1-CFA`/`0-CFA` Whole-Module PTA & Resumable `PtaSession` (`#98`)**: `erek-analysis::pta` deduplicates worklist activations before enqueue, propagates points-to sets via 3-tier `HybridBitSet` + `WordAcc`, normalizes constant dynamic property keys across `LoadPropDyn`/`StorePropDyn`/`CopyProps`, collapses high-fan-in utility functions (`> DEFAULT_CONTEXT_COLLAPSE_THRESHOLD = 16` call contexts, or all recorded callees on mega-bundles `>= WHOLE_MODULE_0CFA_FUNC_THRESHOLD = 16,384` functions) into `PackedCtx::COLLAPSED` (`0-CFA`) with retroactive caller replay while keeping low-fan-in methods `1-CFA` below that threshold, exposes policy-clean `ArkUiStorageCanary` / `ThisStorePropFilter` hooks and incremental `PtaSession`, and retires `erek-taint`'s 2-hop `compute_pta_roots` slice so `58,699`-function `modules.abc` converges whole-module uncapped (`alias_rung_used == 2`).
  3. **Canonical `ArkUiPropertyIndex` & `ClosedDispatchIndex` in `erek-analysis` (`#97`)**: `erek_analysis::callgraph` indexes ArkUI `ViewPU`/`View`/`ViewV2` reactive wrappers (`ObservedProperty*PU`, `SynchedProperty*PU`, `ObservedObject.GetRawObject`, `@Provide`/`@Consume`, `@StorageLink`/`@LocalStorageLink`, `@Watch`, `@Track`, `@Observed`) and prototype `ReactiveAccessorBridge`s without mutating `Module`, and sinks whole-module `ClosedDispatchIndex` + post-deflation fixed-point verification + `CallGraph::refine_with_closed_dispatch` (plus `StaticLexEnvIndex`) from `erek-taint` into `erek-analysis`.
  4. **Factored Sparse Two-Phase IFDS, Global Channel Lane & Distributive Single-Site `HeapKey` (`#99`)**: `IfdsSolver` factors intraprocedural path edges into `FactoredGraph` + per-function `FuncAnchorTable` (`HybridBitSet` anchor bitsets, dual-view `NodeCsr`, `SummaryTable`), memoizes intraprocedural next-relevant jumps in `SparseJumpCache`, routes monotone state facts through `GlobalLane` (`GlobalOrigin`, `take_reopened_unbalanced_funcs`), drains balanced tabulation before Phase-2 unbalanced returns gated by `IfdsProblem::{allow_unbalanced_return, retain_returned_fact}`, tracks invariant `IfdsConfig::step_budget` (`IfdsResult::{steps_taken, is_capped}`, `erek taint --ifds-budget`), and pairs with `erek-taint`'s distributive single-site `HeapKey`, `ChannelObserverIndex` (`PidGroupedPostings`, `StickyPrefixDelivery`), `StoreWidenIndex` + Rung-2 primitive/container/lexical subsumption, `HeapConeKey` corridor memoization, and `Local` demand liveness pruning.
- **Crates**: `erek-ir`, `erek-abc-lift`, `erek-opt`, `erek-analysis`, `erek-taint`, `erek-cli`.

### ADR-25 — Dual-Pillar Bytecode Scope (`.abc` + `.hbc`), Zero-C++ Default Workspace & Symmetric 19-Crate Ring (`#106`, `#108`, `#110`, `#111`)
- **Ruling**:
  1. **Focused Dual-Pillar Scope & Explicit Anti-Goals (`#106`)**: The toolkit targets the two register-based mobile/cross-platform ECMAScript/TypeScript/ArkTS AOT bytecode ecosystems covering `>95%` of real-world precompiled JS/TS applications: **OpenHarmony ArkCompiler (`.abc`: dynamic `0.0.0.2`, `9.0`–`24.0`, and static ArkTS 1.2 `0.1.0.x` `#36`)** and **Meta Hermes (`.hbc`: released Legacy `v84, v85, v89, v90, v94, v96` + released Hermes V1 `v98, v99`, tracking `v100` once tagged)**, plus their direct intersection in **React Native for OpenHarmony (RNOH `.hap` `resources/rawfile/*.hbc` ↔ `ets/*.abc`)**. Upstream compiler `Hermes IR` (`Instrs.def`) serves strictly as a semantic design reference for `erek-ir` (no `-dump-ir` text frontend). Non-ECMAScript memory/VM models (Android DEX/JVM, WebAssembly, Dart AOT, Lua/Luau, native `.so` / `shermes` C output), speculative stack-VM frontends (**PrimJS/Lynx, QuickJS**), and unstable Chromium heap snapshots (**V8 `.jsc`**) are explicitly out of scope; cross-native calls terminate at typed `NativeBoundary` summaries.
  2. **Zero-C++ Default Workspace, Verbatim Hermes Spec Bundles & Excluded `oracles/abc-cpp/` (`#108`, `#110`)**:
     - **Hermes upstream (`0` C++ compiled)**: Vendor verbatim, SHA-256-locked MIT header/def bundles per pinned release under `vendor/hermes/v{N}/` (`BytecodeList.def`, `BytecodeFileFormat.h`, `BytecodeVersion.h`, `StringKind.h`, `DebugInfo.h`, literal-serialization headers, `Builtins.def`, `RegexOpcodes.def`/`RegexBytecode.h`, identifier hash, `LICENSE` — never compiling `hermesHBCBackendLean` / `llvh` C++), parsed by zero-recursion pure Python (`scripts/vendor-gen.py`, porting Panda's legacy Ruby `.erb` templates to Python as well) and verified locally via pure-Rust round-trips, inline hex micro-vectors, and an optional cached native `hermesc` binary (`./scripts/test-local.sh hbc-oracle`).
     - **ArkCompiler upstream**: Once `#108` completes pure Safe Rust `.abc` writing in `erek-abc-file` (and gates `mimalloc` behind a default Cargo feature in `erek-cli`), `erek-abc-isa-sys` and `erek-abc-file-sys` move out of default `[dev-dependencies]` into an **excluded nested workspace `oracles/abc-cpp/`** (`exclude = ["oracles/abc-cpp"]`, run via `./scripts/test-local.sh oracle` and CI `ASan+UBSan` jobs) so default `cargo build/test --workspace` requires **zero C++17 toolchain, zero Ruby, and zero Docker**.
  3. **Symmetric 19-Crate Monorepo & Mechanical Ring Gate (`#106`)**: Keep a single Git monorepo + Cargo workspace enforced by `tests/dependency_ring_gate.rs` (`cargo metadata` verification forbidding `abc ↔ hbc` cross-edges and upward `core → model-*` dependencies), slated for a single atomic `erek-*` prefix rename in `#112` under the **`EREK`** (**E**CMAScript **R**everse **E**ngineering **K**it / **E**CMAScript **R**ewriting, **E**xtraction, and analysis **K**it) brand (`erek-pkg`, `erek-abc-{isa,file,lift,lower}` ↔ `erek-hbc-{isa,file,lift,lower}`, `erek-ir`, `erek-lift-core`, `erek-opt`, `erek-analysis`, `erek-taint`, `erek-decompile`, `erek-model-{ohos,rn,rnoh}`, `erek-cli`).
- **Crates**: All workspace crates, `oracles/abc-cpp/`, `vendor/`.

### ADR-26 — Frontend-Neutral Closed `erek-ir`, Symmetric `erek-hbc-{isa,file}`, `v99`-Pinned HBC Lowering & Model Packs (`#106`, `#107`, `#109`–`#111`)
- **Ruling**:
  1. **Single Closed `erek-ir` & Stage-0 Neutrality (`#107`)**: `erek-ir` remains a single closed, zero-dependency SSA IR (`ADR-02` — no dual-IR split and no `Op::Ext` escape hatch), designed upfront for Hermes V1 and ArkTS 1.2 (`#36`/`#65`). Stage 0 (`#107`) normalizes `BinaryOp`/`Compare` to canonical left-to-right `lhs OP rhs` order (confining Panda's `vreg OP acc` swap to `erek-abc-lift`/`erek-abc-lower`), moves `FrameAbi` and `Dialect` to per-function granularity with explicit `FuncRole`/`ClassRole` enums, unifies implicit stack and explicit SSA lexical environments via `EnvBase::{Current, Value(ValueId)}`, decouples `ModuleRecord` (`Esm | Cjs | Metro`) from `ClassData`, adds `Op::RequireModule` + `Op::Switch`, and enforces neutrality via `tests/ir_neutrality_gate.rs`.
  2. **Symmetric `erek-hbc-isa` / `erek-hbc-file` Split & `v99`-Pinned Lowering (`#110`, `#111`)**:
     - **`erek-hbc-isa` (`0` workspace deps)** represents all supported HBC versions with one width-erased `HbcOp` enum (`raw_opcode: u8` side-band for exact `hbcdump` disassembly; version-suffixed variants strictly for signature/semantic-changed mnemonics such as `CreateEnvironment` vs. `CreateEnvironmentV98`), paired with a crate-owned `spec/overlay.toml` (`RegIn`/`RegOut`, `may_throw`, typed pool/cache/shape roles) + `vendor-gen.py` doc-drift alarm, Fenwick `Addr8 → Addr32` branch relaxation, and `CodeSlice { code, tail, base_align_mod4 }` to decode/encode file-aligned `SwitchImm` / `UIntSwitchImm` / `StringSwitchImm` jump tables without container header coupling.
     - **`erek-hbc-file` & `erek-hbc-lower` (`v99` emit target)**: `erek-hbc-file` reads `v84`–`v99` containers (`16B` vs. `12B` `SmallFuncHeader` + overflow `FunctionHeader`, dual ASCII/UTF-16 strings, `ShapeTable`, SLD literal buffers, `BigInt`/`RegExp`/`CJS` tables, `DebugInfo`, SHA-1 footers), while `erek-hbc-file` writing and `erek-hbc-lower` target strictly **`v99` (the latest released Hermes V1 version, bumping when a newer V1 release tag ships)**, including a coroutine-to-state-machine pass so legacy `<= v96` generator/`async` functions lower losslessly and verify directly on the `v99` `hermes` VM.
  3. **Canonical `erek-pkg`, ECMA-262 Builtin & Model-Pack Ownership (`#109`–`#111`)**:
     - `erek-hap` evolves into unified zero-dependency **`erek-pkg`**, sniffing payload magic bytes (`PANDA\0` vs. HBC `0x1F1903C103BC1FC6`/`~MAGIC` — never trusting `.bundle`/`.js` extensions) across `.hap`/`.hsp`/`.app`, `.apk`/`.aab`, and `.ipa`.
     - Standard ECMA-262 builtin call/callback/alias facts sink into **`erek-analysis`** (`standards.md` §2.5) while ECMA-262 taint templates stay in **`erek-taint`** core; compiler intrinsics (`HermesBuiltin.*`, `callruntime.*`) canonicalize into `erek-ir` inside `*-lift`; platform models live in **`erek-model-ohos`** (gating `--arkui` AST sugar behind an optional `decompile` feature) and **`erek-model-rn`**; and RNOH cross-bridge linking (`TurboModuleRegistry` / `DeviceEventEmitter` in `.hbc` ↔ `UITurboModule` / `RNPackage` in `.abc`) lives in dedicated **`erek-model-rnoh`**.
- **Crates**: `erek-pkg`, `erek-abc-{isa,file,lift,lower}`, `erek-hbc-{isa,file,lift,lower}`, `erek-ir`, `erek-lift-core`, `erek-opt`, `erek-analysis`, `erek-taint`, `erek-decompile`, `erek-model-{ohos,rn,rnoh}`, `erek-cli`.

---

## 2. Quick Lookup of Code-Referenced `N*` Tags

| Tag | Summary |
| :--- | :--- |
| `S1` / `N2` | Method identity is file `method_offset` → `FuncId`, never method name string |
| `S2` | Reserved low-register (`v0..v255`) range-call window + 5-slot `lda`/`sta` scratch block |
| `B4` | Accumulator-as-cache (`AccContent`) replacing register-coloring of `acc` |
| `N10` / `N11` / `N18` | RPO places catch handlers after entry; DCE/reachability uses exception-augmented CFG |
| `N13` / `N21` | Catch entry seeds `acc` with `ExceptionParam`; zero phi copies permitted on exception edges |
| `N15` / `N53` | Class `.length` (`count`) preserved; `DefineSendableClass` kept distinct from `DefineClass` |
| `N20` | Bit-exact determinism across hash seeds, runs, and platforms |
| `N23` / `N27` | Branch folding prunes dead phi inputs; zero-predecessor phis on reachable blocks are verifier errors |
| `N36`–`N42` | Vendor `vreg OP acc` order (`N36`), `-0.0` bits (`N37`), handler-phi `Bottom` & nullish `==` (`N38`/`N41`), bitwise `not` (`N39`), IEEE `===` (`N40`), modular `ToInt32` (`N42`) |
| `N45` / `N64` | Normal-edge SSA dominance check excluding unreachable Normal predecessors |
| `N46` / `N52` | IR stores table-local `ClassId`/`ConstId`/`FuncId`/`Sym`, never raw file offsets |
| `N48` / `N50` | `Op::effects()` single source of truth; `TryGetGlobal` may invoke getters and throw |
| `N51` | *(Repealed in `#93` — `ldthisby*` / `stthisby*` lifted via `this_param_index` + `LoadProp`/`StoreProp`)* |
| `N55` / `N56` | Loud `DebugInfoExtraction` error on corrupt LNP; `moduleRequestPhaseIdx` guard before `_ESModuleRecord` |
| `N57`–`N61` | Distinct `CallKind::{Apply, SuperSpread, SuperForwardAllArgs}`, `AllocArray`, `StoreOwnProp*`, `TryStoreGlobal` |
| `N62` | Accepted content-keyed `LiteralArray` deduplication during rewrite |
| `N65` | `delobjprop` operand roles: `v0 = object`, `acc = key` |
| `N66` / `N67` | Vendored `[func][new.target][this]` frame-slot convention (`erek_ir::frame`) |
| `N68`–`N70` | Async `acc` value modeling + `async`/`for await..of` state-machine folds |
| `N71` / `N73` | 8-bit-first IC slot assignment + `_ESSlotNumberAnnotation` sync on `encode` |
| `N72` / `N75` | Lossless lone-surrogate MUTF-8 side table + `\uXXXX` decompiler escaping |
| `N74` / `N76`–`N80` | `test262` & wild-corpus decompiler structuring, `late_decl_fold`, tower de-absorption, loop-cut `try`, `effective_kind` async detection |
| `N81` / `N83` | C++ bridge prefix+span bounded string reads (`N81`) and payload-clamped array counts (`N83`) |
| `N82` | Inliner pre-validates block-terminal calls before mutating caller CFG |
| `N84` | `pandasm` `%g` float formatter strips trailing zeros only when a decimal point is present |

---

## 3. Retired & Overturned Historical Workarounds

The following early K3 hard-error rulings were overturned after upstream verification and root-cause fixes:

1. **`NestedLiteralArrayInAnnotation` (`c-COV W5`, overturned in `#32`)**: Previously blamed the vendored C++ writer and rejected nested `LiteralValue::LiteralArray` inside annotations; fixed via two-pass `LiteralArray` handle creation in `erek-abc-file::encode`.
2. **`Error::TypeSummaryOffset` (`N8`, overturned in `#38`)**: Previously stored `typeSummaryOffset` opaquely and refused `encode` on 77 wild OHOS apps; replaced by structural `FieldValue::LiteralArrayRef` decoding and nested literal-array relocation.
3. **`LiftError::UnsupportedDeprecatedDefineClassWithBuffer` (`N54`, overturned in `#38`)**: Previously blocked `lift`/`decompile`/`analyze`/`taint` on 20 legacy OHOS 3.2/4.0 modules; replaced by vendor-grounded `Op::DefineClass` lifting (`v1 = lexenv`, `v2 = proto`).
4. **`Error::UnsupportedAnnotationArrayType` (overturned in `#38`)**: Previously rejected 64-bit (`I64`/`U64`/`F64`) annotation array elements on `encode`; fixed by widening `AbcAnnotationElemDefEx` across `erek-abc-file-sys` and `erek-abc-file`.
5. **Raw `std::cerr` `logger.h` Shim & `scripts/remote-test.sh` (`dabai` + local Docker, retired in `#38`)**: Replaced by silent non-fatal C++ logging + exception-throwing `LOG(FATAL)` in `vendor/shim/utils/logger.h`, zero-OrbStack `./scripts/test-local.sh`, and full-workspace cross-platform CI.
