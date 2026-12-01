# Static Analysis & Taint Engine (`abcd-analysis`, `abcd-taint`)

This document specifies the format-independent static analysis library (`abcd-analysis`) and the interprocedural taint analyzer (`abcd-taint`) built on top of [`abcd-ir`](ir.md).

---

## 1. Layering & Architectural Principles

- **Pure IR Consumers**: `abcd-analysis` depends **only** on `abcd-ir`; `abcd-taint` depends **only** on `abcd-ir` and `abcd-analysis`.
- **Iterative Stack Safety & Determinism**: Every graph, dominator, region, alias, PTA, and module-link traversal uses explicit heap workstacks with cycle guards (zero input-depth call-stack recursion) and deterministic ordering (`N20`).
- **Soundness Floor**: Whenever dynamic features, recursion-depth caps, or step budgets prevent exact resolution, queries degrade loudly to conservative sound approximations (`Rung0` local def-chains, `CallTargets::UnknownCallees`, or over-approximate taint retention)—never silent drops.

---

## 2. `abcd-analysis` Infrastructure

### 2.1 Control-Flow, Coroutine Index & Dominators (`src/control/`)
- **CFG Relations & `CoroutineIndex`**: Re-exports canonical Normal-only (`block_succs`), structural exception-augmented (`augmented_succs` / `augmented_succs_with_map`), and throwing-only exception-augmented (`augmented_succs_throwing`) successor queries and deterministic iterative RPO (`compute_rpo`) from `abcd_ir::cfg`, plus linear-time `CoroutineIndex` (`ResumeSiteInfo`, `SuspendGenerator`/`AwaitUncaught` → `ResumeGenerator` pairing, and `ResumeMode::Throw == 1` branch-polarity synthetic-rethrow classification; `#100`).
- **Dominators & Post-Dominators (`dom.rs`)**: Delegates forward normal-CFG dominance to `abcd_ir::cfg::{DomTree, IndexedDom}` (`O((V + E) log V)` Georgiadis Semi-NCA + Euler `tin`/`tout` intervals for `O(1)` queries, with lazy `BitSet` materialization) and models catch-protected `Return` / uncaught `Throw` exit blocks in `PostDominators::augmented`.

### 2.2 Dataflow, Lexical Scopes & IFDS Tabulation (`src/dataflow/`)
- **Def-Use Chains & Static Lexical Scopes (`usedef.rs`, `lex_env.rs`, `callable.rs`)**: Edge-aware per-function SSA `UseDefChains`, whole-module `StaticLexEnvIndex` (`NewLexEnv` / `ImplicitFunc` scope-chain tracking across closures and private fields), and shared `ParamBinding` / `FuncBitSet` / `classify_dyn_prop_key` helpers.
- **IFDS Solver (`ifds/`)**: Reps–Horwitz–Sagiv interprocedural tabulation engine with Naeem–Lhoták–Rodriguez practical extensions, factored anchor bitsets, sparse jumps, and Two-Phase scheduling (`#99`):
  - `FactoredGraph` + per-function `FuncAnchorTable` (`HybridBitSet` anchor deltas, dual-view `NodeCsr`, `SummaryTable`, separated normal `VId` vs. uncaught `UncVId` domains, and zero-copy `FactId(u32)` `FlowSink::pass_through`), memoized `SparseJumpCache` (`IfdsProblem::{sparse_fact_class, is_sparse_relevant}`), monotone `GlobalLane` (`GlobalOrigin` provenance + `IfdsProblem::take_reopened_unbalanced_funcs`), selective zero-fact call gating (`IfdsProblem::propagate_zero_to_callee`), **Two-Phase balanced-first / unbalanced-second scheduling** (`IfdsProblem::{allow_unbalanced_return, retain_returned_fact}` under `follow_returns_past_seeds`), invariant `IfdsConfig::step_budget` (`IfdsResult::{steps_taken, is_capped}`), first-class `ExceptionHandlerMap` + `Op::effects_in(module)` exceptional edges, and iterative multi-frame uncaught-exception propagation (`IfdsProblem::call_uncaught_exit_flow`).
  - Parameterized over client `IfdsProblem` and `CallGraphOracle`.

### 2.3 The Alias & Pointer-Analysis Ladder

| Rung | Implementation | Mechanism & Trade-off |
| :--- | :--- | :--- |
| **Rung 0** | `dataflow::heap::Rung0AliasOracle` | Allocation-site keying (`InstId` of `AllocObject`/`AllocArray`/`AllocClosure`/`AllocRegExp`) + cycle-guarded local SSA def-chains (`peel_movs`); strong update iff single proven site with no intervening `Phi` on concrete named properties. |
| **Rung 0.5** | `callgraph::{ClassHierarchyIndex, ArkUiPropertyIndex, ClosedDispatchIndex}` | Linear-time class/prototype hierarchy, ArkUI `ViewPU`/`View`/`ViewV2` reactive wrapper & prototype `ReactiveAccessorBridge` modeling (`@State`/`@Prop`/`@Link`/`@ObjectLink`/`@Provide`/`@Consume`/`@StorageLink`/`@LocalStorageLink`/`@Watch`/`@Track`/`@Observed`), and whole-module `ClosedDispatchIndex` + post-deflation fixed-point verification (`CallGraph::refine_with_closed_dispatch`; `#97`). |
| **Rung 1** | `dataflow::alias::Rung1AliasOracle` | Demand-driven memoized backward `points_to(base, at)` queries (including implicit `CallKind::New` instance sites) with a balanced-parentheses call-site context stack across [`abcd_ir::frame`](ir.md) bindings (depth cap `8`, falling back to Rung 0 on cuts). |
| **Rung 2** | `dataflow::pta::{Rung2AliasOracle, PtaSession}` | Adaptive `k=1`/`0-CFA` context-sensitive Andersen subset PTA (`PackedCtx::COLLAPSED` above `context_collapse_threshold` with retroactive caller replay, `HybridBitSet` + `WordAcc` bitset propagation, duplicate-free worklist delivery, keyed `DefineClass`/`DefineSendableClass`/`New` site identity, closed-caller `is_func_externally_invocable`, cached `ClosedDispatchIndex` & zero-alloc `value_has_local_phi`, correlated `CopyProps` & constant `StorePropDyn` normalization, `ArkUiStorageCanary` & `ThisStorePropFilter` policy hooks, **on-the-fly call-graph co-evolution**, and resumable `PtaSession` expansion; `#97`, `#98`). |

### 2.4 Call Graph, Cross-Module Linker & OHOS Lifecycle (`callgraph`, `module_link`, `ohos_lifecycle`)
- **`CallGraph`, `ArkUiPropertyIndex` & `ClosedDispatchIndex`**: Resolves `Direct`, closure/method/class `Dynamic`/`New`/`Apply`/`Super*`, `ClassHierarchyIndex` + `ArkUiPropertyIndex` OOP/reactive dispatches, and cross-record ES imports; refined by Rung 1 `points_to` or Rung 2 PTA + `ClosedDispatchIndex` (`CallGraph::refine_with_closed_dispatch`), while unresolved sites remain explicit `CallTargets::UnknownCallees`.
- **`ModuleLinkTable` & `merge_ir_modules`**: Links ES `ImportDecl` / `ExportDecl::{Local, Indirect, Star}` (cycle-guarded, ECMA-262 `default` non-forwarding on `export *`), commercial OHMUrl (`@bundle:`, `@package:`, 4/5-segment & bare-`&` `@normalized:`), dot-encoded record descriptors, relative paths, `jsonFileContent` JSON modules, and topological `func_main_0` order across `--merge-abc` records and multi-`.abc` `.hap`/`.hsp` containers.
- **`ohos_lifecycle`**: Discovers Stage/FA `UIAbility`, `AbilityStage`, `*ExtensionAbility`, and ArkUI `ViewPU`/`View` components (honoring `module.json`/`config.json` `srcEntry` hints and prototype-overflow methods) and synthesizes deterministic steady-state `while (*)` lifecycle dispatch harnesses (`CallKind::New` component instantiation + explicit `FuncId` handles) with per-component `this`, `this.context`, and `__ohos_want__` bindings.

---

## 3. `abcd-taint` Application Engine

`abcd-taint` instantiates `IfdsProblem` over `Fact = Zero | Taint(TaintFact)` where `TaintFact { base, fields }` pairs a `k`-capped `FieldChain` (default `k = 5`) with five bases:
1. `Local(ValueId)` — function-local SSA value;
2. `Heap(HeapKey)` — distributive single-site (`HeapKey::Site { site, weak }`) or wildcard (`HeapKey::Unknown`) abstract heap locations resolved via the active alias rung (default `alias_rung = 2`);
3. `Global(Sym)` — global bindings (monotone weak updates across scripts);
4. `ModuleVar(ClassId, u32)` — per-record module slots bridged across imports/exports via `ModuleLinkTable`;
5. `LexVar(level, slot)` — lexical closure slots (refined to `Heap(NewLexEnv)` sites when Rung 2 proves environment identity).

### Call Handling, Summaries & OpenHarmony Rule Pack
- **Precedence, Callee Name & Receiver Prototype Resolution**: Resolved non-external user bodies take precedence over builtin name shadowing; unresolved/external SDK calls match qualified def-chain names (`SummaryRegistry` with variadic `Endpoint::AnyParamFrom` and zero-interning negative caching) or receiver prototype families (`PrototypeResolver`, always applied non-exclusively), while incomplete call targets (`!resolution_complete`) preserve conservative caller bypass alongside resolved bodies.
- **Exception, Multi-Phi, ArkUI Reactive & Container Transfers**: Multi-phi block headers (including phi-headed catch handlers), multi-frame uncaught `Throw` propagation (`UNCAUGHT_EXCEPTION_VALUE`), ArkUI `ObservedProperty*PU`/`SynchedProperty*PU`/`ReactiveAccessorBridge`/`@Provide`–`@Consume` property bridging, `ArraySpread` / `CopyDataProps` / `CreateObjectWithExcludedKeys` / `Apply` / `NewSpread` / `SuperSpread` / `SuperForwardAllArgs` / `CopyRestArgs` / `GetUnmappedArgs` / `StoreSuper` / `LoadGlobalObject`, and heap-keyed sink operand matching are modeled end-to-end.
- **Callback-Gap Propagator (`src/gap.rs`)**: Summarized higher-order builtins (`Array.prototype.{forEach,map,filter}`, `String.prototype.replace`, `Promise.then`) wire tainted elements/receivers into resolved user callback formals (`N66` frame offset) and propagate callback returns/side-effects back to the caller.
- **OpenHarmony Security Preset (`src/ohos.rs`, `ohos_preset()`)**: Curated sources (`Want`, `geoLocationManager`, `pasteboard`, `oaid`, `telephony`, `contact`, `preferences`, `relationalStore`, `deviceInfo`, `registerJavaScriptProxy`), sinks (`@ohos.net.http`, `socket`, `webview`, `file.fs`, `startAbility*`, `executeSql`, `hilog`), `@kit.*` → `@ohos.*` canonicalization, cross-block async `AwaitUncaught`/`ResumeGenerator` & `(err, data)` callback wiring, and `TaintReport` backward-BFS witness path reconstruction (`Zero`-minted source steps included).
- **Whole-Module `58k`-Function & Sub-3-GiB `300k`-Function Scalability (`src/driver/`, `src/problem/`, `ADR-23`, `ADR-24`)**: `PreparedModule` (`owned` / `borrowed`) appends the OHOS lifecycle harness in-place with zero `Module` cloning (`#71`, `#74`–`#76`) and drops `SymbolTable`/`ConstPool` hash indexes before solving (`#72`); adaptive whole-module Rung-2 PTA (`#98`) converges uncapped on `modules.abc`; iterative Tarjan **Root-SCC `Zero` seeding**, `ChannelObserverIndex` (`PidGroupedPostings` + entry-order `StickyPrefixDelivery` + `CandUcSet` global-lane routing), `StoreWidenIndex` `G_store_all` SCC condensation + Rung-2 primitive/container/lexical store subsumption, `ArkUiTaintIndex` / `ArkUiViewModel` wrapper & channel specialization, `HeapConeKey` corridor memoization (`S_corridor_safe`, `allow_unbalanced_return`, `retain_returned_fact`), and exact `Local` taint-use liveness pruning (`#97`, `#99`) scale Two-Phase IFDS tabulation across `58,699`-function bundles while surfacing deterministic `ifds_step_budget` (`ifds_steps`, `ifds_capped`) telemetry.
