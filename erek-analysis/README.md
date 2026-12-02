# erek-analysis — Static Analysis Infrastructure on `erek-ir`

Format-independent control-flow, call-graph, cross-module linkage,
OpenHarmony lifecycle, and interprocedural dataflow / pointer-analysis
infrastructure for `erek`.

## 1. Purpose & Layering Contract

`erek-analysis` operates exclusively on the SSA intermediate representation
(`erek_ir::Module`). Its `Cargo.toml` `[dependencies]` table contains
**`erek-ir` and `hashbrown` only** — never `erek-abc-file`, `erek-abc-isa`,
`erek-abc-lift`, `erek-abc-lower`, or `erek-opt`.

Container and lifter crates (`erek-abc-file`, `erek-abc-lift`) appear solely under
`[dev-dependencies]` so integration tests can decode and lift real `.abc`
fixtures end-to-end. Taint-specific fact lattices, source/sink presets, and
external SDK summaries live downstream in `erek-taint`; JavaScript/TypeScript
expression recovery, control-flow folding, and AST emission live in
`erek-decompile`.

## 2. Module & Precision-Ladder Architecture

| Module | Responsibility |
|---|---|
| `control` | Normal (`normal_succs`, `NormalSuccs`, `block_succs`, `inst_succs`, including multi-way `Op::Switch`), exception-augmented (`augmented_succs`, `augmented_succs_with_map`, `augmented_succs_throwing`, `block_may_throw`), and linear-time coroutine/async resumption & polarity-verified synthetic-rethrow indexing (`CoroutineIndex`, `ResumeSiteInfo`), iterative reverse post-order (`compute_rpo`, `compute_rpo_with`), BFS reachability (`reachable_blocks`, `reachable_from`), iterative Semi-NCA `Dominators` and `PostDominators`, and natural-loop detection (`back_edges`, `back_edges_in_blocks`, `natural_loop`). |
| `frame` | Frontend-neutral frame-ABI query (`frame_slots_of`) over `FunctionData::{dialect, frame_abi}` (`FrameAbi`, `FrameSlots`): uses canonical `StaticArkTS` (`H = 0` static / `H = 1` instance) frames on `Dialect::StaticArkTS`, honors `FrameAbi::explicit` (including Panda `L_ESCallTypeAnnotation;` lifted bits and Hermes `FrameAbi::HERMES_DEFAULT` `THIS_ONLY`) plus `Modifiers::STATIC` on `Dialect::DynamicEcma`, and returns `None` for unannotated non-static `DynamicEcma` callees (`N66`, `#107`). |
| `dataflow::usedef` | Per-function `UseDefChains` (plain operand uses and edge-carrying SSA `Phi` uses). |
| `dataflow::ifds` | Binary-lattice Reps–Horwitz–Sagiv IFDS tabulation solver (`ifds/{mod,solver,factored,summaries,sparse,global_lane}`: `IfdsProblem`, `IfdsSolver`, `IfdsResult`, `FactId`, `FlowOut`, `FlowSink`, `GlobalOrigin`) over normal/exceptional/`Op::Switch` CFGs and `Op::Call` / `Op::RequireModule` call sites, with factored `(InstId, FactId)` one-time vertex transfer expansion, per-function local `AnchorId` bijection (`FuncAnchorTable`), sparse `FactoredGraph` `v_delta` slab, factored `ExitVId` exit summaries, `(call_site, callee)` `CallSiteId` batched `O(K + M)` return joins with identity-`d3` bitsets and inline-1 `CallVidRegs`, three-tier `HybridBitSet` (`Inline` / `Spilled` / `Dense`) anchor propagation (`#99`), two-phase balanced-first / unbalanced-second tabulation (`take_reopened_unbalanced_funcs`), `O(1)` CTR-subsumed identity exit fast-path (`classify_identity_ctr_subsumption`), intraprocedural sparse next-relevant tabulation, opt-in monotone global state-channel routing, pruning hooks, optional `IfdsConfig::step_budget`, lazy per-visited-function `Supergraph`, non-materializing CSR queries, separated `VId` vs `UncVId` domains (`D6`), and zero-copy `FlowSink::pass_through()`. |
| `dataflow::heap` | Rung-0 allocation-site keying (`HeapRef`, inline-4/`Arc` `AllocSiteSet`, inline-5/`Arc` `FieldChain`, `UpdateKind`, `AliasOracle<F>`, `Rung0AliasOracle` / `with_links_and_graph`) and `O(1)` concrete-runtime-singleton classification (`SingletonSiteClassifier`, `is_concrete_singleton_site`, `update_kind_for` — `D5`, gating strong updates on `FuncRole` singleton-init roots and Tarjan-SCC loop-free blocks). |
| `dataflow::alias` | Rung-1 demand-driven backward alias queries (`Rung1AliasOracle` / `with_links` / `with_links_and_max_depth`, `QueryAnswer`, `AliasEngineStats`) with balanced-parentheses CFL-reachability, context-isolated cross-module `ModuleHop` transitions, bounds-checked arena queries, and concrete-singleton strong-update gating. |
| `dataflow::lex_env` | Whole-module exception-edge-aware static lexical-environment scope-chain index (`StaticLexEnvIndex`) covering implicit `EnvBase::Current` stacks (`NewLexEnv` / `NewLexEnvWithName` / `PopLexEnv`) as well as explicit SSA `EnvBase::Value(ValueId)` chains and `Op::GetEnv` hops across closure captures (`#97`, `#107`). |
| `dataflow::callable` | Canonical IR value/property/frame helpers (`definitely_not_callable`, `const_string_sym`, `classify_dyn_prop_key`, `call_base_value`, `ParamBinding`, `param_binding`, `FuncBitSet`) shared across closed-dispatch and taint analyses (`#97`). |
| `dataflow::pta` | Rung-2 whole-module and resumable demand-driven `k=1` context-sensitive subset pointer analysis (`pta/{mod,session,env,bitset,graph,scan,solver,arkui,arkui_storage,arkui_storage_canary,this_filter,ctor_return,escape,oracle}`: `analyze`, `analyze_with_links_and_roots`, `PtaSession`, `PtaConfig`, dense `PtrId`/`ObjId` + three-tier `HybridBitSet` word-level delta worklist core, adaptive `1-CFA -> 0-CFA` `PackedCtx::COLLAPSED` collapsing, per-`ObjLoc` receiver-class `FilterThis`, slot-preserving `CopyDataProps` / `Object.assign` / correlated `dst[k] = src[k]`, external `super(...)` constructor return, `Op::RequireModule` activation & conservative `Obj::Unknown` result seeding, ArkUI reactive `ViewPU` wrapper / `@Provide`–`@Consume` / prototype accessor & thresholded `StorageChannel::{App, Local}` canary modeling, `env` lexical-environment pre-pass supporting both `EnvBase::Current` and `EnvBase::Value` + `Op::GetEnv` (`EnvAnswer`), sparse `Rung2Tables`, & `Rung2AliasOracle`). |
| `callgraph` | `CallGraph::build` (`callgraph/{mod,class_hierarchy,arkui_state,closed_dispatch}`) backward callee-value resolution across `Mov` / `Phi` / `LoadConst(MethodRef)` / `AllocClosure` / `DefineFunc` / `DefineClass` plus synchronous `Op::RequireModule` (`Cjs` / `Metro` / `Esm` `ModuleRecord::entry_func`) resolution, static + dynamic `extends` `ClassHierarchyIndex` virtual/override & prototype accessor resolution, `ArkUiPropertyIndex` (`@State` / `@Prop` / `@Link` / `@ObjectLink` / `@Provide` / `@Consume` / `@Observed` / `@StorageLink` / `@LocalStorage*` + `resolve_const_string_sym`), `ClosedDispatchIndex` + `CallGraph::refine_with_closed_dispatch` (`#97`), `CallGraph::refine_with_points_to` (Rung 1), co-evolved PTA assembly (Rung 2), and explicit `CallTargets::UnknownCallees` retention. |
| `ohmurl` | Canonical zero-copy `OhmUrl` / `OhmUrlKind` parser (`D3`) supporting 5-field and 4-field `@normalized:`, bare `&...`, `@bundle:`, `@package:`, `@app:`, `@ohos:`, `@hms:`, `@kit.`, `@arkts.`, `@system:`, and `@native:` module specifiers and `L...;` descriptors. |
| `module_link` | `ModuleLinkTable` (`build`, `build_with_harness`, `extend_appended`, `block_func_slice`, `resolve_require_module`) and `merge_ir_modules` / `merge_ir_modules_owned`: cross-record `ModuleRecord` (`Esm` / `Cjs` / `Metro`) linkage, ES `import` / `export` (`Local`, `Indirect`, Tarjan-SCC memoized cyclic `Star` with monotone `unresolved_external`), constant string/integer `Op::RequireModule` specifier resolution, `OhmUrl` and POSIX/dot relative specifier resolution, bundled JSON asset imports, `ClassRole`/`FuncRole`-aware merging, and topological module-init ordering (`#107`). |
| `ohos_lifecycle` | `EntryPlan` / `plan_entry_model` / `OhosHarness` (two-phase zero-clone in-place harness synthesis stamping `FuncRole::SyntheticHarness`), `EntryModel`, `parse_manifest_src_entries`, `discover_components`, and `synthesize_ohos_harness` (`D3`): discovers OpenHarmony `UIAbility` / `*ExtensionAbility` and ArkUI `ViewPU` / `View` classes and synthesizes `__erek_ohos_harness__` with creation, non-deterministic `while (*)` steady-state callback dispatch, and teardown phases. |

### Heap & Call-Graph Precision Ladder

| Rung | Engine | Scope & Mechanism |
|---|---|---|
| **Rung 0** | `dataflow::heap::Rung0AliasOracle` | Intraprocedural SSA def-chain walk to keyed `AllocObject` / `AllocArray` / `AllocClosure` / `AllocRegExp` instructions, `k`-bounded field access paths (`FieldChain`), and single-site non-`Phi` strong updates. |
| **Rung 1** | `dataflow::alias::Rung1AliasOracle` | Memoized demand-driven backward `points_to(base, at)` queries using balanced-parentheses CFL-reachability (call results push call sites; parameters pop via `frame_slots_of`), plus one-pass `CallGraph::refine_with_points_to` callback bridging. |
| **Rung 2** | `dataflow::pta::Rung2AliasOracle` | Whole-module Andersen-style `k=1` call-site context-sensitive subset PTA keyed by `(alloc InstId, Option<call InstId>)`, per-object `Named` / `Index` / `Dynamic` field buckets, two-half delta worklist propagation, on-the-fly `CallGraph` co-evolution, and `NewLexEnv` capture-stack reconstruction (`lex_env_at`). |

## 3. Core Soundness, Determinism & Stack-Safety Invariants

- **Zero Input-Depth Native Recursion**: Every graph, tree, SSA def-chain,
  literal, type, and module-export traversal (`Dominators`, `Rung0`/`Rung1`/`Rung2` resolvers,
  `CallGraph::build`, `ModuleLinkTable`, `ohos_lifecycle`) executes on
  explicit heap stacks or flat worklists, guaranteeing bounded native
  call-stack usage on deeply nested inputs (verified on `256 KiB` threads).
- **Byte-Identical Determinism (`N20`)**: Worklists and iterated sets use
  deterministic ordering (`BTreeMap` / `BTreeSet`, dense `BlockId`-sorted
  `BitSet`s, RPO slices, or insertion-ordered compact sets); hash tables are
  lookup-only and never iterated to produce output.
- **Frame-ABI Discipline (`N66` / `N67` / `#107`)**: Interprocedural parameter
  binding reads `FunctionData::{dialect, frame_abi}` directly (`frame_slots_of`),
  supporting `StaticArkTS`, Panda `[func][new.target][this]` (`0xF`), and Hermes
  `[this]` (`FrameAbi::HERMES_DEFAULT`) conventions uniformly while falling back
  to conservative all-argument propagation when a non-static `DynamicEcma`
  function carries an implicit (`explicit == false`) ABI.
- **Monotonic Precision-Ladder Soundness**: Climbing from Rung 0 to Rung 1 or
  Rung 2 refines `AllocSiteSet` keys without changing fact representations.
  Whenever an answer encounters opaque operations, `Obj::Unknown`, unbalanced
  caller fan-out, `max_depth`, or `step_budget`, `site_info_at` degrades
  cleanly to the sound Rung-0 local def-chain floor — never silently dropping
  flows or fabricating must-alias proofs.

See [`../design/analysis.md`](../design/analysis.md),
[`../design/ir.md`](../design/ir.md), and
[`../design/decisions.md`](../design/decisions.md) for the full architectural
specifications and decision records.

## 4. Quick Start

```rust,no_run
use erek_analysis::callgraph::CallGraph;
use erek_analysis::control::Dominators;
use erek_analysis::dataflow::pta::{PtaConfig, Rung2AliasOracle, analyze};
use erek_ir::{FuncId, InstId, Module, ValueId};

fn inspect_module(module: &Module, func: FuncId, ptr: ValueId, at: InstId) {
    let dom = Dominators::normal(module, func);
    assert!(!dom.rpo().is_empty());

    let base_cg = CallGraph::build(module);
    let (cg, tables, stats) = analyze(module, &base_cg, &PtaConfig::default()).into_parts();
    let oracle = Rung2AliasOracle::new(module, tables, stats);
    let site_info = oracle.site_info_at(ptr, at);
    let _ = (cg.site_count(), site_info.is_single_precise());
}
```

## 5. Verification

```bash
# Workspace zero-Docker local gate (inside 32 GiB erek.slice)
./scripts/test-local.sh full

# Package unit + crafted integration suites, lints, and rustdoc link gate
./scripts/run-capped.sh cargo test -p erek-analysis
./scripts/run-capped.sh cargo clippy -p erek-analysis --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" ./scripts/run-capped.sh cargo doc -p erek-analysis --no-deps
```
