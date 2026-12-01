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
| `control` | Normal (`block_succs`, `inst_succs`), exception-augmented (`augmented_succs`, `augmented_succs_with_map`, `augmented_succs_throwing`, `block_may_throw`), and linear-time coroutine/async resumption & polarity-verified synthetic-rethrow indexing (`CoroutineIndex`, `ResumeSiteInfo`), iterative reverse post-order (`compute_rpo`, `compute_rpo_with`), BFS reachability (`reachable_blocks`, `reachable_from`), iterative Semi-NCA `Dominators` and `PostDominators`, and natural-loop detection (`back_edges`, `back_edges_in_blocks`, `natural_loop`). |
| `frame` | Analysis-side adapter over `erek_ir::frame::FrameSlots`: decodes `L_ESCallTypeAnnotation;` when present, uses canonical `StaticArkTS` (`H = 0` static / `H = 1` instance) frames on `Dialect::StaticArkTS` modules, applies the `0xF` default for `DynamicEcma` `STATIC` callees, and returns `None` for unannotated non-static `DynamicEcma` functions (`N66`). |
| `dataflow::usedef` | Per-function `UseDefChains` (plain operand uses and edge-carrying SSA `Phi` uses). |
| `dataflow::ifds` | Binary-lattice Reps–Horwitz–Sagiv IFDS tabulation solver (`ifds/{mod,solver,factored,summaries,sparse,global_lane}`: `IfdsProblem`, `IfdsSolver`, `IfdsResult`, `FactId`, `FlowOut`, `FlowSink`, `GlobalOrigin`) with factored `(InstId, FactId)` one-time vertex transfer expansion, per-function local `AnchorId` bijection (`FuncAnchorTable`), sparse `FactoredGraph` `v_delta` slab, factored `ExitVId` exit summaries, `(call_site, callee)` `CallSiteId` batched `O(K + M)` return joins with identity-`d3` bitsets and inline-1 `CallVidRegs`, and three-tier `HybridBitSet` (`Inline` / `Spilled` / `Dense`) anchor propagation (`#99`), two-phase balanced-first / unbalanced-second tabulation (`take_reopened_unbalanced_funcs`), `O(1)` CTR-subsumed identity exit fast-path (`classify_identity_ctr_subsumption`), intraprocedural sparse next-relevant tabulation with `(FuncId, u32)` class memoization & bypassed-call bitset (`sparse_enabled`, `sparse_fact_class`, `is_sparse_relevant`, `sparse_bypassed_call_words`, `for_each_sparse_bypassed_call`), opt-in monotone global state-channel routing (`is_global_channel_fact`, `classify_global_publication`, `collect_global_fact_readers`, `collect_global_channel_projections`, `can_global_fact_derive_callee_entry`, `global_fact_origin`, `global_origins`), pruning hooks (`allow_unbalanced_return`, `retain_returned_fact`), optional `IfdsConfig::step_budget` (`steps_taken`, `is_capped`), lazy per-visited-function `Supergraph`, non-materializing `O(log K)` / single-pass node-indexed CSR queries (`reached_node_facts`, `has_anchor_at`, `for_each_anchor_at`, `has_any_fact_with_anchor_at`, `for_each_fact_with_anchor_at`), separated `VId` vs `UncVId` domains (`D6`), and zero-copy `FlowSink::pass_through()`. |
| `dataflow::heap` | Rung-0 allocation-site keying (`HeapRef`, inline-4/`Arc` `AllocSiteSet`, inline-5/`Arc` `FieldChain`, `UpdateKind`, `AliasOracle<F>`, `Rung0AliasOracle` / `with_links_and_graph`) and `O(1)` concrete-runtime-singleton classification (`SingletonSiteClassifier`, `is_concrete_singleton_site`, `update_kind_for` — `D5`, gating strong updates on single-execution functions and Tarjan-SCC loop-free blocks). |
| `dataflow::alias` | Rung-1 demand-driven backward alias queries (`Rung1AliasOracle` / `with_links` / `with_links_and_max_depth`, `QueryAnswer`, `AliasEngineStats`) with balanced-parentheses CFL-reachability, context-isolated cross-module `ModuleHop` transitions, bounds-checked arena queries, and concrete-singleton strong-update gating. |
| `dataflow::lex_env` | Whole-module exception-edge-aware static `NewLexEnv` / `NewLexEnvWithName` / `PopLexEnv` / closure-capture stack index (`StaticLexEnvIndex`), shared across `ArkUiPropertyIndex`, `ClosedDispatchIndex`, and downstream consumers (`#97`). |
| `dataflow::callable` | Canonical IR value/property/frame helpers (`definitely_not_callable`, `const_string_sym`, `classify_dyn_prop_key`, `call_base_value`, `ParamBinding`, `param_binding`, `FuncBitSet`) shared across closed-dispatch and taint analyses (`#97`). |
| `dataflow::pta` | Rung-2 whole-module and resumable demand-driven `k=1` context-sensitive subset pointer analysis (`pta/{mod,session,env,bitset,graph,scan,solver,arkui,arkui_storage,arkui_storage_canary,this_filter,ctor_return,escape,oracle}`: `analyze`, `analyze_with_links_and_roots`, `PtaSession`, `PtaConfig`, dense `PtrId`/`ObjId` + three-tier `HybridBitSet` (`Inline` / `Spilled` / `Dense`) word-level delta worklist core, adaptive `1-CFA -> 0-CFA` `PackedCtx::COLLAPSED` collapsing, per-`ObjLoc` receiver-class `FilterThis`, slot-preserving `CopyDataProps` / `Object.assign` / correlated `dst[k] = src[k]`, external `super(...)` constructor return, ArkUI reactive `ViewPU` wrapper / `@Provide`–`@Consume` / prototype accessor & thresholded `StorageChannel::{App, Local}` canary modeling, `env` lexical-environment capture pre-pass & `EnvAnswer`, sparse `Rung2Tables`, & `Rung2AliasOracle`). |
| `callgraph` | `CallGraph::build` (`callgraph/{mod,class_hierarchy,arkui_state,closed_dispatch}`) backward callee-value resolution across `Mov` / `Phi` / `LoadConst(MethodRef)` / `AllocClosure` / `DefineFunc` / `DefineClass`, static + dynamic `extends` `ClassHierarchyIndex` virtual/override & prototype accessor resolution, `ArkUiPropertyIndex` (`@State` / `@Prop` / `@Link` / `@ObjectLink` / `@Provide` / `@Consume` / `@Observed` / `@StorageLink` / `@LocalStorage*` + `resolve_const_string_sym` over `#static_initializer`, `export enum` IIFEs, `GetModuleNamespace` / cleanly-tracked `await import(...)` namespaces in `arkui_state/ns_imports`, & hole-checked static calls), `ClosedDispatchIndex` + `CallGraph::refine_with_closed_dispatch` (`#97`), `CallGraph::refine_with_points_to` (Rung 1), co-evolved PTA assembly (Rung 2), and explicit `CallTargets::UnknownCallees` retention. |
| `ohmurl` | Canonical zero-copy `OhmUrl` / `OhmUrlKind` parser (`D3`) supporting 5-field and 4-field `@normalized:`, bare `&...`, `@bundle:`, `@package:`, `@app:`, `@ohos:`, `@hms:`, `@kit.`, `@arkts.`, `@system:`, and `@native:` module specifiers and `L...;` descriptors. |
| `module_link` | `ModuleLinkTable` (`build`, `build_with_harness`, `extend_appended`, `block_func_slice`) and `merge_ir_modules` / `merge_ir_modules_owned`: cross-record ES `import` / `export` (`Local`, `Indirect`, Tarjan-SCC memoized cyclic `Star` with monotone `unresolved_external`), `OhmUrl` and POSIX/dot relative specifier resolution, bundled JSON asset imports, and topological `func_main_0` initialization ordering. |
| `ohos_lifecycle` | `EntryPlan` / `plan_entry_model` / `OhosHarness` (two-phase zero-clone in-place harness synthesis), `EntryModel`, `parse_manifest_src_entries`, `discover_components`, and `synthesize_ohos_harness` (`D3`): discovers OpenHarmony `UIAbility` / `*ExtensionAbility` and ArkUI `ViewPU` / `View` classes and synthesizes `__erek_ohos_harness__` with creation, non-deterministic `while (*)` steady-state callback dispatch, and teardown phases. |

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
- **Frame-Slot Discipline (`N66` / `N67`)**: Interprocedural parameter
  binding honors ArkCompiler's `[func][new.target][this]` convention
  (`frame_slots_of`), falling back to conservative all-argument propagation
  when a non-static function lacks `L_ESCallTypeAnnotation;`.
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
# Workspace zero-Docker local gate
./scripts/test-local.sh

# Package unit + crafted integration suites, lints, and rustdoc link gate
cargo test -p erek-analysis
cargo clippy -p erek-analysis --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc -p erek-analysis --no-deps
```
