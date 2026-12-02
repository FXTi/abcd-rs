# erek-taint — Interprocedural IFDS Taint Analysis on `erek-ir`

Format-independent interprocedural taint analysis, builtin/SDK summary modeling,
and OpenHarmony security rule pack for `erek`.

## 1. Purpose & Layering Contract

`erek-taint` implements whole-module taint tracking as a client of
`erek-analysis`'s [`IfdsProblem`](../erek-analysis/src/dataflow/ifds/mod.rs)
tabulation solver over `erek_ir::Module`:

- **Strict Crate Layering**: `[dependencies]` in [`Cargo.toml`](Cargo.toml) contain **only `erek-ir` and `erek-analysis`**. Format decoders, bytecode tables, lifters, and optimizers (`erek-abc-file`, `erek-abc-isa`, `erek-abc-lift`, `erek-abc-lower`, `erek-opt`) are never linked by the library; `erek-abc-file` and `erek-abc-lift` appear solely under `[dev-dependencies]` for test fixtures.
- **Error Honesty & Documentation**: Non-test library code enforces `#![deny(missing_docs)]` and `#![cfg_attr(not(test), deny(clippy::unwrap_used))]`, with zero stdout/stderr output and bounded heap-worklist traversals.

## 2. Architecture

| Module | Responsibility |
| :--- | :--- |
| [`fact`](src/fact.rs) | `Fact = Zero \| Taint(TaintFact)` access-path lattice (`TaintBase` + `k`-capped `FieldChain`, default `k = 5`). |
| [`names`](src/names.rs) | Cycle-guarded, DAG-memoized callee-name resolution across `TryGetGlobal`, `LoadProp`, ES / CJS / Metro `ModuleRecord`s (`ModuleLinkTable`, `GetModuleNamespace`, `export * as ns`, `Op::RequireModule`), `OhmUrl` / `@kit.*` aliases, and SDK factories. |
| [`summary`](src/summary.rs) | `(Sym, Option<usize>)` summary registry with `Endpoint::parse` validation, endpoint flows, clears, `is_alias`, `exclusive` call-edge kills, negative caching, and miss telemetry. |
| [`gap`](src/gap.rs) | Eager callback-gap propagator (`GapCallGraph`) materializing synthetic IFDS call edges into user closures and `DefineMethod` / `MethodRef` callbacks passed to higher-order builtins. |
| [`prototype`](src/prototype.rs) | DAG-memoized receiver prototype-family resolver (`Array`, `Object`, `RegExp`, `Function`, `String`, `Number`, `Boolean`, `Iterator`, `Promise`). |
| [`oracle`](src/oracle.rs) | Uniform point-aware adapter (`Oracle`) over Alias Oracle Rungs `0`, `1`, and `2`, `ClosedDispatchOracle`, and `SingletonSiteClassifier` concrete-singleton gating. |
| [`problem/`](src/problem/mod.rs) | Cohesive `TaintProblem` subsystem: `mod.rs` state & constructors, `channel.rs` / `channel_index.rs` `StrongKillIndex` + `ChannelObserverIndex` monotone global state channel routing, `sparse.rs` lazy `FuncSparseIndex` & non-materializing post-solve skipped-call reconciliation, `uncaught.rs` multi-frame exception-unwind gating, `corridor.rs` / `corridor_harness.rs` sink-corridor (`S_corridor_safe`) & iterative Tarjan Root-SCC `Zero` seeding, `arkui.rs` / `arkui_storage.rs` / `arkui_storage_wrappers.rs` / `arkui_view.rs` / `arkui_hierarchy.rs` ArkUI reactive wrapper/bridge, `@Provide`/`@Consume`, imperative `AppStorage`/`LocalStorage` (reusing `ArkUiPropertyIndex::resolve_const_string_sym` plus thin storage forwarding wrapper call-site specialization), & OHOS SDK `super` modeling, `cones.rs` / `cones_prop.rs` reader/writer/heap/property cones, `escape.rs` / `harness_escape.rs` local & OHOS harness escape gating, `dyn_key.rs` dynamic key sealing, `classify.rs` fallback ladder & return observation (`Op::Call` + `Op::RequireModule` + `Op::Switch`), `transfer.rs` load/store/summary/GAP rules, `store_widen.rs` iterative Tarjan SCC cyclic Rung-2 store-chain cut, `ifds.rs` zero-copy `IfdsProblem` flow functions, `lex_env.rs` synthetic `#private`/`@Provide`/storage/lexical slots & `ExplicitLexEnvIndex` (`EnvBase::Value` + `Op::GetEnv`), `indexes.rs` source/guard/variadic/`RequireModule` indexes (`FuncRole`/`ClassRole`), and `liveness.rs` backward SSA liveness & JSBridge seeds. |
| [`ohos`](src/ohos.rs) | Versioned OpenHarmony (`@ohos.*` / `@kit.*`) sources, sinks, and ArkUI declarative component summaries (`ohos_preset`). |
| [`driver/`](src/driver/mod.rs) | Pipeline driver (`PreparedModule`, `run_taint`, `run_taint_prepared`), in-place zero-clone `OhosHarness` lifecycle synthesis, sink matching, and `path_replay.rs` factored `EdgeKey` witness-path reconstruction over `IfdsResult` without triple materialization. |

### Access-Path Fact Model
Each `TaintFact` pairs a `FieldChain` (`Named(Sym)`, `AnyIndex`, `AnyDynamic`,
plus collision-free synthetic symbols for `#private` class slots and Rung 2
lexical slots) with one of five bases:
- `Local(ValueId)` — function-local SSA value; rebased across `Mov`/`Phi`/calls/returns,
  strong-killed on `Normal` edges when `v == object` overwrites an exact named
  property (never on `EdgeKind::Exceptional`), and preserved alongside `Heap(HeapKey)`
  when a store receiver has `has_unknown && !sites.is_empty()`.
- `Heap(HeapKey)` — atomic allocation-site-keyed heap state (`Unknown` or `Site { site, weak }`);
  monotone atoms (`Unknown`, `weak == true`, or singletons with no potential `D5` overwrite)
  route over the demand-driven global state channel (`GlobalLane`), while `D5`-killable
  concrete singletons (`weak == false`) execute flow-sensitive strong kills on `Normal`
  edges when `SiteInfo::as_concrete_singleton` proves a single-execution site.
- `Global(Sym)` — global property/lexical-record binding (`StoreGlobal*`, `TryGetGlobal`,
  and `Mov`-peeled `LoadGlobalObject` `globalThis.<name>` accesses), always weak-updated.
- `ModuleVar(ClassId, u32)` — per-record ES module slot bridged across `import`,
  `export`, `export *`, `export * as ns`, `GetModuleNamespace`, and `Op::RequireModule`
  (plus CJS/Metro `exports` / `module.exports`, `ModuleImport` sources, `SummaryRegistry`
  module summaries, and dynamic tainted specifiers) via `ModuleLinkTable`.
- `LexVar(u32, u16)` — closure lexical slot `(scope_id, slot)` resolved across both
  implicit (`EnvBase::Current`) and explicit SSA (`EnvBase::Value` + `Op::GetEnv`
  via `ExplicitLexEnvIndex`) lexical environments at Rungs `0` and `1` (handling nested
  `level` shifts) and refined at Rung `2` into `Heap(NewLexEnv)` environment sites.

### Fallback Ladder, Summaries, Callback Gaps & Receiver Prototype Resolver
Each call site is classified once in strict precedence order:
1. **Direct-name user summary** (`TaintConfig::extra_summaries` / `SummaryRegistry::register`) —
   overrides both preloaded builtins and resolved function bodies; `exclusive` summaries kill the
   callee-body call edge while preserving caller operand facts on `call_to_return_flow` unless
   explicitly listed in `Summary::clears`.
2. **Resolved user body** — steps into non-external `FunctionData` bodies via normal
   IFDS call/return edges (concrete user code takes precedence over preloaded builtin summaries
   and receiver heuristics; incomplete or mixed external/body call edges additionally retain
   conservative caller bypass and `native_identity` flows unless sealed by `ClosedDispatchIndex`).
3. **Direct-name builtin summary** (`SummaryRegistry::with_builtins`) — applies preloaded
   ECMAScript/builtin propagation rules when no user summary or concrete body overrides the site.
4. **Receiver prototype summary** — `PrototypeResolver` infers receiver families from
   `Alloc*` ops, literal constants, global-store provenance, builtin `GetIterator`,
   `new` builtin constructors, and `Promise`/`async` chains to apply
   `Family.prototype.method` **additively**.
5. **Named native keep** / **6. Unnamed unknown keep** — conservatively retains
   incoming taint and (when `native_identity` is enabled) propagates tainted operands
   to the call result while recording named misses in `RegistryStats::misses_named`.

Higher-order summaries (`Array.prototype.{forEach,map,filter}`, `String.prototype.replace`, `Promise.prototype.then`, ArkUI `ViewPU` / UI events) pre-scan resolved closure arguments into static `GapCallGraph` edges, wiring `GapEnter` endpoints into callback formals and `return_to_result` chains back to the caller's result. Uncaught `Op::Throw` exceptions propagate across arbitrarily deep unprotected call chains via `IfdsProblem::call_uncaught_exit_flow` (`UNCAUGHT_EXCEPTION_VALUE`) into enclosing `catch` handlers without blinding normal or summary return flows inside `catch` blocks.

### Alias Oracle Rungs (`0` / `1` / `2`) & OpenHarmony Rule Pack
- **Rung 0** (`Rung0AliasOracle`): intraprocedural SSA def-chain allocation-site walk (the universal sound fallback floor).
- **Rung 1** (`Rung1AliasOracle`): memoized demand-driven backward `points_to` with balanced call-site context stacks plus one-pass `CallGraph::refine_with_points_to`.
- **Rung 2** (`Rung2AliasOracle`, default `alias_rung = 2`): adaptive whole-module `1-CFA` / `0-CFA` Andersen PTA (collapsing high-fan-in callees above `DEFAULT_CONTEXT_COLLAPSE_THRESHOLD` into shared `0-CFA` activations, retrying whole-module `0-CFA` on step-budget saturation before degrading to Rung 1) with on-the-fly call-graph co-evolution, `ClosedDispatchIndex` refinement, `ArkUiPropertyIndex` reactive state resolution, `NewLexEnv` capture disambiguation, and fresh summary-container call-site keying. `TaintProblem` pairs whole-module PTA with `S_corridor_safe` sink-corridor gating, iterative Tarjan Root-SCC `Zero` seeding, continuation-observer return pruning, and `TaintConfig::ifds_step_budget` telemetry (`ifds_steps`, `ifds_capped`).
- **OpenHarmony (`ohos_preset` + `ohos_lifecycle`)**: synthesizes Stage/FA `UIAbility`, `*ExtensionAbility`, and ArkUI `ViewPU` entry harnesses (`__erek_ohos_harness__`), seeds tainted `Want` / `deviceInfo` / privacy SDK returns and `WebviewController.registerJavaScriptProxy` JSBridge methods, and tracks sync, `Promise`, `AwaitUncaught`/`ResumeGenerator`, and `(err, data)` callback flows into network, WebView, filesystem, IPC, RDB, and HiLog sinks.

## 3. Soundness & Determinism Invariants

- **Non-Exclusive Prototype Summaries**: Receiver prototype inference is a may-analysis;
  prototype-dispatched summaries always force `exclusive = false` so flows are strictly
  additive and never kill incoming taint or user callback edges.
- **Sound `Rung0` Floor on Budget Cuts**: Incomplete or depth-capped Rung 1/2 queries
  fall back to `Rung0` local def-chains without fabricating must-alias kills. If whole-module
  PTA exceeds `TaintConfig::pta_step_budget`, Rung 2 degrades explicitly to Rung 1 (with
  `Rung0` query fallback) and reports the active tier in `TaintReport::alias_rung_used`.
- **Vendored Frame-Slot Binding (`N66`)**: Call, callback-gap, `CallReturn`, and JSBridge
  parameter binding honors implicit `[func][new.target][this]` slots
  (`erek_analysis::frame::frame_slots_of`), over-approximating to all callee parameter
  slots when a non-static function lacks `L_ESCallTypeAnnotation;`.
- **Deterministic Reports (`N20`)**: Summary counters, gap edge tables, and family sets
  use ordered maps/sets (`BTreeMap`/`BTreeSet`), and `TaintReport::hits` are canonically
  ordered by `(call, position, fact, sink)` with deterministic witness-path BFS.

See [`../design/analysis.md`](../design/analysis.md) and
[`../design/decisions.md`](../design/decisions.md) for full architectural rulings.

## 4. Quick Start

```rust,no_run
use erek_ir::Module;
use erek_taint::{PreparedModule, SinkSpec, SourceSpec, TaintConfig, ohos_preset, run_taint_prepared};

let module = Module::new(); // or lifted via `erek_abc_lift::lift_file`
let mut config: TaintConfig = ohos_preset();
config.sources.push(SourceSpec::GlobalLoad {
    name: "HOST_INPUT".to_owned(),
});
config.sinks.push(SinkSpec::Call {
    name: "print".to_owned(),
});

let prepared = PreparedModule::owned(module, &config);
let report = run_taint_prepared(&prepared, &config);
for hit in &report.hits {
    println!("{} ({}) at {:?}", hit.sink, hit.position, hit.loc);
}
```

## 5. Verification

```sh
# Workspace zero-Docker L1 gate & targeted crate check (unit + integration + clippy + rustdoc)
./scripts/test-local.sh
./scripts/test-local.sh crate erek-taint
RUSTDOCFLAGS="-D warnings" cargo doc -p erek-taint --no-deps

# End-to-end lift -> taint precision probes, OHOS suite & offline corpus smoke
cargo test -p erek-workspace --test lift-taint --release -- --ignored --nocapture
```
