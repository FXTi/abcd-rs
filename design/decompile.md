# Decompiler Architecture (`erek-decompile`)

`erek-decompile` translates [`erek-ir::Module`](ir.md) into readable, syntactically valid JavaScript / TypeScript (plus optional OpenHarmony ArkUI `@Component struct` source and CommonJS / Metro `module_records` splitting), verified end-to-end by recompiling emitted source with both `es2abc` (`ark_js_vm`) and `hermesc` (`hermes` `v84` / `v89` / `v96` / `v98` / `v99`).

---

## 1. Architectural Rules

- **Pure IR Consumer**: Depends **only** on `erek-ir` in `[dependencies]` (zero dependency on `erek-analysis`).
- **Pipeline Ordering Rule**: Never run `erek_opt::inline::inline_module` before `erek-decompile`—inlining erases function boundaries.
- **Fallback Honesty**: Silent miscompilation is forbidden. Any IR operation or state-machine shape that cannot be proven equivalent to surface syntax emits an explicit `Expr::Fallback` / `Stmt::Fallback` node, increments `DecompileStats`, and is enforced by two-way self-cleaning corpus ledgers.
- **Zero Recursion & Bit-Exact Determinism**: Every region walk, AST fold, scope pass, and expression/statement printer uses explicit heap workstacks (`256 KiB` stack-safe) and produces deterministic output (`N20`).

---

## 2. Three-Stage Pipeline

### Stage A — Expression & Name Recovery (`src/recover.rs`, `src/names.rs`, `src/consts.rs`)
1. **SSA Def-Use Inlining & Coercion-Order Monotonicity**: Single-use expressions inline into their same-block consumer across [`UseDefChains`](analysis.md) only when intervening instructions are absorbed or pure under [`Op::effects_in(module)`](ir.md) and effectful/mutable-reading operands preserve left-to-right JS evaluation order (`N36`). Unconditional runtime throw ops (`ThrowConstAssignment`, `ThrowNotExists`, `ThrowPatternNonCoercible`, and provably-hole TDZ guards) materialize as executable `throw new TypeError/ReferenceError(...)` statements rather than elided comments.
2. **Out-of-SSA Phi Wiring & Pre-Throw Flushing**: Parallel `Op::Phi` assignments on CFG edges are scheduled in `O(k)` via reader-count worklists so inlined expressions read pre-edge values before clobbering target slots, breaking permutation cycles with `PhiDecl` temporaries and flushing exception-edge phis prior to each block's first potentially throwing statement (`ADR-04`).
3. **Canonical Operand, `FrameAbi` & Constant Fidelity**: Evaluates canonical left-to-right `lhs OP rhs` operands directly (`#107`, `ADR-06`), derives parameter roles directly from per-function [`erek_ir::frame::FrameAbi`](ir.md) (`ADR-05`, zero container annotation string scans), formats `f64` bit-exactly (`-0.0` preserved, negative literals parenthesized in primary/exponentiation positions), escapes NUL before digits as `\x00` and unpaired MUTF-8 surrogates as `\uXXXX` (`N75`), bounds shared-literal DAG expansion, and recovers raw/cooked template quasi arrays.
4. **Evidence-Only Name Resolution (`src/names.rs`, `src/legalize.rs`)**:
   - Propagates `NewLexEnvWithName` / `ClassData::scope_names` / debug local names transitively across `Arc`-shared parent closure frames and reserves globals/lexical bindings before minting `O(1)`-suffixed synthetic temporaries.
   - Isolates per-record `EsModule` external, namespace, and local export slot spaces in both single-file and `--split-modules` emission (including side-effect-only `import "./dep";` requests).
   - Legalizes identifiers against JS keywords and read-only globals (`NaN`, `Infinity`, `undefined`).

### Stage B — Control-Flow Structuring & Desugaring Folds (`src/structure/`, `src/folds/`, `src/classfold.rs`)
1. **Pattern-Independent Structuring & Ramsey Forward Merges (`src/structure/regions.rs`, `src/structure/mod.rs`)**: Builds single-pass Tarjan-SCC `Seq` / `If` / `Loop` / `Switch` region trees in `src/structure/regions.rs` and emits clean `while` / `do...while` / labeled `break` & `continue` constructs, resolving cross-arm forward DAG merges via **Ramsey (*ICFP* 2022)** labeled blocks (`L$M: { ... break L$M; }`) with bounded tail duplication and a state-dispatch escape hatch for irreducible loops.
2. **Laminar `TryRegion` Projection (`src/structure/try_project.rs`)**: Projects PC-range `TryRegion`s onto structured AST nodes while keeping catch handlers outside the Normal region tree—supporting cut-try join hoisting (`emit_cut_try`), loop-cut `do...while` tries, and continuation tower de-absorption (`emit_deabsorb_tower`).
3. **Idiomatic JS/TS Desugaring (`src/folds/`)**:
   - **State Machines (`folds/machines/`)**: Folds `es2abc` and Hermes Legacy/V1 (`hbc_v1_coro.rs` `CreateGenerator` / `HermesBuiltin.spawnAsync` inner stepper) `function*` (`yield`), `async function` (`await`, including `effective_kind` recovery on API 9 metadata-less methods), `async function*`, `yield*` delegation, and `for await (const x of ...)` loops back into native syntax whenever the function's entry/dispatch protocol matches upstream compiler shapes.
   - **Scopes, Control & Literals**: Reconstructs block-scoped `let` declarations (`scope_fold`, TDZ-honest `late_decl_fold`), `...rest` parameters and object rest destructuring, `for...of` / `for...in` loops, `switch` chains, alpha-equivalent duplicated `finally` blocks, object/array literal builders, and ES/TS classes (`classfold.rs`, including static/instance placement from `MemberAttrs`, field initializers, accessors, and `#private` fields).

### Stage C — Emission, `--split-modules`, and Pluggable `--arkui` Sugar (`src/emit/`, `src/split.rs`, `src/sugar.rs`, `erek-model-ohos/src/decompile/`)
- **Precedence-Exact Printer (`src/emit/`)**: Emits single-file JS or TypeScript-annotated output (`EmitOptions::ts`, rendering surviving `Signature` metadata without fabricating missing types).
- **Multi-Module Bundle Recovery (`--split-modules`, `src/split.rs`, `SplitPathPolicy`)**: Splits `--merge-abc` bundles into safe relative directory trees per `ClassData` record, isolating per-record `EsModule` import/export index spaces, emitting `jsonFileContent` `.json` assets, and rewriting intra-bundle specifiers via `SplitPathPolicy` (`erek_model_ohos::decompile::OHOS_SPLIT_POLICY` rewrites `@bundle:` / `@package:pkg_modules/.ohpm/` / `@normalized:` OHMUrls to POSIX relative imports).
- **Pluggable Syntax-Sugar Surface (`src/sugar.rs`, `DecompileExtension`, `#109`)**: `erek-decompile` stays 100% framework-neutral and exposes `DecompileExtension` + `erek_decompile::sugar`; under `erek-model-ohos` (`feature = "decompile"`), `ArkUiDecompileExtension` (`arkui_emit_options()`) reconstructs `@Entry` / `@CustomDialog` / `@Component struct`, reactive state decorators (`@State`, `@Prop`, `@Link`, `@ObjectLink`, `@Provide`, `@Consume`, `@LocalStorage*`, `@Storage*`), `@Builder` methods, and `build() { ... }` component trees (`observeComponentCreation2`, `If`, `ForEach`, `LazyForEach`, child `$link` bindings) from `ViewPU`/`View` classes.

---

## 3. Verification Gates

| Gate (`tests/lift-decompile/`) | Coverage & Contract |
| :--- | :--- |
| **`dream_gate`** | **`1,475 / 1,536`** runtime-passed corpus fixtures (`1,149 / 1,149` legacy baseline + upstream `moduletest`/`compiler` suites): `decompile → es2abc → ark_js_vm` stdout/stderr/exit-code equivalence (`61` documented entries in `scripts/dream-gate-divergences.json`, `0` undocumented, `0` stale) |
| **`dream_gate_t262`** | **`3,500 / 3,533`** `test262` fixtures pass `decompile → es2abc → ark_js_vm` (`33` documented entries in `scripts/test262-dream-divergences.json`, `0` undocumented, `0` stale) |
| **`wild_gate`** | **`64 / 64`** `.abc` modules across the core-25 wild OpenHarmony `.hap` set recompile cleanly under `es2abc`, exercise `--split-modules` + `--arkui`, and match `scripts/wild-dream-divergences.json` (`< 1%` global fallback ceiling) |
| **`merge-abc`** | Multi-file `--merge-abc` bundles across `12.0.6.0`–`24.0.0.0` decompiled with `--split-modules`, re-bundled by `es2abc --merge-abc`, and verified on `ark_js_vm` |
| **`hbc_dream_gate` (`tests/hbc-pipeline/`)** | **`6,833 / 6,833`** runnable Hermes `v84` / `v89` / `v96` / `v98` / `v99` `project`, `upstream`, and `test262` `.hbc` fixtures recompile `100%` cleanly under `hermesc` and execute against `hermes` (`6,787` exact passes + `46` documented coroutine/loop-rotation ledger entries in `scripts/hbc-dream-divergences.json`, `0` undocumented, `0` stale) |
