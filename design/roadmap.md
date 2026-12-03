# Project Roadmap

## Shipped Foundation

- **Pure-Rust Container & ISA Stack (`erek-abc-isa`, `erek-abc-file`, `erek-pkg`) + Isolated C++ Oracles (`oracles/abc-cpp`)**:
  - Hermetic `vendor/arkcompiler_runtime_core/` snapshot (`OpenHarmony-v7.0-Release`) verified by `vendor/UPSTREAM.toml` SHA-256, pure-Python zero-recursion `scripts/vendor-gen.py` + `scripts/panda_codegen.py` (zero Ruby), and `109` compile-time C++17 `static_assert` enum locks in the excluded `oracles/abc-cpp/` workspace (`#108`)—zero C/C++ compiler, zero Git submodules, zero `bindgen`/`libclang`, and zero Ruby in the default workspace (`tests/zero_cpp_workspace_gate.rs`).
  - 100% pure Safe Rust (`#![forbid(unsafe_code)]`) `.abc` reader (`#49`) & byte-identical `ItemContainer` binary writer (`#108`), modern/legacy ISA codec (`#91`), DWARF/LNP decoder (`#44`), and ZIP/HAP unpacker (`#46`) across `60B` dynamic (`0.0.0.2`, `0.0.0.3`, `9.0.0.0`–`24.0.0.0`) and `64B`/`72B` static (`0.0.0.5`, `0.0.0.6`, `0.1.0.7`) containers with `DecodeMode::{Strict, Forensic}`, lazy `Arc<[u8]>` `MethodCode::Span`, C++ differential reader/writer oracles (`./scripts/test-local.sh oracle`), and byte-identical `erek dis` (`5,517/5,517` vs. `ark_disasm`).
- **Frontend-Neutral `97`-Op SSA IR & Rewriter (`erek-ir`, `erek-abc-lift`, `erek-opt`, `erek-abc-lower`)**:
  - Flat-arena `SymbolTable` & `HashTable`-backed `ConstPool` (`#72`), bit-identical parallel Braun SSA lifting (`#84`), `Effects`-derived optimization (`Peephole`, `Sccp`, `Adce` + `CfgSimplify`, `CopyProp`, `inline`), Hack–Grund–Goos + CSSA register allocation (`#93`), streaming batched `rewrite_file_owned` (`#84`), per-method `u16` entity compaction, and full `--merge-abc` + `242/242` modern wild `.hap` rewrite gates (`1,149/1,149` × 3 variants + `2,685/2,685` `test262` VM oracle).
- **Static Analysis, IFDS Taint & Decompiler (`erek-analysis`, `erek-taint`, `erek-decompile`, `erek-cli`)**:
  - Iterative Semi-NCA dominators (`#92`), Ramsey forward labeled-block region structuring (`#95`), throwing-only `EdgeKind::Exceptional` CFG pruning (`#100`), adaptive `1-CFA`/`0-CFA` `HybridBitSet` whole-module PTA (`#98`), `ArkUiPropertyIndex` + `ClosedDispatchIndex` (`#97`), factored sparse two-phase sink-corridor IFDS (`FactoredGraph` + `GlobalLane` + `SparseJumpCache`, `#99`), zero-clone `PreparedModule` + `EntryPlan` steady-state `while (*)` OHOS lifecycle harness (`#71`, `#94`), and uncapped `58,699`-function `modules.abc` / sub-3-GiB `300k`-function `@ohos.*`/`@kit.*` taint analysis.
  - Three-stage JS/TS decompiler (`1,149/1,149` dream gate, `2,680/2,685` `test262` dream gate, `64/64` wild recompile gate) with deduplicated instruction-weight batching (`#84`), `--split-modules`, and `--arkui` V1 sugar, exposed through the unified `erek` CLI (`--jobs`, `--timings`, `--forensic`), pure-Rust `erek` facade crate, and `bindings/erek-py` wheel, gated by a `22`-job 4-tier cloud CI pipeline (`#114`) plus `erek-oracles` and `erek-private-bench`.

---

## Active ArkCompiler Deep-Water Milestones (`#35`, `#36`, `#70`)

1. **[#35](https://github.com/erek-rs/erek/issues/35) & [#70](https://github.com/erek-rs/erek/issues/70) — Decompiler Readability, Obfuscation Robustness & ArkUI V2 Recovery**:
   - High-readability desugaring (`this` arrow recovery, `?.`/`??`, destructuring, TS enums/decorators), `arkguard` `--name-cache` resilience, and ArkUI V2 (`@ComponentV2`, `@Local`, `@Param`, `@Once`, `@Event`, `@Monitor`, `@ObservedV2`/`@Trace`) lifecycle/sugar reconstruction.
2. **[#36](https://github.com/erek-rs/erek/issues/36) (`#62`–`#69`) — ArkTS 1.2 Static Bytecode (`0.1.0.x` / `ets2panda`) & 1.1↔1.2 Interop**:
   - Independent static ISA codegen (`#62`, `#64`), `0.0.0.5`/`0.0.0.6`/`0.1.0.7` static container & hybrid `.hap` decoding (`#63`), orthogonal static typed `Op` family (`#65`), static Braun SSA lifter (`#66`), `interop_js`/`ESValue`/`ANI` cross-dialect taint (`#67`), typed ArkTS 1.2 decompilation (`#68`), and isolated `ets2panda`/`ark` CI oracle gates (`#69`).

---

## Dual-Pillar Evolution: Zero-C++ Workspace, Symmetric 19-Crate Ring, Hermes (`.hbc`) & RNOH ([#106](https://github.com/erek-rs/erek/issues/106))

Per `ADR-25` and `ADR-26`, the monorepo focuses strictly on **ArkCompiler (`.abc`)** and **Meta Hermes (`.hbc`)** plus **RNOH (`.hbc ↔ .abc`)**, organized as a symmetric 19-crate dependency ring (`erek-abc-{isa,file,lift,lower}` ↔ `erek-hbc-{isa,file,lift,lower}`, `erek-pkg`, `erek-model-{ohos,rn,rnoh}`, gated by `tests/dependency_ring_gate.rs`; atomic `abcd-*` → `erek-*` workspace rename completed in [#112](https://github.com/erek-rs/erek/issues/112)):

1. **[Stage 0 — `#107`](https://github.com/erek-rs/erek/issues/107) *(Shipped)* — Frontend-Neutral `erek-ir` Purification**:
   - Canonical left-to-right `lhs OP rhs` operand order, per-function `FrameAbi` + `Dialect`, explicit `FuncRole`/`ClassRole` enums and `Modifiers::{NATIVE, CONCURRENT, SENDABLE}`, first-class `EnvBase` lexical environment values + `Op::GetEnv` (aligned upfront with Hermes V1 & `#65`), standalone `ModuleRecord` (`Esm | Cjs | Metro`), `Op::RequireModule` + `Op::Switch` + `NormalSuccs`, and `tests/ir_neutrality_gate.rs` + `tests/dependency_ring_gate.rs` with zero regressions on all `22` CI gates.
2. **[Stage 1A — `#108`](https://github.com/erek-rs/erek/issues/108) *(Shipped)* — Pure-Rust `.abc` Writer, Excluded `oracles/abc-cpp/` & Pure-Python `vendor-gen.py`**:
   - Shipped 100% Safe Rust `.abc` container writer (`ItemContainer` + lock-free `Builder`) in `erek-abc-file`, moved `erek-abc-isa-sys` + `erek-abc-file-sys` into the excluded `oracles/abc-cpp/` nested workspace (`./scripts/test-local.sh oracle`), gated `mimalloc` in `erek-cli`, and ported all 12 Ruby `.erb` codegen steps to `scripts/panda_codegen.py` so default `cargo build/test --workspace --no-default-features` requires **zero C/C++, zero Ruby, and zero Docker**.
3. **[Stage 1B — `#109`](https://github.com/erek-rs/erek/issues/109) *(Shipped)* — Sink ECMA-262 Builtin Facts & Extract `erek-model-ohos`**:
   - Sunk 72 ECMA-262 builtin callback/alias/prototype facts into `erek-analysis::builtins` (`standards.md` §2.5), kept ECMA-262 taint templates in `erek-taint`, extracted all OpenHarmony/ArkUI/OHMUrl/OHPM domain logic and platform-specific test suites into `erek-model-ohos` (`feature = "decompile"` gating `--arkui` `DecompileExtension` & `OHOS_SPLIT_POLICY`) over `0`-`dyn Trait` monomorphic `ReactiveModelIndex` + `ReactiveTaintIndex` tables, and locked zero-allowlist framework neutrality across `erek-analysis`, `erek-taint`, and `erek-decompile` in `tests/ir_neutrality_gate.rs`.
4. **[Stage 2 — `#110`](https://github.com/erek-rs/erek/issues/110) *(Shipped)* — Symmetric `erek-hbc-isa` + `erek-hbc-file`, `erek-pkg` Multi-Container Unpacker, `erek-lift-core` + `erek-hbc-lift` (`v84`–`v96`) & `erek-model-rn`**:
   - Verbatim SHA-256-locked MIT `vendor/hermes/v{84,85,89,90,93,94,95,96}/` spec bundles + pure-Python `scripts/hermes_codegen.py` (`0` Hermes C++), width-erased `139`-op `HbcOp` + `SwitchImm` `CodeSlice` jump-table codec + Fenwick encoder in `erek-hbc-isa`, `.hbc` reader (`Strict`/`Forensic`) + SLD/RegExp/`DebugInfo` (`lexicalData` & `scopeDescData`) + FIPS 180-4 SHA-1 + `HbcBuilder` + `.hasm` disassembler in `erek-hbc-file`, magic-byte `.hap`/`.app`/`.apk`/`.aab`/`.ipa`/RNOH unpacking in `erek-pkg`, shared `erek-lift-core` (`-2,061` net lines in `erek-abc-lift`) + `erek-hbc-lift`, `erek-model-rn` (`__d`/`__r` Metro recovery, `RN_SPLIT_POLICY`, `--preset rn`), `ClassRole::ModuleRecord` split emission in `erek-decompile`, and host-native `v84`/`v89`/`v96` `hermesc`/`hermes` `4,016`-fixture corpus + `3,539`-row Dream Gate (`hbc-oracle` CI lane).
5. **[Stage 3 — `#111`](https://github.com/erek-rs/erek/issues/111) — Hermes V1 (`v98`–`v99`), `v99`-Pinned `erek-hbc-lower` Rewriter & `erek-model-rnoh` (`.hbc ↔ .abc`)**:
   - Hermes V1 (`v98`–`v99`, tracking `v100` once tagged) reader/lifter + V1 generator state-machine folding, pure-Rust **`v99`-targeted `.hbc` writer (`erek-hbc-file`) + `erek-hbc-lower` SSA bytecode rewriter** (including legacy-coroutine-to-V1-state-machine lowering, verified on the `v99` `hermes` VM), and dedicated **`erek-model-rnoh`** linking `.hap` `resources/rawfile/*.hbc` ↔ ArkTS `UITurboModule` ↔ `@ohos.*` sinks end-to-end.

---

## Post-Horizon Surfaces

- **Interactive Inspection Surfaces ([#1](https://github.com/erek-rs/erek/issues/1) — `erek-mcp` / `erek-gui`)**: Expose stabilized IR, cross-module/cross-bridge call graphs, taint paths, and split/framework decompilation views to AI agents (MCP) and interactive desktop workflows.
