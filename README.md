# EREK

[![CI](https://github.com/erek-rs/erek/actions/workflows/ci.yml/badge.svg)](https://github.com/erek-rs/erek/actions/workflows/ci.yml)
[![codecov](https://codecov.io/github/erek-rs/erek/graph/badge.svg)](https://codecov.io/github/erek-rs/erek)

A high-performance 100% Safe Rust toolkit for inspecting, disassembling, assembling, optimizing, rewriting, statically analyzing, and decompiling **OpenHarmony / HarmonyOS NEXT ArkCompiler (`.abc`)** and **Meta Hermes / React Native (`.hbc`, `v84`–`v99`)** bytecode and mobile application packages (`.hap`, `.hsp`, `.app`, `.hqf`, `.apk`, `.aab`, `.ipa`, and hybrid RNOH bundles).

---

## Features

- **Multi-Container & Dual-Engine Codec (`erek-pkg`, `erek-abc-file`, `erek-abc-isa`, `erek-hbc-file`, `erek-hbc-isa`)**:
  - 100% pure Safe Rust readers **and** `.abc` / `v99` `.hbc` writers (`#![forbid(unsafe_code)]`, zero C/C++ dependencies) for `.hap`/`.hsp`/`.app`/`.hqf`/`.apk`/`.aab`/`.ipa` packages, `.abc` containers (`60B` dynamic `0.0.0.2`/`0.0.0.3`/`9.0.0.0`–`24.0.0.0` + `64B`/`72B` static `0.0.0.5`/`0.0.0.6`/`0.1.0.7`), and Meta Hermes `.hbc` containers (`v84`–`v99`, including V1 `12B` `SmallFuncHeader`, `V98Variant::{Early, Release}`, `ShapeTable`, `UIntSwitchImm` / `StringSwitchImm`, SLD literal pools, UTF-16/ASCII string tables, RegExp bytecode, `DebugInfo` `v84`–`v99`, and FIPS 180-4 footer SHA-1), with zero-copy `Arc<[u8]>` spans and `DecodeMode::{Strict, Forensic}`.
  - Byte-identical `.pa` disassembler (`erek dis` on `.abc`, `7,435/7,435` vs. upstream `ark_disasm`), semantic `.pa` assembler (`erek asm`), and `hbcdump`-compatible `.hasm` disassembler (`erek dis` on `.hbc`).
- **Frontend-Neutral `97`-Op SSA IR, Shared Lifter Core & Dual-Engine Rewriters (`erek-ir`, `erek-lift-core`, `erek-abc-lift`, `erek-hbc-lift`, `erek-opt`, `erek-abc-lower`, `erek-hbc-lower`)**:
  - Flat-arena `SymbolTable` & `HashTable`-backed `ConstPool`, shared Braun SSA + lexical-augmented `TryRegion` CFG core (`erek-lift-core`), bit-identical parallel `.abc` & `.hbc` (`v84`–`v99`) SSA lifting, `Effects`-driven optimization (`Peephole`, `SCCP`, `ADCE` + `CfgSimplify`, `CopyProp`, intra-module `inline`), Hack–Grund–Goos dominance-tree CSSA `.abc` lowering (`erek-abc-lower`), and **`v99`-pinned Hermes V1 `.hbc` lowering (`erek-hbc-lower`)** with legacy-coroutine-to-V1-state-machine transformation (`erek rewrite`).
- **Interprocedural Static, Cross-Module & Cross-Bridge Taint Analysis (`erek-analysis`, `erek-taint`, `erek-model-ohos`, `erek-model-rn`, `erek-model-rnoh`)**:
  - Engine-neutral iterative Semi-NCA dominators, ECMA-262 builtin fact registry, cursor-driven IFDS tabulation with shared `IfdsResult` CSR, and `3`-rung alias & `k=1` whole-module pointer analysis (`PTA`) paired with pluggable **OpenHarmony (`erek-model-ohos`, `--preset ohos`)**, **React Native / Metro (`erek-model-rn`, `--preset rn`)**, and **React Native for OpenHarmony (`erek-model-rnoh`, `--preset rnoh`)** domain model packs (`.hap` `resources/rawfile/*.hbc` `TurboModuleRegistry` / `NativeModules` / `DeviceEventEmitter` ↔ `ets/*.abc` ArkTS `UITurboModule` / `emitDeviceEvent` ↔ `@ohos.*` bidirectional cross-bridge linking).
- **JS / TS, Metro & ArkUI Decompiler (`erek-decompile`, `erek-model-ohos/decompile`)**:
  - Three-stage expression, control-flow, and state-machine (`function*`, `async`, `async*`, `yield*`, `for await..of`, including Hermes V1 `CreateGenerator` / `spawnAsync` stepper state machines) recovery across both `.abc` and `.hbc` (`v84`/`v89`/`v96`/`v98`/`v99` `hermesc`/`hermes` `6,833`-row Dream Gate) with deduplicated instruction-weight batching, `--split-modules` multi-file bundle recovery (`OHOS_SPLIT_POLICY` & `RN_SPLIT_POLICY` over `ClassRole::ModuleRecord`), and pluggable `--arkui` `@Component struct` reconstruction (`DecompileExtension`).

---

## Workspace Crates

| Crate | Description |
| :--- | :--- |
| [`erek`](erek/README.md) | Top-level Rust facade re-exporting `pkg`, `abc_isa`, `hbc_isa`, `ir`, and wire-magic payload classification |
| [`erek-abc-isa`](erek-abc-isa/README.md) | Pure-Rust ArkCompiler `Bytecode` enum, modern & legacy `0.0.0.2` decoders, Fenwick encoder, relocation, and `Version` |
| [`erek-abc-file`](erek-abc-file/README.md) | Pure-Rust zero-copy `.abc` reader (`Strict`/`Forensic`), deterministic `Builder` / `encode` writer, flat-arena `StringPool`, and `pandasm` `.pa` layer |
| [`erek-hbc-isa`](erek-hbc-isa/README.md) | Pure-Rust width-erased `202`-op Hermes `HbcOp` enum (`v84`–`v99`), `SwitchImm`/`UIntSwitchImm`/`StringSwitchImm` `CodeSlice` codec, Fenwick encoder, and `66`-entry `HbcBuiltin` table |
| [`erek-hbc-file`](erek-hbc-file/README.md) | Pure-Rust `.hbc` reader (`v84`–`v99`, `Strict`/`Forensic`), `ShapeTable`/SLD/RegExp/`DebugInfo` codecs, FIPS 180-4 SHA-1 verifier, `v99`-capable `HbcBuilder`, and `.hasm` disassembler |
| [`erek-pkg`](erek-pkg/README.md) | Pure-Rust magic-byte container unpacker for `.hap` / `.hsp` / `.app` / `.hqf` / `.apk` / `.aab` / `.ipa` & hybrid RNOH packages |
| [`erek-ir`](erek-ir/README.md) | Frontend-neutral `97`-op SSA IR, Semi-NCA `DomTree`, `Effects`, `Ty`, `FrameAbi`, and verifier |
| [`erek-lift-core`](erek-lift-core/README.md) | Shared frontend-neutral bytecode CFG partitioner, iterative Braun `SsaBuilder`, lexical-augmented `TryRegion` dominators, and post-lift helpers |
| [`erek-abc-lift`](erek-abc-lift/README.md) | `erek_abc_file::File` → `erek_ir::Module` lifter |
| [`erek-hbc-lift`](erek-hbc-lift/README.md) | `erek_hbc_file::HbcFile` → `erek_ir::Module` lifter (`v84`–`v99`, `FrameAbi::HERMES_DEFAULT`, V1 `ShapeTable` & lexical environments, SLD/coroutine/iterator diamonds) |
| [`erek-opt`](erek-opt/README.md) | SSA optimization passes (`Peephole`, `SCCP`, `ADCE`, `CopyProp`, `inline`) |
| [`erek-abc-lower`](erek-abc-lower/README.md) | `erek_ir::Module` → `erek_abc_file::File` dominance-tree CSSA register allocator & bytecode lowerer |
| [`erek-hbc-lower`](erek-hbc-lower/README.md) | `erek_ir::Module` → Hermes V1 `v99` `.hbc` coroutine state-machine lowerer, dominance-tree CSSA `SHLocals` register allocator, and bytecode emitter |
| [`erek-analysis`](erek-analysis/README.md) | Engine-neutral IFDS solver, ECMA-262 builtin facts, Rung `0`–`2` alias/PTA, call graph, `ModuleLinkTable` (`SpecifierPolicy`), `EntryPlan`, and `ReactiveModelIndex` |
| [`erek-taint`](erek-taint/README.md) | Engine-neutral access-path IFDS taint analyzer, ECMA-262 callback-gap summaries, `TaintPlatformModel`, and `ReactiveTaintIndex` |
| [`erek-decompile`](erek-decompile/README.md) | Engine-neutral bytecode → JS/TS decompiler (Ramsey labeled-block structuring, `.abc` & Hermes V1 coroutine folds, `SplitPathPolicy`, `ClassRole::ModuleRecord` splitting, `DecompileExtension`) |
| [`erek-model-ohos`](erek-model-ohos/README.md) | OpenHarmony / HarmonyOS NEXT domain pack: `OhmUrl`/OHPM policy, `UIAbility` lifecycle harness, ArkUI V1/V2 reactive model, `ohos` taint preset, and optional `--arkui` decompile sugar |
| [`erek-model-rn`](erek-model-rn/README.md) | React Native / Metro domain pack: `__d`/`__r` Metro module recovery, `RN_SPECIFIER_POLICY`, RN lifecycle harness, `NativeModules`/`TurboModuleRegistry`/`Linking` `rn` taint preset, and `RN_SPLIT_POLICY` |
| [`erek-model-rnoh`](erek-model-rnoh/README.md) | React Native for OpenHarmony cross-bridge domain pack: hybrid `.hap` `.hbc` ↔ `.abc` discovery, pure-IR `TurboModule` / `emitDeviceEvent` linker, and `rnoh` taint preset (`RNOH001`–`RNOH004`) |
| [`erek-cli`](erek-cli/README.md) | Unified `erek` command-line binary |

---

## Building & Quick Start

Requires only a stable Rust toolchain (`1.88+`, Edition 2024) and standard host linker (`cc`): `--no-default-features` compiles **zero C and zero C++ crates** across the entire workspace (`default` in `erek-cli` enables only the optional `mimalloc` allocator), and no ArkCompiler or Hermes C++ compiler, Git submodules, Ruby, `bindgen`, or `libclang` are needed at build time. Vendored C++17 differential oracles live in the excluded [`oracles/abc-cpp/`](oracles/abc-cpp/abc-cpp-oracle/README.md) workspace (`./scripts/test-local.sh oracle`).

```sh
cargo build --release -p erek-cli

# Inspect or disassemble an .abc/.hbc file or .hap/.app/.apk/.ipa package directly
./target/release/erek info app.hap
./target/release/erek dis app.apk -o index.android.hasm

# Decompile merged OpenHarmony or React Native Metro bundles into source trees
./target/release/erek decompile app.hap --split-modules --arkui -o out_ohos/
./target/release/erek decompile app.apk --split-modules -o out_rn/

# Run OpenHarmony, React Native, or hybrid RNOH cross-bridge taint analysis
./target/release/erek taint app.hap --all --link-modules --preset ohos --json
./target/release/erek taint app.apk --preset rn --json
./target/release/erek taint rnoh_app.hap --all --preset rnoh --json

# Optimize and rewrite .abc or .hbc (v84..v99 -> Hermes V1 v99) bytecode with verification
./target/release/erek rewrite input.abc --opt --check -o optimized.abc
./target/release/erek rewrite index.android.bundle --opt --check -o index.v99.hbc
```

---

## Testing & Documentation

Local verification runs natively with **zero Docker / OrbStack dependency**:

```sh
./scripts/test-local.sh quick      # Fast fmt + clippy + unit tests (<5s incremental)
./scripts/test-local.sh full       # Full L1 static gates + synthetic workspace suite (<15s)
./scripts/test-local.sh oracle     # Optional C++17 differential .abc oracle suite (oracles/abc-cpp)
./scripts/test-local.sh hbc-oracle # Live Hermes CLI (v84/v89/v96/v98/v99) + 7,706-fixture Dream & v99 Rewrite Gates
./scripts/test-local.sh all        # Full L1 + local offline corpus suites (.abc + .hbc)
```

Cross-OS builds (`6` 64-bit + `3` 32-bit targets), nightly Rust/C++ `ASan+UBSan` and `TSan` sanitizer gates, `llvm-cov` coverage, host-native Hermes CLI Dream Gates, and Docker-backed `ark_js_vm` / `es2abc` oracle comparisons run across the **`23`-job CI pipeline** (`.github/workflows/ci.yml`).

- [**Architecture & Design Index (`design/README.md`)**](design/README.md)
- [**Engineering Standards (`design/standards.md`)**](design/standards.md) & [**Design Decisions (`design/decisions.md`)**](design/decisions.md)
- [**Contributor & Agent Guide (`AGENTS.md`)**](AGENTS.md)

## License

Apache-2.0.
