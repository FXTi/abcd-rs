# Architecture Overview

`erek` is a 100% pure-Rust toolkit for inspecting, disassembling, assembling, optimizing, rewriting, analyzing, and decompiling **OpenHarmony / HarmonyOS NEXT ArkCompiler (`.abc`)** and **Meta Hermes / React Native (`.hbc`, `v84`–`v96`)** bytecode and mobile application packages (`.hap`, `.hsp`, `.app`, `.hqf`, `.apk`, `.aab`, `.ipa`, and hybrid RNOH packages), backed by isolated C++17 (`.abc`) and Hermes CLI (`.hbc`) differential oracle suites.

---

## 1. Layered Workspace Architecture

The default Cargo workspace comprises **18 pure-Rust crates** (`17` library/CLI crates + `erek-workspace` integration tests) organized around a strict one-way dependency ring separating `.abc`/`.hbc`/ZIP container codecs and OS/framework model packs (`erek-model-ohos`, `erek-model-rn`) from the engine-neutral semantic SSA IR and core analysis/decompile engines (with vendored C++17 `.abc` oracles isolated in the excluded `oracles/abc-cpp/` nested workspace):

```mermaid
flowchart TD
    CLI["erek-cli (erek binary)"]
    PKG["erek-pkg (.hap/.app/.apk/.aab/.ipa)"]
    MOD_OH["erek-model-ohos (OHOS/ArkUI/OhmUrl pack)"]
    MOD_RN["erek-model-rn (RN/Metro/TurboModule pack)"]
    DEC["erek-decompile (JS/TS + Split + DecompileExtension)"]
    TNT["erek-taint (IFDS + ECMA-262 summaries)"]
    ANA["erek-analysis (CFG / Dom / Builtins / IFDS / PTA)"]
    OPT["erek-opt (Peephole / SCCP / ADCE / CopyProp / Inline)"]
    ALFT["erek-abc-lift (File → IR)"]
    HLFT["erek-hbc-lift (HbcFile → IR)"]
    LCORE["erek-lift-core (CFG + Braun SSA + TryRegion core)"]
    ALWR["erek-abc-lower (IR → File)"]
    IR["erek-ir (97-op SSA IR + Verifier)"]
    AFIL["erek-abc-file (.abc decode / encode / pandasm)"]
    AISA["erek-abc-isa (.abc Bytecode codec)"]
    HFIL["erek-hbc-file (.hbc decode / HbcBuilder / .hasm)"]
    HISA["erek-hbc-isa (.hbc HbcOp v84–v96 codec)"]

    CLI --> PKG & AFIL & AISA & HFIL & HISA & IR & ALFT & HLFT & OPT & ALWR & ANA & TNT & DEC & MOD_OH & MOD_RN
    MOD_OH --> IR & ANA & TNT & DEC
    MOD_RN --> IR & ANA & TNT & DEC
    DEC --> IR & ANA
    TNT --> IR & ANA
    ANA --> IR
    OPT --> IR
    ALFT --> AFIL & IR & AISA & LCORE
    HLFT --> HFIL & IR & HISA & LCORE
    LCORE --> IR
    ALWR --> IR & AFIL & AISA
    AFIL --> AISA
    HFIL --> HISA
```

### Crate Responsibilities

| Crate | Role |
| :--- | :--- |
| `erek` | Top-level pure-Rust facade (`pkg`, `abc_isa`, `hbc_isa`, `ir`, wire-magic payload classification) |
| `erek-abc-isa` | Safe ArkCompiler `Bytecode` enum, modern (`9.0.0.0`–`24.0.0.0`) decoder/encoder, legacy (`0.0.0.2`) decoder, and entity operand metadata |
| `erek-abc-file` | Pure Safe Rust `.abc` `decode` & `ItemContainer` `encode`, lossless MUTF-8 `StringPool`, structural relocation, and `pandasm` `.pa` disassembler/assembler |
| `erek-hbc-isa` | Safe `139`-op Hermes `HbcOp` enum (`v84`–`v96`), `SwitchImm` `CodeSlice` jump-table codec, Fenwick encoder, and `56`-entry `HbcBuiltin` catalog |
| `erek-hbc-file` | Pure Safe Rust `.hbc` `decode` (`Strict`/`Forensic`), SLD/RegExp/`DebugInfo` decoders, FIPS 180-4 SHA-1 verifier, `HbcBuilder`, and `.hasm` disassembler |
| `oracles/abc-cpp` | Excluded C++17 differential oracle workspace (`erek-abc-isa-sys`, `erek-abc-file-sys`, `abc-cpp-oracle`) |
| `erek-pkg` | Pure-Rust, zero-C magic-byte unpacker for `.hap`, `.hsp`, `.app`, `.hqf`, `.apk`, `.aab`, `.ipa`, and hybrid RNOH packages |
| `erek-ir` | Frontend-neutral `97`-op SSA IR (`Module`, `Op`, `Effects`, `Ty`, `TryRegion`, `frame::FrameAbi`, `verify_module`) |
| `erek-lift-core` | Shared frontend-neutral bytecode CFG partitioner (`InsnControl::Switch`), iterative Braun `SsaBuilder`, lexical-augmented `TryRegion` dominators, and post-lift helpers |
| `erek-abc-lift` | `File → Module` converter: entity resolution, literal trees, ES module records, Braun SSA construction, and exception CFG |
| `erek-hbc-lift` | `HbcFile → Module` converter (`v84`–`v96`): `FrameAbi::HERMES_DEFAULT`, SLD literals, lexical environments, iterator/coroutine diamonds, and `DebugData` |
| `erek-opt` | `Module → Module` SSA passes: `Peephole`, `Sccp`, `Adce` + `CfgSimplify`, `CopyProp`, and opt-in intra-module `inline` |
| `erek-abc-lower` | `Module → File` converter: dominance-tree CSSA register allocation, parallel-copy cycle breaking, `acc`-as-cache `isel`, RPO layout, IC-slot sync, and per-method `u16` entity compaction |
| `erek-analysis` | Engine-neutral static analysis library: Semi-NCA dominators, ECMA-262 `builtins`, `ConstStringAnalysis`, IFDS solver, Rung `0`/`1`/`2` alias/PTA ladder, `CallGraph`, `ModuleLinkTable` (`SpecifierPolicy`), `EntryPlan` (`lifecycle`), and monomorphic `ReactiveModelIndex` |
| `erek-taint` | Engine-neutral access-path IFDS taint engine, ECMA-262 builtin & callback-gap summary library, prototype family resolver, `TaintPlatformModel` / `PlatformNameRules`, and monomorphic `ReactiveTaintIndex` |
| `erek-decompile` | Engine-neutral three-stage bytecode → JS/TS decompiler with async/generator folds, `SplitPathPolicy` + `ClassRole::ModuleRecord` `--split-modules` tree recovery, and `DecompileExtension` syntax-sugar hooks |
| `erek-model-ohos` | OpenHarmony / HarmonyOS NEXT model pack: `OhmUrl` (`OHOS_SPECIFIER_POLICY`), `UIAbility`/`ExtensionAbility` `plan_ohos_entry_model`, ArkUI V1/V2 `build_ohos_reactive_index`, `@ohos.*`/`@kit.*` `ohos_preset()`, and optional `decompile` `--arkui` `@Component struct` sugar |
| `erek-model-rn` | React Native / Metro model pack: `recover_metro_modules` (`__d`/`__r`), `RN_SPECIFIER_POLICY`, `synthesize_rn_harness`, `build_rn_reactive_index`, `rn_preset()`, and `RN_SPLIT_POLICY` |
| `erek-cli` | End-user `erek` CLI (`extract`, `info`, `dis`, `asm`, `decompile`, `rewrite`, `analyze`, `taint`) |

---

## 2. Primary Data-Flow Pipelines

- **Inspection & Extraction**: `.hap/.app/.apk/.aab/.ipa` → `erek-pkg` → `.abc` / `.hbc` → `erek-{abc,hbc}-file::decode` → `erek info`
- **Disassembly & Pandasm Round-Trip**: `.abc` → `pandasm::emit_file` (`erek dis`, `.pa`) ↔ `pandasm::parse_file` + `encode` (`erek asm`); `.hbc` → `disassemble_hbc` (`erek dis`, `.hasm`)
- **`.abc` Bytecode Rewriting**: `.abc` → `erek-abc-file::decode` → `erek-abc-lift::lift_file` → `erek-ir::verify_module` → `[erek-opt::optimize_module]` → `erek-abc-lower::rewrite_file` → `erek-abc-file::encode` (`erek rewrite`)
- **Static & Taint Analysis**: `.abc` / `.hbc` / container → `decode` → `lift_{file,hbc}` → `[recover_metro_modules | merge_ir_modules + synthesize_{ohos,rn}_harness]` → `erek-analysis` / `erek-taint::run_taint` (`erek analyze`, `erek taint --preset {ohos|rn}`)
- **Decompilation**: `.abc` / `.hbc` / container → `decode` → `lift_{file,hbc}` → `[recover_metro_modules]` → `erek-decompile::{decompile_module, decompile_module_split}` (`erek decompile [--ts] [--split-modules] [--arkui]`)

---

## 3. Supported Bytecode Format Versions

| Engine & Format Version | SDK / Origin | Status in `erek` |
| :--- | :--- | :--- |
| **ArkCompiler** `0.0.0.2` | OpenHarmony 3.2 / 4.0 pre-freeze (`ecma.*` prefixed ISA) | **Supported (Read / Lift / Analyze / Taint / Decompile)** via `erek-abc-isa::decode_legacy` + `erek-abc-lift` |
| **ArkCompiler** `9.0.0.0`–`24.0.0.0` | API 9–24 (`OpenHarmony-v7.0-Release` pin, incl. `20+ MB` `--merge-abc`) | **Full Support** (`decode`, `encode`, `dis`, `asm`, `lift`, `opt`, `lower`, `decompile`, `analyze`, `taint`) |
| **Meta Hermes** `v84`–`v96` | React Native `0.69`–`0.77` & RNOH Legacy Hermes `.hbc` (`v84`, `v85`, `v89`, `v90`, `v93`, `v94`, `v95`, `v96`) | **Supported (`#110`: Read / `.hasm` Dis / Lift / Opt / Decompile / Split / Analyze / Taint)**; `.hbc` writer & `erek-hbc-lower` planned in Stage 3 (`#111`) |
| **Meta Hermes V1** `v98`–`v99` | React Native `0.78+` / Static Hermes V1 | **Planned (`#111`)** — V1 ISA/container reader, `v99`-pinned `.hbc` writer + `erek-hbc-lower`, and `erek-model-rnoh` (`.hbc ↔ .abc`) |
| **ArkCompiler** `0.1.0.7` (`STATIC`) | ArkTS 1.2 (`ets2panda` statically typed bytecode) | **Planned (`#36`)** — static ISA/container decoding, static IR calling convention (`H = 0`) & typed ops, analysis, and decompilation |
