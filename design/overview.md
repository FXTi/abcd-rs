# Architecture Overview

`erek` is a 100% pure-Rust toolkit for inspecting, disassembling, assembling, optimizing, rewriting, analyzing, and decompiling OpenHarmony / HarmonyOS NEXT ArkCompiler (`.abc`) bytecode and application packages (`.hap`, `.hsp`, `.app`, `.hqf`), backed by an isolated C++17 differential oracle suite (`oracles/abc-cpp/`).

---

## 1. Layered Workspace Architecture

The default Cargo workspace comprises **13 pure-Rust crates** organized around a strict one-way dependency ring separating `.abc`/ISA container details and OS/framework model packs (`erek-model-ohos`) from the engine-neutral semantic SSA IR and core analysis/decompile engines (with vendored C++17 differential oracles isolated in the excluded `oracles/abc-cpp/` nested workspace):

```mermaid
flowchart TD
    CLI["erek-cli (erek binary)"]
    HAP["erek-pkg (.hap/.hsp/.app/.hqf)"]
    MOD["erek-model-ohos (OHOS/ArkUI/OhmUrl pack)"]
    DEC["erek-decompile (JS/TS + DecompileExtension)"]
    TNT["erek-taint (IFDS + ECMA-262 summaries)"]
    ANA["erek-analysis (CFG / Dom / Builtins / IFDS / PTA)"]
    OPT["erek-opt (Peephole / SCCP / ADCE / CopyProp / Inline)"]
    LFT["erek-abc-lift (File → IR)"]
    LWR["erek-abc-lower (IR → File)"]
    IR["erek-ir (97-op SSA IR + Verifier)"]
    FIL["erek-abc-file (.abc decode / encode / pandasm)"]
    ISA["erek-abc-isa (Bytecode decode / encode / legacy 0.0.0.2)"]

    CLI --> HAP & FIL & ISA & IR & LFT & OPT & LWR & ANA & TNT & DEC & MOD
    MOD --> IR & ANA & TNT & DEC
    DEC --> IR & ANA
    TNT --> IR & ANA
    ANA --> IR
    OPT --> IR
    LFT --> FIL & IR & ISA
    LWR --> IR & FIL & ISA
    FIL --> ISA
```

### Crate Responsibilities

| Crate | Role |
| :--- | :--- |
| `erek` | Top-level pure-Rust facade (`pkg`, `abc_isa`, `ir`, wire-magic payload classification) |
| `erek-abc-isa` | Safe `Bytecode` enum, modern (`9.0.0.0`–`24.0.0.0`) decoder/encoder, legacy (`0.0.0.2`) decoder, and entity operand metadata |
| `erek-abc-file` | Pure Safe Rust `.abc` `decode` & `ItemContainer` `encode`, lossless MUTF-8 `StringPool`, structural relocation, and `pandasm` `.pa` disassembler/assembler |
| `oracles/abc-cpp` | Excluded C++17 differential oracle workspace (`erek-abc-isa-sys`, `erek-abc-file-sys`, `abc-cpp-oracle`) |
| `erek-pkg` | Pure-Rust, zero-C reader for `.hap`, `.hsp`, `.app`, and `.hqf` OpenHarmony packages |
| `erek-ir` | Frontend-neutral `97`-op SSA IR (`Module`, `Op`, `Effects`, `Ty`, `TryRegion`, `frame::FrameAbi`, `verify_module`) |
| `erek-abc-lift` | `File → Module` converter: entity resolution, literal trees, ES module records, Braun SSA construction, and exception CFG |
| `erek-opt` | `Module → Module` SSA passes: `Peephole`, `Sccp`, `Adce` + `CfgSimplify`, `CopyProp`, and opt-in intra-module `inline` |
| `erek-abc-lower` | `Module → File` converter: dominance-tree CSSA register allocation, parallel-copy cycle breaking, `acc`-as-cache `isel`, RPO layout, IC-slot sync, and per-method `u16` entity compaction |
| `erek-analysis` | Engine-neutral static analysis library: Semi-NCA dominators, ECMA-262 `builtins`, `ConstStringAnalysis`, IFDS solver, Rung `0`/`1`/`2` alias/PTA ladder, `CallGraph`, `ModuleLinkTable` (`SpecifierPolicy`), `EntryPlan` (`lifecycle`), and monomorphic `ReactiveModelIndex` |
| `erek-taint` | Engine-neutral access-path IFDS taint engine, ECMA-262 builtin & callback-gap summary library, prototype family resolver, `TaintPlatformModel` / `PlatformNameRules`, and monomorphic `ReactiveTaintIndex` |
| `erek-decompile` | Engine-neutral three-stage bytecode → JS/TS decompiler with async/generator folds, `SplitPathPolicy` `--split-modules` tree recovery, and `DecompileExtension` syntax-sugar hooks |
| `erek-model-ohos` | OpenHarmony / HarmonyOS NEXT model pack: `OhmUrl` (`OHOS_SPECIFIER_POLICY`), `UIAbility`/`ExtensionAbility` `plan_ohos_entry_model`, ArkUI V1/V2 `build_ohos_reactive_index`, `@ohos.*`/`@kit.*` `ohos_preset()`, and optional `decompile` `--arkui` `@Component struct` sugar |
| `erek-cli` | End-user `erek` CLI (`extract`, `info`, `dis`, `asm`, `decompile`, `rewrite`, `analyze`, `taint`) |

---

## 2. Primary Data-Flow Pipelines

- **Inspection & Extraction**: `.hap/.hsp/.app` → `erek-pkg` → `.abc` → `erek-abc-file::decode` → `erek info`
- **Pandasm Round-Trip**: `.abc` → `erek-abc-file::decode` → `pandasm::emit_file` (`erek dis`, byte-identical to `ark_disasm`) → `pandasm::parse_file` + `erek-abc-file::encode` (`erek asm`)
- **Bytecode Rewriting**: `.abc` → `erek-abc-file::decode` → `erek-abc-lift::lift_file` → `erek-ir::verify_module` → `[erek-opt::optimize_module]` → `erek-abc-lower::rewrite_file` → `erek-abc-file::encode` (`erek rewrite`)
- **Static & Taint Analysis**: `.abc` / `.hap` → `decode` → `lift_file` → `[merge_ir_modules + synthesize_ohos_harness]` → `erek-analysis` / `erek-taint::run_taint` (`erek analyze`, `erek taint`)
- **Decompilation**: `.abc` / `.hap` → `decode` → `lift_file` → `erek-decompile::{decompile_module, decompile_module_split}` (`erek decompile [--ts] [--split-modules] [--arkui]`)

---

## 3. Supported Bytecode Format Versions

| Format Version | SDK / Origin | Status in `erek` |
| :--- | :--- | :--- |
| `0.0.0.2` | OpenHarmony 3.2 / 4.0 pre-freeze (`ecma.*` prefixed ISA) | **Supported (Read / Lift / Analyze / Taint / Decompile)** via `erek-abc-isa::decode_legacy` + `erek-abc-lift`; raw `0.0.0.2` binary emission is unsupported by upstream `libpandafile` writer |
| `9.0.0.0` | API 9 (HarmonyOS 3.1 / OpenHarmony 3.2 Release) | **Full Support** (`decode`, `encode`, `dis`, `asm`, `lift`, `opt`, `lower`, `decompile`, `analyze`, `taint`) |
| `11.0.2.0` | API 11 (HarmonyOS 4.x / OpenHarmony 4.1) | **Full Support** |
| `12.0.2.0` / `12.0.6.0` | API 12 (HarmonyOS NEXT 5.0 / OpenHarmony 5.0) | **Full Support** (including `20+ MB` commercial `--merge-abc` bundles) |
| `13.0.1.0` | API 13 (OpenHarmony 5.1) | **Full Support** |
| `24.0.0.0` | API 14–24 (`OpenHarmony-v7.0-Release` pin) | **Full Support** |
| `0.1.0.7` (`STATIC`) | ArkTS 1.2 (`ets2panda` statically typed bytecode) | **Planned (`#36`)** — static ISA/container decoding, static IR calling convention (`H = 0`) & typed ops, analysis, and decompilation |
