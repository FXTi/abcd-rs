# EREK

[![CI](https://github.com/erek-rs/erek/actions/workflows/ci.yml/badge.svg)](https://github.com/erek-rs/erek/actions/workflows/ci.yml)
[![codecov](https://codecov.io/github/erek-rs/erek/graph/badge.svg)](https://codecov.io/github/erek-rs/erek)

A high-performance Rust toolkit for inspecting, disassembling, assembling, optimizing, rewriting, statically analyzing, and decompiling OpenHarmony / HarmonyOS NEXT ArkCompiler (`.abc`) bytecode and application packages (`.hap`, `.hsp`, `.app`, `.hqf`).

---

## Features

- **Container & `.abc` Codec (`erek-pkg`, `erek-abc-file`, `erek-abc-isa`)**:
  - 100% pure Safe Rust readers **and** writers (`#![forbid(unsafe_code)]`, zero C/C++ dependencies) for `.hap`/`.hsp`/`.app`/`.hqf` packages and `.abc` containers (`60B` dynamic `0.0.0.2`/`0.0.0.3`/`9.0.0.0`–`24.0.0.0` + `64B`/`72B` static `0.0.0.5`/`0.0.0.6`/`0.1.0.7`), with zero-copy `Arc<[u8]>` `MethodCode::Span`, `DecodeMode::{Strict, Forensic}`, deterministic pure-Rust `Builder` / `encode` (byte-identical to upstream `ItemContainer`), and isolated C++17 differential oracles (`oracles/abc-cpp/`).
  - Byte-identical `.pa` disassembler (`erek dis`, `5,517/5,517` vs. upstream `ark_disasm`) and semantic `.pa` assembler (`erek asm`).
- **Frontend-Neutral `97`-Op SSA IR & Rewriter (`erek-ir`, `erek-abc-lift`, `erek-opt`, `erek-abc-lower`)**:
  - Flat-arena `SymbolTable` & `HashTable`-backed `ConstPool`, bit-identical parallel Braun SSA lifting, `Effects`-driven optimization (`Peephole`, `SCCP`, `ADCE` + `CfgSimplify`, `CopyProp`, intra-module `inline`), Hack–Grund–Goos dominance-tree SSA coloring + Boissinot CSSA coalescing, streaming batched `rewrite_file_owned`, and per-method `u16` entity compaction.
- **Interprocedural Static & Taint Analysis (`erek-analysis`, `erek-taint`, `erek-model-ohos`)**:
  - Engine-neutral iterative Semi-NCA dominators, ECMA-262 builtin fact registry, cursor-driven IFDS tabulation with shared `IfdsResult` CSR, `3`-rung alias & `k=1` whole-module pointer analysis (`PTA`) with sparse `Rung2Tables` and monomorphic `ReactiveModelIndex` / `ReactiveTaintIndex` tables, paired with pluggable OpenHarmony (`erek-model-ohos`) `OhmUrl`/OHPM linking, `UIAbility` / ArkUI steady-state `while (*)` lifecycle synthesis, and curated `@ohos.*` / `@kit.*` security rules.
- **JS / TS & ArkUI Decompiler (`erek-decompile`, `erek-model-ohos/decompile`)**:
  - Three-stage expression, control-flow, and state-machine (`function*`, `async`, `async*`, `yield*`, `for await..of`) recovery (`1,149/1,149` corpus dream gate, `2,680/2,685` `test262` dream gate) with deduplicated instruction-weight batching, `--split-modules` multi-file bundle recovery (`SplitPathPolicy`), and pluggable `--arkui` `@Component struct` reconstruction (`DecompileExtension`).

---

## Workspace Crates

| Crate | Description |
| :--- | :--- |
| [`erek`](erek/README.md) | Top-level Rust facade re-exporting `pkg`, `abc_isa`, `ir`, and wire-magic payload classification |
| [`erek-abc-isa`](erek-abc-isa/README.md) | Pure-Rust `Bytecode` enum, modern & legacy `0.0.0.2` decoders, Fenwick encoder, relocation, and `Version` |
| [`erek-abc-file`](erek-abc-file/README.md) | Pure-Rust zero-copy `.abc` reader (`Strict`/`Forensic`), deterministic `Builder` / `encode` writer, flat-arena `StringPool`, and `pandasm` `.pa` layer |
| [`erek-pkg`](erek-pkg/README.md) | Pure-Rust `.hap` / `.hsp` / `.app` / `.hqf` container & manifest reader |
| [`erek-ir`](erek-ir/README.md) | Frontend-neutral `97`-op SSA IR, Semi-NCA `DomTree`, `Effects`, `Ty`, `FrameAbi`, and verifier |
| [`erek-abc-lift`](erek-abc-lift/README.md) | `erek_abc_file::File` → `erek_ir::Module` lifter |
| [`erek-opt`](erek-opt/README.md) | SSA optimization passes (`Peephole`, `SCCP`, `ADCE`, `CopyProp`, `inline`) |
| [`erek-abc-lower`](erek-abc-lower/README.md) | `erek_ir::Module` → `erek_abc_file::File` dominance-tree CSSA register allocator & bytecode lowerer |
| [`erek-analysis`](erek-analysis/README.md) | Engine-neutral IFDS solver, ECMA-262 builtin facts, Rung `0`–`2` alias/PTA, call graph, `ModuleLinkTable` (`SpecifierPolicy`), `EntryPlan`, and `ReactiveModelIndex` |
| [`erek-taint`](erek-taint/README.md) | Engine-neutral access-path IFDS taint analyzer, ECMA-262 callback-gap summaries, `TaintPlatformModel`, and `ReactiveTaintIndex` |
| [`erek-decompile`](erek-decompile/README.md) | Engine-neutral bytecode → JS/TS decompiler (Ramsey labeled-block structuring, `SplitPathPolicy`, `DecompileExtension`) |
| [`erek-model-ohos`](erek-model-ohos/README.md) | OpenHarmony / HarmonyOS NEXT domain pack: `OhmUrl`/OHPM policy, `UIAbility` lifecycle harness, ArkUI V1/V2 reactive model, `ohos` taint preset, and optional `--arkui` decompile sugar |
| [`erek-cli`](erek-cli/README.md) | Unified `erek` command-line binary |

---

## Building & Quick Start

Requires only a stable Rust toolchain (`1.88+`, Edition 2024) and standard host linker (`cc`): `--no-default-features` compiles **zero C and zero C++ crates** across the entire workspace (`default` in `erek-cli` enables only the optional `mimalloc` allocator), and no ArkCompiler C++17 compiler, Git submodules, Ruby, `bindgen`, or `libclang` are needed at build time. Vendored C++17 differential oracles live in the excluded [`oracles/abc-cpp/`](oracles/abc-cpp/abc-cpp-oracle/README.md) workspace (`./scripts/test-local.sh oracle`).

```sh
cargo build --release -p erek-cli

# Inspect or disassemble an .abc file or .hap/.app package directly
./target/release/erek info app.hap
./target/release/erek dis app.hap --module entry -o entry.pa

# Decompile a merged bundle into a source tree with ArkUI @Component sugar
./target/release/erek decompile app.hap --split-modules --arkui -o out_src/

# Run cross-module OpenHarmony taint analysis
./target/release/erek taint app.hap --all --link-modules --preset ohos --json

# Optimize and rewrite bytecode with post-encode verification
./target/release/erek rewrite input.abc --opt --check -o optimized.abc
```

---

## Testing & Documentation

Local verification runs natively with **zero Docker / OrbStack dependency**:

```sh
./scripts/test-local.sh quick    # Fast fmt + clippy + unit tests (<5s incremental)
./scripts/test-local.sh full     # Full L1 static gates + synthetic workspace suite (<15s)
./scripts/test-local.sh oracle   # Optional C++17 differential oracle suite (oracles/abc-cpp)
./scripts/test-local.sh all      # Full L1 + local corpus suites when exports/ is present
```

Cross-OS builds (`6` 64-bit + `3` 32-bit targets), nightly Rust/C++ `ASan+UBSan` and `TSan` sanitizer gates, `llvm-cov` coverage, and Docker-backed `ark_js_vm` / `es2abc` oracle comparisons run across the **`22`-job CI pipeline** (`.github/workflows/ci.yml`).

- [**Architecture & Design Index (`design/README.md`)**](design/README.md)
- [**Engineering Standards (`design/standards.md`)**](design/standards.md) & [**Design Decisions (`design/decisions.md`)**](design/decisions.md)
- [**Contributor & Agent Guide (`AGENTS.md`)**](AGENTS.md)

## License

Apache-2.0.
