# `erek` Architecture & Design Documentation

Authoritative architecture specifications, engineering standards, and design decisions for the `erek` ArkCompiler (`.abc`) & Meta Hermes (`.hbc`) bytecode toolkit.

> **Repository Documentation Rule**: `design/` contains **only** active as-built specifications and binding engineering guidance. Historical investigation logs, benchmark comparisons, and debugging narratives live in GitHub Issues and Commit Messages.

---

## Governance & Engineering Rules

- [**Project Engineering Standards (`standards.md`)**](standards.md) — Layering ring, zero input-depth recursion, linear scaling, bit-exact determinism, error honesty, C++ FFI firewall bounds, and zero-Docker local testing.
- [**Architecture Decisions & `N*` Registry (`decisions.md`)**](decisions.md) — Canonical `ADR-01`–`ADR-26` rulings, quick lookup for `N*` source-comment tags, and retired legacy rulings.
- [**Agent & Contributor Guide (`../AGENTS.md`)**](../AGENTS.md) — Crate ownership table, multi-agent Git coordination, and `./scripts/test-local.sh` commands.

## Architecture & Subsystem Specifications

- [**Architecture Overview (`overview.md`)**](overview.md) — 19-crate dependency graph (`18` library/CLI crates + `erek-workspace`), dual-pillar `.abc` + `.hbc` + `RNOH` pipeline data flow, and supported bytecode format versions (`.abc` `0.0.0.2`, `9.0.0.0`–`24.0.0.0`, static `0.1.0.7`, and Hermes `.hbc` `v84`–`v99`).
- [**Roadmap (`roadmap.md`)**](roadmap.md) — Shipped foundation (including the completed `#106`–`#111` Dual-Pillar Zero-C++ + Hermes `v84`–`v99` + RNOH evolution) and active ArkCompiler deep-water milestones (`#35`, `#36`, `#70`).
- [**ISA & Bytecode Layer (`isa.md`)**](isa.md) & [**ISA Compatibility (`isa-compat.md`)**](isa-compat.md) — Vendored `isa.yaml` & `vendor/hermes/` (`v84`–`v99`) codegen, typed `Bytecode` / `HbcOp` stream codecs, entity relocation, and version compatibility.
- [**`.abc` & `.hbc` File Format Layer (`file-format.md`)**](file-format.md) — `File` container model (`erek-abc-file`), dual-bucket MUTF-8 strings, nested literal/module/annotation relocation, `pandasm` `.pa` disassembler/assembler, and symmetric Hermes `.hbc` (`v84`–`v99`, `erek-hbc-file`) reader, `v99` `HbcBuilder` writer, and `.hasm` conventions (`ADR-26` §2).
- [**Mobile Package Containers (`hap-container.md`)**](hap-container.md) — Pure-Rust `.hap` / `.hsp` / `.app` / `.hqf` / `.apk` / `.aab` / `.ipa` & hybrid RNOH ZIP unpacker (`erek-pkg`), magic-byte sniffing, signing-block tolerance, and multi-module discovery.
- [**SSA IR & Lift/Opt/Lower Pipeline (`ir.md`)**](ir.md) — Self-contained `97`-op SSA IR (`erek-ir`, including `ssa_build` CFG + Braun SSA construction and `regalloc` dominance-tree CSSA coloring), `.abc` & `.hbc` lifters (`erek-abc-lift`, `erek-hbc-lift`), `Effects`-driven optimization passes (`erek-opt`), and `.abc` & `v99` `.hbc` lowerers (`erek-abc-lower`, `erek-hbc-lower`).
- [**Static Analysis & Taint Engine (`analysis.md`)**](analysis.md) — Engine-neutral Semi-NCA dominators, ECMA-262 builtin facts, IFDS solver, Rung `0`/`1`/`2` alias & `k=1` PTA ladder, cross-module linking (`erek-analysis`), access-path taint engine (`erek-taint`), and OpenHarmony (`erek-model-ohos`), React Native (`erek-model-rn`), & RNOH cross-bridge (`erek-model-rnoh`) domain model packs.
- [**Decompiler (`decompile.md`)**](decompile.md) — Three-stage JS/TS decompiler (`erek-decompile`), generator/`async`/`for await` state-machine folds, `SplitPathPolicy` + `ClassRole::ModuleRecord` `--split-modules` bundle recovery, and pluggable `DecompileExtension` `--arkui` `@Component struct` sugar (`erek-model-ohos`).
- [**Command-Line Interface (`cli.md`)**](cli.md) — Unified `erek` binary (`erek-cli`), magic-byte container auto-detection, exit codes, TOML taint configuration, and allocator policy.
- [**CI & Verification Architecture (`ci.md`)**](ci.md) — `23`-job GitHub Actions pipeline, self-cleaning divergence ledgers, and local zero-Docker verification.
- [**Vendor Snapshot Maintenance (`vendor-sync.md`)**](vendor-sync.md) — Managing `vendor/arkcompiler_runtime_core/`, `vendor/hermes/`, `vendor/UPSTREAM.toml`, `scripts/vendor-gen.py`, and `scripts/hermes_codegen.py`.
