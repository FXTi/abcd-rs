# `erek` Architecture & Design Documentation

Authoritative architecture specifications, engineering standards, and design decisions for the `erek` ArkCompiler bytecode toolkit.

> **Repository Documentation Rule**: `design/` contains **only** active as-built specifications and binding engineering guidance. Historical investigation logs, benchmark comparisons, and debugging narratives live in GitHub Issues and Commit Messages.

---

## Governance & Engineering Rules

- [**Project Engineering Standards (`standards.md`)**](standards.md) — Layering ring, zero input-depth recursion, linear scaling, bit-exact determinism, error honesty, C++ FFI firewall bounds, and zero-Docker local testing.
- [**Architecture Decisions & `N*` Registry (`decisions.md`)**](decisions.md) — Canonical `ADR-01`–`ADR-26` rulings, quick lookup for `N*` source-comment tags, and retired legacy rulings.
- [**Agent & Contributor Guide (`../AGENTS.md`)**](../AGENTS.md) — Crate ownership table, multi-agent Git coordination, and `./scripts/test-local.sh` commands.

## Architecture & Subsystem Specifications

- [**Architecture Overview (`overview.md`)**](overview.md) — 13-crate dependency graph, pipeline data flow, and supported `.abc` format versions (`0.0.0.2`, `9.0.0.0`–`24.0.0.0`, and static ArkTS 1.2 `0.1.0.7`).
- [**Roadmap (`roadmap.md`)**](roadmap.md) — Shipped capabilities, active ArkCompiler milestones (`#35`, `#36`, `#70`), and the dual-pillar Zero-C++ + Hermes (`.hbc`) / RNOH evolution (`#106`–`#111`).
- [**ISA & Bytecode Layer (`isa.md`)**](isa.md) & [**ISA Compatibility (`isa-compat.md`)**](isa-compat.md) — Vendored `isa.yaml` codegen, typed `Bytecode` stream codec, entity relocation, and legacy `0.0.0.2` / static `0.1.0.7` version handling.
- [**`.abc` File Format Layer (`file-format.md`)**](file-format.md) — `libpandafile` FFI bridge (`erek-abc-file-sys`), `File` container model (`erek-abc-file`), dual-bucket MUTF-8 strings, nested literal/module/annotation relocation, and `pandasm` `.pa` text disassembler/assembler.
- [**OpenHarmony Containers (`hap-container.md`)**](hap-container.md) — Pure-Rust `.hap` / `.hsp` / `.app` / `.hqf` ZIP reader (`erek-pkg`), signing-block tolerance, and multi-module discovery.
- [**SSA IR & Lift/Opt/Lower Pipeline (`ir.md`)**](ir.md) — Frontend-neutral `97`-op SSA IR (`erek-ir`), Braun SSA lifter (`erek-abc-lift`), `Effects`-driven optimization passes (`erek-opt`), and dominance-tree CSSA register allocation + `acc`-as-cache lowering (`erek-abc-lower`).
- [**Static Analysis & Taint Engine (`analysis.md`)**](analysis.md) — Engine-neutral Semi-NCA dominators, ECMA-262 builtin facts, IFDS solver, Rung `0`/`1`/`2` alias & `k=1` PTA ladder, cross-module ES linking (`erek-analysis`), access-path taint engine (`erek-taint`), and OpenHarmony domain model pack (`erek-model-ohos`).
- [**Decompiler (`decompile.md`)**](decompile.md) — Three-stage JS/TS decompiler (`erek-decompile`), generator/`async`/`for await` state-machine folds, `SplitPathPolicy` `--split-modules` bundle recovery, and pluggable `DecompileExtension` `--arkui` `@Component struct` sugar (`erek-model-ohos`).
- [**Command-Line Interface (`cli.md`)**](cli.md) — Unified `erek` binary (`erek-cli`), container auto-detection, exit codes, TOML taint configuration, and allocator policy.
- [**CI & Verification Architecture (`ci.md`)**](ci.md) — `22`-job GitHub Actions pipeline, self-cleaning divergence ledgers, and local zero-Docker verification.
- [**Vendor Snapshot Maintenance (`vendor-sync.md`)**](vendor-sync.md) — Managing `vendor/arkcompiler_runtime_core/`, `vendor/UPSTREAM.toml`, and `scripts/vendor-gen.py`.
