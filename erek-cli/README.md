# erek-cli

Unified command-line interface (`erek`) for the `erek` ArkCompiler (`.abc`) and Meta Hermes / React Native (`.hbc`) bytecode toolkit.

## 1. Purpose & Input Contract

`erek-cli` is a thin orchestration binary sitting atop `erek-pkg`, `erek-abc-file`, `erek-hbc-file`, `erek-abc-lift`, `erek-hbc-lift`, `erek-opt`, `erek-abc-lower`, `erek-hbc-lower`, `erek-analysis`, `erek-taint`, `erek-decompile`, `erek-model-ohos`, `erek-model-rn`, and `erek-model-rnoh`:

- **Magic-byte format sniffing & zero-copy `Arc<[u8]>` loading ([`src/input.rs`](src/input.rs), [`src/hbc_bridge.rs`](src/hbc_bridge.rs))**: every bytecode-consuming subcommand (`info`, `dis`, `decompile`, `rewrite`, `analyze`, `taint`) accepts standalone `.abc` (`PANDA\0\0\0`) and `.hbc` (`v84`–`v99`, even under `.bundle`/`.jsbundle`/`.js` filenames) payloads alongside OpenHarmony (`.hap`, `.hsp`, `.app`, `.hqf`), Android (`.apk`, `.aab`), iOS (`.ipa`), and RNOH hybrid `.hap` (`ets/modules.abc` + `resources/rawfile/bundle.harmony.js`) ZIP containers (`PK\x03\x04` / `PK\x05\x06`). Inflated and nested entries convert to `InputModule.abc: Arc<[u8]>` (`InputModule::payload()`) in `O(1)` via `erek_pkg::EntryData::into_arc` and drop the raw backing buffer immediately once decoding/lifting completes.
- **Explicit multi-module disambiguation**: single-module archives (`.hap`, `.hsp`, `.apk`, `.aab`, `.ipa`) run directly; multi-module `.app` bundles, multi-bundle Android archives, and RNOH hybrid `.hap`s never pick an arbitrary module silently and require `--module <NAME>` or `--all` (for example, an RNOH hybrid `.hap` yields `entry` for `ets/modules.abc` and `entry__bundle.harmony` for `resources/rawfile/bundle.harmony.js`).
- **Path-traversal & Windows device containment**: container-supplied module names and `--split-modules` paths are sanitized deterministically into inert portable path segments, rejecting traversal segments, backslashes, control/Windows-forbidden chars, trailing dots/spaces, and Windows reserved device stems (`CON`, `AUX`, `COM0`..`COM9`, `LPT0`..`LPT9`, `CONIN$`, `CONOUT$`).

## 2. Global Flags & Subcommand Reference

Global flags accepted before or after any subcommand:

- `-j <N>` / `--jobs <N>`: configure the dedicated host-owned `rayon::ThreadPool` (`8 MiB` worker stacks; `--jobs 0` exits `1`).
- `--timings`: emit concise per-phase wall-clock timings (`decode`, `lift`, `dis`/`decompile`/`rewrite`/`analyze`/`taint`) strictly to `stderr` while keeping `stdout` byte-identical.
- `--forensic`: best-effort forensic `.abc` and `.hbc` recovery (`DecodeMode::Forensic` on `dis`, `decompile`, `analyze`, `taint`), emitting structured `warning:` diagnostics to `stderr` and recovering healthy functions past corrupted checksums/SHA-1 footers, debug tables, or damaged bodies; rejected with exit code `1` on writer/strict subcommands (`extract`, `info`, `asm`, `rewrite`).

| Subcommand | Synopsis | Pipeline & Key Flags |
|------------|----------|----------------------|
| `extract` | `erek extract <container> [-o <dir>] [--force]` | Unpacks `<module>.abc` or `<module>.hbc` (plus `<module>.module.json` when present) from `.hap`/`.hsp`/`.app`/`.hqf`/`.apk`/`.aab`/`.ipa`; preflight-rejects existing targets without `--force`. |
| `info` | `erek info [--verify] [--json] [--module <name> \| --all] <input>` | Reports header version (`M.m.p.b` or `hbc-v84`..`hbc-v99`), file type (`dynamic`/`static`/`invalid`/`hermes`), checksum / `footer_sha1`, entity & `hbc` table counts (including V1 `v98_variant`, `obj_shape_tables`, and `string_switch_imms`), and optional full decode + SHA-1/instruction verification (`--verify`). |
| `dis` | `erek dis [-o <path>] [--forensic] [--module <name> \| --all] <input>` | Disassembles `.abc` to pandasm `.pa` raw bytes (`ADR-11`, byte-identical to `ark_disasm`) and `.hbc` (`v84`–`v99`) to deterministic `hbcdump`-style `.hasm` text (`--all -o <dir>` writes `<module>.pa` / `<module>.hasm`). |
| `asm` | `erek asm [-o <out.abc>] [--version <M.m.p.b>] [--check] <input.pa>` | Assembles pandasm `.pa` text into `.abc` with optional format version override and `--check` re-decode self-check. |
| `decompile` | `erek decompile [-o <path>] [--split-modules] [--arkui] [--ts] [--line-anchors] [--call-entry] [--forensic] [--module <name> \| --all] <input>` | Decompiles pre-opt SSA IR to JS/TS, reconstructing both `--merge-abc` (`OHOS_SPLIT_POLICY`) and React Native Metro `__d`/`_$$_REQUIRE`/`__r` `.hbc` (`recover_metro_modules` + `RN_SPLIT_POLICY`) multi-file source trees under `--split-modules`, plus OpenHarmony ArkUI `@Component struct` views (`--arkui`, `.abc` only). |
| `rewrite` | `erek rewrite [-o <path>] [--opt] [--check] [--module <name> \| --all] <input>` | Rewrites `.abc` through `decode_lazy → lift → verify → [opt] → rewrite_file_owned → encode` and `.hbc` (`v84`–`v99`) into Hermes V1 `v99` through `decode → lift → verify → [opt] → lower_to_hbc_v99` (`--all -o <dir>` emits `<module>.abc` / `<module>.hbc`) with optional `--opt` passes and `--check` self-verification. |
| `analyze` | `erek analyze [--callgraph] [--dominators] [--pta] [--alias-rung <0\|1\|2>] [--pta-budget <steps>] [--forensic] [--json] [--module <name> \| --all] <input>` | Emits IR arena summaries, call-graph resolution histograms, Metro module recovery + `OHOS_*` / `RN_*` reactive & specifier linking, adaptive Rung-2 pointer-analysis telemetry (`--pta` / `--pta-budget`), per-site targets (`--callgraph`), and RPO immediate-dominator trees (`--dominators`). |
| `taint` | `erek taint [--preset ohos\|rn\|rnoh] [--config <taint.toml>] [--link-modules] [--alias-rung <0\|1\|2>] [--pta-budget <steps>] [--ifds-budget <steps>] [--forensic] [--json] [--module <name> \| --all] <input>` | Runs zero-clone interprocedural IFDS taint analysis (`PreparedModule::owned` + `run_taint_prepared`) with built-in OpenHarmony (`--preset ohos`), React Native / Metro (`--preset rn`), and hybrid RNOH cross-bridge (`--preset rnoh`, linking `ets/*.abc` ↔ `resources/rawfile/*.hbc`) platform models, custom TOML configs (`--config`), budget controls, and cross-module linking (`--link-modules`). |

## 3. Exit Codes, Stdio Discipline & Global Allocator

Full specification in [`../design/cli.md`](../design/cli.md), [`../design/standards.md`](../design/standards.md), and [`../design/decisions.md`](../design/decisions.md):

- **`0` — Success**: primary artifacts (`.pa`, `.hasm`, `.js`/`.ts`/`.ets`, `.abc`, `.hbc`, aligned text, or `--json` object/array) are written strictly to `stdout` or `-o <path>` with zero diagnostic chatter on `stdout` (`BrokenPipe` on `stdout` exits `0` cleanly; `--timings` and `--forensic` diagnostics go exclusively to `stderr`).
- **`1` — User / Invocation Error**: invalid CLI flags (`clap` parse errors remapped from `2` to `1`, `--jobs 0`, `--forensic` on unsupported subcommands, `--arkui` on `.hbc`, conflicting `--pta` / `--pta-budget` with `--alias-rung < 2`, or unsupported `asm --version`), unreadable inputs, undisambiguated multi-module containers, existing `extract` targets without `--force`, unparseable `.pa` text, or invalid `taint.toml` / `--preset` arguments (`stderr`).
- **`2` — Tool / Processing Error**: corrupt `.abc`/`.hbc`/ZIP inputs (in strict mode), delta-form Hermes bytecode (`~HBC_MAGIC`), `decode`/`lift`/`verify`/`lower`/`encode` failures, I/O write errors, or `--verify`/`--check` failures (`stderr`; writer commands are all-or-nothing and never emit partial files).
- **Binary-only `mimalloc` (`ADR-12`)**: `erek-cli` ([`src/main.rs`](src/main.rs)) is the **only** crate in the workspace that sets `#[global_allocator]` (`mimalloc::MiMalloc`), gated behind the default-enabled `mimalloc` Cargo feature so `--no-default-features` builds with the system allocator and zero C/C++ toolchain dependencies.

## 4. Quick Start & `taint.toml` Schema

```sh
# Inspect and verify an Android React Native .apk, iOS .ipa, or OpenHarmony .app as JSON
erek info --verify --json app-release.apk
erek info --all --verify --json hybrid-rnoh.hap

# Reconstruct a React Native Metro .hbc bundle (inside an .apk) into multi-file JS sources
erek -j 8 --timings decompile app-release.apk --split-modules -o out_rn_src/

# Disassemble both .abc (.pa) and .hbc (.hasm) payloads of an RNOH hybrid .hap
erek dis hybrid-rnoh.hap --all -o out_dis/

# Rewrite Legacy/V1 .hbc into Hermes V1 v99 or rewrite both payloads of an RNOH hybrid .hap
erek rewrite app-release.apk --opt --check -o index.android.v99.hbc
erek rewrite hybrid-rnoh.hap --all --opt --check -o out_rewritten/

# Run React Native, OpenHarmony, or hybrid RNOH cross-bridge taint analysis
erek taint app-release.apk --preset rn --json
erek taint bundle.app --all --link-modules --preset ohos --json
erek taint hybrid-rnoh.hap --all --preset rnoh --json
```

`erek taint --config <taint.toml>` parses a strict (`#[serde(deny_unknown_fields)]`) TOML document ([`src/taint_config.rs`](src/taint_config.rs)) mapping to `erek_taint::TaintConfig` (combine with `--preset ohos` / `--preset rn` / `--preset rnoh` or `preset = "ohos" | "rn" | "rnoh"`):

```toml
# preset = "ohos"     # or "rn" / "rnoh"
builtin_summaries = true
seed_all_functions = true
follow_returns_past_seeds = true
native_identity = true
lifecycle_harness = true  # (aliases: ohos_lifecycle, rn_lifecycle)
max_field_chain = 5
alias_rung = 2            # 0 = local def-chain, 1 = demand alias, 2 = k=1 Andersen PTA
# pta_step_budget = 250000
# ifds_step_budget = 500000
```

## 5. Verification

```sh
./scripts/test-local.sh crate erek-cli
./scripts/run-capped.sh cargo check -p erek-cli --no-default-features
```
