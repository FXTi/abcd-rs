# Command-Line Interface (`erek-cli`)

`erek-cli` provides the single unified `erek` binary exposing every layer of `erek` with automatic `.abc` vs. OpenHarmony container (`.hap`, `.hsp`, `.app`, `.hqf`) input detection.

---

## 1. Shared Input & Container Layer

Every bytecode-consuming subcommand (`info`, `dis`, `decompile`, `rewrite`, `analyze`, `taint`) shares a single input loader (`erek-cli/src/input.rs`):

1. **Magic-Byte Sniffing & Zero-Copy `Arc<[u8]>` Handoff (`#49`, `#78`)**:
   - `PANDA\0\0\0` → wrapped once as `Arc<[u8]>` and decoded lazily via `erek_abc_file::decode_lazy` (`MethodCode::Span`).
   - `PK\x03\x04` / `PK\x05\x06` → unpacked in memory via `erek_pkg::abc_modules` and handed off via `EntryData::into_arc` (`O(1)` zero copy on inflated payloads), dropping the backing `Arc<[u8]>` immediately once IR lifting finishes.
2. **Global Execution Flags (`#49`, `#84`)**:
   - `-j` / `--jobs <N>` configures a host-owned `rayon::ThreadPool` (`8 MiB` worker stacks); `--timings` emits phase wall-clock durations strictly to `stderr`; `--forensic` enables best-effort `DecodeMode::Forensic` recovery on read-only inspection subcommands (`dis`, `decompile`, `analyze`, `taint`), surfacing `DecodeDiagnostics` on `stderr`.
3. **Multi-Module Disambiguation**:
   - Single-module `.hap`/`.hsp`/`.hqf` inputs run directly without extra flags.
   - Multi-module containers (`.app` bundles or per-ability `.hap`s) **never** pick an arbitrary module silently: the user must pass either `--module <NAME>` or `--all` (disambiguated as `<module>__<entry-stem>` when multiple `.abc` entries share a package).

---

## 2. Subcommand Surface

| Subcommand | Pipeline | Key Options |
| :--- | :--- | :--- |
| `erek extract` | `erek-pkg::unpack` | `-o <dir>`, `--force` (safe Zip-Slip sanitized extraction of `.abc` + manifests) |
| `erek info` | `erek-abc-file` header / full `decode` | `--verify` (full decode check), `--json`, `--module` / `--all` |
| `erek dis` | `decode` → `pandasm::emit_file` | `-o <path>`, `--module` / `--all` (byte-identical to upstream `ark_disasm`) |
| `erek asm` | `pandasm::parse_file_with_version` → `encode` | `-o <out.abc>`, `--version <M.m.p.b>`, `--check` (readback verification) |
| `erek decompile` | `decode` → `lift_file` → `erek-decompile` | `-o <path>`, `--split-modules` (`--merge-abc` source tree), `--arkui` (`@Component struct` sugar), `--ts`, `--line-anchors`, `--call-entry`, `--module` / `--all` |
| `erek rewrite` | `decode` → `lift_file` → `verify` → `[opt]` → `rewrite_file` → `encode` | `-o <path>`, `--opt`, `--check` (re-decode + re-lift + re-verify), `--module` / `--all` |
| `erek analyze` | `decode` → `lift_file` → `erek-analysis` | `--callgraph`, `--dominators`, `--pta` (Rung 2, exposes `root_sliced`), `--alias-rung`, `--pta-budget`, `--json`, `--module` / `--all` |
| `erek taint` | `decode` → `lift_file` → `[merge_ir_modules]` → `run_taint` | `--preset ohos` or `--config <taint.toml>` (`any_param_from:N` variadic flows), `--link-modules` (cross-`.abc` linking), `--json` (`pta_root_sliced`, `ohos_lifecycle`), `--module` / `--all` |

---

## 3. Exit Codes, Path Containment & Stream Discipline

- **`0` — Success**: Primary output (`.pa`, `.js`/`.ts`, JSON report, info summary) is written to `stdout` (or `-o <path>`). Closed downstream pipes (`BrokenPipe`, e.g. `| head`) terminate cleanly with `0` rather than panicking. Zero diagnostic chatter is written to `stdout`.
- **`1` — User / Invocation Error**: Invalid or contradictory CLI arguments (`analyze --pta` with `--alias-rung < 2`, `asm --version 0.0.0.2`), missing input paths, un-disambiguated multi-module container without `--module`/`--all`, or malformed `taint.toml` (`serde` `deny_unknown_fields`); human-readable error printed to `stderr`.
- **`2` — Input / Processing Error**: Corrupt `.abc`/ZIP input, empty container (`PK\x05\x06` with zero `.abc` entries), unsafe/Windows-reserved output paths (`CON`, `NUL`, `COM0..9`, `LPT0..9`, trailing dots/spaces), decode/lift/verify/lower/encode error, or `--verify`/`--check` failure; diagnostic printed to `stderr`.
- **Case-Folded Output Disambiguation**: Multi-module container extraction and `--split-modules` source emission deduplicate collision keys case-insensitively (`to_ascii_lowercase()`) while preserving display casing, preventing silent overwrites on APFS and NTFS.

---

## 4. Global Allocator Policy

`erek-cli` (`src/main.rs`) is the **sole** crate in the workspace that installs `#[global_allocator]` (`mimalloc::MiMalloc`), providing fast multi-threaded allocation across Linux (glibc & musl), macOS, and Windows MSVC while keeping all library crates allocator-neutral for downstream Rust embedders.
