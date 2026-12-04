# Vendor Snapshot & Codegen Maintenance (`vendor/`)

`erek` embeds a minimal, test-stripped snapshot of upstream `arkcompiler_runtime_core` (`libpandafile`, `libpandabase`, `isa/isa.yaml`) under `vendor/` paired with pure-Python offline codegen (`scripts/vendor-gen.py` + `scripts/panda_codegen.py`). `cargo build/test --workspace --no-default-features` compiles **100% pure Rust with zero C/C++ crates, zero Git submodules, zero `bindgen`/`libclang`, and zero Ruby** (default `erek-cli` enables only optional `mimalloc`); the vendored C++17 differential oracles live in the excluded `oracles/abc-cpp/` nested workspace (`./scripts/test-local.sh oracle`).

---

## 1. Directory Layout

| Path | Contents & Ownership |
| :--- | :--- |
| `vendor/UPSTREAM.toml` | Pinned upstream repository URL, release tag/commit (`OpenHarmony-v7.0-Release`), and per-file SHA-256 manifest |
| `vendor/arkcompiler_runtime_core/` | Read-only upstream C++/YAML snapshot (`281` files); **never hand-edit** |
| `vendor/shim/` | Minimal cross-platform C++ shims (`platform_compat.h`, `utils/logger.h` silent sink + `FATAL` exception throw, `utils/span.h` release-checked `Span<T>`, `securec.h` hardened `memcpy_s`) |
| `vendor/generated/` | Pre-generated upstream C++ ISA/version headers + `file_bridge_enum_checks.h` (`109` C++17 `static_assert`s) |
| `oracles/abc-cpp/erek-abc-isa-sys/` | Excluded C++17 ISA FFI bridge (`bridge/generated/`, `src/generated/bindings.rs`) |
| `oracles/abc-cpp/erek-abc-file-sys/` | Excluded C++17 `libpandafile` FFI bridge (`src/generated/bindings.rs`, `src/generated/enum_bindings.rs`) |
| `oracles/abc-cpp/abc-cpp-oracle/tests/generated/` | Pre-generated C++ differential oracle decoder (`oracle_decode.rs`) |
| `erek-abc-isa/src/generated/` | Pre-generated pure-Rust `Bytecode` model (`bytecode.rs`), `0.0.0.2` translator (`legacy_table.rs`), and `.abc` version table (`version_table.rs`) |
| `erek-abc-file/src/generated/`, `erek-abc-file/src/pandasm/generated/` | Pre-generated pure-Rust upstream enum/flag constants (`vendor_enums.rs`) and `pandasm` mnemonic constructor table (`insn_ctor.rs`) |
| `vendor/hermes/v{84,85,89,90,94,96,98,99}/`, `vendor/hermes/UPSTREAM.toml` | Verbatim MIT-licensed upstream Hermes header/def snapshots (`BytecodeList.def`, `Builtins.def`, `BytecodeFileFormat.h`, `BytecodeVersion.h`, `StringKind.h`, `DebugInfo.h`, `RegexBytecode.h`, `SHLocals.h`, `LICENSE`) and SHA-256 manifest; **never hand-edit** |
| `erek-hbc-isa/src/generated/`, `erek-hbc-isa/spec/overlay.toml` | Pre-generated pure-Rust `v84`–`v99` `HbcOp` (`202` ops) / `HbcBuiltin` (`66` builtins) decode/encode tables and crate-owned semantic overlay verified by `vendor-gen.py` |
| `scripts/vendor-gen.py`, `scripts/panda_codegen.py`, `scripts/hermes_codegen.py` | Zero-recursion pure-Python offline maintenance & YAML/def/ISA codegen tools (`sync`, `codegen`, `verify` — zero Ruby, zero `bindgen`) |

---

## 2. Standard Maintenance Workflows

### Modifying `isa_bridge.h` or `file_bridge.h`
Whenever a C99 signature, struct, or enum in `oracles/abc-cpp/erek-abc-isa-sys/bridge/isa_bridge.h` or `oracles/abc-cpp/erek-abc-file-sys/bridge/file_bridge.h` changes:

```sh
python3 scripts/vendor-gen.py codegen
python3 scripts/vendor-gen.py verify
./scripts/test-local.sh full
./scripts/test-local.sh oracle
```

`codegen` re-parses the C99 bridge headers and upstream enum headers, regenerates `ffi_bindings.rs` and `file_bridge_enum_checks.h`, formats with `rustfmt`, and `verify` confirms zero drift.

### Syncing to a Newer Upstream OpenHarmony Release
1. Point `scripts/vendor-gen.py sync` at a local checkout of the target `arkcompiler_runtime_core` tag:
   ```sh
   python3 scripts/vendor-gen.py sync --upstream /path/to/arkcompiler_runtime_core --ref OpenHarmony-vX.Y-Release
   python3 scripts/vendor-gen.py codegen
   python3 scripts/vendor-gen.py verify
   ```
2. Compile and run `./scripts/test-local.sh all`:
   - Any upstream C++ enum discriminant or `AccessFlags` bit shift fails at compile time via `vendor/generated/file_bridge_enum_checks.h`.
   - Any new `isa.yaml` opcode surfaces as a compile-time non-exhaustive `Bytecode` match in `erek-abc-isa` / `erek-abc-lift`—audit its runtime semantics in `arkcompiler_ets_runtime` before mapping it into `erek-ir` (`ADR-06`, `ADR-07`).
3. Push and verify all `23` CI jobs (including cross-OS, 32-bit, ASan, `pandasm` byte-identity, `hbc-oracle`, and VM oracles).
