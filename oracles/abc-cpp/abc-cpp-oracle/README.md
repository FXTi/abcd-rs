# `abc-cpp-oracle` (`oracles/abc-cpp`)

## 1. Purpose & Layering Contract

`abc-cpp-oracle` is the differential verification harness inside the excluded `oracles/abc-cpp/` nested workspace (`ADR-25`, `#108`). It drives the vendored C++17 `erek-abc-isa-sys` and `erek-abc-file-sys` FFI bridges side-by-side against the 100% pure Safe Rust `erek-abc-isa` and `erek-abc-file` crates without introducing any C/C++ compiler dependency into the default root workspace.

## 2. Architecture / Module Map

- `tests/isa_oracle.rs` + `tests/generated/oracle_decode.rs` — Exhaustive `65,536` `u16` opcode decode/flags/relocation sweep, boundary operand & jump emission byte-identity vs. C++ `BytecodeEmitter`, and `Version` table parity.
- `tests/file_reader_oracle.rs` — Differential reader parity vs. C++ `libpandafile` (`abc_file_open`, `ProtoDataAccessor`, `DebugInfoExtractor`, 4-bucket annotations, and legacy `0.0.0.2` archaeology probes).
- `tests/file_writer_oracle.rs` — 7 synthetic **byte-for-byte binary equality** suites (`rust_bytes == cpp_bytes`) between pure Safe Rust `erek_abc_file::Builder` and C++ `ItemContainer` across `9.0.0.0`–`24.0.0.0`, annotations, LNP, ES modules, deduplication, and `> 65,534` multi-`IndexHeader` splitting, plus the `5,517`-fixture corpus pure-Rust `encode` → C++ `libpandafile` structural & checksum validation sweep (`abc_file_open`, `abc_file_validate_checksum`, class count, header version).
- `tests/vendor_name_pins.rs` — Vendor metadata string pins (`typeSummaryOffset`, `moduleRequestPhaseIdx`, `_ESScopeNamesRecord`, `scopeNames`) and exhaustive `FileType` / `AnnotationValueType` discriminant parity against `erek-abc-file-sys` C++ `static_assert`s.

## 3. Key Invariants

- Zero runtime impact on root workspace crates (`exclude = ["bindings/erek-py", "oracles/abc-cpp"]` in root `Cargo.toml`; [`design/decisions.md`](../../../design/decisions.md) `ADR-25`).
- Serializes C++ `AbcBuilder` invocations via a test mutex (`ItemContainer::api_` is process-global in upstream C++) while pure-Rust `Builder` runs lock-free.
- Scanned by `tests/zero_recursion_gate.rs` for zero direct, mutual, or derived-trait recursion.

## 4. Compiling Quick Start

Requires a host C++17 compiler (`clang++`, `g++`, or MSVC):

```sh
cargo test --manifest-path oracles/abc-cpp/Cargo.toml --workspace
```

## 5. Verification

```sh
./scripts/test-local.sh oracle
```
