# `erek`

Top-level Rust library facade for **EREK** (**E**CMAScript **R**everse **E**ngineering **K**it).

## 1. Purpose & Layering Contract

`erek` re-exports the pure Safe Rust foundational crates of the EREK workspace (`erek::pkg`, `erek::abc_isa`, `erek::hbc_isa`, `erek::ir`) and provides zero-allocation magic-byte payload classification (`PayloadFormat`, `classify_payload`) across OpenHarmony ArkCompiler (`.abc`), Meta Hermes (`.hbc`), and mobile ZIP containers (`.hap`, `.hsp`, `.app`, `.apk`, `.aab`, `.ipa`).

## 2. Architecture / Module Map

- `erek::pkg` (`erek-pkg`) — Hardened PKZIP/CRC-32 multi-platform container reader (`.hap`/`.app`/`.apk`/`.aab`/`.ipa`) and manifest unpacker.
- `erek::abc_isa` (`erek-abc-isa`) — Pure Safe Rust ArkCompiler bytecode decoder, Fenwick branch-relaxing encoder, and entity relocator.
- `erek::hbc_isa` (`erek-hbc-isa`) — Pure Safe Rust Meta Hermes (`.hbc` `v84`–`v96`) bytecode decoder, narrowest-width Fenwick encoder, and `SwitchImm` jump-table codec.
- `erek::ir` (`erek-ir`) — Frontend-neutral SSA intermediate representation, Semi-NCA dominator tree, `Effects`, and module verifier.
- `erek::classify_payload` — Byte-slice magic sniffer for `.abc`, `.hbc` (execution & delta forms), and PKZIP archives.

## 3. Key Invariants

- `#![forbid(unsafe_code)]`, `#![deny(missing_docs)]`, zero input-depth recursion, and bit-exact determinism (`N20`, see [`../design/decisions.md`](../design/decisions.md)).
- Never trusts filename extensions; payload classification inspects wire magic bytes strictly with checked slice bounds.

## 4. Compiling Quick Start

```sh
cargo build -p erek
```

## 5. Verification

```sh
./scripts/test-local.sh crate erek
```
