//! Isolated C++17 differential-oracle harness crate for `erek-abc-isa` and `erek-abc-file`.
//!
//! All differential verification suites against `erek-abc-isa-sys` (`BytecodeInst` /
//! `BytecodeEmitter`) and `erek-abc-file-sys` (`libpandafile` reader & `ItemContainer`
//! writer) live under `tests/`.
#![forbid(unsafe_code)]
#![deny(missing_docs)]
