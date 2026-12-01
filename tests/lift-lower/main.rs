//! lift → lower integration suites, migrated from `erek-abc-lower/tests/`
//! (the cross-crate corpus gates; the crate-local L1 lowering tests stay
//! in `erek-abc-lower/tests/`).
//!
//! Layout choice: one Cargo target per data-flow chain
//! (`tests/lift-lower/main.rs` + one module per former standalone test
//! file) instead of per-file `tests/lift-lower_<name>.rs` targets — the
//! target name stays `lift-lower` and each suite is selected by its
//! module path, e.g.:
//!
//! ```text
//! cargo test -p erek-workspace --test lift-lower --release -- --ignored --nocapture corpus_lower_oracle
//! ```

mod corpus_lower_async;
mod corpus_lower_oracle;
mod lower_determinism;
mod lower_sendable_class;
mod n71_ic_slots;
mod n72_args_array;
mod n72_property;
mod n72_subclass;
mod n72_unicode;
mod n73_segv;
mod regalloc_pressure;
mod rewrite_pipeline;
mod round3_conformance;
mod test262_vm;
