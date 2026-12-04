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

mod corpus_lower_oracle;
mod lower_conformance;
mod lower_sendable_class;
mod rewrite_pipeline;
mod test262_vm;
