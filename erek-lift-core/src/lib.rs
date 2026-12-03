//! Shared frontend-neutral CFG partitioning, exceptional-edge pruning,
//! dead-island sweeping, and iterative Braun SSA construction (`ADR-26` §2,
//! `#110`).
//!
//! This crate forms the pure-Rust (`#![forbid(unsafe_code)]`), zero-recursion
//! lifting backbone shared across EREK bytecode frontends, depending strictly on
//! [`erek_ir`] and [`thiserror`]:
//! - [`arenas`] — [`IrArenas`] trait, worker-local [`LocalArenas`], leading-phi
//!   [`emit_inst`], and [`shrink_function_data`];
//! - [`mod@cfg`] — monomorphic [`CfgInsn`] / [`InsnControl`] basic-block leader
//!   partitioning ([`build_raw_cfg`]), multi-target switch deduplication,
//!   throwing-aware `try` boundary splitting (`R2-C2`), and handler-liveness
//!   pre-write splitting (`R2-C1`);
//! - [`ssa`] — iterative heap-stack Braun [`SsaBuilder`] with union-find
//!   trivial-phi cascade collapse, mixed `Normal`/`Exceptional` handler
//!   accumulator merging, and lexical-dominator zero-predecessor handler
//!   resolution;
//! - [`post`] — [`compute_lexical_augmented_idom`],
//!   [`prune_non_throwing_exceptional_edges`] (`#100`), and [`sweep_dead_blocks`]
//!   (`N18`, `ADR-24` `X5`).

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![cfg_attr(not(test), deny(clippy::unwrap_used))]

pub mod arenas;
pub mod cfg;
pub mod post;
pub mod ssa;

pub use arenas::{IrArenas, LocalArenas, emit_inst, shrink_function_data};
pub use cfg::{
    CfgError, CfgInsn, InsnControl, RawBlock, RawCatch, RawCfg, RawTryBlock, RegOrAcc,
    build_raw_cfg,
};
pub use post::{
    compute_lexical_augmented_idom, prune_non_throwing_exceptional_edges, sweep_dead_blocks,
};
pub use ssa::SsaBuilder;
