//! Bidirectional Meta Hermes Bytecode (`.hbc` `v84`–`v99`) ↔ [`erek_ir::Module`]
//! SSA lifter and `v99` V1 bytecode lowerer (`ADR-26`, `ADR-27` / `#125`).
//!
//! Unifies the Hermes-to-IR and IR-to-Hermes conversion pipelines in 100% pure Safe Rust
//! (`#![forbid(unsafe_code)]`) with zero recursion (`N20` deterministic across runs and
//! worker counts):
//!
//! - [`lift`] — lifts decoded [`erek_hbc::HbcFile`] containers (`v84`–`v99`) into verified
//!   [`erek_ir::Module`] SSA graphs ([`lift_hbc`], [`lift_hbc_with_options`]).
//! - [`lower`] — lowers verified [`erek_ir::Module`] SSA graphs into deterministic Hermes V1
//!   (`HbcVersion::V99`) `.hbc` containers ([`lower_to_hbc_v99`],
//!   [`lower_to_hbc_v99_with_options`], [`lower_to_hbc_builder_v99`]).

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![cfg_attr(not(test), deny(clippy::unwrap_used))]

pub mod lift;
pub mod lower;

pub use lift::{DEFAULT_MAX_SLD_ELEMENTS, LiftError, LiftOptions, lift_hbc, lift_hbc_with_options};
pub use lower::{
    LowerError, LowerOptions, LowerStats, lower_to_hbc_builder_v99, lower_to_hbc_v99,
    lower_to_hbc_v99_with_options,
};
