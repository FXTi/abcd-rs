//! Bidirectional ArkCompiler (`.abc`) ↔ [`erek_ir::Module`] SSA IR lifter,
//! container-preserving binary rewriter, and bytecode lowerer (`ADR-27`, `#125`).
//!
//! `erek-abc-ir` unifies both directions of the Panda / OpenHarmony `.abc`
//! format boundary on top of [`erek_abc`] and [`erek_ir`]:
//!
//! - [`lift`] — Format-aware `.abc` → [`erek_ir::Module`] lifter
//!   ([`lift_file`], [`lift_file_with_options`]): decodes modern (`9.0.0.0`–`24.0.0.0`,
//!   static ArkTS `0.1.0.7`) and legacy (`0.0.0.2`, `deprecated.*`) containers
//!   into verified SSA IR via [`erek_ir::ssa_build`], preserving lossless MUTF-8
//!   symbols, compact `MethodIdx` → `FuncId` identity, ES module records,
//!   annotations, LNP debug metadata, and deterministic (`N20`) Rayon parallelism.
//! - [`lower`] — Format-aware [`erek_ir::Module`] → [`erek_abc::File`] /
//!   [`erek_abc::MethodBody`] lowerer and rewriter ([`rewrite_file`],
//!   [`rewrite_file_owned`], [`lower_module`], [`lower_module_with_options`],
//!   [`lower_function`], [`to_method_body`]): lowers SSA IR back to `.abc`
//!   bytecodes and container records via Hack–Grund–Goos dominance-tree CSSA
//!   register allocation ([`erek_ir::regalloc`]), parallel-copy resolution,
//!   accumulator-as-cache instruction selection, RPO block layout, and `O(1)`
//!   borrowed byte-keyed entity compaction.

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![cfg_attr(not(test), deny(clippy::unwrap_used))]

pub mod lift;
pub mod lower;

pub use lift::{
    LiftError, LiftOptions, SuperKeyForm, lift_file, lift_file_with_options, super_key,
};
pub use lower::{
    EntityResolver, LayoutResult, LowerError, LowerOptions, LoweredCatchBlock, LoweredTryBlock,
    RegAlloc, lower_function, lower_function_with_options, lower_module, lower_module_bodies,
    lower_module_with_options, rebuild_method_debug, rewrite_file, rewrite_file_owned,
    to_method_body,
};
