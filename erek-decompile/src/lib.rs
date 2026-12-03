//! # erek-decompile — bytecode → JS/TS decompiler
//!
//! Consumes the **lifted (pre-opt) SSA IR** ([`erek_ir::Module`]) and emits
//! readable JavaScript (or TypeScript-annotated output on ≤11-format files) in
//! three stages (`design/decompile.md` §4):
//!
//! - **Stage A — expression recovery** ([`recover`], [`expr`], [`names`]):
//!   SSA def-use → per-block expression trees using [`erek_ir::Effects`]
//!   barrier checks; phis become temporaries with per-predecessor `PhiAssign`
//!   records; `ExceptionParam` values bind `catch (e)` clauses; lexical,
//!   private, and G2 module-var names resolve from IR/debug evidence.
//! - **Stage B — control-flow structuring & desugaring** ([`structure`],
//!   [`folds`], [`classfold`]): pattern-independent structuring over
//!   [`structure::regions::structure_regions`], `TryRegion` / `finally` / cut-try
//!   projection, class reconstruction, raw+cooked template literals,
//!   `for..of` / `for..in` / `for await..of`, and generator / async /
//!   async-generator / `yield*` state-machine folds.
//! - **Stage C — emission** ([`emit`], [`split`], [`sugar`]): precedence-exact
//!   pretty-printing ([`decompile_module`], [`decompile_module_to_writer`],
//!   [`decompile_module_split`], [`decompile_module_split_each`]), pluggable
//!   component syntax-sugar ([`DecompileExtension`]) and bundle path policies
//!   ([`SplitPathPolicy`]), module imports/exports, and explicit fallback /
//!   elided-guard annotations.
//!
//! ## Pipeline rules (`design/decompile.md` §3.2)
//!
//! 1. **The `erek-opt` `inline` pass must never run before decompile** —
//!    it destroys function boundaries, the structural unit readers rely on.
//! 2. Guard ops (`Throw*`, `AsyncFunctionEnter`) are **elided on purpose**
//!    and recorded as [`recover::Stmt::Elided`] markers with source locations.
//! 3. Any unrecovered op or un-folded state-machine residual renders as an
//!    explicit [`expr::Expr::Fallback`] / [`recover::Stmt::Fallback`] comment
//!    naming the op (see [`fitness`]) — never silently dropped.

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![cfg_attr(not(test), deny(clippy::unwrap_used))]

pub mod classfold;
pub mod consts;
pub mod dump;
pub mod emit;
pub mod expr;
pub mod fitness;
pub mod folds;
pub mod legalize;
pub mod names;
pub mod recover;
pub mod split;
pub(crate) mod split_records;
pub mod structure;
pub mod sugar;

pub use emit::{
    DecompileExtension, DecompileStats, DecompiledModule, EmitOptions, Emitter, PreparedFunc,
    decompile_module, decompile_module_to_writer,
};
pub use recover::{RecoveredFunc, recover_func};
pub use split::{
    SplitDecompiledModule, SplitFile, SplitFileKind, SplitPathPolicy, decompile_module_split,
    decompile_module_split_each, normalize_record_path, normalize_record_path_with_policy,
};
pub use structure::{SNode, Structured, structure_func};
