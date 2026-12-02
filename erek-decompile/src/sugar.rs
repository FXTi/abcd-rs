//! Public extension and syntax-sugar authoring surface (`ADR-26` §3).
//!
//! Downstream model crates implement [`DecompileExtension`] and
//! [`SplitPathPolicy`] on top of the Stage-A/B/C AST types, literal/identifier
//! helpers, and [`Emitter`] methods re-exported here, without duplicating core
//! recovery, structuring, or pretty-printing logic.

pub use erek_ir::op::MemberAttrs;

pub use crate::consts::{ConstMethodRefCache, lit_of, render_string, sym_str};
pub use crate::emit::{
    DecompileExtension, DecompileStats, EmitOptions, Emitter, PreparedFunc, lex_decls, stmt_exprs,
};
pub use crate::expr::{ArrayElem, Expr, IterOp, Lit, NodeStatus, ObjEntry, ObjKey};
pub use crate::folds::{expr_children, expr_children_mut, leaf_exprs};
pub use crate::legalize::{Legalizer, is_ident_name, is_legal_ident, sanitize};
pub use crate::names::{DecompileIndex, RecordModuleEnv};
pub use crate::recover::{RecoveredFunc, Stmt, effective_kind};
pub use crate::split::{
    SplitPathPolicy, normalize_record_path, normalize_record_path_with_policy, strip_known_ext,
};
pub use crate::structure::{CatchClause, Leaf, SNode, SwitchCase};
