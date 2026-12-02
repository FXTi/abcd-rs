//! Peephole optimization: local constant folding and conditional-branch /
//! switch folding backed by [`crate::const_eval`] (`design/ir.md`,
//! `design/decisions.md` `N23`, `N37`–`N42`, `#107`).
//!
//! Key design invariants:
//!
//! - Arithmetic, relational/equality, and unary folds delegate to the single
//!   shared ECMA-262 constant-evaluation kernel in [`crate::const_eval`] using
//!   left-to-right `lhs OP rhs` operand order.
//! - Folded value instructions become [`Op::LoadConst`] of a freshly interned
//!   [`Const`] (append-only pool; the instruction keeps its result
//!   [`erek_ir::ValueId`], so no use rewrites are needed).
//! - Block-ending [`Op::CondBranch`] and [`Op::Switch`] instructions fold to
//!   [`Op::Branch`] when all normal arms share one unique target
//!   (`normal_succs(&op).len() == 1`), when `cond`'s ECMA-262 `ToBoolean`
//!   truthiness is statically known, or when `discriminant` is a local constant
//!   resolved by ECMA-262 `===`, pruning any dropped normal predecessor edges
//!   and matching [`Op::Phi`] incoming entries (`N23`) while leaving producer
//!   instructions intact if they have observable effects.

use erek_ir::{BlockId, Const, FuncId, InstId, Module, Op, normal_succs};

use crate::FuncPass;
use crate::const_eval::{
    SwitchEval, const_ref_of_value, eval_binary_op, eval_compare_op, eval_switch, eval_truthiness,
    eval_unary_op, fold_terminator_to_jump, has_static_ty,
};

/// The peephole pass: local constant folding and branch/switch simplification.
pub struct Peephole;

impl FuncPass for Peephole {
    fn run(&self, module: &mut Module, func: FuncId) -> bool {
        let mut changed = false;
        let Some(func_data) = module.func(func) else {
            return false;
        };
        let Some(entry) = func_data.entry() else {
            return false;
        };
        let blocks: Vec<BlockId> = func_data.blocks.clone();

        for bb in blocks {
            let Some(block) = module.block(bb) else {
                continue;
            };
            let insts: Vec<InstId> = block.insts.clone();
            for inst_id in insts {
                if let Some(folded) = try_fold(module, inst_id) {
                    let cid = module.consts.intern(folded);
                    if let Some(inst) = module.inst_mut(inst_id) {
                        inst.op = Op::LoadConst(cid);
                        changed = true;
                    }
                    continue;
                }
                if try_fold_terminator(module, entry, bb, inst_id) {
                    changed = true;
                }
            }
        }
        changed
    }
}

/// Try to fold a value-producing instruction into a scalar [`Const`].
fn try_fold(module: &Module, inst_id: InstId) -> Option<Const> {
    if has_static_ty(module, inst_id) {
        return None;
    }
    let inst = module.inst(inst_id)?;
    inst.result?;
    match &inst.op {
        Op::BinaryOp { op, lhs, rhs } => {
            let lc = const_ref_of_value(module, *lhs)?;
            let rc = const_ref_of_value(module, *rhs)?;
            eval_binary_op(*op, lc, rc)
        }
        Op::Compare { op, lhs, rhs } => {
            let lc = const_ref_of_value(module, *lhs)?;
            let rc = const_ref_of_value(module, *rhs)?;
            eval_compare_op(&module.sym, *op, lc, rc)
        }
        Op::UnaryOp { op, operand } => {
            let oc = const_ref_of_value(module, *operand);
            eval_unary_op(module, *op, *operand, oc)
        }
        _ => None,
    }
}

/// Try to fold a `CondBranch` or `Switch` (single unique normal successor,
/// statically known `ToBoolean` condition, or constant `Switch` discriminant)
/// into an unconditional `Branch`.
fn try_fold_terminator(module: &mut Module, entry: BlockId, bb: BlockId, inst_id: InstId) -> bool {
    let target = {
        let Some(inst) = module.inst(inst_id) else {
            return false;
        };
        match &inst.op {
            Op::CondBranch {
                cond,
                true_dest,
                false_dest,
            } => {
                if *true_dest == *false_dest {
                    Some(*true_dest)
                } else {
                    let known_const = const_ref_of_value(module, *cond);
                    eval_truthiness(module, *cond, known_const)
                        .map(|is_true| if is_true { *true_dest } else { *false_dest })
                }
            }
            op @ Op::Switch(data) => {
                if normal_succs(op).len() == 1 {
                    Some(data.default_dest)
                } else if let Some(disc_c) = const_ref_of_value(module, data.discriminant) {
                    match eval_switch(module, disc_c, data) {
                        SwitchEval::Resolved(dest) => Some(dest),
                        SwitchEval::UnknownFrom(_) => None,
                    }
                } else {
                    None
                }
            }
            _ => None,
        }
    };
    let Some(target) = target else {
        return false;
    };
    fold_terminator_to_jump(module, entry, bb, inst_id, target)
}
