//! Constants, frame/receiver loaders, arithmetic/bitwise/comparison ops,
//! `arguments` accessors, `RegExp` allocation, `SwitchImm` / `UIntSwitchImm` /
//! `StringSwitchImm`, V1 `TypeOfIs` / `JmpTypeOfIs`, and `NaN`-preserving
//! conditional branches (`JLess*` / `JNotLess*`).

use erek_hbc::isa::{HbcOp, Label, Reg};
use erek_ir::ssa_build::{IrArenas, RegOrAcc, emit_inst};
use erek_ir::{BinOp, CmpOp, Const, EdgeKind, Op, SwitchData, UnOp, ValueId};

use crate::lift::backend::HbcLiftBackend;
use crate::lift::diamond::{PendingDiamond, TypeOfClause, decompose_typeof_mask};
use crate::lift::error::LiftError;

use super::FnLiftCtx;

pub(super) fn translate_arith_cmp<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    op: &HbcOp,
) -> Result<(), LiftError> {
    let common = ctx.backend.base().common;
    let wk = ctx.backend.base().wk;

    match *op {
        HbcOp::Unreachable => {
            ctx.emit(Op::Unreachable);
        }
        HbcOp::Mov { dst, src } => {
            let v = ctx.read_reg(src);
            ctx.write_reg(dst, v);
        }

        // ── Scalar Constants & Frame / Receiver Loaders ─────────────────────
        HbcOp::LoadConstUndefined { dst } => {
            let v = ctx.emit_const_val(common.undefined);
            ctx.write_reg(dst, v);
        }
        HbcOp::LoadConstNull { dst } => {
            let v = ctx.emit_const_val(common.null);
            ctx.write_reg(dst, v);
        }
        HbcOp::LoadConstTrue { dst } => {
            let v = ctx.emit_const_val(common.bool_true);
            ctx.write_reg(dst, v);
        }
        HbcOp::LoadConstFalse { dst } => {
            let v = ctx.emit_const_val(common.bool_false);
            ctx.write_reg(dst, v);
        }
        HbcOp::LoadConstZero { dst } => {
            let v = ctx.emit_const_val(common.int_zero);
            ctx.write_reg(dst, v);
        }
        HbcOp::LoadConstEmpty { dst } => {
            let v = ctx.emit_const_val(common.hole);
            ctx.write_reg(dst, v);
        }
        HbcOp::LoadConstInt { dst, value } => {
            let cid = ctx.backend.intern_const(Const::Int32(value as u32));
            let v = ctx.emit_const_val(cid);
            ctx.write_reg(dst, v);
        }
        HbcOp::LoadConstDouble { dst, raw_bits } => {
            let cid = ctx.backend.intern_const(Const::Number(raw_bits));
            let v = ctx.emit_const_val(cid);
            ctx.write_reg(dst, v);
        }
        HbcOp::LoadConstBigInt { dst, bigint_id } => {
            let cid = ctx.backend.base().const_of_bigint_id(bigint_id)?;
            let v = ctx.emit_const_val(cid);
            ctx.write_reg(dst, v);
        }
        HbcOp::LoadConstString { dst, str_id } => {
            let sym = ctx.backend.base().sym_of_str_id(str_id)?;
            let cid = ctx.backend.intern_const(Const::String(sym));
            let v = ctx.emit_const_val(cid);
            ctx.write_reg(dst, v);
        }
        HbcOp::LoadParam { dst, param_idx } => {
            let v = if let Some(&pv) = ctx.fd.params.get(param_idx as usize) {
                pv
            } else {
                let args = ctx.emit_val(Op::GetUnmappedArgs);
                let idx_cid = ctx.backend.intern_const(Const::Int32(param_idx - 1));
                let idx_v = ctx.emit_const_val(idx_cid);
                ctx.emit_val(Op::LoadPropDyn {
                    object: args,
                    key: idx_v,
                })
            };
            ctx.write_reg(dst, v);
        }
        HbcOp::LoadThisNS { dst } => {
            let this_v = ctx.fd.params[0];
            ctx.write_reg(dst, this_v);
        }
        HbcOp::CoerceThisNS { dst, src } => {
            let src_v = ctx.read_reg(src);
            let (marker_dst, marker_v) = ctx.emit_diamond_marker();
            ctx.pending_diamonds.push(PendingDiamond::CoerceThisNS {
                marker_dst,
                src: src_v,
                loc: ctx.cur_loc,
            });
            ctx.write_reg(dst, marker_v);
        }
        HbcOp::GetNewTarget { dst } => {
            let v = ctx.emit_val(Op::LoadNewTarget);
            ctx.write_reg(dst, v);
        }
        HbcOp::CreateRegExp {
            dst,
            pattern_id,
            flags_id,
            regexp_id,
        } => {
            if (regexp_id.0 as usize) >= ctx.file.regexps.len() {
                return Err(LiftError::InvalidRegExpId {
                    id: regexp_id,
                    regexp_count: ctx.file.regexps.len(),
                });
            }
            let pattern = ctx.backend.base().sym_of_str_id(pattern_id)?;
            let Some(flags_str) = ctx.file.string(flags_id) else {
                return Err(LiftError::InvalidStringId {
                    id: flags_id,
                    string_count: ctx.file.strings.len(),
                });
            };
            let flags = encode_regexp_flags(flags_str.to_lossy_str().as_ref());
            let v = ctx.emit_val(Op::AllocRegExp { pattern, flags });
            ctx.write_reg(dst, v);
        }

        // ── Unary Operators, Coercions & V1 `TypeOfIs` ──────────────────────
        HbcOp::Negate { dst, src } => emit_unary(ctx, dst, src, UnOp::Minus),
        HbcOp::Not { dst, src } => emit_unary(ctx, dst, src, UnOp::LogicalNot),
        HbcOp::BitNot { dst, src } => emit_unary(ctx, dst, src, UnOp::BitNot),
        HbcOp::TypeOf { dst, src } => emit_unary(ctx, dst, src, UnOp::TypeOf),
        HbcOp::TypeOfIs {
            dst,
            src,
            types_mask,
        } => {
            let src_v = ctx.read_reg(src);
            let res = emit_typeof_is_bool(ctx, src_v, types_mask);
            ctx.write_reg(dst, res);
        }
        HbcOp::Inc { dst, src } => emit_unary(ctx, dst, src, UnOp::Inc),
        HbcOp::Dec { dst, src } => emit_unary(ctx, dst, src, UnOp::Dec),
        HbcOp::ToNumber { dst, src } => emit_unary(ctx, dst, src, UnOp::ToNumber),
        HbcOp::ToNumeric { dst, src } => emit_unary(ctx, dst, src, UnOp::ToNumeric),
        HbcOp::ToPropertyKey { dst, src } => emit_unary(ctx, dst, src, UnOp::ToPropertyKey),
        HbcOp::ToInt32 { dst, src } => {
            let lhs = ctx.read_reg(src);
            let zero = ctx.emit_const_val(common.int_zero);
            let res = ctx.emit_val(Op::BinaryOp {
                op: BinOp::BitOr,
                lhs,
                rhs: zero,
            });
            ctx.write_reg(dst, res);
        }
        HbcOp::ToUint32 { dst, src } => {
            let lhs = ctx.read_reg(src);
            let zero = ctx.emit_const_val(common.int_zero);
            let res = ctx.emit_val(Op::BinaryOp {
                op: BinOp::Shr,
                lhs,
                rhs: zero,
            });
            ctx.write_reg(dst, res);
        }
        HbcOp::AddEmptyString { dst, src } => {
            let rhs = ctx.read_reg(src);
            let empty = ctx.emit_const_val(common.empty_str);
            let res = ctx.emit_val(Op::BinaryOp {
                op: BinOp::Add,
                lhs: empty,
                rhs,
            });
            ctx.write_reg(dst, res);
        }

        // ── Binary Operators & Relational / Brand Comparisons ───────────────
        HbcOp::Add { dst, lhs, rhs }
        | HbcOp::AddN { dst, lhs, rhs }
        | HbcOp::AddS { dst, lhs, rhs } => {
            emit_binary(ctx, dst, lhs, rhs, BinOp::Add);
        }
        HbcOp::Sub { dst, lhs, rhs } | HbcOp::SubN { dst, lhs, rhs } => {
            emit_binary(ctx, dst, lhs, rhs, BinOp::Sub);
        }
        HbcOp::Mul { dst, lhs, rhs } | HbcOp::MulN { dst, lhs, rhs } => {
            emit_binary(ctx, dst, lhs, rhs, BinOp::Mul);
        }
        HbcOp::Div { dst, lhs, rhs } | HbcOp::DivN { dst, lhs, rhs } => {
            emit_binary(ctx, dst, lhs, rhs, BinOp::Div);
        }
        HbcOp::Mod { dst, lhs, rhs } => emit_binary(ctx, dst, lhs, rhs, BinOp::Mod),
        HbcOp::LShift { dst, lhs, rhs } => emit_binary(ctx, dst, lhs, rhs, BinOp::Shl),
        HbcOp::RShift { dst, lhs, rhs } => emit_binary(ctx, dst, lhs, rhs, BinOp::Ashr),
        HbcOp::URshift { dst, lhs, rhs } => emit_binary(ctx, dst, lhs, rhs, BinOp::Shr),
        HbcOp::BitAnd { dst, lhs, rhs } => emit_binary(ctx, dst, lhs, rhs, BinOp::BitAnd),
        HbcOp::BitXor { dst, lhs, rhs } => emit_binary(ctx, dst, lhs, rhs, BinOp::BitXor),
        HbcOp::BitOr { dst, lhs, rhs } => emit_binary(ctx, dst, lhs, rhs, BinOp::BitOr),

        HbcOp::Eq { dst, lhs, rhs } => emit_cmp(ctx, dst, lhs, rhs, CmpOp::Eq),
        HbcOp::StrictEq { dst, lhs, rhs } => emit_cmp(ctx, dst, lhs, rhs, CmpOp::StrictEq),
        HbcOp::Neq { dst, lhs, rhs } => emit_cmp(ctx, dst, lhs, rhs, CmpOp::NotEq),
        HbcOp::StrictNeq { dst, lhs, rhs } => emit_cmp(ctx, dst, lhs, rhs, CmpOp::StrictNotEq),
        HbcOp::Less { dst, lhs, rhs } => emit_cmp(ctx, dst, lhs, rhs, CmpOp::Less),
        HbcOp::LessEq { dst, lhs, rhs } => emit_cmp(ctx, dst, lhs, rhs, CmpOp::LessEq),
        HbcOp::Greater { dst, lhs, rhs } => emit_cmp(ctx, dst, lhs, rhs, CmpOp::Greater),
        HbcOp::GreaterEq { dst, lhs, rhs } => emit_cmp(ctx, dst, lhs, rhs, CmpOp::GreaterEq),
        HbcOp::InstanceOf { dst, lhs, rhs } => emit_cmp(ctx, dst, lhs, rhs, CmpOp::InstanceOf),
        HbcOp::IsIn { dst, lhs, rhs } => emit_cmp(ctx, dst, lhs, rhs, CmpOp::In),

        // ── `arguments` Exotic Object ───────────────────────────────────────
        HbcOp::ReifyArguments { lazy_reg }
        | HbcOp::ReifyArgumentsLoose { lazy_reg }
        | HbcOp::ReifyArgumentsStrict { lazy_reg } => {
            let _ = ctx.read_reg(lazy_reg);
            let args = ctx.emit_val(Op::GetUnmappedArgs);
            ctx.write_reg(lazy_reg, args);
        }
        HbcOp::GetArgumentsLength { dst, lazy_reg } => {
            let _ = ctx.read_reg(lazy_reg);
            let args = ctx.emit_val(Op::GetUnmappedArgs);
            let len = ctx.emit_val(Op::LoadProp {
                object: args,
                name: wk.length,
            });
            ctx.write_reg(dst, len);
        }
        HbcOp::GetArgumentsPropByVal {
            dst,
            index,
            lazy_reg,
        }
        | HbcOp::GetArgumentsPropByValLoose {
            dst,
            index,
            lazy_reg,
        }
        | HbcOp::GetArgumentsPropByValStrict {
            dst,
            index,
            lazy_reg,
        } => {
            let idx_v = ctx.read_reg(index);
            let _ = ctx.read_reg(lazy_reg);
            let args = ctx.emit_val(Op::GetUnmappedArgs);
            let elem = ctx.emit_val(Op::LoadPropDyn {
                object: args,
                key: idx_v,
            });
            ctx.write_reg(lazy_reg, args);
            ctx.write_reg(dst, elem);
        }

        // ── Exceptions, Return, Debugger & No-Op Hooks ──────────────────────
        HbcOp::Catch { dst } => {
            let bb = ctx.cur_bb;
            if let Some(&exc_val) = ctx.handler_exc_params.get(&bb) {
                let all_exc = ctx.backend.arenas().blocks()[bb.index()]
                    .preds
                    .iter()
                    .all(|e| e.kind == EdgeKind::Exceptional);
                if all_exc {
                    ctx.write_reg(dst, exc_val);
                } else {
                    let undef_v = ctx
                        .ssa
                        .frame_initial(RegOrAcc::Reg(0), ctx.backend.arenas_mut());
                    let entries = ctx.backend.arenas().blocks()[bb.index()]
                        .preds
                        .iter()
                        .map(|&e| {
                            let val = if e.kind == EdgeKind::Exceptional {
                                exc_val
                            } else {
                                undef_v
                            };
                            (e, val)
                        })
                        .collect();
                    let (_, phi_res) = emit_inst(
                        ctx.backend.arenas_mut(),
                        bb,
                        Op::Phi { entries },
                        ctx.cur_loc,
                    );
                    ctx.write_reg(dst, phi_res.expect("Phi produces a ValueId"));
                }
            } else {
                let u = ctx.emit_const_val(common.undefined);
                ctx.write_reg(dst, u);
            }
        }
        HbcOp::ThrowIfEmpty { dst, src } => {
            let val = ctx.read_reg(src);
            ctx.emit(Op::ThrowUndefinedIfHoleWithName {
                name: wk.tdz_binding,
                value: val,
            });
            ctx.write_reg(dst, val);
        }
        HbcOp::ThrowIfUndefined { dst, src } => {
            let val = ctx.read_reg(src);
            let fid = ctx
                .prescan
                .helpers
                .throw_if_undef
                .expect("throw_if_undef helper reserved in prescan");
            let res = ctx.emit_helper_call(fid, 1, vec![val]);
            ctx.write_reg(dst, res);
        }
        HbcOp::Throw { value } => {
            let val = ctx.read_reg(value);
            ctx.emit(Op::Throw { value: val });
            ctx.emit(Op::Unreachable);
        }
        HbcOp::Ret { value } => {
            let val = ctx.read_reg(value);
            ctx.emit(Op::Return { value: Some(val) });
        }
        HbcOp::Debugger => {
            ctx.emit(Op::Debugger);
        }
        HbcOp::AsyncBreakCheck | HbcOp::ProfilePoint { .. } => {}

        // ── `*SwitchImm` & Conditional / Unconditional Branches ─────────────
        HbcOp::SwitchImm {
            val,
            default_target,
            ref cases,
            ..
        }
        | HbcOp::UIntSwitchImm {
            val,
            default_target,
            ref cases,
            ..
        } => {
            let discriminant = ctx.read_reg(val);
            let default_dest = ctx.target_block(default_target);
            let mut ir_cases = Vec::with_capacity(cases.len());
            for &(case_u32, lbl) in cases {
                let cid = if case_u32 <= i32::MAX as u32 {
                    ctx.backend.intern_const(Const::Int32(case_u32))
                } else {
                    ctx.backend
                        .intern_const(Const::Number(f64::from(case_u32).to_bits()))
                };
                ir_cases.push((cid, ctx.target_block(lbl)));
            }
            ctx.emit(Op::Switch(Box::new(SwitchData {
                discriminant,
                cases: ir_cases,
                default_dest,
            })));
        }
        HbcOp::StringSwitchImm {
            val,
            default_target,
            ref cases,
            ..
        } => {
            let discriminant = ctx.read_reg(val);
            let default_dest = ctx.target_block(default_target);
            let mut ir_cases = Vec::with_capacity(cases.len());
            for &(str_id, lbl) in cases {
                let sym = ctx.backend.base().sym_of_str_id(str_id)?;
                let cid = ctx.backend.intern_const(Const::String(sym));
                ir_cases.push((cid, ctx.target_block(lbl)));
            }
            ctx.emit(Op::Switch(Box::new(SwitchData {
                discriminant,
                cases: ir_cases,
                default_dest,
            })));
        }
        HbcOp::Jmp { target } => {
            let dest = ctx.target_block(target);
            ctx.emit(Op::Branch { dest });
        }
        HbcOp::JmpTrue { target, cond } => {
            let c = ctx.read_reg(cond);
            if let Some(dest_pc) = ctx.facts.folded_resume_jmp[ctx.cur_pc] {
                let raw_bi = ctx.facts.raw_cfg.leader_to_block[&dest_pc];
                let dest = ctx.block_map[raw_bi];
                ctx.emit(Op::Branch { dest });
                return Ok(());
            }
            let true_dest = ctx.target_block(target);
            let false_dest = ctx.fallthrough_block();
            ctx.emit(Op::CondBranch {
                cond: c,
                true_dest,
                false_dest,
            });
        }
        HbcOp::JmpFalse { target, cond } => {
            let c = ctx.read_reg(cond);
            if let Some(dest_pc) = ctx.facts.folded_resume_jmp[ctx.cur_pc] {
                let raw_bi = ctx.facts.raw_cfg.leader_to_block[&dest_pc];
                let dest = ctx.block_map[raw_bi];
                ctx.emit(Op::Branch { dest });
                return Ok(());
            }
            let target_bb = ctx.target_block(target);
            let fall_bb = ctx.fallthrough_block();
            ctx.emit(Op::CondBranch {
                cond: c,
                true_dest: fall_bb,
                false_dest: target_bb,
            });
        }
        HbcOp::JmpUndefined { target, cond } => {
            let c = ctx.read_reg(cond);
            let u = ctx.emit_const_val(common.undefined);
            let cmp = ctx.emit_val(Op::Compare {
                op: CmpOp::StrictEq,
                lhs: c,
                rhs: u,
            });
            let true_dest = ctx.target_block(target);
            let false_dest = ctx.fallthrough_block();
            ctx.emit(Op::CondBranch {
                cond: cmp,
                true_dest,
                false_dest,
            });
        }
        HbcOp::JmpTypeOfIs {
            target,
            cond,
            types_mask,
        } => {
            let cond_v = ctx.read_reg(cond);
            let true_dest = ctx.target_block(target);
            let false_dest = ctx.fallthrough_block();
            let b = emit_typeof_is_bool(ctx, cond_v, types_mask);
            ctx.emit(Op::CondBranch {
                cond: b,
                true_dest,
                false_dest,
            });
        }

        // Positive relational & equality branches (`cmp ? target : fallthrough`).
        HbcOp::JLess { target, lhs, rhs } | HbcOp::JLessN { target, lhs, rhs } => {
            emit_cmp_branch(ctx, CmpOp::Less, lhs, rhs, target, false);
        }
        HbcOp::JLessEqual { target, lhs, rhs } | HbcOp::JLessEqualN { target, lhs, rhs } => {
            emit_cmp_branch(ctx, CmpOp::LessEq, lhs, rhs, target, false);
        }
        HbcOp::JGreater { target, lhs, rhs } | HbcOp::JGreaterN { target, lhs, rhs } => {
            emit_cmp_branch(ctx, CmpOp::Greater, lhs, rhs, target, false);
        }
        HbcOp::JGreaterEqual { target, lhs, rhs } | HbcOp::JGreaterEqualN { target, lhs, rhs } => {
            emit_cmp_branch(ctx, CmpOp::GreaterEq, lhs, rhs, target, false);
        }
        HbcOp::JEqual { target, lhs, rhs } => {
            emit_cmp_branch(ctx, CmpOp::Eq, lhs, rhs, target, false);
        }
        HbcOp::JNotEqual { target, lhs, rhs } => {
            emit_cmp_branch(ctx, CmpOp::NotEq, lhs, rhs, target, false);
        }
        HbcOp::JStrictEqual { target, lhs, rhs } => {
            emit_cmp_branch(ctx, CmpOp::StrictEq, lhs, rhs, target, false);
        }
        HbcOp::JStrictNotEqual { target, lhs, rhs } => {
            emit_cmp_branch(ctx, CmpOp::StrictNotEq, lhs, rhs, target, false);
        }

        // `NaN`-aware negated relational branches: `!(lhs OP rhs)` jumps to `target`
        // when `Compare(OP, lhs, rhs)` is `false` (including `NaN` operands!).
        HbcOp::JNotLess { target, lhs, rhs } | HbcOp::JNotLessN { target, lhs, rhs } => {
            emit_cmp_branch(ctx, CmpOp::Less, lhs, rhs, target, true);
        }
        HbcOp::JNotLessEqual { target, lhs, rhs } | HbcOp::JNotLessEqualN { target, lhs, rhs } => {
            emit_cmp_branch(ctx, CmpOp::LessEq, lhs, rhs, target, true);
        }
        HbcOp::JNotGreater { target, lhs, rhs } | HbcOp::JNotGreaterN { target, lhs, rhs } => {
            emit_cmp_branch(ctx, CmpOp::Greater, lhs, rhs, target, true);
        }
        HbcOp::JNotGreaterEqual { target, lhs, rhs }
        | HbcOp::JNotGreaterEqualN { target, lhs, rhs } => {
            emit_cmp_branch(ctx, CmpOp::GreaterEq, lhs, rhs, target, true);
        }

        _ => unreachable!("dispatched exclusively to arith_cmp"),
    }

    Ok(())
}

/// Emit a pure (`may_throw == false`) boolean `ValueId` evaluating `Typeof.h` `types_mask`.
fn emit_typeof_is_bool<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    src_v: ValueId,
    types_mask: u16,
) -> ValueId {
    let common = ctx.backend.base().common;
    let wk = ctx.backend.base().wk;
    let m = types_mask & 0x1FF;
    if m == 0 {
        return ctx.emit_const_val(common.bool_false);
    }
    if m == 0x1FF {
        return ctx.emit_const_val(common.bool_true);
    }
    let (clauses, invert) = decompose_typeof_mask(m, &wk);
    if clauses.len() == 1 {
        let cmp_op = if invert {
            CmpOp::StrictNotEq
        } else {
            CmpOp::StrictEq
        };
        match clauses[0] {
            TypeOfClause::IsUndefined => {
                let u_v = ctx.emit_const_val(common.undefined);
                return ctx.emit_val(Op::Compare {
                    op: cmp_op,
                    lhs: src_v,
                    rhs: u_v,
                });
            }
            TypeOfClause::IsNull => {
                let n_v = ctx.emit_const_val(common.null);
                return ctx.emit_val(Op::Compare {
                    op: cmp_op,
                    lhs: src_v,
                    rhs: n_v,
                });
            }
            TypeOfClause::TypeOfEq(sym) => {
                let t_v = ctx.emit_val(Op::UnaryOp {
                    op: UnOp::TypeOf,
                    operand: src_v,
                });
                let s_cid = ctx.backend.intern_const(Const::String(sym));
                let s_v = ctx.emit_const_val(s_cid);
                return ctx.emit_val(Op::Compare {
                    op: cmp_op,
                    lhs: t_v,
                    rhs: s_v,
                });
            }
            TypeOfClause::IsNonNullObject => {}
        }
    }

    let (marker_dst, marker_v) = ctx.emit_diamond_marker();
    ctx.pending_diamonds.push(PendingDiamond::TypeOfIs {
        marker_dst,
        src: src_v,
        mask: m,
        loc: ctx.cur_loc,
    });
    marker_v
}

#[inline]
fn emit_unary<B: HbcLiftBackend>(ctx: &mut FnLiftCtx<'_, B>, dst: Reg, src: Reg, op: UnOp) {
    let operand = ctx.read_reg(src);
    let res = ctx.emit_val(Op::UnaryOp { op, operand });
    ctx.write_reg(dst, res);
}

#[inline]
fn emit_binary<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    dst: Reg,
    lhs: Reg,
    rhs: Reg,
    op: BinOp,
) {
    let l = ctx.read_reg(lhs);
    let r = ctx.read_reg(rhs);
    let res = ctx.emit_val(Op::BinaryOp { op, lhs: l, rhs: r });
    ctx.write_reg(dst, res);
}

#[inline]
fn emit_cmp<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    dst: Reg,
    lhs: Reg,
    rhs: Reg,
    op: CmpOp,
) {
    let l = ctx.read_reg(lhs);
    let r = ctx.read_reg(rhs);
    let res = ctx.emit_val(Op::Compare { op, lhs: l, rhs: r });
    ctx.write_reg(dst, res);
}

#[inline]
fn emit_cmp_branch<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    op: CmpOp,
    lhs: Reg,
    rhs: Reg,
    target: Label,
    negate_branch: bool,
) {
    let l = ctx.read_reg(lhs);
    let r = ctx.read_reg(rhs);
    let cmp = ctx.emit_val(Op::Compare { op, lhs: l, rhs: r });
    let target_bb = ctx.target_block(target);
    let fall_bb = ctx.fallthrough_block();
    let (true_dest, false_dest) = if negate_branch {
        (fall_bb, target_bb)
    } else {
        (target_bb, fall_bb)
    };
    ctx.emit(Op::CondBranch {
        cond: cmp,
        true_dest,
        false_dest,
    });
}

fn encode_regexp_flags(flags: &str) -> u32 {
    let mut bits = 0u32;
    for b in flags.bytes() {
        match b {
            b'g' => bits |= 1 << 0,
            b'i' => bits |= 1 << 1,
            b'm' => bits |= 1 << 2,
            b's' => bits |= 1 << 3,
            b'u' => bits |= 1 << 4,
            b'y' => bits |= 1 << 5,
            b'd' => bits |= 1 << 6,
            b'v' => bits |= 1 << 7,
            _ => {}
        }
    }
    bits
}
