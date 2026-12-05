//! Arithmetic, unary coercions, comparisons, scalar/aggregate constants,
//! object/array/`RegExp`/`IterResult` allocations, and frame loaders (`v99`).

use std::collections::HashSet;

use erek_hbc::isa::{FunctionId, HbcBuiltin, HbcOp, HbcRegexOpcode, Reg};
use erek_hbc::{RegexBytecodeHeader, RegexSyntaxFlags, SldValue};
use erek_ir::{BinOp, CmpOp, Const, ConstId, Sym, UnOp, ValueId};

use crate::lower::error::LowerError;
use crate::lower::pool::{decode_regexp_flags_string, parse_ecma_array_index};
use crate::lower::regalloc::ISEL_SCRATCH_REGS;

use super::IselCtx;

pub(super) fn lower_binary_op(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    op: BinOp,
    lhs: ValueId,
    rhs: ValueId,
) -> Result<(), LowerError> {
    if op == BinOp::Exp {
        let l8 = ctx.read_reg8(lhs, 1)?;
        let r8 = ctx.read_reg8(rhs, 2)?;
        return ctx.emit_call_builtin_regs(
            res,
            HbcBuiltin::HermesBuiltinExponentiationOperator,
            &[l8, r8],
            0,
        );
    }

    if matches!(op, BinOp::BitOr | BinOp::Shr) && ctx.const_u32_of_val(rhs) == Some(0) {
        let src = ctx.read_reg8(lhs, 1)?;
        let (dst, wb) = ctx.prepare_dst_reg8(res, 0)?;
        let hbc = if op == BinOp::BitOr {
            HbcOp::ToInt32 { dst, src }
        } else {
            HbcOp::ToUint32 { dst, src }
        };
        ctx.emit(hbc);
        ctx.finish_dst(wb, dst);
        return Ok(());
    }

    let l = ctx.read_reg8(lhs, 1)?;
    let r = ctx.read_reg8(rhs, 2)?;
    let (dst, wb) = ctx.prepare_dst_reg8(res, 0)?;
    let hbc = match op {
        BinOp::Add => HbcOp::Add {
            dst,
            lhs: l,
            rhs: r,
        },
        BinOp::Sub => HbcOp::Sub {
            dst,
            lhs: l,
            rhs: r,
        },
        BinOp::Mul => HbcOp::Mul {
            dst,
            lhs: l,
            rhs: r,
        },
        BinOp::Div => HbcOp::Div {
            dst,
            lhs: l,
            rhs: r,
        },
        BinOp::Mod => HbcOp::Mod {
            dst,
            lhs: l,
            rhs: r,
        },
        BinOp::Shl => HbcOp::LShift {
            dst,
            lhs: l,
            rhs: r,
        },
        BinOp::Shr => HbcOp::URshift {
            dst,
            lhs: l,
            rhs: r,
        },
        BinOp::Ashr => HbcOp::RShift {
            dst,
            lhs: l,
            rhs: r,
        },
        BinOp::BitAnd => HbcOp::BitAnd {
            dst,
            lhs: l,
            rhs: r,
        },
        BinOp::BitOr => HbcOp::BitOr {
            dst,
            lhs: l,
            rhs: r,
        },
        BinOp::BitXor => HbcOp::BitXor {
            dst,
            lhs: l,
            rhs: r,
        },
        BinOp::Exp => {
            return Err(LowerError::UnsupportedInstruction {
                func: ctx.func_id,
                message: "unexpected BinOp::Exp in binary ALU dispatch".into(),
            });
        }
    };
    ctx.emit(hbc);
    ctx.finish_dst(wb, dst);
    Ok(())
}

pub(super) fn lower_unary_op(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    op: UnOp,
    operand: ValueId,
) -> Result<(), LowerError> {
    match op {
        UnOp::Void => {
            let _ = ctx.reg_of(operand)?;
            let (dst, wb) = ctx.prepare_dst_reg8(res, 0)?;
            ctx.emit(HbcOp::LoadConstUndefined { dst });
            ctx.finish_dst(wb, dst);
            Ok(())
        }
        UnOp::IsTrue => {
            let src = ctx.read_reg8(operand, 1)?;
            let s_mid = ISEL_SCRATCH_REGS[0];
            ctx.emit(HbcOp::Not { dst: s_mid, src });
            ctx.emit(HbcOp::Not {
                dst: s_mid,
                src: s_mid,
            });
            ctx.write_result_reg(res, s_mid)
        }
        UnOp::JumpEqz => {
            let src = ctx.read_reg8(operand, 1)?;
            let s_tmp = ISEL_SCRATCH_REGS[2];
            let s_out = ISEL_SCRATCH_REGS[0];
            let l_done = ctx.alloc_sym_label();
            ctx.emit(HbcOp::LoadConstFalse { dst: s_tmp });
            ctx.emit(HbcOp::StrictEq {
                dst: s_out,
                lhs: src,
                rhs: s_tmp,
            });
            ctx.emit(HbcOp::JmpTrue {
                target: l_done,
                cond: s_out,
            });
            ctx.emit(HbcOp::LoadConstZero { dst: s_tmp });
            ctx.emit(HbcOp::StrictEq {
                dst: s_out,
                lhs: src,
                rhs: s_tmp,
            });
            ctx.bind_internal_label(l_done);
            ctx.write_result_reg(res, s_out)
        }
        UnOp::JumpNez => {
            let src = ctx.read_reg8(operand, 1)?;
            let s_tmp = ISEL_SCRATCH_REGS[2];
            let s_ty = ISEL_SCRATCH_REGS[3];
            let s_out = ISEL_SCRATCH_REGS[0];
            let l_done = ctx.alloc_sym_label();
            ctx.emit(HbcOp::LoadConstTrue { dst: s_tmp });
            ctx.emit(HbcOp::StrictEq {
                dst: s_out,
                lhs: src,
                rhs: s_tmp,
            });
            ctx.emit(HbcOp::JmpTrue {
                target: l_done,
                cond: s_out,
            });
            let num_sid = ctx.pool.intern_str_lit(ctx.module, "number", false);
            ctx.emit(HbcOp::TypeOf { dst: s_ty, src });
            ctx.emit(HbcOp::LoadConstString {
                dst: s_tmp,
                str_id: num_sid,
            });
            ctx.emit(HbcOp::StrictEq {
                dst: s_out,
                lhs: s_ty,
                rhs: s_tmp,
            });
            ctx.emit(HbcOp::JmpFalse {
                target: l_done,
                cond: s_out,
            });
            ctx.emit(HbcOp::LoadConstZero { dst: s_tmp });
            ctx.emit(HbcOp::StrictNeq {
                dst: s_out,
                lhs: src,
                rhs: s_tmp,
            });
            ctx.bind_internal_label(l_done);
            ctx.write_result_reg(res, s_out)
        }
        UnOp::Minus
        | UnOp::BitNot
        | UnOp::LogicalNot
        | UnOp::IsFalse
        | UnOp::Inc
        | UnOp::Dec
        | UnOp::TypeOf
        | UnOp::ToNumber
        | UnOp::ToNumeric
        | UnOp::ToPropertyKey => {
            let src = ctx.read_reg8(operand, 1)?;
            let (dst, wb) = ctx.prepare_dst_reg8(res, 0)?;
            let hbc = match op {
                UnOp::Minus => HbcOp::Negate { dst, src },
                UnOp::BitNot => HbcOp::BitNot { dst, src },
                UnOp::LogicalNot | UnOp::IsFalse => HbcOp::Not { dst, src },
                UnOp::Inc => HbcOp::Inc { dst, src },
                UnOp::Dec => HbcOp::Dec { dst, src },
                UnOp::TypeOf => HbcOp::TypeOf { dst, src },
                UnOp::ToNumber => HbcOp::ToNumber { dst, src },
                UnOp::ToNumeric => HbcOp::ToNumeric { dst, src },
                UnOp::ToPropertyKey => HbcOp::ToPropertyKey { dst, src },
                _ => {
                    return Err(LowerError::UnsupportedInstruction {
                        func: ctx.func_id,
                        message: "unexpected UnOp in simple unary dispatch".into(),
                    });
                }
            };
            ctx.emit(hbc);
            ctx.finish_dst(wb, dst);
            Ok(())
        }
    }
}

pub(super) fn lower_compare(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    op: CmpOp,
    lhs: ValueId,
    rhs: ValueId,
) -> Result<(), LowerError> {
    let l = ctx.read_reg8(lhs, 1)?;
    let r = ctx.read_reg8(rhs, 2)?;
    let (dst, wb) = ctx.prepare_dst_reg8(res, 0)?;
    let hbc = match op {
        CmpOp::Eq => HbcOp::Eq {
            dst,
            lhs: l,
            rhs: r,
        },
        CmpOp::NotEq => HbcOp::Neq {
            dst,
            lhs: l,
            rhs: r,
        },
        CmpOp::StrictEq => HbcOp::StrictEq {
            dst,
            lhs: l,
            rhs: r,
        },
        CmpOp::StrictNotEq => HbcOp::StrictNeq {
            dst,
            lhs: l,
            rhs: r,
        },
        CmpOp::Less => HbcOp::Less {
            dst,
            lhs: l,
            rhs: r,
        },
        CmpOp::LessEq => HbcOp::LessEq {
            dst,
            lhs: l,
            rhs: r,
        },
        CmpOp::Greater => HbcOp::Greater {
            dst,
            lhs: l,
            rhs: r,
        },
        CmpOp::GreaterEq => HbcOp::GreaterEq {
            dst,
            lhs: l,
            rhs: r,
        },
        CmpOp::In => HbcOp::IsIn {
            dst,
            lhs: l,
            rhs: r,
        },
        CmpOp::InstanceOf => HbcOp::InstanceOf {
            dst,
            lhs: l,
            rhs: r,
        },
    };
    ctx.emit(hbc);
    ctx.finish_dst(wb, dst);
    Ok(())
}

pub(super) fn lower_mov(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    src: ValueId,
) -> Result<(), LowerError> {
    let src_r = ctx.reg_of(src)?;
    ctx.write_result_reg(res, src_r)
}
/// Emit a scalar `Const` into `dst8` (`<= 255`), returning `Ok(true)` if handled as scalar.
pub(super) fn try_emit_scalar_const_reg8(
    ctx: &mut IselCtx<'_, '_>,
    cid: ConstId,
    dst8: Reg,
    aux_scratch_idx: usize,
    aux2_scratch_idx: Option<usize>,
    allow_literal_placeholder: bool,
) -> Result<bool, LowerError> {
    let Some(c) = ctx.module.consts.get(cid) else {
        ctx.emit(HbcOp::LoadConstUndefined { dst: dst8 });
        return Ok(true);
    };
    match c {
        Const::Undefined => {
            ctx.emit(HbcOp::LoadConstUndefined { dst: dst8 });
        }
        Const::Accessor(_) | Const::MethodAffiliate(_) => {
            if allow_literal_placeholder {
                ctx.emit(HbcOp::LoadConstUndefined { dst: dst8 });
            } else {
                return Err(LowerError::UnsupportedInstruction {
                    func: ctx.func_id,
                    message: format!("placeholder constant {c:?} invalid as standalone value"),
                });
            }
        }
        Const::BuiltinTypeIndex(_)
        | Const::EtsImplements(_)
        | Const::LiteralBufferRef(_)
        | Const::TypedArrayLiteral { .. } => {
            return Err(LowerError::UnsupportedInstruction {
                func: ctx.func_id,
                message: format!("non-JS constant {c:?} cannot be lowered to Hermes bytecode"),
            });
        }
        Const::Hole => {
            ctx.emit(HbcOp::LoadConstEmpty { dst: dst8 });
        }
        Const::Null | Const::LitNull(_) => {
            ctx.emit(HbcOp::LoadConstNull { dst: dst8 });
        }
        Const::Bool(true) => {
            ctx.emit(HbcOp::LoadConstTrue { dst: dst8 });
        }
        Const::Bool(false) => {
            ctx.emit(HbcOp::LoadConstFalse { dst: dst8 });
        }
        Const::Int8(b) => {
            if *b == 0 {
                ctx.emit(HbcOp::LoadConstZero { dst: dst8 });
            } else {
                ctx.emit(HbcOp::LoadConstInt {
                    dst: dst8,
                    value: i32::from(*b),
                });
            }
        }
        Const::Int32(raw) => {
            let v = *raw as i32;
            if v == 0 {
                ctx.emit(HbcOp::LoadConstZero { dst: dst8 });
            } else {
                ctx.emit(HbcOp::LoadConstInt {
                    dst: dst8,
                    value: v,
                });
            }
        }
        Const::Int64(v) => {
            if *v == 0 {
                ctx.emit(HbcOp::LoadConstZero { dst: dst8 });
            } else if let Ok(v32) = i32::try_from(*v) {
                ctx.emit(HbcOp::LoadConstInt {
                    dst: dst8,
                    value: v32,
                });
            } else {
                ctx.emit(HbcOp::LoadConstDouble {
                    dst: dst8,
                    raw_bits: (*v as f64).to_bits(),
                });
            }
        }
        Const::UInt64(v) => {
            if *v == 0 {
                ctx.emit(HbcOp::LoadConstZero { dst: dst8 });
            } else if let Ok(v32) = i32::try_from(*v) {
                ctx.emit(HbcOp::LoadConstInt {
                    dst: dst8,
                    value: v32,
                });
            } else {
                ctx.emit(HbcOp::LoadConstDouble {
                    dst: dst8,
                    raw_bits: (*v as f64).to_bits(),
                });
            }
        }
        Const::Float32(bits) => {
            let f = f64::from(f32::from_bits(*bits));
            let raw_bits = f.to_bits();
            if raw_bits == 0 {
                ctx.emit(HbcOp::LoadConstZero { dst: dst8 });
            } else {
                ctx.emit(HbcOp::LoadConstDouble {
                    dst: dst8,
                    raw_bits,
                });
            }
        }
        Const::Number(raw_bits) => {
            if *raw_bits == 0 {
                ctx.emit(HbcOp::LoadConstZero { dst: dst8 });
            } else {
                ctx.emit(HbcOp::LoadConstDouble {
                    dst: dst8,
                    raw_bits: *raw_bits,
                });
            }
        }
        Const::String(sym) => {
            let str_id = ctx.pool.intern_sym(ctx.module, *sym, false);
            ctx.emit(HbcOp::LoadConstString { dst: dst8, str_id });
        }
        Const::BigInt(sym) => {
            let bigint_id = ctx.pool.intern_bigint(ctx.module, *sym, ctx.func_id)?;
            ctx.emit(HbcOp::LoadConstBigInt {
                dst: dst8,
                bigint_id,
            });
        }
        Const::MethodRef { func, .. } => {
            if ctx.has_self_env(*func) {
                let Some(env_scratch) = aux2_scratch_idx else {
                    return Err(LowerError::UnsupportedInstruction {
                        func: ctx.func_id,
                        message: "MethodRef invalid as property key".into(),
                    });
                };
                let s_menv = super::calls_cls::alloc_self_env_reg8(
                    ctx,
                    *func,
                    erek_ir::EnvBase::Current,
                    &[],
                    aux_scratch_idx,
                    env_scratch,
                )?;
                ctx.emit(HbcOp::CreateClosure {
                    dst: dst8,
                    env: s_menv,
                    func_id: FunctionId(func.index() as u32),
                });
                ctx.emit(HbcOp::StoreToEnvironment {
                    env: s_menv,
                    slot: 0,
                    value: dst8,
                });
            } else {
                let env_r = super::calls_cls::resolve_closure_parent_env_reg8(
                    ctx,
                    *func,
                    erek_ir::EnvBase::Current,
                    &[],
                    aux_scratch_idx,
                )?;
                ctx.emit(HbcOp::CreateClosure {
                    dst: dst8,
                    env: env_r,
                    func_id: FunctionId(func.index() as u32),
                });
            }
        }
        Const::ArrayLiteral(_) | Const::ObjectLiteral { .. } => return Ok(false),
    }
    Ok(true)
}

pub(super) fn lower_load_const(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    cid: ConstId,
) -> Result<(), LowerError> {
    let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
    if try_emit_scalar_const_reg8(ctx, cid, dst8, 1, Some(2), false)? {
        ctx.finish_dst(wb, dst8);
        return Ok(());
    }
    match ctx.module.consts.get(cid) {
        Some(Const::ArrayLiteral(_)) => lower_alloc_array(ctx, res, Some(cid)),
        Some(Const::ObjectLiteral { .. }) => lower_alloc_object(ctx, res, cid),
        _ => {
            ctx.emit(HbcOp::LoadConstUndefined { dst: dst8 });
            ctx.finish_dst(wb, dst8);
            Ok(())
        }
    }
}
fn emit_single_array_const(
    ctx: &mut IselCtx<'_, '_>,
    items: &[ConstId],
    dst8: Reg,
    nested_slots: Option<(Reg, &std::collections::HashMap<ConstId, u16>)>,
) -> Result<(), LowerError> {
    if items.is_empty() {
        ctx.emit(HbcOp::NewArray { dst: dst8, size: 0 });
        return Ok(());
    }
    if items.len() <= usize::from(u16::MAX) {
        let mut sld_items: Vec<SldValue> = Vec::with_capacity(items.len());
        let mut all_sld = true;
        for &icid in items {
            if let Some(sv) = ctx.pool.try_const_to_sld_value(ctx.module, icid) {
                sld_items.push(sv);
            } else {
                all_sld = false;
                break;
            }
        }
        if all_sld {
            let (array_buf_idx, count) = ctx.pool.builder.add_array_literal(&sld_items)?;
            let cnt16 = count as u16;
            ctx.emit(HbcOp::NewArrayWithBuffer {
                dst: dst8,
                size_hint: cnt16,
                static_elements: cnt16,
                array_buf_idx,
            });
            return Ok(());
        }
    }

    let init_sz = u16::try_from(items.len()).unwrap_or(0);
    ctx.emit(HbcOp::NewArray {
        dst: dst8,
        size: init_sz,
    });
    let s_val = ISEL_SCRATCH_REGS[1];
    if items.len() > usize::from(u16::MAX)
        && let Ok(len32) = i32::try_from(items.len())
    {
        let len_id = ctx.pool.intern_str_lit(ctx.module, "length", true);
        let ic = ctx.alloc_write_ic();
        ctx.emit(HbcOp::LoadConstInt {
            dst: s_val,
            value: len32,
        });
        ctx.emit(HbcOp::PutByIdLoose {
            obj: dst8,
            value: s_val,
            cache_idx: ic,
            name_id: len_id,
        });
    }
    for (idx, &icid) in items.iter().enumerate() {
        if matches!(ctx.module.consts.get(icid), Some(Const::Hole)) {
            continue;
        }
        if !try_emit_scalar_const_reg8(ctx, icid, s_val, 2, Some(3), true)? {
            if let Some((env_r, map)) = nested_slots
                && let Some(&slot) = map.get(&icid)
            {
                ctx.emit(HbcOp::LoadFromEnvironment {
                    dst: s_val,
                    env: env_r,
                    slot,
                });
            } else {
                ctx.emit(HbcOp::LoadConstUndefined { dst: s_val });
            }
        }
        if let Ok(idx32) = u32::try_from(idx) {
            ctx.emit(HbcOp::DefineOwnByIndex {
                obj: dst8,
                value: s_val,
                index: idx32,
            });
        }
    }
    Ok(())
}

fn emit_single_object_const(
    ctx: &mut IselCtx<'_, '_>,
    keys: &[ConstId],
    values: &[ConstId],
    dst8: Reg,
    nested_slots: Option<(Reg, &std::collections::HashMap<ConstId, u16>)>,
) -> Result<(), LowerError> {
    if keys.is_empty() || keys.len() != values.len() {
        ctx.emit(HbcOp::NewObject { dst: dst8 });
        return Ok(());
    }
    if let Some((shape_id, val_buf_idx)) = ctx
        .pool
        .try_encode_v1_object_literal(ctx.module, keys, values)?
    {
        ctx.emit(HbcOp::NewObjectWithBufferV98 {
            dst: dst8,
            shape_id,
            val_buf_idx,
        });
        return Ok(());
    }

    ctx.emit(HbcOp::NewObject { dst: dst8 });
    let s_val = ISEL_SCRATCH_REGS[1];
    let s_key = ISEL_SCRATCH_REGS[2];
    let s_aux = ISEL_SCRATCH_REGS[3];
    for (&k_cid, &v_cid) in keys.iter().zip(values.iter()) {
        if !try_emit_scalar_const_reg8(ctx, v_cid, s_val, 2, Some(3), true)? {
            if let Some((env_r, map)) = nested_slots
                && let Some(&slot) = map.get(&v_cid)
            {
                ctx.emit(HbcOp::LoadFromEnvironment {
                    dst: s_val,
                    env: env_r,
                    slot,
                });
            } else {
                ctx.emit(HbcOp::LoadConstUndefined { dst: s_val });
            }
        }
        if matches!(
            ctx.module.consts.get(v_cid),
            Some(Const::MethodRef { func, .. }) if ctx.has_home_obj(*func)
        ) {
            ctx.emit(HbcOp::GetClosureEnvironment {
                dst: s_aux,
                closure: s_val,
            });
            ctx.emit(HbcOp::StoreToEnvironment {
                env: s_aux,
                slot: 1,
                value: dst8,
            });
        }
        let accessor_is_getter = match ctx.module.consts.get(v_cid) {
            Some(Const::MethodRef {
                kind: erek_ir::LitMethodKind::Getter,
                ..
            }) => Some(true),
            Some(Const::MethodRef {
                kind: erek_ir::LitMethodKind::Setter,
                ..
            }) => Some(false),
            _ => None,
        };
        if let Some(is_getter) = accessor_is_getter {
            if let Some(&Const::String(k_sym)) = ctx.module.consts.get(k_cid) {
                let str_id = ctx.pool.intern_sym(ctx.module, k_sym, false);
                ctx.emit(HbcOp::LoadConstString { dst: s_key, str_id });
            } else if !try_emit_scalar_const_reg8(ctx, k_cid, s_key, 3, None, false)? {
                return Err(LowerError::UnsupportedInstruction {
                    func: ctx.func_id,
                    message: format!("non-scalar object key constant {k_cid:?}"),
                });
            }
            ctx.emit(HbcOp::LoadConstUndefined { dst: s_aux });
            let (getter, setter) = if is_getter {
                (s_val, s_aux)
            } else {
                (s_aux, s_val)
            };
            ctx.emit(HbcOp::DefineOwnGetterSetterByVal {
                obj: dst8,
                key: s_key,
                getter,
                setter,
                enumerable: 1,
            });
            continue;
        }
        if let Some(Const::String(k_sym)) = ctx.module.consts.get(k_cid) {
            let k_sym = *k_sym;
            if ctx.module.sym.as_str(k_sym) == Some("__proto__") {
                ctx.emit_call_builtin_regs(
                    None,
                    HbcBuiltin::HermesBuiltinSilentSetPrototypeOf,
                    &[dst8, s_val],
                    3,
                )?;
                continue;
            }
            if let Some(idx) = ctx
                .module
                .sym
                .as_str(k_sym)
                .and_then(parse_ecma_array_index)
            {
                ctx.emit(HbcOp::DefineOwnByIndex {
                    obj: dst8,
                    value: s_val,
                    index: idx,
                });
                continue;
            }
            let name_id = ctx.pool.intern_sym(ctx.module, k_sym, true);
            let ic = ctx.alloc_write_ic();
            ctx.emit(HbcOp::DefineOwnById {
                obj: dst8,
                value: s_val,
                cache_idx: ic,
                name_id,
            });
        } else {
            if !try_emit_scalar_const_reg8(ctx, k_cid, s_key, 3, None, false)? {
                return Err(LowerError::UnsupportedInstruction {
                    func: ctx.func_id,
                    message: format!("non-scalar object key constant {k_cid:?}"),
                });
            }
            ctx.emit(HbcOp::DefineOwnByVal {
                obj: dst8,
                value: s_val,
                key: s_key,
                enumerable: 1,
            });
        }
    }
    Ok(())
}

fn materialize_aggregate_const_iteratively(
    ctx: &mut IselCtx<'_, '_>,
    root_cid: ConstId,
    dst8: Reg,
) -> Result<(), LowerError> {
    let mut postorder: Vec<ConstId> = Vec::new();
    let mut visited: HashSet<ConstId> = HashSet::new();
    let mut stack: Vec<(ConstId, bool)> = vec![(root_cid, false)];

    while let Some((cid, expanded)) = stack.pop() {
        if expanded {
            postorder.push(cid);
            continue;
        }
        if !visited.insert(cid) {
            continue;
        }
        match ctx.module.consts.get(cid) {
            Some(Const::ArrayLiteral(items)) => {
                stack.push((cid, true));
                for &child in items.iter().rev() {
                    if matches!(
                        ctx.module.consts.get(child),
                        Some(Const::ArrayLiteral(_) | Const::ObjectLiteral { .. })
                    ) {
                        stack.push((child, false));
                    }
                }
            }
            Some(Const::ObjectLiteral { values, .. }) => {
                stack.push((cid, true));
                for &child in values.iter().rev() {
                    if matches!(
                        ctx.module.consts.get(child),
                        Some(Const::ArrayLiteral(_) | Const::ObjectLiteral { .. })
                    ) {
                        stack.push((child, false));
                    }
                }
            }
            _ => {}
        }
    }

    if postorder.len() <= 1 {
        return match ctx.module.consts.get(root_cid).cloned() {
            Some(Const::ArrayLiteral(items)) => emit_single_array_const(ctx, &items, dst8, None),
            Some(Const::ObjectLiteral { keys, values }) => {
                emit_single_object_const(ctx, &keys, &values, dst8, None)
            }
            _ => {
                ctx.emit(HbcOp::NewObject { dst: dst8 });
                Ok(())
            }
        };
    }

    let sub_count = postorder.len() - 1;
    let s_env = ISEL_SCRATCH_REGS[4];
    ctx.emit(HbcOp::CreateTopLevelEnvironment {
        dst: s_env,
        size: sub_count as u32,
    });
    let mut slot_map: std::collections::HashMap<ConstId, u16> =
        std::collections::HashMap::with_capacity(sub_count);
    let s_tmp = ISEL_SCRATCH_REGS[0];

    for (idx, &cid) in postorder[..sub_count].iter().enumerate() {
        match ctx.module.consts.get(cid).cloned() {
            Some(Const::ArrayLiteral(items)) => {
                emit_single_array_const(ctx, &items, s_tmp, Some((s_env, &slot_map)))?;
            }
            Some(Const::ObjectLiteral { keys, values }) => {
                emit_single_object_const(ctx, &keys, &values, s_tmp, Some((s_env, &slot_map)))?;
            }
            _ => ctx.emit(HbcOp::LoadConstUndefined { dst: s_tmp }),
        }
        let slot = u16::try_from(idx).map_err(|_| LowerError::RegisterOverflow(ctx.func_id))?;
        ctx.emit(HbcOp::StoreToEnvironment {
            env: s_env,
            slot,
            value: s_tmp,
        });
        slot_map.insert(cid, slot);
    }

    match ctx.module.consts.get(root_cid).cloned() {
        Some(Const::ArrayLiteral(items)) => {
            emit_single_array_const(ctx, &items, dst8, Some((s_env, &slot_map)))
        }
        Some(Const::ObjectLiteral { keys, values }) => {
            emit_single_object_const(ctx, &keys, &values, dst8, Some((s_env, &slot_map)))
        }
        _ => {
            ctx.emit(HbcOp::NewObject { dst: dst8 });
            Ok(())
        }
    }
}
pub(super) fn lower_alloc_object(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    shape: ConstId,
) -> Result<(), LowerError> {
    let s_out = ISEL_SCRATCH_REGS[0];
    materialize_aggregate_const_iteratively(ctx, shape, s_out)?;
    ctx.write_result_reg(res, s_out)
}

pub(super) fn lower_alloc_array(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    shape: Option<ConstId>,
) -> Result<(), LowerError> {
    let Some(cid) = shape else {
        let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
        ctx.emit(HbcOp::NewArray { dst: dst8, size: 0 });
        ctx.finish_dst(wb, dst8);
        return Ok(());
    };
    let s_out = ISEL_SCRATCH_REGS[0];
    if matches!(ctx.module.consts.get(cid), Some(Const::ArrayLiteral(_))) {
        materialize_aggregate_const_iteratively(ctx, cid, s_out)?;
    } else {
        ctx.emit(HbcOp::NewArray {
            dst: s_out,
            size: 0,
        });
    }
    ctx.write_result_reg(res, s_out)
}

fn is_pure_ascii_literal_regex(pat: &str, flags: u32) -> Option<RegexSyntaxFlags> {
    // Only flags `g` (1), `m` (4), `s` (8), `y` (32) without `i`/`u`/`d`/`v`.
    const SAFE_MASK: u32 = (1 << 0) | (1 << 2) | (1 << 3) | (1 << 5);
    if (flags & !SAFE_MASK) != 0 || pat.len() > 255 {
        return None;
    }
    if pat == "(?:)" {
        return Some(encode_syntax_flags(flags));
    }
    if pat.is_empty() {
        return None;
    }
    for b in pat.bytes() {
        if !(0x20..=0x7E).contains(&b) {
            return None;
        }
        if matches!(
            b,
            b'.' | b'^'
                | b'$'
                | b'*'
                | b'+'
                | b'?'
                | b'('
                | b')'
                | b'['
                | b']'
                | b'{'
                | b'}'
                | b'|'
                | b'\\'
                | b'/'
        ) {
            return None;
        }
    }
    Some(encode_syntax_flags(flags))
}

fn encode_syntax_flags(flags: u32) -> RegexSyntaxFlags {
    let mut sf = RegexSyntaxFlags::empty();
    if (flags & (1 << 0)) != 0 {
        sf |= RegexSyntaxFlags::GLOBAL;
    }
    if (flags & (1 << 1)) != 0 {
        sf |= RegexSyntaxFlags::IGNORE_CASE;
    }
    if (flags & (1 << 2)) != 0 {
        sf |= RegexSyntaxFlags::MULTILINE;
    }
    if (flags & (1 << 3)) != 0 {
        sf |= RegexSyntaxFlags::DOT_ALL;
    }
    if (flags & (1 << 4)) != 0 {
        sf |= RegexSyntaxFlags::UNICODE;
    }
    if (flags & (1 << 5)) != 0 {
        sf |= RegexSyntaxFlags::STICKY;
    }
    sf
}

pub(super) fn lower_alloc_regexp(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    pattern: Sym,
    flags: u32,
) -> Result<(), LowerError> {
    let flags_str = decode_regexp_flags_string(flags);
    if let Some(pat_str) = ctx.module.sym.as_str(pattern)
        && let Some(sf) = is_pure_ascii_literal_regex(pat_str, flags)
    {
        let pat_str_owned = pat_str.to_owned();
        let hdr = RegexBytecodeHeader {
            marked_count: 0,
            loop_count: 0,
            syntax_flags: sf.bits(),
            constraints: 0,
        };
        let mut bc = Vec::with_capacity(6 + 2 + pat_str_owned.len() + 1);
        bc.extend_from_slice(&hdr.to_bytes());
        if pat_str_owned != "(?:)" {
            bc.push(HbcRegexOpcode::MatchNChar8 as u8);
            bc.push(pat_str_owned.len() as u8);
            bc.extend_from_slice(pat_str_owned.as_bytes());
        }
        bc.push(HbcRegexOpcode::Goal as u8);
        let regexp_id = ctx.pool.builder.add_regexp(bc);
        let pattern_id = ctx.pool.intern_sym(ctx.module, pattern, false);
        let flags_id = ctx.pool.intern_str_lit(ctx.module, &flags_str, false);
        let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
        ctx.emit(HbcOp::CreateRegExp {
            dst: dst8,
            pattern_id,
            flags_id,
            regexp_id,
        });
        ctx.finish_dst(wb, dst8);
        return Ok(());
    }

    let re_name = ctx.pool.intern_str_lit(ctx.module, "RegExp", true);
    let pat_id = ctx.pool.intern_sym(ctx.module, pattern, false);
    let flg_id = ctx.pool.intern_str_lit(ctx.module, &flags_str, false);
    let ic = ctx.alloc_read_ic();

    let s_out = ISEL_SCRATCH_REGS[0];
    let s_ctor = ISEL_SCRATCH_REGS[1];
    let s_u = ISEL_SCRATCH_REGS[2];
    let s_pat = ISEL_SCRATCH_REGS[3];
    let s_flg = ISEL_SCRATCH_REGS[4];
    ctx.emit(HbcOp::GetGlobalObject { dst: s_ctor });
    ctx.emit(HbcOp::TryGetById {
        dst: s_ctor,
        obj: s_ctor,
        cache_idx: ic,
        name_id: re_name,
    });
    ctx.emit(HbcOp::LoadConstUndefined { dst: s_u });
    ctx.emit(HbcOp::LoadConstString {
        dst: s_pat,
        str_id: pat_id,
    });
    ctx.emit(HbcOp::LoadConstString {
        dst: s_flg,
        str_id: flg_id,
    });
    ctx.emit(HbcOp::Call3 {
        dst: s_out,
        callee: s_ctor,
        arg0: s_u,
        arg1: s_pat,
        arg2: s_flg,
    });
    ctx.write_result_reg(res, s_out)
}

pub(super) fn lower_create_iter_result(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    value: ValueId,
    done: ValueId,
) -> Result<(), LowerError> {
    let val_r = ctx.read_reg8(value, 1)?;
    let done_r = ctx.read_reg8(done, 2)?;
    let s_obj = ISEL_SCRATCH_REGS[0];
    let val_id = ctx.pool.intern_str_lit(ctx.module, "value", true);
    let done_id = ctx.pool.intern_str_lit(ctx.module, "done", true);
    let ic1 = ctx.alloc_write_ic();
    let ic2 = ctx.alloc_write_ic();
    ctx.emit(HbcOp::NewObject { dst: s_obj });
    ctx.emit(HbcOp::DefineOwnById {
        obj: s_obj,
        value: val_r,
        cache_idx: ic1,
        name_id: val_id,
    });
    ctx.emit(HbcOp::DefineOwnById {
        obj: s_obj,
        value: done_r,
        cache_idx: ic2,
        name_id: done_id,
    });
    ctx.write_result_reg(res, s_obj)
}

pub(super) fn lower_load_symbol(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
) -> Result<(), LowerError> {
    let b_idx = ctx.builtin_idx(HbcBuiltin::GlobalThisSymbol)?;
    let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
    ctx.emit(HbcOp::GetBuiltinClosure {
        dst: dst8,
        builtin_idx: b_idx,
    });
    ctx.finish_dst(wb, dst8);
    Ok(())
}

pub(super) fn lower_load_new_target(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
) -> Result<(), LowerError> {
    let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
    ctx.emit(HbcOp::GetNewTarget { dst: dst8 });
    ctx.finish_dst(wb, dst8);
    Ok(())
}

pub(super) fn lower_load_global_object(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
) -> Result<(), LowerError> {
    let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
    ctx.emit(HbcOp::GetGlobalObject { dst: dst8 });
    ctx.finish_dst(wb, dst8);
    Ok(())
}

pub(super) fn lower_load_function(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
) -> Result<(), LowerError> {
    if let Some(rv) = res
        && ctx.used_vals.contains(&rv)
    {
        let Some(cls_reg) = ctx.alloc.cls_env_reg else {
            return Err(LowerError::UnsupportedInstruction {
                func: ctx.func_id,
                message: "Op::LoadFunction outside bound closure".into(),
            });
        };
        let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
        ctx.emit(HbcOp::LoadFromEnvironment {
            dst: dst8,
            env: cls_reg,
            slot: 0,
        });
        ctx.finish_dst(wb, dst8);
        return Ok(());
    }
    if res.is_some() {
        let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
        ctx.emit(HbcOp::LoadConstUndefined { dst: dst8 });
        ctx.finish_dst(wb, dst8);
    }
    Ok(())
}

pub(super) fn lower_get_unmapped_args(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
) -> Result<(), LowerError> {
    let lazy_reg = if let Some(la) = ctx.alloc.lazy_args_reg {
        la
    } else {
        let s0 = ISEL_SCRATCH_REGS[0];
        ctx.emit(HbcOp::LoadConstUndefined { dst: s0 });
        s0
    };
    if ctx.is_strict {
        ctx.emit(HbcOp::ReifyArgumentsStrict { lazy_reg });
    } else {
        ctx.emit(HbcOp::ReifyArgumentsLoose { lazy_reg });
    }
    ctx.write_result_reg(res, lazy_reg)
}

pub(super) fn lower_copy_rest_args(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    start_index: u16,
) -> Result<(), LowerError> {
    let s_idx = ISEL_SCRATCH_REGS[1];
    if start_index == 0 {
        ctx.emit(HbcOp::LoadConstZero { dst: s_idx });
    } else {
        ctx.emit(HbcOp::LoadConstInt {
            dst: s_idx,
            value: i32::from(start_index),
        });
    }
    ctx.emit_call_builtin_regs(res, HbcBuiltin::HermesBuiltinCopyRestArgs, &[s_idx], 0)
}
