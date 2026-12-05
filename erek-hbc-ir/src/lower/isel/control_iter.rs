//! Instruction selection for ES6/async/`for..in` iteration, `CreateGenerator`,
//! and block terminators (`Branch`, `CondBranch`, `Switch`, `Return`) (`ADR-26` §2.2, `#111`).

use std::collections::{BTreeMap, HashSet};

use erek_hbc::isa::{FunctionId, HbcBuiltin, HbcOp, Reg, StringId};
use erek_ir::{BlockId, Const, ConstId, SwitchData, ValueId};

use crate::lower::error::LowerError;
use crate::lower::regalloc::ISEL_SCRATCH_REGS;

use super::{IselCtx, compute, trace_closure_def};

fn emit_ensure_object(ctx: &mut IselCtx<'_, '_>, val_r: Reg, msg: &str) -> Result<(), LowerError> {
    let msg_id = ctx.pool.intern_str_lit(ctx.module, msg, false);
    let s_msg = ISEL_SCRATCH_REGS[4];
    ctx.emit(HbcOp::LoadConstString {
        dst: s_msg,
        str_id: msg_id,
    });
    let b_idx = ctx.builtin_idx(HbcBuiltin::HermesBuiltinEnsureObject)?;
    ctx.stage_call_arg(1, val_r)?;
    ctx.stage_call_arg(2, s_msg)?;
    let s_tmp = ISEL_SCRATCH_REGS[3];
    ctx.emit(HbcOp::CallBuiltin {
        dst: s_tmp,
        builtin_idx: b_idx,
        argc: 3,
    });
    Ok(())
}

pub(super) fn lower_get_iterator(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    obj: ValueId,
) -> Result<(), LowerError> {
    let obj_r = ctx.read_reg8(obj, 1)?;
    let sym_b = ctx.builtin_idx(HbcBuiltin::GlobalThisSymbol)?;
    let iter_name = ctx.pool.intern_str_lit(ctx.module, "iterator", true);
    let ic = ctx.alloc_read_ic();
    let s_sym = ISEL_SCRATCH_REGS[2];
    let s_out = ISEL_SCRATCH_REGS[0];
    ctx.emit(HbcOp::GetBuiltinClosure {
        dst: s_sym,
        builtin_idx: sym_b,
    });
    ctx.emit(HbcOp::GetById {
        dst: s_sym,
        obj: s_sym,
        cache_idx: ic,
        name_id: iter_name,
    });
    ctx.emit(HbcOp::GetByVal {
        dst: s_sym,
        obj: obj_r,
        key: s_sym,
    });
    ctx.emit(HbcOp::Call1 {
        dst: s_out,
        callee: s_sym,
        arg0: obj_r,
    });
    emit_ensure_object(ctx, s_out, "Iterator is not an object")?;
    ctx.write_result_reg(res, s_out)
}

pub(super) fn lower_get_async_iterator(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    obj: ValueId,
) -> Result<(), LowerError> {
    let obj_r = ctx.read_reg8(obj, 1)?;
    let b_idx = ctx.builtin_idx(HbcBuiltin::HermesBuiltinMakeAsyncIterator)?;
    let s_fn = ISEL_SCRATCH_REGS[2];
    let s_u = ISEL_SCRATCH_REGS[3];
    let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
    ctx.emit(HbcOp::GetBuiltinClosure {
        dst: s_fn,
        builtin_idx: b_idx,
    });
    ctx.emit(HbcOp::LoadConstUndefined { dst: s_u });
    ctx.emit(HbcOp::Call2 {
        dst: dst8,
        callee: s_fn,
        arg0: s_u,
        arg1: obj_r,
    });
    ctx.finish_dst(wb, dst8);
    Ok(())
}

pub(super) fn lower_iterator_next(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    iterator: ValueId,
) -> Result<(), LowerError> {
    let iter_r = ctx.read_reg8(iterator, 1)?;
    let next_id = ctx.pool.intern_str_lit(ctx.module, "next", true);
    let ic = ctx.alloc_read_ic();
    let s_fn = ISEL_SCRATCH_REGS[2];
    let s_out = ISEL_SCRATCH_REGS[0];
    ctx.emit(HbcOp::GetById {
        dst: s_fn,
        obj: iter_r,
        cache_idx: ic,
        name_id: next_id,
    });
    ctx.emit(HbcOp::Call1 {
        dst: s_out,
        callee: s_fn,
        arg0: iter_r,
    });
    emit_ensure_object(ctx, s_out, "Iterator.next() did not return an object")?;
    ctx.write_result_reg(res, s_out)
}

pub(super) fn lower_iterator_return(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    iterator: ValueId,
) -> Result<(), LowerError> {
    let iter_r = ctx.read_reg8(iterator, 1)?;
    if res.is_none() {
        ctx.emit(HbcOp::IteratorClose {
            iter_or_idx: iter_r,
            ignore_inner_exception: false,
        });
        return Ok(());
    }

    let ret_id = ctx.pool.intern_str_lit(ctx.module, "return", true);
    let val_id = ctx.pool.intern_str_lit(ctx.module, "value", true);
    let done_id = ctx.pool.intern_str_lit(ctx.module, "done", true);
    let ic = ctx.alloc_read_ic();
    let w1 = ctx.alloc_write_ic();
    let w2 = ctx.alloc_write_ic();
    let s_fn = ISEL_SCRATCH_REGS[2];
    let s_tmp = ISEL_SCRATCH_REGS[3];
    let s_out = ISEL_SCRATCH_REGS[0];
    let l_missing = ctx.alloc_sym_label();
    let l_end = ctx.alloc_sym_label();

    ctx.emit(HbcOp::GetById {
        dst: s_fn,
        obj: iter_r,
        cache_idx: ic,
        name_id: ret_id,
    });
    ctx.emit(HbcOp::JmpUndefined {
        target: l_missing,
        cond: s_fn,
    });
    ctx.emit(HbcOp::LoadConstNull { dst: s_tmp });
    ctx.emit(HbcOp::JStrictEqual {
        target: l_missing,
        lhs: s_fn,
        rhs: s_tmp,
    });
    ctx.emit(HbcOp::Call1 {
        dst: s_out,
        callee: s_fn,
        arg0: iter_r,
    });
    emit_ensure_object(ctx, s_out, "Iterator.return() did not return an object")?;
    ctx.emit(HbcOp::Jmp { target: l_end });

    ctx.bind_internal_label(l_missing);
    ctx.emit(HbcOp::NewObject { dst: s_out });
    ctx.emit(HbcOp::LoadConstUndefined { dst: s_tmp });
    ctx.emit(HbcOp::DefineOwnById {
        obj: s_out,
        value: s_tmp,
        cache_idx: w1,
        name_id: val_id,
    });
    ctx.emit(HbcOp::LoadConstTrue { dst: s_tmp });
    ctx.emit(HbcOp::DefineOwnById {
        obj: s_out,
        value: s_tmp,
        cache_idx: w2,
        name_id: done_id,
    });

    ctx.bind_internal_label(l_end);
    ctx.write_result_reg(res, s_out)
}
pub(super) fn lower_iterator_throw(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    iterator: ValueId,
) -> Result<(), LowerError> {
    let iter_r = ctx.read_reg8(iterator, 1)?;
    let thr_id = ctx.pool.intern_str_lit(ctx.module, "throw", true);
    let msg_id =
        ctx.pool
            .intern_str_lit(ctx.module, "Iterator does not have a throw method", false);
    let ic = ctx.alloc_read_ic();
    let s_fn = ISEL_SCRATCH_REGS[2];
    let s_tmp = ISEL_SCRATCH_REGS[3];
    let s_out = ISEL_SCRATCH_REGS[0];
    let l_missing = ctx.alloc_sym_label();
    let l_end = ctx.alloc_sym_label();

    ctx.emit(HbcOp::GetById {
        dst: s_fn,
        obj: iter_r,
        cache_idx: ic,
        name_id: thr_id,
    });
    ctx.emit(HbcOp::JmpUndefined {
        target: l_missing,
        cond: s_fn,
    });
    ctx.emit(HbcOp::LoadConstNull { dst: s_tmp });
    ctx.emit(HbcOp::JStrictEqual {
        target: l_missing,
        lhs: s_fn,
        rhs: s_tmp,
    });
    ctx.emit(HbcOp::Call1 {
        dst: s_out,
        callee: s_fn,
        arg0: iter_r,
    });
    emit_ensure_object(ctx, s_out, "Iterator.throw() did not return an object")?;
    ctx.emit(HbcOp::Jmp { target: l_end });

    ctx.bind_internal_label(l_missing);
    ctx.emit(HbcOp::IteratorClose {
        iter_or_idx: iter_r,
        ignore_inner_exception: false,
    });
    ctx.emit(HbcOp::LoadConstString {
        dst: s_tmp,
        str_id: msg_id,
    });
    let b_err = ctx.builtin_idx(HbcBuiltin::HermesBuiltinThrowTypeError)?;
    ctx.stage_call_arg(1, s_tmp)?;
    ctx.emit(HbcOp::CallBuiltin {
        dst: s_out,
        builtin_idx: b_err,
        argc: 2,
    });

    ctx.bind_internal_label(l_end);
    ctx.write_result_reg(res, s_out)
}

pub(super) fn lower_get_prop_iterator(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    obj: ValueId,
) -> Result<(), LowerError> {
    let s_obj = ctx.copy_to_scratch(obj, 1)?;
    let s_plist = ISEL_SCRATCH_REGS[2];
    let s_idx = ISEL_SCRATCH_REGS[3];
    let s_size = ISEL_SCRATCH_REGS[4];
    let s_env = ISEL_SCRATCH_REGS[0];

    ctx.emit(HbcOp::LoadConstZero { dst: s_idx });
    ctx.emit(HbcOp::LoadConstZero { dst: s_size });
    ctx.emit(HbcOp::GetPNameList {
        prop_list: s_plist,
        obj: s_obj,
        iter_idx: s_idx,
        list_size: s_size,
    });
    ctx.emit(HbcOp::CreateTopLevelEnvironment {
        dst: s_env,
        size: 4,
    });
    ctx.emit(HbcOp::StoreToEnvironment {
        env: s_env,
        slot: 0,
        value: s_plist,
    });
    ctx.emit(HbcOp::StoreToEnvironment {
        env: s_env,
        slot: 1,
        value: s_obj,
    });
    ctx.emit(HbcOp::StoreToEnvironment {
        env: s_env,
        slot: 2,
        value: s_idx,
    });
    ctx.emit(HbcOp::StoreToEnvironment {
        env: s_env,
        slot: 3,
        value: s_size,
    });
    ctx.write_result_reg(res, s_env)
}

pub(super) fn lower_next_prop_name(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    iterator: ValueId,
) -> Result<(), LowerError> {
    let env_r = ctx.read_reg8(iterator, 0)?;
    let s_plist = ISEL_SCRATCH_REGS[1];
    let s_obj = ISEL_SCRATCH_REGS[2];
    let s_idx = ISEL_SCRATCH_REGS[3];
    let s_size = ISEL_SCRATCH_REGS[4];
    let l_empty = ctx.alloc_sym_label();
    let l_done = ctx.alloc_sym_label();

    ctx.emit(HbcOp::LoadFromEnvironment {
        dst: s_plist,
        env: env_r,
        slot: 0,
    });
    ctx.emit(HbcOp::JmpUndefined {
        target: l_empty,
        cond: s_plist,
    });
    ctx.emit(HbcOp::LoadFromEnvironment {
        dst: s_obj,
        env: env_r,
        slot: 1,
    });
    ctx.emit(HbcOp::LoadFromEnvironment {
        dst: s_idx,
        env: env_r,
        slot: 2,
    });
    ctx.emit(HbcOp::LoadFromEnvironment {
        dst: s_size,
        env: env_r,
        slot: 3,
    });
    // `env_r` may occupy `s0`; write `GetNextPName` output into `s_plist` first, after saving
    // updated `s_idx` back to `env_r` slot 2.
    ctx.emit(HbcOp::GetNextPName {
        dst: s_plist,
        prop_list: s_plist,
        obj: s_obj,
        iter_idx: s_idx,
        list_size: s_size,
    });
    ctx.emit(HbcOp::StoreToEnvironment {
        env: env_r,
        slot: 2,
        value: s_idx,
    });
    ctx.emit(HbcOp::Jmp { target: l_done });

    ctx.bind_internal_label(l_empty);
    ctx.emit(HbcOp::LoadConstUndefined { dst: s_plist });

    ctx.bind_internal_label(l_done);
    ctx.write_result_reg(res, s_plist)
}

pub(super) fn lower_create_generator_op(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    func: ValueId,
) -> Result<(), LowerError> {
    if let Some((_, _, step_fid, _)) = trace_closure_def(ctx.module, func) {
        let cls_r = ctx.read_reg8(func, 1)?;
        let s_env = ISEL_SCRATCH_REGS[2];
        ctx.emit(HbcOp::GetClosureEnvironment {
            dst: s_env,
            closure: cls_r,
        });
        let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
        ctx.emit(HbcOp::CreateGenerator {
            dst: dst8,
            env: s_env,
            func_id: FunctionId(step_fid.index() as u32),
        });
        ctx.finish_dst(wb, dst8);
        return Ok(());
    }
    Err(LowerError::UnsupportedInstruction {
        func: ctx.func_id,
        message: "Op::CreateGenerator target is not a statically traceable generator closure"
            .into(),
    })
}
pub(super) fn lower_branch(ctx: &mut IselCtx<'_, '_>, dest: BlockId) -> Result<(), LowerError> {
    let from_bb = ctx.cur_bb;
    ctx.emit_inline_edge_copies(from_bb, dest)?;
    let target = ctx.block_sym_label(dest)?;
    ctx.emit(HbcOp::Jmp { target });
    Ok(())
}

pub(super) fn lower_cond_branch(
    ctx: &mut IselCtx<'_, '_>,
    cond: ValueId,
    true_dest: BlockId,
    false_dest: BlockId,
) -> Result<(), LowerError> {
    let from_bb = ctx.cur_bb;
    let cond_r = ctx.read_reg8(cond, 0)?;
    if true_dest == false_dest {
        let target = ctx.edge_target_label(from_bb, true_dest)?;
        ctx.emit(HbcOp::Jmp { target });
        return Ok(());
    }
    let t_lbl = ctx.edge_target_label(from_bb, true_dest)?;
    let f_lbl = ctx.edge_target_label(from_bb, false_dest)?;
    ctx.emit(HbcOp::JmpTrue {
        target: t_lbl,
        cond: cond_r,
    });
    ctx.emit(HbcOp::Jmp { target: f_lbl });
    Ok(())
}

fn const_as_switch_u32(c: &Const) -> Option<u32> {
    match *c {
        Const::Int8(b) => Some(u32::from(b)),
        Const::Int32(raw) => ((raw as i32) >= 0).then_some(raw),
        Const::Int64(v) => u32::try_from(v).ok(),
        Const::UInt64(v) => u32::try_from(v).ok(),
        Const::Number(bits) => {
            let f = f64::from_bits(bits);
            if f.is_finite() && f >= 0.0 && f <= f64::from(u32::MAX) && (f as u32 as f64) == f {
                Some(f as u32)
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(super) fn lower_switch(ctx: &mut IselCtx<'_, '_>, sw: &SwitchData) -> Result<(), LowerError> {
    let from_bb = ctx.cur_bb;
    if sw.cases.is_empty() {
        return lower_branch(ctx, sw.default_dest);
    }

    // 1. Dense `UIntSwitchImm` fast path (`>= 2` distinct `u32` cases, dense span).
    let mut all_u32 = true;
    let mut u_map: BTreeMap<u32, BlockId> = BTreeMap::new();
    for &(cid, target_bb) in &sw.cases {
        if let Some(c) = ctx.module.consts.get(cid)
            && let Some(uv) = const_as_switch_u32(c)
        {
            u_map.entry(uv).or_insert(target_bb);
        } else {
            all_u32 = false;
            break;
        }
    }
    if all_u32
        && u_map.len() >= 2
        && let (Some(&min), Some(&max)) = (u_map.keys().next(), u_map.keys().next_back())
    {
        let span = u64::from(max) - u64::from(min) + 1;
        let max_dense = (u_map.len() as u64) * 4 + 16;
        if span <= 4096 && span <= max_dense {
            let val_r = ctx.read_reg8(sw.discriminant, 0)?;
            let default_target = ctx.edge_target_label(from_bb, sw.default_dest)?;
            let mut cases = Vec::with_capacity(span as usize);
            for v in min..=max {
                let lbl = if let Some(&tb) = u_map.get(&v) {
                    ctx.edge_target_label(from_bb, tb)?
                } else {
                    default_target
                };
                cases.push((v, lbl));
            }
            ctx.emit(HbcOp::UIntSwitchImm {
                val: val_r,
                default_target,
                min,
                max,
                cases,
            });
            return Ok(());
        }
    }

    // 2. All-string `StringSwitchImm` fast path (`>= 2` distinct string cases).
    let mut all_strings = true;
    let mut seen_strs: HashSet<StringId> = HashSet::new();
    let mut str_cases_raw: Vec<(StringId, BlockId)> = Vec::new();
    for &(cid, target_bb) in &sw.cases {
        if let Some(Const::String(sym)) = ctx.module.consts.get(cid) {
            let sid = ctx.pool.intern_sym(ctx.module, *sym, false);
            if seen_strs.insert(sid) {
                str_cases_raw.push((sid, target_bb));
            }
        } else {
            all_strings = false;
            break;
        }
    }
    if all_strings && str_cases_raw.len() >= 2 {
        let val_r = ctx.read_reg8(sw.discriminant, 0)?;
        let table_id = *ctx.next_string_switch_id;
        *ctx.next_string_switch_id = ctx.next_string_switch_id.wrapping_add(1);
        let default_target = ctx.edge_target_label(from_bb, sw.default_dest)?;
        let mut cases = Vec::with_capacity(str_cases_raw.len());
        for (sid, tb) in str_cases_raw {
            let lbl = ctx.edge_target_label(from_bb, tb)?;
            cases.push((sid, lbl));
        }
        ctx.emit(HbcOp::StringSwitchImm {
            val: val_r,
            table_id,
            default_target,
            cases,
        });
        return Ok(());
    }

    // 3. General `JStrictEqual` cascade preserving first-match-wins order (`N20`).
    let val_r = ctx.read_reg8(sw.discriminant, 0)?;
    let mut seen_cids: HashSet<ConstId> = HashSet::new();
    for &(cid, target_bb) in &sw.cases {
        if !seen_cids.insert(cid) {
            continue;
        }
        let s_case = ISEL_SCRATCH_REGS[1];
        if !compute::try_emit_scalar_const_reg8(ctx, cid, s_case, 2, Some(3), false)? {
            return Err(LowerError::UnsupportedInstruction {
                func: ctx.func_id,
                message: format!("non-scalar switch case constant {cid:?}"),
            });
        }
        let lbl = ctx.edge_target_label(from_bb, target_bb)?;
        ctx.emit(HbcOp::JStrictEqual {
            target: lbl,
            lhs: val_r,
            rhs: s_case,
        });
    }
    let def_lbl = ctx.edge_target_label(from_bb, sw.default_dest)?;
    ctx.emit(HbcOp::Jmp { target: def_lbl });
    Ok(())
}

fn find_this_param_val(ctx: &IselCtx<'_, '_>) -> Option<ValueId> {
    let slots = ctx.func.frame_abi.slots;
    if !slots.this {
        return None;
    }
    let idx = usize::from(slots.func) + usize::from(slots.new_target);
    ctx.func.params.get(idx).copied()
}

pub(super) fn lower_return(
    ctx: &mut IselCtx<'_, '_>,
    value: Option<ValueId>,
) -> Result<(), LowerError> {
    if ctx
        .info
        .is_ir_base_class_ctor
        .get(ctx.func_id.index())
        .copied()
        .unwrap_or(false)
        && let Some(this_pval) = find_this_param_val(ctx)
    {
        let this_r = ctx.read_reg8(this_pval, 1)?;
        if let Some(v) = value {
            let val_r = ctx.read_reg8(v, 2)?;
            let s_ret = ISEL_SCRATCH_REGS[0];
            ctx.emit(HbcOp::SelectObject {
                dst: s_ret,
                this_obj: this_r,
                constructed: val_r,
            });
            ctx.emit(HbcOp::Ret { value: s_ret });
        } else {
            ctx.emit(HbcOp::Ret { value: this_r });
        }
        return Ok(());
    }

    if let Some(v) = value {
        let val_r = ctx.read_reg8(v, 0)?;
        ctx.emit(HbcOp::Ret { value: val_r });
    } else {
        let s0 = ISEL_SCRATCH_REGS[0];
        ctx.emit(HbcOp::LoadConstUndefined { dst: s0 });
        ctx.emit(HbcOp::Ret { value: s0 });
    }
    Ok(())
}
