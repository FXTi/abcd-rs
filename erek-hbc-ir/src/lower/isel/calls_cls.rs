//! Instruction selection for closures, calls, ES6 classes, `#private` fields,
//! and exception guards (`ADR-26` §2.2, `#111`).

use erek_hbc::isa::{FunctionId, HbcBuiltin, HbcOp, Reg};
use erek_ir::{
    CallKind, Const, ConstId, DefineClassData, EnvBase, FuncId, FunctionKind, LitMethodKind,
    SuperCheck, Sym, ValueId,
};

use crate::lower::error::LowerError;
use crate::lower::regalloc::ISEL_SCRATCH_REGS;

use super::{IselCtx, prop_env, trace_closure_def};

pub(super) fn lower_alloc_closure(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    func: ValueId,
) -> Result<(), LowerError> {
    let src_r = ctx.reg_of(func)?;
    ctx.write_result_reg(res, src_r)
}

pub(super) fn lower_define_func(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    body: FuncId,
    env: EnvBase,
    captures: &[(Sym, ValueId)],
    _length: u16,
) -> Result<(), LowerError> {
    if let Some(res_val) = res {
        if ctx.elided_cg_defs.contains(&res_val) {
            let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
            ctx.emit(HbcOp::LoadConstUndefined { dst: dst8 });
            ctx.finish_dst(wb, dst8);
            return Ok(());
        }
        if ctx.elided_gen_step_defs.contains_key(&res_val) {
            let env_r = resolve_closure_parent_env_reg8(ctx, body, env, captures, 0)?;
            return ctx.write_result_reg(res, env_r);
        }
    }

    if ctx.info.spawn_async_fids.contains(&body) {
        let b_idx = ctx.builtin_idx(HbcBuiltin::HermesBuiltinSpawnAsync)?;
        let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
        ctx.emit(HbcOp::GetBuiltinClosure {
            dst: dst8,
            builtin_idx: b_idx,
        });
        ctx.finish_dst(wb, dst8);
        return Ok(());
    }

    if ctx.has_self_env(body) {
        let s_fenv = alloc_self_env_reg8(ctx, body, env, captures, 1, 2)?;
        let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
        ctx.emit(HbcOp::CreateClosure {
            dst: dst8,
            env: s_fenv,
            func_id: FunctionId(body.index() as u32),
        });
        ctx.emit(HbcOp::StoreToEnvironment {
            env: s_fenv,
            slot: 0,
            value: dst8,
        });
        ctx.finish_dst(wb, dst8);
        return Ok(());
    }

    let parent_env_r = resolve_closure_parent_env_reg8(ctx, body, env, captures, 1)?;
    let closure_env_r = if captures.is_empty() {
        parent_env_r
    } else {
        let size =
            u32::try_from(captures.len()).map_err(|_| LowerError::RegisterOverflow(ctx.func_id))?;
        let s_cap_env = ISEL_SCRATCH_REGS[2];
        let parent_is_undef = matches!(env, EnvBase::Value(pv) if matches!(ctx.const_of_val(pv), Some(Const::Undefined)))
            || (matches!(env, EnvBase::Current) && ctx.is_root && ctx.alloc.cur_env_reg.is_none());
        if parent_is_undef {
            ctx.emit(HbcOp::CreateTopLevelEnvironment {
                dst: s_cap_env,
                size,
            });
        } else {
            ctx.emit(HbcOp::CreateEnvironmentV98 {
                dst: s_cap_env,
                parent_env: parent_env_r,
                size,
            });
        }
        for (slot_idx, &(_sym, cap_val)) in captures.iter().enumerate() {
            let slot =
                u16::try_from(slot_idx).map_err(|_| LowerError::RegisterOverflow(ctx.func_id))?;
            let val_r = ctx.read_reg8(cap_val, 3)?;
            ctx.emit(HbcOp::StoreToEnvironment {
                env: s_cap_env,
                slot,
                value: val_r,
            });
        }
        s_cap_env
    };

    let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
    ctx.emit(HbcOp::CreateClosure {
        dst: dst8,
        env: closure_env_r,
        func_id: FunctionId(body.index() as u32),
    });
    ctx.finish_dst(wb, dst8);
    Ok(())
}

pub(super) fn resolve_closure_parent_env_reg8(
    ctx: &mut IselCtx<'_, '_>,
    body: FuncId,
    env: EnvBase,
    captures: &[(Sym, ValueId)],
    scratch_slot: usize,
) -> Result<Reg, LowerError> {
    let needs_parent = ctx
        .info
        .func_needs_parent_env
        .get(body.index())
        .copied()
        .unwrap_or(false);
    if matches!(env, EnvBase::Value(pv) if matches!(ctx.const_of_val(pv), Some(Const::Undefined))) {
        let s = ISEL_SCRATCH_REGS[scratch_slot];
        if needs_parent && captures.is_empty() {
            ctx.emit(HbcOp::CreateTopLevelEnvironment { dst: s, size: 0 });
        } else {
            ctx.emit(HbcOp::LoadConstUndefined { dst: s });
        }
        return Ok(s);
    }
    if matches!(env, EnvBase::Current)
        && captures.is_empty()
        && ctx.is_root
        && ctx.alloc.cur_env_reg.is_none()
        && !needs_parent
    {
        let s = ISEL_SCRATCH_REGS[scratch_slot];
        ctx.emit(HbcOp::LoadConstUndefined { dst: s });
        return Ok(s);
    }
    prop_env::resolve_env_at_level_reg8(ctx, env, 0, scratch_slot)
}

pub(super) fn alloc_self_env_reg8(
    ctx: &mut IselCtx<'_, '_>,
    callee: FuncId,
    parent_env: EnvBase,
    captures: &[(Sym, ValueId)],
    outer_scratch: usize,
    env_scratch: usize,
) -> Result<Reg, LowerError> {
    let s_par = ISEL_SCRATCH_REGS[outer_scratch];
    let s_out = ISEL_SCRATCH_REGS[env_scratch];
    let needs_parent = ctx
        .info
        .func_needs_parent_env
        .get(callee.index())
        .copied()
        .unwrap_or(false)
        || !captures.is_empty();
    let parent_is_undef = matches!(
        parent_env,
        EnvBase::Value(pv) if matches!(ctx.const_of_val(pv), Some(Const::Undefined))
    ) || (matches!(parent_env, EnvBase::Current)
        && ctx.is_root
        && ctx.alloc.cur_env_reg.is_none());

    if !needs_parent && parent_is_undef {
        ctx.emit(HbcOp::CreateTopLevelEnvironment {
            dst: s_out,
            size: 2,
        });
        return Ok(s_out);
    }

    let base_env_r = if captures.is_empty() {
        if parent_is_undef {
            ctx.emit(HbcOp::CreateTopLevelEnvironment {
                dst: s_par,
                size: 0,
            });
            s_par
        } else {
            prop_env::resolve_env_at_level_reg8(ctx, parent_env, 0, outer_scratch)?
        }
    } else {
        let cap_size =
            u32::try_from(captures.len()).map_err(|_| LowerError::RegisterOverflow(ctx.func_id))?;
        if parent_is_undef {
            ctx.emit(HbcOp::CreateTopLevelEnvironment {
                dst: s_par,
                size: cap_size,
            });
        } else {
            let p_r = prop_env::resolve_env_at_level_reg8(ctx, parent_env, 0, env_scratch)?;
            ctx.emit(HbcOp::CreateEnvironmentV98 {
                dst: s_par,
                parent_env: p_r,
                size: cap_size,
            });
        }
        for (slot_idx, &(_sym, cap_val)) in captures.iter().enumerate() {
            let slot =
                u16::try_from(slot_idx).map_err(|_| LowerError::RegisterOverflow(ctx.func_id))?;
            let val_r = ctx.read_reg8(cap_val, env_scratch)?;
            ctx.emit(HbcOp::StoreToEnvironment {
                env: s_par,
                slot,
                value: val_r,
            });
        }
        s_par
    };

    ctx.emit(HbcOp::CreateEnvironmentV98 {
        dst: s_out,
        parent_env: base_env_r,
        size: 2,
    });
    Ok(s_out)
}

fn try_lower_v1_create_generator_call(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    callee: ValueId,
    args: &[ValueId],
    kind: CallKind,
) -> Result<bool, LowerError> {
    if !matches!(kind, CallKind::Direct | CallKind::Dynamic) || args.len() != 1 {
        return Ok(false);
    }
    let Some((_, _, cg_fid, false)) = trace_closure_def(ctx.module, callee) else {
        return Ok(false);
    };
    if !ctx.info.create_gen_fids.contains(&cg_fid) {
        return Ok(false);
    }

    let step_arg = args[0];
    if let Some(&step_fid) = ctx.elided_gen_step_cls.get(&step_arg) {
        let env_r = ctx.read_reg8(step_arg, 1)?;
        let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
        ctx.emit(HbcOp::CreateGenerator {
            dst: dst8,
            env: env_r,
            func_id: FunctionId(step_fid.index() as u32),
        });
        ctx.finish_dst(wb, dst8);
        return Ok(true);
    }

    if let Some((_, _, step_fid, false)) = trace_closure_def(ctx.module, step_arg) {
        let cls_r = ctx.read_reg8(step_arg, 1)?;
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
        return Ok(true);
    }

    Ok(false)
}
pub(super) fn lower_call(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    callee: ValueId,
    this: Option<ValueId>,
    args: &[ValueId],
    kind: CallKind,
) -> Result<(), LowerError> {
    if try_lower_v1_create_generator_call(ctx, res, callee, args, kind)? {
        return Ok(());
    }
    if matches!(kind, CallKind::Direct | CallKind::Dynamic)
        && args.len() == 1
        && let Some((_, _, c_fid, false)) = trace_closure_def(ctx.module, callee)
        && ctx.info.check_this_uninit_fids.contains(&c_fid)
    {
        return lower_throw_if_super_not_called(ctx, res, args[0], SuperCheck::Rebind);
    }

    match kind {
        CallKind::Direct | CallKind::Dynamic => lower_normal_call(ctx, res, callee, this, args),
        CallKind::ClassInit => {
            let callee_r = ctx.read_reg8(callee, 1)?;
            let this_r = if let Some(tv) = this {
                ctx.read_reg8(tv, 2)?
            } else {
                let s2 = ISEL_SCRATCH_REGS[2];
                ctx.emit(HbcOp::LoadConstUndefined { dst: s2 });
                s2
            };
            let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
            ctx.emit(HbcOp::Call1 {
                dst: dst8,
                callee: callee_r,
                arg0: this_r,
            });
            ctx.finish_dst(wb, dst8);
            Ok(())
        }
        CallKind::Apply => {
            let b_idx = ctx.builtin_idx(HbcBuiltin::HermesBuiltinFunctionPrototypeApply)?;
            let callee_r = ctx.read_reg8(callee, 1)?;
            let this_r = if let Some(tv) = this {
                ctx.read_reg8(tv, 2)?
            } else {
                let s2 = ISEL_SCRATCH_REGS[2];
                ctx.emit(HbcOp::LoadConstUndefined { dst: s2 });
                s2
            };
            let arr_r = if let Some(&av) = args.first() {
                ctx.read_reg8(av, 3)?
            } else {
                let s3 = ISEL_SCRATCH_REGS[3];
                ctx.emit(HbcOp::NewArray { dst: s3, size: 0 });
                s3
            };
            let s_apply = ISEL_SCRATCH_REGS[4];
            ctx.emit(HbcOp::GetBuiltinClosure {
                dst: s_apply,
                builtin_idx: b_idx,
            });
            let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
            ctx.emit(HbcOp::Call3 {
                dst: dst8,
                callee: s_apply,
                arg0: callee_r,
                arg1: this_r,
                arg2: arr_r,
            });
            ctx.finish_dst(wb, dst8);
            Ok(())
        }
        CallKind::New => lower_construct_call(ctx, res, callee, args),
        CallKind::NewSpread => lower_new_spread_call(ctx, res, callee, args),
        CallKind::Super | CallKind::SuperArrow => {
            lower_super_call(ctx, res, callee, args, kind == CallKind::Super)
        }
        CallKind::SuperSpread => lower_super_spread_call(ctx, res, callee, args, false),
        CallKind::SuperForwardAllArgs => lower_super_spread_call(ctx, res, callee, args, true),
    }
}

fn lower_normal_call(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    callee: ValueId,
    this: Option<ValueId>,
    args: &[ValueId],
) -> Result<(), LowerError> {
    match args.len() {
        0..=3 => {
            let callee_r = ctx.read_reg8(callee, 0)?;
            let this_r = if let Some(tv) = this {
                ctx.read_reg8(tv, 1)?
            } else {
                let s1 = ISEL_SCRATCH_REGS[1];
                ctx.emit(HbcOp::LoadConstUndefined { dst: s1 });
                s1
            };
            let mut a_regs = [ISEL_SCRATCH_REGS[2]; 3];
            for (i, &av) in args.iter().enumerate() {
                a_regs[i] = ctx.read_reg8(av, 2 + i)?;
            }
            let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
            match args.len() {
                0 => ctx.emit(HbcOp::Call1 {
                    dst: dst8,
                    callee: callee_r,
                    arg0: this_r,
                }),
                1 => ctx.emit(HbcOp::Call2 {
                    dst: dst8,
                    callee: callee_r,
                    arg0: this_r,
                    arg1: a_regs[0],
                }),
                2 => ctx.emit(HbcOp::Call3 {
                    dst: dst8,
                    callee: callee_r,
                    arg0: this_r,
                    arg1: a_regs[0],
                    arg2: a_regs[1],
                }),
                3 => ctx.emit(HbcOp::Call4 {
                    dst: dst8,
                    callee: callee_r,
                    arg0: this_r,
                    arg1: a_regs[0],
                    arg2: a_regs[1],
                    arg3: a_regs[2],
                }),
                _ => {
                    return Err(LowerError::UnsupportedInstruction {
                        func: ctx.func_id,
                        message: "unexpected inline call arity".into(),
                    });
                }
            }
            ctx.finish_dst(wb, dst8);
            Ok(())
        }
        _ => {
            let argc = u32::try_from(1usize.saturating_add(args.len()))
                .map_err(|_| LowerError::RegisterOverflow(ctx.func_id))?;
            if let Some(tv) = this {
                let tr = ctx.reg_of(tv)?;
                ctx.stage_call_this(tr)?;
            } else {
                let s_u = ISEL_SCRATCH_REGS[1];
                ctx.emit(HbcOp::LoadConstUndefined { dst: s_u });
                ctx.stage_call_this(s_u)?;
            }
            for (i, &av) in args.iter().enumerate() {
                ctx.stage_call_val((i + 1) as u32, av)?;
            }
            let callee_r = ctx.read_reg8(callee, 1)?;
            let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
            if argc <= 255 {
                ctx.emit(HbcOp::Call {
                    dst: dst8,
                    callee: callee_r,
                    argc,
                });
            } else {
                let s_nt = ISEL_SCRATCH_REGS[2];
                let s_argc = ISEL_SCRATCH_REGS[3];
                let argc_i32 =
                    i32::try_from(argc).map_err(|_| LowerError::RegisterOverflow(ctx.func_id))?;
                ctx.emit(HbcOp::LoadConstUndefined { dst: s_nt });
                ctx.emit(HbcOp::LoadConstInt {
                    dst: s_argc,
                    value: argc_i32,
                });
                ctx.emit(HbcOp::CallWithNewTargetLong {
                    dst: dst8,
                    callee: callee_r,
                    new_target: s_nt,
                    argc_reg: s_argc,
                });
            }
            ctx.finish_dst(wb, dst8);
            Ok(())
        }
    }
}
fn lower_construct_call(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    callee: ValueId,
    args: &[ValueId],
) -> Result<(), LowerError> {
    let argc = u32::try_from(1usize.saturating_add(args.len()))
        .map_err(|_| LowerError::RegisterOverflow(ctx.func_id))?;
    for (i, &av) in args.iter().enumerate() {
        ctx.stage_call_val((i + 1) as u32, av)?;
    }
    let callee_r = ctx.read_reg8(callee, 1)?;
    let s_this = ISEL_SCRATCH_REGS[2];
    let s_ret = ISEL_SCRATCH_REGS[3];
    let s_out = ISEL_SCRATCH_REGS[0];
    let cache_idx = ctx.alloc_read_ic();
    ctx.emit(HbcOp::CreateThisForNew {
        dst: s_this,
        closure: callee_r,
        cache_idx,
    });
    ctx.stage_call_this(s_this)?;
    if argc <= 255 {
        ctx.emit(HbcOp::Construct {
            dst: s_ret,
            callee: callee_r,
            argc,
        });
    } else {
        let s_argc = ISEL_SCRATCH_REGS[4];
        let argc_i32 =
            i32::try_from(argc).map_err(|_| LowerError::RegisterOverflow(ctx.func_id))?;
        ctx.emit(HbcOp::LoadConstInt {
            dst: s_argc,
            value: argc_i32,
        });
        ctx.emit(HbcOp::CallWithNewTargetLong {
            dst: s_ret,
            callee: callee_r,
            new_target: callee_r,
            argc_reg: s_argc,
        });
    }
    ctx.emit(HbcOp::SelectObject {
        dst: s_out,
        this_obj: s_this,
        constructed: s_ret,
    });
    ctx.write_result_reg(res, s_out)
}

fn lower_new_spread_call(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    callee: ValueId,
    args: &[ValueId],
) -> Result<(), LowerError> {
    let callee_r = ctx.read_reg8(callee, 1)?;
    let arr_r = if let Some(&av) = args.first() {
        ctx.read_reg8(av, 2)?
    } else {
        let s2 = ISEL_SCRATCH_REGS[2];
        ctx.emit(HbcOp::NewArray { dst: s2, size: 0 });
        s2
    };
    let s_refl = ISEL_SCRATCH_REGS[3];
    let s_fn = ISEL_SCRATCH_REGS[4];
    let s_out = ISEL_SCRATCH_REGS[0];
    let refl_id = ctx.pool.intern_str_lit(ctx.module, "Reflect", true);
    let cons_id = ctx.pool.intern_str_lit(ctx.module, "construct", true);
    let ic1 = ctx.alloc_read_ic();
    let ic2 = ctx.alloc_read_ic();
    ctx.emit(HbcOp::GetGlobalObject { dst: s_refl });
    ctx.emit(HbcOp::TryGetById {
        dst: s_refl,
        obj: s_refl,
        cache_idx: ic1,
        name_id: refl_id,
    });
    ctx.emit(HbcOp::GetById {
        dst: s_fn,
        obj: s_refl,
        cache_idx: ic2,
        name_id: cons_id,
    });
    ctx.emit(HbcOp::Call3 {
        dst: s_out,
        callee: s_fn,
        arg0: s_refl,
        arg1: callee_r,
        arg2: arr_r,
    });
    ctx.write_result_reg(res, s_out)
}

fn resolve_super_ctor_reg8(
    ctx: &mut IselCtx<'_, '_>,
    callee: ValueId,
    walk_parent: bool,
    dst_scratch: usize,
) -> Result<Reg, LowerError> {
    if matches!(ctx.const_of_val(callee), Some(Const::Undefined)) {
        return Err(LowerError::UnsupportedInstruction {
            func: ctx.func_id,
            message: "CallKind::Super* with undefined active constructor".into(),
        });
    }
    let s = ISEL_SCRATCH_REGS[dst_scratch];
    let c_r = ctx.read_reg8(callee, dst_scratch)?;
    ctx.emit_mov(s, c_r);
    if walk_parent {
        ctx.emit(HbcOp::LoadParentNoTraps { dst: s, obj: s });
    }
    Ok(s)
}

fn lower_super_call(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    callee: ValueId,
    args: &[ValueId],
    walk_parent: bool,
) -> Result<(), LowerError> {
    let argc = u32::try_from(1usize.saturating_add(args.len()))
        .map_err(|_| LowerError::RegisterOverflow(ctx.func_id))?;
    for (i, &av) in args.iter().enumerate() {
        ctx.stage_call_val((i + 1) as u32, av)?;
    }
    let s_sup = resolve_super_ctor_reg8(ctx, callee, walk_parent, 1)?;
    let s_nt = ISEL_SCRATCH_REGS[2];
    let s_this = ISEL_SCRATCH_REGS[3];
    let s_out = ISEL_SCRATCH_REGS[0];
    let cache_idx = ctx.alloc_read_ic();
    ctx.emit(HbcOp::GetNewTarget { dst: s_nt });
    ctx.emit(HbcOp::CreateThisForSuper {
        dst: s_this,
        super_ctor: s_sup,
        new_target: s_nt,
        cache_idx,
    });
    ctx.stage_call_this(s_this)?;
    if let Ok(argc8) = u8::try_from(argc) {
        ctx.emit(HbcOp::CallWithNewTarget {
            dst: s_out,
            callee: s_sup,
            new_target: s_nt,
            argc: argc8,
        });
    } else {
        let s_argc = ISEL_SCRATCH_REGS[4];
        let argc_i32 =
            i32::try_from(argc).map_err(|_| LowerError::RegisterOverflow(ctx.func_id))?;
        ctx.emit(HbcOp::LoadConstInt {
            dst: s_argc,
            value: argc_i32,
        });
        ctx.emit(HbcOp::CallWithNewTargetLong {
            dst: s_out,
            callee: s_sup,
            new_target: s_nt,
            argc_reg: s_argc,
        });
    }
    ctx.emit(HbcOp::SelectObject {
        dst: s_out,
        this_obj: s_this,
        constructed: s_out,
    });
    ctx.write_result_reg(res, s_out)
}

fn lower_super_spread_call(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    callee: ValueId,
    args: &[ValueId],
    forward_all_args: bool,
) -> Result<(), LowerError> {
    let s_sup = resolve_super_ctor_reg8(ctx, callee, true, 1)?;
    let s_arr = if forward_all_args {
        let s2 = ISEL_SCRATCH_REGS[2];
        ctx.emit(HbcOp::LoadConstUndefined { dst: s2 });
        if ctx.is_strict {
            ctx.emit(HbcOp::ReifyArgumentsStrict { lazy_reg: s2 });
        } else {
            ctx.emit(HbcOp::ReifyArgumentsLoose { lazy_reg: s2 });
        }
        s2
    } else if let Some(&av) = args.first() {
        ctx.read_reg8(av, 2)?
    } else {
        let s2 = ISEL_SCRATCH_REGS[2];
        ctx.emit(HbcOp::NewArray { dst: s2, size: 0 });
        s2
    };
    let s_nt = ISEL_SCRATCH_REGS[3];
    let s_refl = ISEL_SCRATCH_REGS[4];
    let s_out = ISEL_SCRATCH_REGS[0];
    ctx.emit(HbcOp::GetNewTarget { dst: s_nt });
    let refl_id = ctx.pool.intern_str_lit(ctx.module, "Reflect", true);
    let cons_id = ctx.pool.intern_str_lit(ctx.module, "construct", true);
    let ic1 = ctx.alloc_read_ic();
    let ic2 = ctx.alloc_read_ic();
    ctx.emit(HbcOp::GetGlobalObject { dst: s_refl });
    ctx.emit(HbcOp::TryGetById {
        dst: s_refl,
        obj: s_refl,
        cache_idx: ic1,
        name_id: refl_id,
    });
    ctx.emit(HbcOp::GetById {
        dst: s_out,
        obj: s_refl,
        cache_idx: ic2,
        name_id: cons_id,
    });
    ctx.emit(HbcOp::Call4 {
        dst: s_out,
        callee: s_out,
        arg0: s_refl,
        arg1: s_sup,
        arg2: s_arr,
        arg3: s_nt,
    });
    ctx.write_result_reg(res, s_out)
}
pub(crate) fn extract_class_member_fids(
    module: &erek_ir::Module,
    data: &DefineClassData,
) -> Vec<FuncId> {
    extract_class_member_pairs(module, data)
        .into_iter()
        .map(|(_, fid, _, _)| fid)
        .collect()
}

fn extract_class_member_pairs(
    module: &erek_ir::Module,
    data: &DefineClassData,
) -> Vec<(ConstId, FuncId, bool, LitMethodKind)> {
    let mut raw_pairs: Vec<(ConstId, FuncId, LitMethodKind)> = Vec::new();
    let mut non_static_num: Option<usize> = None;

    match module.consts.get(data.members) {
        Some(Const::ArrayLiteral(elems)) => {
            let mut idx = 0usize;
            while idx < elems.len() {
                let cid = elems[idx];
                match module.consts.get(cid) {
                    Some(Const::MethodAffiliate(_)) => {
                        idx += 1;
                    }
                    Some(Const::Int32(n)) if idx + 1 >= elems.len() => {
                        non_static_num = Some(*n as usize);
                        break;
                    }
                    _ => {
                        if idx + 1 < elems.len()
                            && let Some(Const::MethodRef { func, kind }) =
                                module.consts.get(elems[idx + 1])
                        {
                            raw_pairs.push((cid, *func, *kind));
                            idx += 2;
                            continue;
                        }
                        idx += 1;
                    }
                }
            }
        }
        Some(Const::ObjectLiteral { keys, values }) => {
            for (&k_cid, &v_cid) in keys.iter().zip(values.iter()) {
                if let Some(Const::MethodRef { func, kind }) = module.consts.get(v_cid) {
                    raw_pairs.push((k_cid, *func, *kind));
                }
            }
        }
        _ => {}
    }

    let mut out = Vec::with_capacity(raw_pairs.len());
    for (m_idx, (k_cid, fid, lit_kind)) in raw_pairs.into_iter().enumerate() {
        let (is_static, eff_kind) = if let Some(attr) = data.member_attrs.get(m_idx) {
            let k = match attr.kind {
                FunctionKind::Getter => LitMethodKind::Getter,
                FunctionKind::Setter => LitMethodKind::Setter,
                _ => lit_kind,
            };
            (attr.is_static, k)
        } else {
            let st = non_static_num.is_some_and(|ns| m_idx >= ns);
            (st, lit_kind)
        };
        out.push((k_cid, fid, is_static, eff_kind));
    }
    out
}

pub(super) fn lower_define_class(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    data: &DefineClassData,
) -> Result<(), LowerError> {
    let ctor_has_self = ctx.has_self_env(data.ctor);
    let env_r = if ctor_has_self {
        alloc_self_env_reg8(ctx, data.ctor, EnvBase::Current, &[], 4, 2)?
    } else {
        resolve_closure_parent_env_reg8(ctx, data.ctor, EnvBase::Current, &[], 2)?
    };
    let s_cls = ISEL_SCRATCH_REGS[0];
    let s_home = ISEL_SCRATCH_REGS[1];
    let ctor_fid = FunctionId(data.ctor.index() as u32);

    let effective_heritage = data
        .heritage
        .filter(|&hv| !matches!(ctx.const_of_val(hv), Some(Const::Hole)));

    if let Some(super_val) = effective_heritage {
        let super_r = ctx.read_reg8(super_val, 3)?;
        ctx.emit(HbcOp::CreateDerivedClass {
            dst_closure: s_cls,
            dst_home_obj: s_home,
            env: env_r,
            super_class: super_r,
            func_id: ctor_fid,
        });
    } else {
        ctx.emit(HbcOp::CreateBaseClass {
            dst_closure: s_cls,
            dst_home_obj: s_home,
            env: env_r,
            func_id: ctor_fid,
        });
    }
    if ctor_has_self {
        ctx.emit(HbcOp::StoreToEnvironment {
            env: env_r,
            slot: 0,
            value: s_cls,
        });
        ctx.emit(HbcOp::StoreToEnvironment {
            env: env_r,
            slot: 1,
            value: s_home,
        });
    }

    let members = extract_class_member_pairs(ctx.module, data);
    if !members.is_empty() {
        let s_fn = ISEL_SCRATCH_REGS[3];
        let s_key = ISEL_SCRATCH_REGS[4];
        for (key_cid, m_fid, is_static, m_kind) in members {
            let target_obj = if is_static { s_cls } else { s_home };
            if ctx.has_self_env(m_fid) {
                let s_menv = alloc_self_env_reg8(ctx, m_fid, EnvBase::Current, &[], 4, 2)?;
                ctx.emit(HbcOp::CreateClosure {
                    dst: s_fn,
                    env: s_menv,
                    func_id: FunctionId(m_fid.index() as u32),
                });
                ctx.emit(HbcOp::StoreToEnvironment {
                    env: s_menv,
                    slot: 0,
                    value: s_fn,
                });
                ctx.emit(HbcOp::StoreToEnvironment {
                    env: s_menv,
                    slot: 1,
                    value: target_obj,
                });
            } else {
                let m_env_r =
                    resolve_closure_parent_env_reg8(ctx, m_fid, EnvBase::Current, &[], 2)?;
                ctx.emit(HbcOp::CreateClosure {
                    dst: s_fn,
                    env: m_env_r,
                    func_id: FunctionId(m_fid.index() as u32),
                });
            }
            if !super::compute::try_emit_scalar_const_reg8(ctx, key_cid, s_key, 2, None, false)? {
                return Err(LowerError::UnsupportedInstruction {
                    func: ctx.func_id,
                    message: format!("non-scalar class member key constant {key_cid:?}"),
                });
            }
            match m_kind {
                LitMethodKind::Getter => {
                    let s_undef = ISEL_SCRATCH_REGS[2];
                    ctx.emit(HbcOp::LoadConstUndefined { dst: s_undef });
                    ctx.emit(HbcOp::DefineOwnGetterSetterByVal {
                        obj: target_obj,
                        key: s_key,
                        getter: s_fn,
                        setter: s_undef,
                        enumerable: 0,
                    });
                }
                LitMethodKind::Setter => {
                    let s_undef = ISEL_SCRATCH_REGS[2];
                    ctx.emit(HbcOp::LoadConstUndefined { dst: s_undef });
                    ctx.emit(HbcOp::DefineOwnGetterSetterByVal {
                        obj: target_obj,
                        key: s_key,
                        getter: s_undef,
                        setter: s_fn,
                        enumerable: 0,
                    });
                }
                _ => {
                    ctx.emit(HbcOp::DefineOwnByVal {
                        obj: target_obj,
                        value: s_fn,
                        key: s_key,
                        enumerable: 0,
                    });
                }
            }
        }
    }

    ctx.write_result_reg(res, s_cls)
}
fn load_private_sym_reg8(
    ctx: &mut IselCtx<'_, '_>,
    level: u16,
    slot: u16,
    env_scratch: usize,
    sym_scratch: usize,
) -> Result<Reg, LowerError> {
    let env_r = prop_env::resolve_env_at_level_reg8(ctx, EnvBase::Current, level, env_scratch)?;
    let s_sym = ISEL_SCRATCH_REGS[sym_scratch];
    ctx.emit(HbcOp::LoadFromEnvironment {
        dst: s_sym,
        env: env_r,
        slot,
    });
    Ok(s_sym)
}

pub(super) fn lower_create_private_names(
    ctx: &mut IselCtx<'_, '_>,
    count: u16,
    names: ConstId,
) -> Result<(), LowerError> {
    let Some(ce) = ctx.alloc.cur_env_reg else {
        return Ok(());
    };
    let s_env = ISEL_SCRATCH_REGS[1];
    ctx.emit(HbcOp::CreateEnvironmentV98 {
        dst: s_env,
        parent_env: ce,
        size: u32::from(count),
    });
    ctx.emit_mov(ce, s_env);

    let elem_cids: &[ConstId] = match ctx.module.consts.get(names) {
        Some(Const::ArrayLiteral(items)) | Some(Const::TypedArrayLiteral { items, .. }) => items,
        _ => &[],
    };
    let s_sym = ISEL_SCRATCH_REGS[2];
    for slot in 0..count {
        let desc_id = elem_cids
            .get(usize::from(slot))
            .and_then(|&cid| ctx.module.consts.get(cid))
            .and_then(|c| match c {
                Const::String(sym) => Some(ctx.pool.intern_sym(ctx.module, *sym, false)),
                _ => None,
            })
            .unwrap_or_else(|| ctx.pool.intern_str_lit(ctx.module, "#private", false));
        ctx.emit(HbcOp::CreatePrivateName {
            dst: s_sym,
            desc_id,
        });
        ctx.emit(HbcOp::StoreToEnvironment {
            env: ce,
            slot,
            value: s_sym,
        });
    }
    Ok(())
}

pub(super) fn lower_load_private(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    level: u16,
    slot: u16,
    obj: ValueId,
) -> Result<(), LowerError> {
    let obj_r = ctx.read_reg8(obj, 1)?;
    let s_sym = load_private_sym_reg8(ctx, level, slot, 2, 3)?;
    let cache_idx = ctx.alloc_private_ic();
    let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
    ctx.emit(HbcOp::GetOwnPrivateBySym {
        dst: dst8,
        obj: obj_r,
        cache_idx,
        sym: s_sym,
    });
    ctx.finish_dst(wb, dst8);
    Ok(())
}

pub(super) fn lower_store_private(
    ctx: &mut IselCtx<'_, '_>,
    level: u16,
    slot: u16,
    obj: ValueId,
    value: ValueId,
) -> Result<(), LowerError> {
    let obj_r = ctx.read_reg8(obj, 1)?;
    let val_r = ctx.read_reg8(value, 2)?;
    let s_sym = load_private_sym_reg8(ctx, level, slot, 3, 4)?;
    let cache_idx = ctx.alloc_private_ic();
    ctx.emit(HbcOp::PutOwnPrivateBySym {
        obj: obj_r,
        value: val_r,
        cache_idx,
        sym: s_sym,
    });
    Ok(())
}

pub(super) fn lower_define_private(
    ctx: &mut IselCtx<'_, '_>,
    level: u16,
    slot: u16,
    obj: ValueId,
    value: ValueId,
) -> Result<(), LowerError> {
    let obj_r = ctx.read_reg8(obj, 1)?;
    let val_r = ctx.read_reg8(value, 2)?;
    let s_sym = load_private_sym_reg8(ctx, level, slot, 3, 4)?;
    ctx.emit(HbcOp::AddOwnPrivateBySym {
        obj: obj_r,
        value: val_r,
        sym: s_sym,
    });
    Ok(())
}

pub(super) fn lower_test_private(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    level: u16,
    slot: u16,
    obj: ValueId,
) -> Result<(), LowerError> {
    let obj_r = ctx.read_reg8(obj, 1)?;
    let s_sym = load_private_sym_reg8(ctx, level, slot, 2, 3)?;
    let cache_idx = ctx.alloc_private_ic();
    let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
    ctx.emit(HbcOp::PrivateIsIn {
        dst: dst8,
        sym: s_sym,
        obj: obj_r,
        cache_idx,
    });
    ctx.finish_dst(wb, dst8);
    Ok(())
}

pub(super) fn lower_throw(ctx: &mut IselCtx<'_, '_>, value: ValueId) -> Result<(), LowerError> {
    let val_r = ctx.read_reg8(value, 0)?;
    ctx.emit(HbcOp::Throw { value: val_r });
    Ok(())
}

pub(super) fn lower_throw_if_super_not_called(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    value: ValueId,
    kind: SuperCheck,
) -> Result<(), LowerError> {
    let val_r = ctx.read_reg8(value, 1)?;
    match kind {
        SuperCheck::NotCalled => {
            let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
            ctx.emit(HbcOp::ThrowIfEmpty {
                dst: dst8,
                src: val_r,
            });
            ctx.emit(HbcOp::ThrowIfUndefined {
                dst: dst8,
                src: dst8,
            });
            ctx.finish_dst(wb, dst8);
            Ok(())
        }
        SuperCheck::Rebind => {
            let l_ok = ctx.alloc_sym_label();
            ctx.emit(HbcOp::JmpUndefined {
                target: l_ok,
                cond: val_r,
            });
            ctx.emit(HbcOp::ThrowIfThisInitialized {
                checked_this: val_r,
            });
            ctx.bind_internal_label(l_ok);
            ctx.write_result_reg(res, val_r)
        }
    }
}

pub(super) fn lower_throw_if_hole(
    ctx: &mut IselCtx<'_, '_>,
    res: Option<ValueId>,
    value: ValueId,
) -> Result<(), LowerError> {
    let val_r = ctx.read_reg8(value, 1)?;
    let (dst8, wb) = ctx.prepare_dst_reg8(res, 0)?;
    ctx.emit(HbcOp::ThrowIfEmpty {
        dst: dst8,
        src: val_r,
    });
    ctx.finish_dst(wb, dst8);
    Ok(())
}

pub(super) fn lower_throw_builtin_error(
    ctx: &mut IselCtx<'_, '_>,
    builtin: HbcBuiltin,
    msg: &str,
) -> Result<(), LowerError> {
    let s_msg = ISEL_SCRATCH_REGS[1];
    let str_id = ctx.pool.intern_str_lit(ctx.module, msg, false);
    ctx.emit(HbcOp::LoadConstString { dst: s_msg, str_id });
    ctx.emit_call_builtin_regs(None, builtin, &[s_msg], 0)
}

pub(super) fn lower_throw_if_not_object(
    ctx: &mut IselCtx<'_, '_>,
    value: ValueId,
) -> Result<(), LowerError> {
    let val_r = ctx.read_reg8(value, 1)?;
    let msg_id = ctx
        .pool
        .intern_str_lit(ctx.module, "Value must be an object", false);
    let s_msg = ISEL_SCRATCH_REGS[2];
    ctx.emit(HbcOp::LoadConstString {
        dst: s_msg,
        str_id: msg_id,
    });
    let b_idx = ctx.builtin_idx(HbcBuiltin::HermesBuiltinEnsureObject)?;
    ctx.stage_call_arg(1, val_r)?;
    ctx.stage_call_arg(2, s_msg)?;
    let s_out = ISEL_SCRATCH_REGS[0];
    ctx.emit(HbcOp::CallBuiltin {
        dst: s_out,
        builtin_idx: b_idx,
        argc: 3,
    });
    Ok(())
}
