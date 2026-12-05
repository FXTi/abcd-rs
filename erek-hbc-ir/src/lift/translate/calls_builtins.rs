//! Version-aware outgoing frame-tail calls (`Call`, `Call1`..`Call4`, `CallDirect`,
//! `CallRequire`), `CreateThis` + `Construct` + `SelectObject` (`CallKind::New`),
//! `DirectEval`, `GetBuiltinClosure`, `JmpBuiltinIs` / `JmpBuiltinIsNot`, and
//! `CallBuiltin` across all 66 `HbcBuiltin` variants (`v84`–`v99`).

use erek_hbc::isa::{HbcBuiltin, HbcBuiltinKind, HbcOp, Label, Reg, call_arg_reg_for};
use erek_ir::{BinOp, CallKind, CmpOp, Const, EnvBase, FuncId, Op, OwnStoreKind, ValueId};

use crate::lift::backend::HbcLiftBackend;
use crate::lift::diamond::PendingDiamond;
use crate::lift::error::LiftError;

use super::FnLiftCtx;
use super::prop_env::TrackedExclKey;

pub(super) fn translate_calls_builtins<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    op: &HbcOp,
) -> Result<(), LiftError> {
    let wk = ctx.backend.base().wk;
    let common = ctx.backend.base().common;

    match *op {
        HbcOp::Call { dst, callee, argc } => {
            let callee_v = ctx.read_reg(callee);
            let (this_opt, args) = read_frame_call_args(ctx, argc, true);
            invalidate_call_args(ctx, this_opt, &args);
            let res = if ctx.spawn_async_closures.contains(&callee_v)
                && args.len() >= 3
                && ctx.async_wrapper_closures.contains(&args[0])
            {
                ctx.emit_val(Op::Call {
                    callee: args[0],
                    this: Some(args[1]),
                    args: vec![args[2]],
                    kind: CallKind::Apply,
                })
            } else {
                ctx.emit_val(Op::Call {
                    callee: callee_v,
                    this: this_opt,
                    args,
                    kind: CallKind::Dynamic,
                })
            };
            ctx.write_reg(dst, res);
        }
        HbcOp::Call1 { dst, callee, arg0 } => {
            emit_inline_call(ctx, dst, callee, arg0, &[]);
        }
        HbcOp::Call2 {
            dst,
            callee,
            arg0,
            arg1,
        } => {
            emit_inline_call(ctx, dst, callee, arg0, &[arg1]);
        }
        HbcOp::Call3 {
            dst,
            callee,
            arg0,
            arg1,
            arg2,
        } => {
            emit_inline_call(ctx, dst, callee, arg0, &[arg1, arg2]);
        }
        HbcOp::Call4 {
            dst,
            callee,
            arg0,
            arg1,
            arg2,
            arg3,
        } => {
            let callee_v = ctx.read_reg(callee);
            let t_v = ctx.read_reg(arg0);
            let a1 = ctx.read_reg(arg1);
            let a2 = ctx.read_reg(arg2);
            let a3 = ctx.read_reg(arg3);
            let res = if ctx.spawn_async_closures.contains(&callee_v)
                && ctx.async_wrapper_closures.contains(&a1)
            {
                ctx.emit_val(Op::Call {
                    callee: a1,
                    this: Some(a2),
                    args: vec![a3],
                    kind: CallKind::Apply,
                })
            } else {
                let this_opt = if ctx.backend.is_const_undefined(t_v) {
                    None
                } else {
                    Some(t_v)
                };
                invalidate_call_args(ctx, this_opt, &[a1, a2, a3]);
                ctx.emit_val(Op::Call {
                    callee: callee_v,
                    this: this_opt,
                    args: vec![a1, a2, a3],
                    kind: CallKind::Dynamic,
                })
            };
            ctx.write_reg(dst, res);
        }
        HbcOp::CallDirect { dst, argc, func_id } => {
            let target_fn = ctx
                .file
                .function(func_id)
                .ok_or(LiftError::InvalidFunctionId {
                    id: func_id,
                    function_count: ctx.file.functions.len(),
                })?;
            let length = u16::try_from(target_fn.explicit_param_count()).unwrap_or(u16::MAX);
            let (this_opt, args) = read_frame_call_args(ctx, u32::from(argc), true);
            invalidate_call_args(ctx, this_opt, &args);
            let def = ctx.emit_val(Op::DefineFunc {
                body: FuncId::new(func_id.0),
                env: EnvBase::Current,
                captures: Vec::new(),
                length,
            });
            let cls = ctx.emit_val(Op::AllocClosure { func: def });
            let res = ctx.emit_val(Op::Call {
                callee: cls,
                this: this_opt,
                args,
                kind: CallKind::Direct,
            });
            ctx.write_reg(dst, res);
        }
        HbcOp::CallRequire {
            dst,
            callee,
            mod_idx,
        } => {
            let callee_v = ctx.read_reg(callee);
            let res = if ctx.file.header.options.cjs_modules_statically_resolved {
                let spec_sym = ctx.backend.intern_str(&format!("cjs_module_{mod_idx}"));
                let spec_cid = ctx.backend.intern_const(Const::String(spec_sym));
                let spec_v = ctx.emit_const_val(spec_cid);
                ctx.emit_val(Op::RequireModule { specifier: spec_v })
            } else {
                let idx_cid = if mod_idx <= i32::MAX as u32 {
                    ctx.backend.intern_const(Const::Int32(mod_idx))
                } else {
                    ctx.backend
                        .intern_const(Const::Number(f64::from(mod_idx).to_bits()))
                };
                let idx_v = ctx.emit_const_val(idx_cid);
                ctx.emit_val(Op::Call {
                    callee: callee_v,
                    this: None,
                    args: vec![idx_v],
                    kind: CallKind::Dynamic,
                })
            };
            ctx.write_reg(dst, res);
        }
        HbcOp::CreateThis {
            dst,
            prototype,
            closure,
        } => {
            let proto_v = ctx.read_reg(prototype);
            let _ = ctx.read_reg(closure);
            let res = if ctx.facts.non_escaping_create_this[ctx.cur_pc] {
                ctx.emit_const_val(common.undefined)
            } else {
                let (marker_dst, marker_v) = ctx.emit_diamond_marker();
                ctx.pending_diamonds.push(PendingDiamond::CreateThis {
                    marker_dst,
                    proto: proto_v,
                    loc: ctx.cur_loc,
                });
                marker_v
            };
            ctx.write_reg(dst, res);
        }
        HbcOp::Construct { dst, callee, argc } => {
            let callee_v = ctx.read_reg(callee);
            let (_, args) = read_frame_call_args(ctx, argc, true);
            invalidate_call_args(ctx, None, &args);
            let res = ctx.emit_val(Op::Call {
                callee: callee_v,
                this: None,
                args,
                kind: CallKind::New,
            });
            ctx.constructed_new_vals.insert(res);
            ctx.write_reg(dst, res);
        }
        HbcOp::SelectObject {
            dst,
            this_obj,
            constructed,
        } => {
            let t_v = ctx.read_reg(this_obj);
            let c_v = ctx.read_reg(constructed);
            if ctx.constructed_new_vals.contains(&c_v) {
                ctx.write_reg(dst, c_v);
            } else {
                let (marker_dst, marker_v) = ctx.emit_diamond_marker();
                ctx.pending_diamonds.push(PendingDiamond::SelectObject {
                    marker_dst,
                    this_obj: t_v,
                    constructed: c_v,
                    loc: ctx.cur_loc,
                });
                ctx.write_reg(dst, marker_v);
            }
        }
        HbcOp::DirectEval { dst, eval_text, .. } => {
            let text_v = ctx.read_reg(eval_text);
            let eval_fn = ctx.emit_val(Op::TryGetGlobal {
                name: wk.eval,
                default: None,
            });
            let res = ctx.emit_val(Op::Call {
                callee: eval_fn,
                this: None,
                args: vec![text_v],
                kind: CallKind::Dynamic,
            });
            ctx.write_reg(dst, res);
        }
        HbcOp::GetBuiltinClosure { dst, builtin_idx } => {
            let builtin = HbcBuiltin::from_index(ctx.file.version, builtin_idx).ok_or(
                LiftError::InvalidBuiltinIndex {
                    version: ctx.file.version,
                    builtin_idx,
                },
            )?;
            let fn_v = materialize_builtin_closure(ctx, builtin);
            ctx.write_reg(dst, fn_v);
        }
        HbcOp::JmpBuiltinIs {
            target,
            builtin_idx,
            cond,
        } => {
            emit_jmp_builtin_is(ctx, target, builtin_idx, cond, false)?;
        }
        HbcOp::JmpBuiltinIsNot {
            target,
            builtin_idx,
            cond,
        } => {
            emit_jmp_builtin_is(ctx, target, builtin_idx, cond, true)?;
        }
        HbcOp::CallBuiltin {
            dst,
            builtin_idx,
            argc,
        } => {
            let builtin = HbcBuiltin::from_index(ctx.file.version, builtin_idx).ok_or(
                LiftError::InvalidBuiltinIndex {
                    version: ctx.file.version,
                    builtin_idx,
                },
            )?;
            let (_, args) = read_frame_call_args(ctx, argc, false);
            translate_call_builtin(ctx, dst, builtin, args);
        }

        _ => unreachable!("dispatched exclusively to calls_builtins"),
    }

    Ok(())
}

fn emit_jmp_builtin_is<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    target: Label,
    builtin_idx: u8,
    cond: Reg,
    negate: bool,
) -> Result<(), LiftError> {
    let builtin = HbcBuiltin::from_index(ctx.file.version, builtin_idx).ok_or(
        LiftError::InvalidBuiltinIndex {
            version: ctx.file.version,
            builtin_idx,
        },
    )?;
    let cond_v = ctx.read_reg(cond);
    let builtin_v = materialize_builtin_closure(ctx, builtin);
    let cmp_op = if negate {
        CmpOp::StrictNotEq
    } else {
        CmpOp::StrictEq
    };
    let cmp = ctx.emit_val(Op::Compare {
        op: cmp_op,
        lhs: cond_v,
        rhs: builtin_v,
    });
    let true_dest = ctx.target_block(target);
    let false_dest = ctx.fallthrough_block();
    ctx.emit(Op::CondBranch {
        cond: cmp,
        true_dest,
        false_dest,
    });
    Ok(())
}

fn emit_inline_call<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    dst: Reg,
    callee: Reg,
    this_reg: Reg,
    arg_regs: &[Reg],
) {
    let callee_v = ctx.read_reg(callee);
    let t_v = ctx.read_reg(this_reg);
    let mut args = Vec::with_capacity(arg_regs.len());
    for &r in arg_regs {
        args.push(ctx.read_reg(r));
    }
    let this_opt = if ctx.backend.is_const_undefined(t_v) {
        None
    } else {
        Some(t_v)
    };
    invalidate_call_args(ctx, this_opt, &args);
    let res = ctx.emit_val(Op::Call {
        callee: callee_v,
        this: this_opt,
        args,
        kind: CallKind::Dynamic,
    });
    ctx.write_reg(dst, res);
}

pub(super) fn read_frame_call_args<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    argc: u32,
    read_this: bool,
) -> (Option<ValueId>, Vec<ValueId>) {
    let version = ctx.file.version;
    let frame_size = ctx.func.frame_size;
    let this_opt = if read_this
        && argc > 0
        && let Some(this_reg) = call_arg_reg_for(version, frame_size, 0)
    {
        let tv = ctx.read_reg(this_reg);
        if ctx.backend.is_const_undefined(tv) {
            None
        } else {
            Some(tv)
        }
    } else {
        None
    };
    let cap = (argc as usize).saturating_sub(1).min(frame_size as usize);
    let mut args = Vec::with_capacity(cap);
    for k in 1..argc {
        let Some(reg) = call_arg_reg_for(version, frame_size, k) else {
            break;
        };
        args.push(ctx.read_reg(reg));
    }
    (this_opt, args)
}

pub(super) fn invalidate_call_args<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    this_opt: Option<ValueId>,
    args: &[ValueId],
) {
    if let Some(t) = this_opt {
        ctx.invalidate_tracked_obj(t);
    }
    for &a in args {
        ctx.invalidate_tracked_obj(a);
    }
}

fn materialize_builtin_closure<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    builtin: HbcBuiltin,
) -> ValueId {
    let wk = ctx.backend.base().wk;
    match builtin {
        HbcBuiltin::HermesBuiltinSpawnAsync => {
            let sp = ctx
                .prescan
                .helpers
                .spawn_async
                .expect("spawn_async helper reserved in prescan");
            let def = ctx.emit_val(Op::DefineFunc {
                body: sp.entry,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 3,
            });
            let cls = ctx.emit_val(Op::AllocClosure { func: def });
            ctx.spawn_async_closures.insert(cls);
            cls
        }
        HbcBuiltin::HermesBuiltinExportAll => {
            let fid = ctx
                .prescan
                .helpers
                .export_all
                .expect("export_all helper reserved in prescan");
            let def = ctx.emit_val(Op::DefineFunc {
                body: fid,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 2,
            });
            ctx.emit_val(Op::AllocClosure { func: def })
        }
        HbcBuiltin::HermesBuiltinCopyDataProperties => {
            let fid = ctx
                .prescan
                .helpers
                .copy_data_props
                .expect("copy_data_props helper reserved in prescan");
            let def = ctx.emit_val(Op::DefineFunc {
                body: fid,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 3,
            });
            ctx.emit_val(Op::AllocClosure { func: def })
        }
        HbcBuiltin::HermesBuiltinSetFunctionName => {
            let fid = ctx
                .prescan
                .helpers
                .set_function_name
                .expect("set_function_name helper reserved in prescan");
            let def = ctx.emit_val(Op::DefineFunc {
                body: fid,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 3,
            });
            ctx.emit_val(Op::AllocClosure { func: def })
        }
        HbcBuiltin::HermesBuiltinMakeAsyncIterator => {
            let mai = ctx
                .prescan
                .helpers
                .make_async_iterator
                .expect("make_async_iterator helper reserved in prescan");
            let def = ctx.emit_val(Op::DefineFunc {
                body: mai.entry,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 1,
            });
            ctx.emit_val(Op::AllocClosure { func: def })
        }
        HbcBuiltin::HermesBuiltinAwaitAsyncGenerator => {
            let fid = ctx
                .prescan
                .helpers
                .await_async_generator
                .expect("await_async_generator helper reserved in prescan");
            let def = ctx.emit_val(Op::DefineFunc {
                body: fid,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 1,
            });
            ctx.emit_val(Op::AllocClosure { func: def })
        }
        HbcBuiltin::GlobalThisSymbol => ctx.emit_val(Op::TryGetGlobal {
            name: wk.symbol_ctor,
            default: None,
        }),
        HbcBuiltin::GlobalThisEval => ctx.emit_val(Op::TryGetGlobal {
            name: wk.eval,
            default: None,
        }),
        HbcBuiltin::HermesBuiltinFunctionPrototypeApply
        | HbcBuiltin::HermesBuiltinApplyArguments => {
            let fn_ctor = ctx.emit_val(Op::TryGetGlobal {
                name: wk.function_ctor,
                default: None,
            });
            let fn_proto = ctx.emit_val(Op::LoadProp {
                object: fn_ctor,
                name: wk.prototype,
            });
            ctx.emit_val(Op::LoadProp {
                object: fn_proto,
                name: wk.apply,
            })
        }
        HbcBuiltin::HermesBuiltinFunctionPrototypeCall => {
            let fn_ctor = ctx.emit_val(Op::TryGetGlobal {
                name: wk.function_ctor,
                default: None,
            });
            let fn_proto = ctx.emit_val(Op::LoadProp {
                object: fn_ctor,
                name: wk.prototype,
            });
            ctx.emit_val(Op::LoadProp {
                object: fn_proto,
                name: wk.call,
            })
        }
        _ => match builtin.kind() {
            HbcBuiltinKind::PublicMethod { object, method } => {
                let obj_sym = ctx.backend.intern_str(object);
                let meth_sym = ctx.backend.intern_str(method);
                let g = ctx.emit_val(Op::TryGetGlobal {
                    name: obj_sym,
                    default: None,
                });
                ctx.emit_val(Op::LoadProp {
                    object: g,
                    name: meth_sym,
                })
            }
            HbcBuiltinKind::PrivateNative(name) | HbcBuiltinKind::PrivateJs(name) => {
                let hb_sym = ctx.backend.intern_str("HermesBuiltin");
                let meth_sym = ctx.backend.intern_str(name);
                let g = ctx.emit_val(Op::TryGetGlobal {
                    name: hb_sym,
                    default: None,
                });
                ctx.emit_val(Op::LoadProp {
                    object: g,
                    name: meth_sym,
                })
            }
        },
    }
}

fn arg_or_undef<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    args: &[ValueId],
    idx: usize,
) -> ValueId {
    if let Some(&v) = args.get(idx) {
        v
    } else {
        let u_cid = ctx.backend.base().common.undefined;
        ctx.emit_const_val(u_cid)
    }
}

fn translate_call_builtin<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    dst: Reg,
    builtin: HbcBuiltin,
    args: Vec<ValueId>,
) {
    let wk = ctx.backend.base().wk;
    let common = ctx.backend.base().common;

    if matches!(
        builtin,
        HbcBuiltin::GlobalThisSymbol | HbcBuiltin::GlobalThisEval
    ) {
        invalidate_call_args(ctx, None, &args);
        let sym = if builtin == HbcBuiltin::GlobalThisSymbol {
            wk.symbol_ctor
        } else {
            wk.eval
        };
        let fn_v = ctx.emit_val(Op::TryGetGlobal {
            name: sym,
            default: None,
        });
        let res = ctx.emit_val(Op::Call {
            callee: fn_v,
            this: None,
            args,
            kind: CallKind::Dynamic,
        });
        ctx.write_reg(dst, res);
        return;
    }

    if let HbcBuiltinKind::PublicMethod { object, method } = builtin.kind() {
        invalidate_call_args(ctx, None, &args);
        let obj_sym = ctx.backend.intern_str(object);
        let meth_sym = ctx.backend.intern_str(method);
        let g = ctx.emit_val(Op::TryGetGlobal {
            name: obj_sym,
            default: None,
        });
        let fn_v = ctx.emit_val(Op::LoadProp {
            object: g,
            name: meth_sym,
        });
        let res = ctx.emit_val(Op::Call {
            callee: fn_v,
            this: Some(g),
            args,
            kind: CallKind::Dynamic,
        });
        ctx.write_reg(dst, res);
        return;
    }

    match builtin {
        HbcBuiltin::HermesBuiltinSilentSetPrototypeOf => {
            let obj = arg_or_undef(ctx, &args, 0);
            let proto = arg_or_undef(ctx, &args, 1);
            ctx.invalidate_tracked_obj(obj);
            ctx.emit(Op::SetObjectWithProto { obj, proto });
            ctx.write_reg(dst, obj);
        }
        HbcBuiltin::HermesBuiltinRequireFast => {
            let spec = arg_or_undef(ctx, &args, 0);
            let res = ctx.emit_val(Op::RequireModule { specifier: spec });
            ctx.write_reg(dst, res);
        }
        HbcBuiltin::HermesBuiltinExponentiationOperator => {
            let lhs = arg_or_undef(ctx, &args, 0);
            let rhs = arg_or_undef(ctx, &args, 1);
            let res = ctx.emit_val(Op::BinaryOp {
                op: BinOp::Exp,
                lhs,
                rhs,
            });
            ctx.write_reg(dst, res);
        }
        HbcBuiltin::HermesBuiltinArraySpread => {
            let target = arg_or_undef(ctx, &args, 0);
            let source = arg_or_undef(ctx, &args, 1);
            let next_idx = arg_or_undef(ctx, &args, 2);
            let res = ctx.emit_val(Op::ArraySpread {
                dst: target,
                index: next_idx,
                src: source,
            });
            ctx.write_reg(dst, res);
        }
        HbcBuiltin::HermesBuiltinApply => {
            let callee = arg_or_undef(ctx, &args, 0);
            let args_arr = if let Some(&arr) = args.get(1) {
                arr
            } else {
                ctx.emit_val(Op::AllocArray { shape: None })
            };
            let res = if let Some(&this_arg) = args.get(2) {
                ctx.emit_val(Op::Call {
                    callee,
                    this: Some(this_arg),
                    args: vec![args_arr],
                    kind: CallKind::Apply,
                })
            } else {
                ctx.emit_val(Op::Call {
                    callee,
                    this: None,
                    args: vec![args_arr],
                    kind: CallKind::NewSpread,
                })
            };
            ctx.write_reg(dst, res);
        }
        HbcBuiltin::HermesBuiltinApplyArguments => {
            let callee = arg_or_undef(ctx, &args, 0);
            let this_arg = arg_or_undef(ctx, &args, 1);
            let new_target_opt = args
                .get(2)
                .copied()
                .filter(|&nt| !ctx.backend.is_const_undefined(nt));
            invalidate_call_args(ctx, Some(this_arg), &args);
            let args_obj = ctx.emit_val(Op::GetUnmappedArgs);
            let res = if let Some(new_target) = new_target_opt {
                let refl = ctx.emit_val(Op::TryGetGlobal {
                    name: wk.reflect_ctor,
                    default: None,
                });
                let c_fn = ctx.emit_val(Op::LoadProp {
                    object: refl,
                    name: wk.construct,
                });
                let out = ctx.emit_val(Op::Call {
                    callee: c_fn,
                    this: Some(refl),
                    args: vec![callee, args_obj, new_target],
                    kind: CallKind::Dynamic,
                });
                ctx.constructed_new_vals.insert(out);
                out
            } else {
                ctx.emit_val(Op::Call {
                    callee,
                    this: Some(this_arg),
                    args: vec![args_obj],
                    kind: CallKind::Apply,
                })
            };
            ctx.write_reg(dst, res);
        }
        HbcBuiltin::HermesBuiltinApplyWithNewTarget => {
            let callee = arg_or_undef(ctx, &args, 0);
            let args_arr = if let Some(&arr) = args.get(1) {
                arr
            } else {
                ctx.emit_val(Op::AllocArray { shape: None })
            };
            let this_arg = arg_or_undef(ctx, &args, 2);
            let new_target = arg_or_undef(ctx, &args, 3);
            invalidate_call_args(ctx, Some(this_arg), &[args_arr, new_target]);
            let res = if ctx.backend.is_const_undefined(new_target) {
                ctx.emit_val(Op::Call {
                    callee,
                    this: Some(this_arg),
                    args: vec![args_arr],
                    kind: CallKind::Apply,
                })
            } else {
                let refl = ctx.emit_val(Op::TryGetGlobal {
                    name: wk.reflect_ctor,
                    default: None,
                });
                let c_fn = ctx.emit_val(Op::LoadProp {
                    object: refl,
                    name: wk.construct,
                });
                let out = ctx.emit_val(Op::Call {
                    callee: c_fn,
                    this: Some(refl),
                    args: vec![callee, args_arr, new_target],
                    kind: CallKind::Dynamic,
                });
                ctx.constructed_new_vals.insert(out);
                out
            };
            ctx.write_reg(dst, res);
        }
        HbcBuiltin::HermesBuiltinFunctionPrototypeApply => {
            let callee = arg_or_undef(ctx, &args, 0);
            let this_arg = arg_or_undef(ctx, &args, 1);
            let args_arr = if let Some(&arr) = args.get(2) {
                arr
            } else {
                ctx.emit_val(Op::AllocArray { shape: None })
            };
            invalidate_call_args(ctx, Some(this_arg), &[args_arr]);
            let res = ctx.emit_val(Op::Call {
                callee,
                this: Some(this_arg),
                args: vec![args_arr],
                kind: CallKind::Apply,
            });
            ctx.write_reg(dst, res);
        }
        HbcBuiltin::HermesBuiltinFunctionPrototypeCall => {
            let callee = arg_or_undef(ctx, &args, 0);
            let this_arg = arg_or_undef(ctx, &args, 1);
            let rest: Vec<ValueId> = if args.len() > 2 {
                args[2..].to_vec()
            } else {
                Vec::new()
            };
            let this_opt = if ctx.backend.is_const_undefined(this_arg) {
                None
            } else {
                Some(this_arg)
            };
            invalidate_call_args(ctx, this_opt, &rest);
            let res = ctx.emit_val(Op::Call {
                callee,
                this: this_opt,
                args: rest,
                kind: CallKind::Dynamic,
            });
            ctx.write_reg(dst, res);
        }
        HbcBuiltin::HermesBuiltinCopyDataProperties => {
            let target = arg_or_undef(ctx, &args, 0);
            let source = arg_or_undef(ctx, &args, 1);
            let has_excluded = args
                .get(2)
                .is_some_and(|&ex| !ctx.backend.is_const_undefined(ex));
            if !has_excluded {
                ctx.invalidate_tracked_obj(target);
                ctx.emit(Op::CopyDataProps {
                    dst: target,
                    src: source,
                });
                ctx.write_reg(dst, target);
            } else {
                let excl = args[2];
                let can_fold = ctx.fresh_plain_objects.contains_key(&target)
                    && ctx.null_proto_key_sets.get(&excl).is_some_and(|ks| {
                        ks.iter().all(|k| match *k {
                            TrackedExclKey::Const(_) => true,
                            TrackedExclKey::Dynamic { def_bb, .. } => def_bb == ctx.cur_bb,
                        })
                    });
                if can_fold {
                    ctx.fresh_plain_objects.remove(&target);
                    let tracked = ctx.null_proto_key_sets[&excl].clone();
                    let mut keys = Vec::with_capacity(tracked.len());
                    for tk in tracked {
                        match tk {
                            TrackedExclKey::Const(cid) => keys.push(ctx.emit_const_val(cid)),
                            TrackedExclKey::Dynamic { val, .. } => keys.push(val),
                        }
                    }
                    let res = ctx.emit_val(Op::CreateObjectWithExcludedKeys { obj: source, keys });
                    ctx.write_reg(dst, res);
                } else {
                    ctx.invalidate_tracked_obj(target);
                    let fid = ctx
                        .prescan
                        .helpers
                        .copy_data_props
                        .expect("copy_data_props helper reserved in prescan");
                    let res = ctx.emit_helper_call(fid, 3, vec![target, source, excl]);
                    ctx.write_reg(dst, res);
                }
            }
        }
        HbcBuiltin::HermesBuiltinCopyRestArgs => {
            let from_v = arg_or_undef(ctx, &args, 0);
            let res = if let Some(start_index) = ctx.backend.const_u16_of(from_v) {
                ctx.emit_val(Op::CopyRestArgs { start_index })
            } else {
                let arr_ctor = ctx.emit_val(Op::TryGetGlobal {
                    name: wk.array_ctor,
                    default: None,
                });
                let proto = ctx.emit_val(Op::LoadProp {
                    object: arr_ctor,
                    name: wk.prototype,
                });
                let slice_fn = ctx.emit_val(Op::LoadProp {
                    object: proto,
                    name: wk.slice,
                });
                let call_fn = ctx.emit_val(Op::LoadProp {
                    object: slice_fn,
                    name: wk.call,
                });
                let args_obj = ctx.emit_val(Op::GetUnmappedArgs);
                ctx.emit_val(Op::Call {
                    callee: call_fn,
                    this: Some(slice_fn),
                    args: vec![args_obj, from_v],
                    kind: CallKind::Dynamic,
                })
            };
            ctx.write_reg(dst, res);
        }
        HbcBuiltin::HermesBuiltinGetTemplateObject => {
            let dup = args
                .get(1)
                .and_then(|&v| ctx.backend.const_bool_of(v))
                .unwrap_or(true);
            let str_args = if args.len() > 2 { &args[2..] } else { &[] };
            let (raw_slice, cooked_slice) = if dup {
                (str_args, str_args)
            } else {
                let half = str_args.len() / 2;
                (&str_args[..half], &str_args[half..])
            };
            let raw_arr = build_dense_array(ctx, raw_slice);
            let cooked_arr = build_dense_array(ctx, cooked_slice);
            let pair_arr = build_dense_array(ctx, &[raw_arr, cooked_arr]);
            let res = ctx.emit_val(Op::GetTemplateObject { literal: pair_arr });
            ctx.write_reg(dst, res);
        }
        HbcBuiltin::HermesBuiltinEnsureObject => {
            let val = arg_or_undef(ctx, &args, 0);
            ctx.emit(Op::ThrowIfNotObject { value: val });
            let u = ctx.emit_const_val(common.undefined);
            ctx.write_reg(dst, u);
        }
        HbcBuiltin::HermesBuiltinGetMethod => {
            let obj = arg_or_undef(ctx, &args, 0);
            let prop = arg_or_undef(ctx, &args, 1);
            let (marker_dst, marker_v) = ctx.emit_diamond_marker();
            ctx.pending_diamonds.push(PendingDiamond::GetMethod {
                marker_dst,
                obj,
                prop,
                loc: ctx.cur_loc,
            });
            ctx.write_reg(dst, marker_v);
        }
        HbcBuiltin::HermesBuiltinThrowTypeError => {
            let msg = arg_or_undef(ctx, &args, 0);
            let te_ctor = ctx.emit_val(Op::TryGetGlobal {
                name: wk.type_error,
                default: None,
            });
            let err_obj = ctx.emit_val(Op::Call {
                callee: te_ctor,
                this: None,
                args: vec![msg],
                kind: CallKind::New,
            });
            ctx.emit(Op::Throw { value: err_obj });
            ctx.emit(Op::Unreachable);
        }
        HbcBuiltin::HermesBuiltinThrowReferenceError => {
            let msg = arg_or_undef(ctx, &args, 0);
            let re_ctor = ctx.emit_val(Op::TryGetGlobal {
                name: wk.reference_error,
                default: None,
            });
            let err_obj = ctx.emit_val(Op::Call {
                callee: re_ctor,
                this: None,
                args: vec![msg],
                kind: CallKind::New,
            });
            ctx.emit(Op::Throw { value: err_obj });
            ctx.emit(Op::Unreachable);
        }
        HbcBuiltin::HermesBuiltinGeneratorSetDelegated => {
            if let Some(genobj) = ctx.dummy_gen_obj {
                ctx.emit(Op::SetGeneratorState { genobj, state: 1 });
            }
            let u = ctx.emit_const_val(common.undefined);
            ctx.write_reg(dst, u);
        }
        HbcBuiltin::HermesBuiltinExportAll => {
            let exports_v = arg_or_undef(ctx, &args, 0);
            let source_v = arg_or_undef(ctx, &args, 1);
            let fid = ctx
                .prescan
                .helpers
                .export_all
                .expect("export_all helper reserved in prescan");
            let res = ctx.emit_helper_call(fid, 2, vec![exports_v, source_v]);
            ctx.write_reg(dst, res);
        }
        HbcBuiltin::HermesBuiltinSpawnAsync => {
            let gen_cls = arg_or_undef(ctx, &args, 0);
            let this_arg = arg_or_undef(ctx, &args, 1);
            let args_arr = if let Some(&arr) = args.get(2) {
                arr
            } else {
                ctx.emit_val(Op::AllocArray { shape: None })
            };
            let res = if ctx.async_wrapper_closures.contains(&gen_cls) {
                ctx.emit_val(Op::Call {
                    callee: gen_cls,
                    this: Some(this_arg),
                    args: vec![args_arr],
                    kind: CallKind::Apply,
                })
            } else {
                let sp = ctx
                    .prescan
                    .helpers
                    .spawn_async
                    .expect("spawn_async helper reserved in prescan");
                ctx.emit_helper_call(sp.entry, 3, vec![gen_cls, this_arg, args_arr])
            };
            ctx.write_reg(dst, res);
        }
        HbcBuiltin::HermesBuiltinSetFunctionName => {
            let fn_v = arg_or_undef(ctx, &args, 0);
            let key_v = arg_or_undef(ctx, &args, 1);
            let prefix_v = arg_or_undef(ctx, &args, 2);
            let fid = ctx
                .prescan
                .helpers
                .set_function_name
                .expect("set_function_name helper reserved in prescan");
            let res = ctx.emit_helper_call(fid, 3, vec![fn_v, key_v, prefix_v]);
            ctx.write_reg(dst, res);
        }
        HbcBuiltin::HermesBuiltinMakeAsyncIterator => {
            let obj_v = arg_or_undef(ctx, &args, 0);
            let mai = ctx
                .prescan
                .helpers
                .make_async_iterator
                .expect("make_async_iterator helper reserved in prescan");
            let res = ctx.emit_helper_call(mai.entry, 1, vec![obj_v]);
            ctx.write_reg(dst, res);
        }
        HbcBuiltin::HermesBuiltinAwaitAsyncGenerator => {
            let val_v = arg_or_undef(ctx, &args, 0);
            let fid = ctx
                .prescan
                .helpers
                .await_async_generator
                .expect("await_async_generator helper reserved in prescan");
            let res = ctx.emit_helper_call(fid, 1, vec![val_v]);
            ctx.write_reg(dst, res);
        }
        HbcBuiltin::HermesBuiltinInitRegexNamedGroups => {
            let re_obj = arg_or_undef(ctx, &args, 0);
            let grp_obj = arg_or_undef(ctx, &args, 1);
            ctx.invalidate_tracked_obj(re_obj);
            ctx.invalidate_tracked_obj(grp_obj);
            ctx.emit(Op::StoreOwnPropName {
                object: re_obj,
                name: wk.groups,
                value: grp_obj,
                kind: OwnStoreKind::DefineProperty,
            });
            let u = ctx.emit_const_val(common.undefined);
            ctx.write_reg(dst, u);
        }
        HbcBuiltin::HermesBuiltinGetOriginalNativeErrorConstructor => {
            let tag = args.first().and_then(|&v| ctx.backend.const_u16_of(v));
            let err_name = match tag {
                Some(1) => "AggregateError",
                Some(2) => "EvalError",
                Some(3) => "RangeError",
                Some(4) => "ReferenceError",
                Some(5) => "SyntaxError",
                Some(6) => "TypeError",
                Some(7) => "URIError",
                _ => "Error",
            };
            let err_sym = ctx.backend.intern_str(err_name);
            let res = ctx.emit_val(Op::TryGetGlobal {
                name: err_sym,
                default: None,
            });
            ctx.write_reg(dst, res);
        }
        HbcBuiltin::GlobalThisSymbol
        | HbcBuiltin::GlobalThisEval
        | HbcBuiltin::ArrayIsArray
        | HbcBuiltin::ArrayBufferIsView
        | HbcBuiltin::DateUtc
        | HbcBuiltin::DateNow
        | HbcBuiltin::DateParse
        | HbcBuiltin::JsonParse
        | HbcBuiltin::JsonStringify
        | HbcBuiltin::MathAbs
        | HbcBuiltin::MathAcos
        | HbcBuiltin::MathAsin
        | HbcBuiltin::MathAtan
        | HbcBuiltin::MathAtan2
        | HbcBuiltin::MathCeil
        | HbcBuiltin::MathCos
        | HbcBuiltin::MathExp
        | HbcBuiltin::MathFloor
        | HbcBuiltin::MathHypot
        | HbcBuiltin::MathImul
        | HbcBuiltin::MathLog
        | HbcBuiltin::MathMax
        | HbcBuiltin::MathMin
        | HbcBuiltin::MathPow
        | HbcBuiltin::MathRandom
        | HbcBuiltin::MathRound
        | HbcBuiltin::MathSin
        | HbcBuiltin::MathSqrt
        | HbcBuiltin::MathTan
        | HbcBuiltin::MathTrunc
        | HbcBuiltin::ObjectCreate
        | HbcBuiltin::ObjectDefineProperties
        | HbcBuiltin::ObjectDefineProperty
        | HbcBuiltin::ObjectFreeze
        | HbcBuiltin::ObjectGetOwnPropertyDescriptor
        | HbcBuiltin::ObjectGetOwnPropertyNames
        | HbcBuiltin::ObjectGetPrototypeOf
        | HbcBuiltin::ObjectIsExtensible
        | HbcBuiltin::ObjectIsFrozen
        | HbcBuiltin::ObjectKeys
        | HbcBuiltin::ObjectSeal
        | HbcBuiltin::StringFromCharCode => {
            unreachable!("PublicMethod builtins handled above");
        }
    }
}

pub(super) fn build_dense_array<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    elems: &[ValueId],
) -> ValueId {
    let arr = ctx.emit_val(Op::AllocArray { shape: None });
    for (idx, &elem) in elems.iter().enumerate() {
        let idx_cid = ctx.backend.intern_const(Const::Int32(idx as u32));
        let idx_val = ctx.emit_const_val(idx_cid);
        ctx.emit(Op::StoreOwnPropIdx {
            object: arr,
            index: idx_val,
            value: elem,
            kind: OwnStoreKind::OwnProp,
        });
    }
    arr
}
