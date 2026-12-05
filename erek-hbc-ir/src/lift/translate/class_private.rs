//! Hermes V1 (`v98`–`v99`) ES6 class allocation (`CreateBaseClass`,
//! `CreateDerivedClass`), `super()` / `new` receiver construction
//! (`CreateThisForNew`, `CreateThisForSuper`, `CallWithNewTarget[Long]`,
//! `ThrowIfThisInitialized`), and `WeakMap`-backed `#private` brand/field
//! operations (`CreatePrivateName`, `PrivateIsIn`, `AddOwnPrivateBySym`,
//! `GetOwnPrivateBySym`, `PutOwnPrivateBySym`).

use erek_hbc::isa::{HbcOp, call_arg_reg_for};
use erek_ir::{CallKind, Const, EnvBase, FuncId, Op, OwnStoreKind, ValueId};

use crate::lift::backend::HbcLiftBackend;
use crate::lift::diamond::PendingDiamond;
use crate::lift::error::LiftError;

use super::FnLiftCtx;
use super::calls_builtins::{build_dense_array, invalidate_call_args, read_frame_call_args};

pub(super) fn translate_class_private<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    op: &HbcOp,
) -> Result<(), LiftError> {
    let wk = ctx.backend.base().wk;
    let common = ctx.backend.base().common;

    match *op {
        // ── ES6 Classes (`CreateBaseClass` / `CreateDerivedClass`) ──────────
        HbcOp::CreateBaseClass {
            dst_closure,
            dst_home_obj,
            env,
            func_id,
        } => {
            let target_fn = ctx
                .file
                .function(func_id)
                .ok_or(LiftError::InvalidFunctionId {
                    id: func_id,
                    function_count: ctx.file.functions.len(),
                })?;
            let length = u16::try_from(target_fn.explicit_param_count()).unwrap_or(u16::MAX);
            let env_v = ctx.read_reg(env);
            let env_base = if ctx.backend.is_const_undefined(env_v) {
                EnvBase::Current
            } else {
                EnvBase::Value(env_v)
            };
            let def = ctx.emit_val(Op::DefineFunc {
                body: FuncId::new(func_id.0),
                env: env_base,
                captures: Vec::new(),
                length,
            });
            let cls = ctx.emit_val(Op::AllocClosure { func: def });
            if !ctx.backend.is_const_undefined(env_v) {
                ctx.closure_envs.insert(cls, env_v);
            }
            let home = ctx.emit_val(Op::AllocObject {
                shape: common.empty_obj_shape,
            });
            wire_base_class_prototype(ctx, cls, home);
            // Write `dst_home_obj` (`O2`) before `dst_closure` (`O1`) so `O1` wins
            // when `dst_home_obj` is dead and coalesced to `dst_closure`.
            ctx.write_reg(dst_home_obj, home);
            ctx.write_reg(dst_closure, cls);
        }
        HbcOp::CreateDerivedClass {
            dst_closure,
            dst_home_obj,
            env,
            super_class,
            func_id,
        } => {
            let target_fn = ctx
                .file
                .function(func_id)
                .ok_or(LiftError::InvalidFunctionId {
                    id: func_id,
                    function_count: ctx.file.functions.len(),
                })?;
            let length = u16::try_from(target_fn.explicit_param_count()).unwrap_or(u16::MAX);
            let env_v = ctx.read_reg(env);
            let super_v = ctx.read_reg(super_class);
            let env_base = if ctx.backend.is_const_undefined(env_v) {
                EnvBase::Current
            } else {
                EnvBase::Value(env_v)
            };
            let def = ctx.emit_val(Op::DefineFunc {
                body: FuncId::new(func_id.0),
                env: env_base,
                captures: Vec::new(),
                length,
            });
            let cls = ctx.emit_val(Op::AllocClosure { func: def });
            if !ctx.backend.is_const_undefined(env_v) {
                ctx.closure_envs.insert(cls, env_v);
            }
            let home = ctx.emit_val(Op::AllocObject {
                shape: common.empty_obj_shape,
            });
            let init_fid = ctx
                .prescan
                .helpers
                .init_derived_class
                .expect("init_derived_class helper reserved in prescan");
            let _ = ctx.emit_helper_call(init_fid, 3, vec![cls, home, super_v]);
            ctx.write_reg(dst_home_obj, home);
            ctx.write_reg(dst_closure, cls);
        }

        // ── `new` / `super()` Receiver & `CallWithNewTarget[Long]` ──────────
        HbcOp::CreateThisForNew { dst, closure, .. } => {
            let cls_v = ctx.read_reg(closure);
            let res = if ctx.facts.non_escaping_create_this[ctx.cur_pc] {
                ctx.emit_const_val(common.undefined)
            } else {
                let proto_v = ctx.emit_val(Op::LoadProp {
                    object: cls_v,
                    name: wk.prototype,
                });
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
        HbcOp::CreateThisForSuper {
            dst,
            super_ctor,
            new_target,
            ..
        } => {
            let _ = ctx.read_reg(super_ctor);
            let _ = ctx.read_reg(new_target);
            let res = ctx.emit_const_val(common.undefined);
            ctx.write_reg(dst, res);
        }
        HbcOp::CallWithNewTarget {
            dst,
            callee,
            new_target,
            argc,
        } => {
            let callee_v = ctx.read_reg(callee);
            let new_target_v = ctx.read_reg(new_target);
            let (this_opt, args) = read_frame_call_args(ctx, u32::from(argc), true);
            invalidate_call_args(ctx, this_opt, &args);
            let res = emit_call_with_new_target(
                ctx,
                callee == new_target,
                callee_v,
                new_target_v,
                this_opt,
                args,
            );
            ctx.write_reg(dst, res);
        }
        HbcOp::CallWithNewTargetLong {
            dst,
            callee,
            new_target,
            argc_reg,
        } => {
            let callee_v = ctx.read_reg(callee);
            let new_target_v = ctx.read_reg(new_target);
            let argc_v = ctx.read_reg(argc_reg);
            let argc_opt = ctx.facts.resolved_long_argc[ctx.cur_pc]
                .or_else(|| ctx.backend.const_u32_of(argc_v));
            let res = if let Some(argc) = argc_opt {
                if argc == 0
                    || call_arg_reg_for(ctx.file.version, ctx.func.frame_size, argc - 1).is_none()
                {
                    return Err(LiftError::InvalidCallFrameSlot {
                        func_id: ctx.func.id,
                        pc: ctx.cur_pc,
                        argc,
                        frame_size: ctx.func.frame_size,
                    });
                }
                let (this_opt, args) = read_frame_call_args(ctx, argc, true);
                invalidate_call_args(ctx, this_opt, &args);
                emit_call_with_new_target(
                    ctx,
                    callee == new_target,
                    callee_v,
                    new_target_v,
                    this_opt,
                    args,
                )
            } else {
                emit_call_with_new_target(ctx, false, callee_v, new_target_v, None, Vec::new())
            };
            ctx.write_reg(dst, res);
        }
        HbcOp::ThrowIfThisInitialized { checked_this } => {
            let val = ctx.read_reg(checked_this);
            if !ctx.facts.folded_empty_this_check[ctx.cur_pc] {
                let fid = ctx
                    .prescan
                    .helpers
                    .check_this_uninit
                    .expect("check_this_uninit helper reserved in prescan");
                let _ = ctx.emit_helper_call(fid, 1, vec![val]);
            }
        }

        // ── ES2022 `#private` Brand & Field Operations (`WeakMap`) ──────────
        HbcOp::CreatePrivateName { dst, desc_id } => {
            let _ = ctx.backend.base().sym_of_str_id(desc_id)?;
            let wm_ctor = ctx.emit_val(Op::TryGetGlobal {
                name: wk.weak_map_ctor,
                default: None,
            });
            let wm = ctx.emit_val(Op::Call {
                callee: wm_ctor,
                this: None,
                args: Vec::new(),
                kind: CallKind::New,
            });
            ctx.write_reg(dst, wm);
        }
        HbcOp::PrivateIsIn { dst, sym, obj, .. } => {
            let sym_v = ctx.read_reg(sym);
            let obj_v = ctx.read_reg(obj);
            let fid = ctx
                .prescan
                .helpers
                .private_in
                .expect("private_in helper reserved in prescan");
            let res = ctx.emit_helper_call(fid, 2, vec![sym_v, obj_v]);
            ctx.write_reg(dst, res);
        }
        HbcOp::AddOwnPrivateBySym { obj, value, sym } => {
            let obj_v = ctx.read_reg(obj);
            let val_v = ctx.read_reg(value);
            let sym_v = ctx.read_reg(sym);
            ctx.invalidate_tracked_obj(val_v);
            let set_fn = ctx.emit_val(Op::LoadProp {
                object: sym_v,
                name: wk.set,
            });
            let _ = ctx.emit_val(Op::Call {
                callee: set_fn,
                this: Some(sym_v),
                args: vec![obj_v, val_v],
                kind: CallKind::Dynamic,
            });
        }
        HbcOp::GetOwnPrivateBySym { dst, obj, sym, .. } => {
            let obj_v = ctx.read_reg(obj);
            let sym_v = ctx.read_reg(sym);
            let fid = ctx
                .prescan
                .helpers
                .get_private
                .expect("get_private helper reserved in prescan");
            let res = ctx.emit_helper_call(fid, 2, vec![sym_v, obj_v]);
            ctx.write_reg(dst, res);
        }
        HbcOp::PutOwnPrivateBySym {
            obj, value, sym, ..
        } => {
            let obj_v = ctx.read_reg(obj);
            let val_v = ctx.read_reg(value);
            let sym_v = ctx.read_reg(sym);
            ctx.invalidate_tracked_obj(val_v);
            let fid = ctx
                .prescan
                .helpers
                .put_private
                .expect("put_private helper reserved in prescan");
            let _ = ctx.emit_helper_call(fid, 3, vec![sym_v, obj_v, val_v]);
        }

        _ => unreachable!("dispatched exclusively to class_private"),
    }

    Ok(())
}

fn wire_base_class_prototype<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    cls: ValueId,
    home: ValueId,
) {
    let wk = ctx.backend.base().wk;
    let common = ctx.backend.base().common;
    let obj_ctor = ctx.emit_val(Op::TryGetGlobal {
        name: wk.object_ctor,
        default: None,
    });
    let def_fn = ctx.emit_val(Op::LoadProp {
        object: obj_ctor,
        name: wk.define_property,
    });

    let ctor_desc = ctx.emit_val(Op::AllocObject {
        shape: common.non_enum_desc_shape,
    });
    ctx.emit(Op::StoreOwnPropName {
        object: ctor_desc,
        name: wk.value,
        value: cls,
        kind: OwnStoreKind::OwnProp,
    });
    let k_ctor_cid = ctx.backend.intern_const(Const::String(wk.constructor));
    let k_ctor_val = ctx.emit_const_val(k_ctor_cid);
    let _ = ctx.emit_val(Op::Call {
        callee: def_fn,
        this: Some(obj_ctor),
        args: vec![home, k_ctor_val, ctor_desc],
        kind: CallKind::Dynamic,
    });

    let proto_desc = ctx.emit_val(Op::AllocObject {
        shape: common.frozen_proto_desc_shape,
    });
    ctx.emit(Op::StoreOwnPropName {
        object: proto_desc,
        name: wk.value,
        value: home,
        kind: OwnStoreKind::OwnProp,
    });
    let k_proto_cid = ctx.backend.intern_const(Const::String(wk.prototype));
    let k_proto_val = ctx.emit_const_val(k_proto_cid);
    let _ = ctx.emit_val(Op::Call {
        callee: def_fn,
        this: Some(obj_ctor),
        args: vec![cls, k_proto_val, proto_desc],
        kind: CallKind::Dynamic,
    });
}

fn emit_call_with_new_target<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    same_new_target: bool,
    callee_v: ValueId,
    new_target_v: ValueId,
    this_opt: Option<ValueId>,
    args: Vec<ValueId>,
) -> ValueId {
    let wk = ctx.backend.base().wk;
    if ctx.backend.is_const_undefined(new_target_v) {
        return ctx.emit_val(Op::Call {
            callee: callee_v,
            this: this_opt,
            args,
            kind: CallKind::Dynamic,
        });
    }
    if same_new_target && args.len() <= usize::from(u16::MAX) {
        let res = ctx.emit_val(Op::Call {
            callee: callee_v,
            this: None,
            args,
            kind: CallKind::New,
        });
        ctx.constructed_new_vals.insert(res);
        return res;
    }
    let args_arr = build_dense_array(ctx, &args);
    let refl = ctx.emit_val(Op::TryGetGlobal {
        name: wk.reflect_ctor,
        default: None,
    });
    let c_fn = ctx.emit_val(Op::LoadProp {
        object: refl,
        name: wk.construct,
    });
    let res = ctx.emit_val(Op::Call {
        callee: c_fn,
        this: Some(refl),
        args: vec![callee_v, args_arr, new_target_v],
        kind: CallKind::Dynamic,
    });
    ctx.constructed_new_vals.insert(res);
    res
}
