//! ES6 `for..of` (`IteratorBegin`/`Next`/`Close`), `for..in`
//! (`GetPNameList`/`GetNextPName`), and generator / `async` coroutine
//! (`CreateGenerator`, `StartGenerator`, `SaveGenerator`, `ResumeGenerator`,
//! `CompleteGenerator`) translation (`ADR-26` §6).

use erek_hbc::isa::HbcOp;
use erek_ir::{CallKind, CmpOp, EnvBase, FuncId, FunctionKind, Op};

use crate::lift::backend::HbcLiftBackend;
use crate::lift::diamond::PendingDiamond;
use crate::lift::error::LiftError;

use super::FnLiftCtx;

pub(super) fn translate_iter_coro<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    op: &HbcOp,
) -> Result<(), LiftError> {
    let wk = ctx.backend.base().wk;
    let common = ctx.backend.base().common;

    match *op {
        // ── `for..of` Iteration (`IteratorBegin` / `Next` / `Close`) ────────
        HbcOp::IteratorBegin {
            iter_or_idx,
            source_or_next,
        } => {
            let src_v = ctx.read_reg(source_or_next);
            let iter_v = ctx.emit_val(Op::GetIterator { obj: src_v });
            let next_v = ctx.emit_val(Op::LoadProp {
                object: iter_v,
                name: wk.next,
            });
            ctx.write_reg(iter_or_idx, iter_v);
            ctx.write_reg(source_or_next, next_v);
        }
        HbcOp::IteratorNext {
            dst,
            iter_or_idx,
            source_or_next,
        } => {
            let iter_v = ctx.read_reg(iter_or_idx);
            let next_v = ctx.read_reg(source_or_next);
            let (marker_dst, dst_out) = ctx.emit_diamond_marker();
            let (marker_iter, iter_out) = ctx.emit_diamond_marker();
            ctx.pending_diamonds.push(PendingDiamond::IteratorNext {
                marker_dst,
                marker_iter,
                iter: iter_v,
                next_fn: next_v,
                loc: ctx.cur_loc,
            });
            ctx.write_reg(dst, dst_out);
            ctx.write_reg(iter_or_idx, iter_out);
        }
        HbcOp::IteratorClose {
            iter_or_idx,
            ignore_inner_exception,
        } => {
            let iter_v = ctx.read_reg(iter_or_idx);
            let (marker_void, _) = ctx.emit_diamond_marker();
            ctx.pending_diamonds.push(PendingDiamond::IteratorClose {
                marker_void,
                iter: iter_v,
                ignore_inner_exception,
                loc: ctx.cur_loc,
            });
        }

        // ── `for..in` Property Enumeration (`GetPNameList` / `GetNextPName`) ──
        HbcOp::GetPNameList {
            prop_list,
            obj,
            iter_idx,
            list_size,
        } => {
            let obj_v = ctx.read_reg(obj);
            let p_iter = ctx.emit_val(Op::GetPropIterator { obj: obj_v });
            let zero_v = ctx.emit_const_val(common.int_zero);
            ctx.write_reg(prop_list, p_iter);
            ctx.write_reg(iter_idx, zero_v);
            ctx.write_reg(list_size, zero_v);
        }
        HbcOp::GetNextPName {
            dst,
            prop_list,
            obj,
            iter_idx,
            list_size,
        } => {
            let p_iter = ctx.read_reg(prop_list);
            let _ = ctx.read_reg(obj);
            let _ = ctx.read_reg(iter_idx);
            let _ = ctx.read_reg(list_size);
            let next_k = ctx.emit_val(Op::NextPropName { iterator: p_iter });
            let zero_v = ctx.emit_const_val(common.int_zero);
            ctx.write_reg(dst, next_k);
            ctx.write_reg(iter_idx, zero_v);
        }

        // ── Generators (`function*`) & Async Functions (`spawnAsync`) ───────
        HbcOp::CreateGenerator { dst, env, func_id } => {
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
            let res = if ctx.file.version.is_v1()
                && !ctx
                    .prescan
                    .has_coro_ops
                    .get(func_id.0 as usize)
                    .copied()
                    .unwrap_or(false)
            {
                let cg = ctx
                    .prescan
                    .helpers
                    .create_generator
                    .expect("create_generator helper reserved in prescan");
                ctx.emit_helper_call(cg.entry, 1, vec![cls])
            } else {
                let args_arr = ctx.emit_val(Op::GetUnmappedArgs);
                let this_v = ctx.fd.params[0];
                ctx.emit_val(Op::Call {
                    callee: cls,
                    this: Some(this_v),
                    args: vec![args_arr],
                    kind: CallKind::Apply,
                })
            };
            ctx.write_reg(dst, res);
        }
        HbcOp::StartGenerator | HbcOp::CompleteGenerator => {}
        HbcOp::SaveGenerator { .. } => {
            if let Some(yield_reg) = ctx.facts.save_gen_yield_reg[ctx.cur_pc] {
                let yielded_v = ctx.read_reg(yield_reg);
                let resumed_v = if ctx.fd.kind == FunctionKind::Async {
                    ctx.emit_val(Op::Await { value: yielded_v })
                } else {
                    let genobj = ctx
                        .dummy_gen_obj
                        .expect("generator function allocated dummy_gen_obj");
                    ctx.emit_val(Op::SuspendGenerator {
                        genobj,
                        value: yielded_v,
                    })
                };
                let creg = ctx
                    .facts
                    .coro_reg
                    .expect("coro_reg allocated for SaveGenerator");
                ctx.ssa.write_variable(creg, ctx.write_bb, resumed_v);
            }
        }
        HbcOp::ResumeGenerator { dst, is_return } => {
            let creg = ctx
                .facts
                .coro_reg
                .expect("coro_reg allocated for ResumeGenerator");
            let resumed_v = ctx
                .ssa
                .read_variable(creg, ctx.cur_bb, ctx.backend.arenas_mut());
            let is_ret_v = if ctx.fd.kind == FunctionKind::Async {
                ctx.emit_const_val(common.bool_false)
            } else {
                let genobj = ctx
                    .dummy_gen_obj
                    .expect("non-async coroutine allocated dummy_gen_obj");
                let mode = ctx.emit_val(Op::GetResumeMode { genobj });
                let zero = ctx.emit_const_val(common.int_zero);
                ctx.emit_val(Op::Compare {
                    op: CmpOp::StrictEq,
                    lhs: mode,
                    rhs: zero,
                })
            };
            ctx.write_reg(dst, resumed_v);
            ctx.write_reg(is_return, is_ret_v);
        }

        _ => unreachable!("dispatched exclusively to iter_coro"),
    }

    Ok(())
}
