//! Pure-IR runtime helper synthesis for dynamic `HermesBuiltin` intrinsics and
//! Hermes V1 (`v98`–`v99`) lowered constructs (`spawnAsync`, `exportAll`,
//! `copyDataProperties`, V1 `CreateGenerator`, `CreateDerivedClass`, `#private`
//! `WeakMap` brand checks, `setFunctionName`, `makeAsyncIterator`, `ThrowIfUndefined`,
//! and `ThrowIfThisInitialized`).

use erek_ir::ssa_build::{emit_inst, shrink_function_data};
use erek_ir::{
    BinOp, Block, BlockId, CallKind, Catch, ClassId, CmpOp, Const, Dialect, Edge, EdgeKind,
    EnvBase, FrameAbi, FuncRole, FunctionData, FunctionKind, LexEnvKind, Module, Op, OwnStoreKind,
    PropKey, Sym, TryRegion, Ty, UnOp, Value, ValueDef, ValueId,
};

use crate::lift::backend::SharedModuleBase;
use crate::lift::prescan::{
    CreateGenHelpers, HelperFuncIds, MakeAsyncIterHelpers, SpawnAsyncHelpers,
};

/// Append verified pure-IR helper functions reserved in `helpers` onto `module.functions`
/// in exact `FuncId` reservation order (`N20`).
pub(crate) fn synthesize_helpers(
    module: &mut Module,
    base: &SharedModuleBase,
    helpers: HelperFuncIds,
    retain_tail_capacity: bool,
) {
    if let Some(sp) = helpers.spawn_async {
        push_spawn_async_helpers(module, base, sp, retain_tail_capacity);
    }
    if let Some(fid) = helpers.export_all {
        debug_assert_eq!(module.functions.len(), fid.index());
        let fd = build_export_all_helper(module, base, retain_tail_capacity);
        module.functions.push(fd);
    }
    if let Some(fid) = helpers.copy_data_props {
        debug_assert_eq!(module.functions.len(), fid.index());
        let fd = build_copy_data_props_helper(module, base, retain_tail_capacity);
        module.functions.push(fd);
    }
    if let Some(cg) = helpers.create_generator {
        push_create_generator_helpers(module, base, cg, retain_tail_capacity);
    }
    if let Some(fid) = helpers.init_derived_class {
        debug_assert_eq!(module.functions.len(), fid.index());
        let fd = build_init_derived_class_helper(module, base, retain_tail_capacity);
        module.functions.push(fd);
    }
    if let Some(fid) = helpers.private_in {
        debug_assert_eq!(module.functions.len(), fid.index());
        let fd = build_private_in_helper(module, base, retain_tail_capacity);
        module.functions.push(fd);
    }
    if let Some(fid) = helpers.get_private {
        debug_assert_eq!(module.functions.len(), fid.index());
        let fd = build_get_private_helper(module, base, retain_tail_capacity);
        module.functions.push(fd);
    }
    if let Some(fid) = helpers.put_private {
        debug_assert_eq!(module.functions.len(), fid.index());
        let fd = build_put_private_helper(module, base, retain_tail_capacity);
        module.functions.push(fd);
    }
    if let Some(fid) = helpers.put_with_receiver {
        debug_assert_eq!(module.functions.len(), fid.index());
        let fd = build_put_with_receiver_helper(module, base, retain_tail_capacity);
        module.functions.push(fd);
    }
    if let Some(fid) = helpers.set_function_name {
        debug_assert_eq!(module.functions.len(), fid.index());
        let fd = build_set_function_name_helper(module, base, retain_tail_capacity);
        module.functions.push(fd);
    }
    if let Some(mai) = helpers.make_async_iterator {
        push_make_async_iterator_helpers(module, base, mai, retain_tail_capacity);
    }
    if let Some(fid) = helpers.await_async_generator {
        debug_assert_eq!(module.functions.len(), fid.index());
        let fd = build_await_async_gen_helper(module, base, retain_tail_capacity);
        module.functions.push(fd);
    }
    if let Some(fid) = helpers.throw_if_undef {
        debug_assert_eq!(module.functions.len(), fid.index());
        let fd = build_throw_if_undef_helper(module, base, retain_tail_capacity);
        module.functions.push(fd);
    }
    if let Some(fid) = helpers.check_this_uninit {
        debug_assert_eq!(module.functions.len(), fid.index());
        let fd = build_check_this_uninit_helper(module, base, retain_tail_capacity);
        module.functions.push(fd);
    }
}

fn init_helper_fd(module: &mut Module, name: Sym, param_count_incl_this: u16) -> FunctionData {
    let mut fd = FunctionData::with_dialect(
        ClassId::new(0),
        name,
        FunctionKind::Function,
        Dialect::DynamicEcma,
    );
    fd.frame_abi = FrameAbi::HERMES_DEFAULT;
    fd.role = FuncRole::Normal;
    fd.params.reserve(usize::from(param_count_incl_this));
    for idx in 0..param_count_incl_this {
        let vid = ValueId::new(module.values.len() as u32);
        module.values.push(Value {
            def: ValueDef::Param(idx),
            ty: Ty::Any,
        });
        fd.params.push(vid);
    }
    fd
}

fn add_block(module: &mut Module, fd: &mut FunctionData) -> BlockId {
    let bid = BlockId::new(module.blocks.len() as u32);
    module.blocks.push(Block::default());
    fd.blocks.push(bid);
    bid
}

fn wire_normal(module: &mut Module, from: BlockId, to: BlockId) {
    let edge = Edge {
        from,
        kind: EdgeKind::Normal,
    };
    let preds = &mut module.blocks[to.index()].preds;
    if !preds.contains(&edge) {
        preds.push(edge);
    }
}

fn wire_exceptional(module: &mut Module, from: BlockId, to: BlockId) {
    let edge = Edge {
        from,
        kind: EdgeKind::Exceptional,
    };
    let preds = &mut module.blocks[to.index()].preds;
    if !preds.contains(&edge) {
        preds.push(edge);
    }
}

fn emit_val(module: &mut Module, bb: BlockId, op: Op) -> ValueId {
    emit_inst(module, bb, op, None)
        .1
        .expect("op produces a ValueId")
}

fn emit_cond(
    module: &mut Module,
    from: BlockId,
    cond: ValueId,
    true_dest: BlockId,
    false_dest: BlockId,
) {
    emit_inst(
        module,
        from,
        Op::CondBranch {
            cond,
            true_dest,
            false_dest,
        },
        None,
    );
    wire_normal(module, from, true_dest);
    wire_normal(module, from, false_dest);
}

fn emit_jmp(module: &mut Module, from: BlockId, dest: BlockId) {
    emit_inst(module, from, Op::Branch { dest }, None);
    wire_normal(module, from, dest);
}

fn emit_throw_named_error(module: &mut Module, bb: BlockId, err_ctor_sym: Sym, message: &str) {
    let msg_sym = module.sym.intern(message);
    let msg_cid = module.consts.intern(Const::String(msg_sym));
    let ctor = emit_val(
        module,
        bb,
        Op::TryGetGlobal {
            name: err_ctor_sym,
            default: None,
        },
    );
    let msg_v = emit_val(module, bb, Op::LoadConst(msg_cid));
    let err_v = emit_val(
        module,
        bb,
        Op::Call {
            callee: ctor,
            this: None,
            args: vec![msg_v],
            kind: CallKind::New,
        },
    );
    emit_inst(module, bb, Op::Throw { value: err_v }, None);
    emit_inst(module, bb, Op::Unreachable, None);
}

// ── 1. Multi-Step ES2017 `spawnAsync` Promise Driver DAG (5 Functions) ──────

fn push_spawn_async_helpers(
    module: &mut Module,
    base: &SharedModuleBase,
    sp: SpawnAsyncHelpers,
    retain_tail_capacity: bool,
) {
    let wk = base.wk;

    // (1/5) `__erek_hbc_spawn_async(gen_cls, this_arg, args_arr)`
    debug_assert_eq!(module.functions.len(), sp.entry.index());
    {
        let mut fd = init_helper_fd(module, wk.helper_spawn_async, 4);
        let p_gen_cls = fd.params[1];
        let p_this_arg = fd.params[2];
        let p_args_arr = fd.params[3];
        let b_entry = add_block(module, &mut fd);
        let env = emit_val(
            module,
            b_entry,
            Op::NewLexEnv {
                parent: EnvBase::Current,
                num_vars: 3,
                kind: LexEnvKind::Plain,
            },
        );
        for (slot, val) in [(0u16, p_gen_cls), (1, p_this_arg), (2, p_args_arr)] {
            emit_inst(
                module,
                b_entry,
                Op::PutLexVar {
                    env: EnvBase::Value(env),
                    level: 0,
                    slot,
                    value: val,
                    kind: LexEnvKind::Plain,
                },
                None,
            );
        }
        let exec_def = emit_val(
            module,
            b_entry,
            Op::DefineFunc {
                body: sp.executor,
                env: EnvBase::Value(env),
                captures: Vec::new(),
                length: 2,
            },
        );
        let exec_cls = emit_val(module, b_entry, Op::AllocClosure { func: exec_def });
        let prom_ctor = emit_val(
            module,
            b_entry,
            Op::TryGetGlobal {
                name: wk.promise_ctor,
                default: None,
            },
        );
        let prom = emit_val(
            module,
            b_entry,
            Op::Call {
                callee: prom_ctor,
                this: None,
                args: vec![exec_cls],
                kind: CallKind::New,
            },
        );
        emit_inst(module, b_entry, Op::Return { value: Some(prom) }, None);
        if !retain_tail_capacity {
            shrink_function_data(&mut fd, module);
        }
        module.functions.push(fd);
    }

    // (2/5) `__erek_hbc_spawn_async_exec(resolve, reject)`
    debug_assert_eq!(module.functions.len(), sp.executor.index());
    {
        let mut fd = init_helper_fd(module, wk.helper_spawn_async_exec, 3);
        let p_resolve = fd.params[1];
        let p_reject = fd.params[2];
        let b_entry = add_block(module, &mut fd);
        let outer_env = emit_val(
            module,
            b_entry,
            Op::GetEnv {
                env: EnvBase::Current,
                level: 0,
            },
        );
        let gen_cls = emit_val(
            module,
            b_entry,
            Op::GetLexVar {
                env: EnvBase::Value(outer_env),
                level: 0,
                slot: 0,
                kind: LexEnvKind::Plain,
            },
        );
        let this_arg = emit_val(
            module,
            b_entry,
            Op::GetLexVar {
                env: EnvBase::Value(outer_env),
                level: 0,
                slot: 1,
                kind: LexEnvKind::Plain,
            },
        );
        let args_arr = emit_val(
            module,
            b_entry,
            Op::GetLexVar {
                env: EnvBase::Value(outer_env),
                level: 0,
                slot: 2,
                kind: LexEnvKind::Plain,
            },
        );
        let gen_obj = emit_val(
            module,
            b_entry,
            Op::Call {
                callee: gen_cls,
                this: Some(this_arg),
                args: vec![args_arr],
                kind: CallKind::Apply,
            },
        );
        let exec_env = emit_val(
            module,
            b_entry,
            Op::NewLexEnv {
                parent: EnvBase::Value(outer_env),
                num_vars: 4,
                kind: LexEnvKind::Plain,
            },
        );
        for (slot, val) in [(0u16, gen_obj), (1, p_resolve), (2, p_reject)] {
            emit_inst(
                module,
                b_entry,
                Op::PutLexVar {
                    env: EnvBase::Value(exec_env),
                    level: 0,
                    slot,
                    value: val,
                    kind: LexEnvKind::Plain,
                },
                None,
            );
        }
        let step_def = emit_val(
            module,
            b_entry,
            Op::DefineFunc {
                body: sp.step,
                env: EnvBase::Value(exec_env),
                captures: Vec::new(),
                length: 2,
            },
        );
        let step_cls = emit_val(module, b_entry, Op::AllocClosure { func: step_def });
        emit_inst(
            module,
            b_entry,
            Op::PutLexVar {
                env: EnvBase::Value(exec_env),
                level: 0,
                slot: 3,
                value: step_cls,
                kind: LexEnvKind::Plain,
            },
            None,
        );
        let zero = emit_val(module, b_entry, Op::LoadConst(base.common.int_zero));
        let undef = emit_val(module, b_entry, Op::LoadConst(base.common.undefined));
        let _ = emit_val(
            module,
            b_entry,
            Op::Call {
                callee: step_cls,
                this: None,
                args: vec![zero, undef],
                kind: CallKind::Dynamic,
            },
        );
        emit_inst(module, b_entry, Op::Return { value: Some(undef) }, None);
        if !retain_tail_capacity {
            shrink_function_data(&mut fd, module);
        }
        module.functions.push(fd);
    }

    // (3/5) `__erek_hbc_spawn_async_step(action, arg)`
    debug_assert_eq!(module.functions.len(), sp.step.index());
    {
        let mut fd = init_helper_fd(module, wk.helper_spawn_async_step, 3);
        let p_action = fd.params[1];
        let p_arg = fd.params[2];

        let b_entry = add_block(module, &mut fd);
        let b_next_load = add_block(module, &mut fd);
        let b_next_call = add_block(module, &mut fd);
        let b_throw_load = add_block(module, &mut fd);
        let b_throw_call = add_block(module, &mut fd);
        let b_catch = add_block(module, &mut fd);
        let b_after_try = add_block(module, &mut fd);
        let b_done = add_block(module, &mut fd);
        let b_cont = add_block(module, &mut fd);

        let exec_env = emit_val(
            module,
            b_entry,
            Op::GetEnv {
                env: EnvBase::Current,
                level: 0,
            },
        );
        let gen_obj = emit_val(
            module,
            b_entry,
            Op::GetLexVar {
                env: EnvBase::Value(exec_env),
                level: 0,
                slot: 0,
                kind: LexEnvKind::Plain,
            },
        );
        let resolve_fn = emit_val(
            module,
            b_entry,
            Op::GetLexVar {
                env: EnvBase::Value(exec_env),
                level: 0,
                slot: 1,
                kind: LexEnvKind::Plain,
            },
        );
        let reject_fn = emit_val(
            module,
            b_entry,
            Op::GetLexVar {
                env: EnvBase::Value(exec_env),
                level: 0,
                slot: 2,
                kind: LexEnvKind::Plain,
            },
        );
        let step_fn = emit_val(
            module,
            b_entry,
            Op::GetLexVar {
                env: EnvBase::Value(exec_env),
                level: 0,
                slot: 3,
                kind: LexEnvKind::Plain,
            },
        );
        let zero = emit_val(module, b_entry, Op::LoadConst(base.common.int_zero));
        let is_next = emit_val(
            module,
            b_entry,
            Op::Compare {
                op: CmpOp::StrictEq,
                lhs: p_action,
                rhs: zero,
            },
        );
        emit_cond(module, b_entry, is_next, b_next_load, b_throw_load);

        // Protected blocks: each has exactly 1 throwing op (`R2-D1`) and wires `Exceptional -> b_catch`.
        let next_m = emit_val(
            module,
            b_next_load,
            Op::LoadProp {
                object: gen_obj,
                name: wk.next,
            },
        );
        emit_jmp(module, b_next_load, b_next_call);

        let res_next = emit_val(
            module,
            b_next_call,
            Op::Call {
                callee: next_m,
                this: Some(gen_obj),
                args: vec![p_arg],
                kind: CallKind::Dynamic,
            },
        );
        emit_jmp(module, b_next_call, b_after_try);

        let throw_m = emit_val(
            module,
            b_throw_load,
            Op::LoadProp {
                object: gen_obj,
                name: wk.throw_method,
            },
        );
        emit_jmp(module, b_throw_load, b_throw_call);

        let res_throw = emit_val(
            module,
            b_throw_call,
            Op::Call {
                callee: throw_m,
                this: Some(gen_obj),
                args: vec![p_arg],
                kind: CallKind::Dynamic,
            },
        );
        emit_jmp(module, b_throw_call, b_after_try);

        let protected = vec![b_next_load, b_next_call, b_throw_load, b_throw_call];
        for &pb in &protected {
            wire_exceptional(module, pb, b_catch);
        }
        let exc_val = ValueId::new(module.values.len() as u32);
        module.values.push(Value {
            def: ValueDef::ExceptionParam(b_catch),
            ty: Ty::Any,
        });
        fd.try_regions.push(TryRegion {
            protected,
            catches: vec![Catch {
                handler: b_catch,
                exception: exc_val,
                type_class: None,
            }],
        });

        // `b_catch`: `reject(exc); return undefined;`
        let _ = emit_val(
            module,
            b_catch,
            Op::Call {
                callee: reject_fn,
                this: None,
                args: vec![exc_val],
                kind: CallKind::Dynamic,
            },
        );
        let u_catch = emit_val(module, b_catch, Op::LoadConst(base.common.undefined));
        emit_inst(
            module,
            b_catch,
            Op::Return {
                value: Some(u_catch),
            },
            None,
        );

        // `b_after_try`: inspect `res.value` and `res.done`.
        let step_res = emit_val(
            module,
            b_after_try,
            Op::Phi {
                entries: vec![
                    (
                        Edge {
                            from: b_next_call,
                            kind: EdgeKind::Normal,
                        },
                        res_next,
                    ),
                    (
                        Edge {
                            from: b_throw_call,
                            kind: EdgeKind::Normal,
                        },
                        res_throw,
                    ),
                ],
            },
        );
        let val = emit_val(
            module,
            b_after_try,
            Op::LoadProp {
                object: step_res,
                name: wk.value,
            },
        );
        let done = emit_val(
            module,
            b_after_try,
            Op::LoadProp {
                object: step_res,
                name: wk.done,
            },
        );
        emit_cond(module, b_after_try, done, b_done, b_cont);

        // `b_done`: `resolve(val); return undefined;`
        let _ = emit_val(
            module,
            b_done,
            Op::Call {
                callee: resolve_fn,
                this: None,
                args: vec![val],
                kind: CallKind::Dynamic,
            },
        );
        let u_done = emit_val(module, b_done, Op::LoadConst(base.common.undefined));
        emit_inst(
            module,
            b_done,
            Op::Return {
                value: Some(u_done),
            },
            None,
        );

        // `b_cont`: `Promise.resolve(val).then(on_fulfilled, on_rejected); return undefined;`
        let cb_env = emit_val(
            module,
            b_cont,
            Op::NewLexEnv {
                parent: EnvBase::Current,
                num_vars: 1,
                kind: LexEnvKind::Plain,
            },
        );
        emit_inst(
            module,
            b_cont,
            Op::PutLexVar {
                env: EnvBase::Value(cb_env),
                level: 0,
                slot: 0,
                value: step_fn,
                kind: LexEnvKind::Plain,
            },
            None,
        );
        let ok_def = emit_val(
            module,
            b_cont,
            Op::DefineFunc {
                body: sp.on_fulfilled,
                env: EnvBase::Value(cb_env),
                captures: Vec::new(),
                length: 1,
            },
        );
        let ok_cls = emit_val(module, b_cont, Op::AllocClosure { func: ok_def });
        let err_def = emit_val(
            module,
            b_cont,
            Op::DefineFunc {
                body: sp.on_rejected,
                env: EnvBase::Value(cb_env),
                captures: Vec::new(),
                length: 1,
            },
        );
        let err_cls = emit_val(module, b_cont, Op::AllocClosure { func: err_def });
        let prom_ctor = emit_val(
            module,
            b_cont,
            Op::TryGetGlobal {
                name: wk.promise_ctor,
                default: None,
            },
        );
        let res_m = emit_val(
            module,
            b_cont,
            Op::LoadProp {
                object: prom_ctor,
                name: wk.resolve,
            },
        );
        let wrapped = emit_val(
            module,
            b_cont,
            Op::Call {
                callee: res_m,
                this: Some(prom_ctor),
                args: vec![val],
                kind: CallKind::Dynamic,
            },
        );
        let then_m = emit_val(
            module,
            b_cont,
            Op::LoadProp {
                object: wrapped,
                name: wk.then,
            },
        );
        let _ = emit_val(
            module,
            b_cont,
            Op::Call {
                callee: then_m,
                this: Some(wrapped),
                args: vec![ok_cls, err_cls],
                kind: CallKind::Dynamic,
            },
        );
        let u_cont = emit_val(module, b_cont, Op::LoadConst(base.common.undefined));
        emit_inst(
            module,
            b_cont,
            Op::Return {
                value: Some(u_cont),
            },
            None,
        );

        if !retain_tail_capacity {
            shrink_function_data(&mut fd, module);
        }
        module.functions.push(fd);
    }

    // (4/5) & (5/5) `__erek_hbc_spawn_async_ok(v)` / `__erek_hbc_spawn_async_err(e)`
    for (fid, name, action_cid) in [
        (
            sp.on_fulfilled,
            wk.helper_spawn_async_ok,
            base.common.int_zero,
        ),
        (
            sp.on_rejected,
            wk.helper_spawn_async_err,
            base.common.int_one,
        ),
    ] {
        debug_assert_eq!(module.functions.len(), fid.index());
        let mut fd = init_helper_fd(module, name, 2);
        let p_val = fd.params[1];
        let b_entry = add_block(module, &mut fd);
        let env = emit_val(
            module,
            b_entry,
            Op::GetEnv {
                env: EnvBase::Current,
                level: 0,
            },
        );
        let step_fn = emit_val(
            module,
            b_entry,
            Op::GetLexVar {
                env: EnvBase::Value(env),
                level: 0,
                slot: 0,
                kind: LexEnvKind::Plain,
            },
        );
        let act = emit_val(module, b_entry, Op::LoadConst(action_cid));
        let res = emit_val(
            module,
            b_entry,
            Op::Call {
                callee: step_fn,
                this: None,
                args: vec![act, p_val],
                kind: CallKind::Dynamic,
            },
        );
        emit_inst(module, b_entry, Op::Return { value: Some(res) }, None);
        if !retain_tail_capacity {
            shrink_function_data(&mut fd, module);
        }
        module.functions.push(fd);
    }
}

// ── 2. `exportAll` & 3-Arg `copyDataProperties` ─────────────────────────────

fn build_export_all_helper(
    module: &mut Module,
    base: &SharedModuleBase,
    retain_tail_capacity: bool,
) -> FunctionData {
    let wk = base.wk;
    let mut fd = init_helper_fd(module, wk.helper_export_all, 3);
    let p_exports = fd.params[1];
    let p_source = fd.params[2];

    let b_entry = add_block(module, &mut fd);
    let b_head = add_block(module, &mut fd);
    let b_body = add_block(module, &mut fd);
    let b_copy = add_block(module, &mut fd);
    let b_exit = add_block(module, &mut fd);

    let default_str_cid = module.consts.intern(Const::String(wk.default_prop));
    let undef_v = emit_val(module, b_entry, Op::LoadConst(base.common.undefined));
    let def_str_v = emit_val(module, b_entry, Op::LoadConst(default_str_cid));
    let iter = emit_val(module, b_entry, Op::GetPropIterator { obj: p_source });
    emit_jmp(module, b_entry, b_head);

    let key = emit_val(module, b_head, Op::NextPropName { iterator: iter });
    let is_done = emit_val(
        module,
        b_head,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: key,
            rhs: undef_v,
        },
    );
    emit_cond(module, b_head, is_done, b_exit, b_body);

    let is_default = emit_val(
        module,
        b_body,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: key,
            rhs: def_str_v,
        },
    );
    emit_cond(module, b_body, is_default, b_head, b_copy);

    let prop_val = emit_val(
        module,
        b_copy,
        Op::LoadPropDyn {
            object: p_source,
            key,
        },
    );
    emit_inst(
        module,
        b_copy,
        Op::StorePropDyn {
            object: p_exports,
            key,
            value: prop_val,
        },
        None,
    );
    emit_jmp(module, b_copy, b_head);

    emit_inst(
        module,
        b_exit,
        Op::Return {
            value: Some(p_exports),
        },
        None,
    );

    if !retain_tail_capacity {
        shrink_function_data(&mut fd, module);
    }
    fd
}

fn build_copy_data_props_helper(
    module: &mut Module,
    base: &SharedModuleBase,
    retain_tail_capacity: bool,
) -> FunctionData {
    let wk = base.wk;
    let mut fd = init_helper_fd(module, wk.helper_copy_props, 4);
    let p_target = fd.params[1];
    let p_source = fd.params[2];
    let p_excluded = fd.params[3];

    let b_entry = add_block(module, &mut fd);
    let b_chk_n = add_block(module, &mut fd);
    let b_init = add_block(module, &mut fd);
    let b_head = add_block(module, &mut fd);
    let b_chk_ex = add_block(module, &mut fd);
    let b_chk_ex_n = add_block(module, &mut fd);
    let b_test_in = add_block(module, &mut fd);
    let b_copy = add_block(module, &mut fd);
    let b_exit = add_block(module, &mut fd);

    let undef_v = emit_val(module, b_entry, Op::LoadConst(base.common.undefined));
    let null_v = emit_val(module, b_entry, Op::LoadConst(base.common.null));
    let src_u = emit_val(
        module,
        b_entry,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: p_source,
            rhs: undef_v,
        },
    );
    emit_cond(module, b_entry, src_u, b_exit, b_chk_n);

    let src_n = emit_val(
        module,
        b_chk_n,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: p_source,
            rhs: null_v,
        },
    );
    emit_cond(module, b_chk_n, src_n, b_exit, b_init);

    let iter = emit_val(module, b_init, Op::GetPropIterator { obj: p_source });
    emit_jmp(module, b_init, b_head);

    let key = emit_val(module, b_head, Op::NextPropName { iterator: iter });
    let is_done = emit_val(
        module,
        b_head,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: key,
            rhs: undef_v,
        },
    );
    emit_cond(module, b_head, is_done, b_exit, b_chk_ex);

    let ex_u = emit_val(
        module,
        b_chk_ex,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: p_excluded,
            rhs: undef_v,
        },
    );
    emit_cond(module, b_chk_ex, ex_u, b_copy, b_chk_ex_n);

    let ex_n = emit_val(
        module,
        b_chk_ex_n,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: p_excluded,
            rhs: null_v,
        },
    );
    emit_cond(module, b_chk_ex_n, ex_n, b_copy, b_test_in);

    let in_ex = emit_val(
        module,
        b_test_in,
        Op::TestProp {
            object: p_excluded,
            key: PropKey::Dynamic(key),
        },
    );
    emit_cond(module, b_test_in, in_ex, b_head, b_copy);

    let prop_val = emit_val(
        module,
        b_copy,
        Op::LoadPropDyn {
            object: p_source,
            key,
        },
    );
    emit_inst(
        module,
        b_copy,
        Op::StoreOwnPropDyn {
            object: p_target,
            key,
            value: prop_val,
            kind: OwnStoreKind::OwnProp,
        },
        None,
    );
    emit_jmp(module, b_copy, b_head);

    emit_inst(
        module,
        b_exit,
        Op::Return {
            value: Some(p_target),
        },
        None,
    );

    if !retain_tail_capacity {
        shrink_function_data(&mut fd, module);
    }
    fd
}

// ── 3. V1 `CreateGenerator` State-Machine Wrapper (`GeneratorResumeMethod.h`) ──

fn push_create_generator_helpers(
    module: &mut Module,
    base: &SharedModuleBase,
    cg: CreateGenHelpers,
    retain_tail_capacity: bool,
) {
    let wk = base.wk;

    // Entry `__erek_hbc_create_generator(step_cls)`
    debug_assert_eq!(module.functions.len(), cg.entry.index());
    {
        let mut fd = init_helper_fd(module, wk.helper_create_gen, 2);
        let p_step_cls = fd.params[1];
        let b_entry = add_block(module, &mut fd);
        let env = emit_val(
            module,
            b_entry,
            Op::NewLexEnv {
                parent: EnvBase::Current,
                num_vars: 1,
                kind: LexEnvKind::Plain,
            },
        );
        emit_inst(
            module,
            b_entry,
            Op::PutLexVar {
                env: EnvBase::Value(env),
                level: 0,
                slot: 0,
                value: p_step_cls,
                kind: LexEnvKind::Plain,
            },
            None,
        );
        let gen_obj = emit_val(
            module,
            b_entry,
            Op::AllocObject {
                shape: base.common.empty_obj_shape,
            },
        );
        for (prop_sym, body_fid) in [
            (wk.next, cg.next_fn),
            (wk.throw_method, cg.throw_fn),
            (wk.return_method, cg.return_fn),
        ] {
            let m_def = emit_val(
                module,
                b_entry,
                Op::DefineFunc {
                    body: body_fid,
                    env: EnvBase::Value(env),
                    captures: Vec::new(),
                    length: 1,
                },
            );
            let m_cls = emit_val(module, b_entry, Op::AllocClosure { func: m_def });
            emit_inst(
                module,
                b_entry,
                Op::StoreOwnPropName {
                    object: gen_obj,
                    name: prop_sym,
                    value: m_cls,
                    kind: OwnStoreKind::OwnProp,
                },
                None,
            );
        }
        let it_def = emit_val(
            module,
            b_entry,
            Op::DefineFunc {
                body: cg.iter_fn,
                env: EnvBase::Current,
                captures: Vec::new(),
                length: 0,
            },
        );
        let it_cls = emit_val(module, b_entry, Op::AllocClosure { func: it_def });
        let sym_ctor = emit_val(
            module,
            b_entry,
            Op::TryGetGlobal {
                name: wk.symbol_ctor,
                default: None,
            },
        );
        let sym_iter = emit_val(
            module,
            b_entry,
            Op::LoadProp {
                object: sym_ctor,
                name: wk.iterator,
            },
        );
        emit_inst(
            module,
            b_entry,
            Op::StoreOwnPropDyn {
                object: gen_obj,
                key: sym_iter,
                value: it_cls,
                kind: OwnStoreKind::OwnProp,
            },
            None,
        );
        emit_inst(
            module,
            b_entry,
            Op::Return {
                value: Some(gen_obj),
            },
            None,
        );
        if !retain_tail_capacity {
            shrink_function_data(&mut fd, module);
        }
        module.functions.push(fd);
    }

    // `Action::Next = 0`, `Action::Throw = 1`, `Action::Return = 2`
    for (fid, name, action_cid) in [
        (cg.next_fn, wk.helper_create_gen_next, base.common.int_zero),
        (cg.throw_fn, wk.helper_create_gen_throw, base.common.int_one),
        (
            cg.return_fn,
            wk.helper_create_gen_return,
            base.common.int_two,
        ),
    ] {
        debug_assert_eq!(module.functions.len(), fid.index());
        let mut fd = init_helper_fd(module, name, 2);
        let p_arg = fd.params[1];
        let b_entry = add_block(module, &mut fd);
        let env = emit_val(
            module,
            b_entry,
            Op::GetEnv {
                env: EnvBase::Current,
                level: 0,
            },
        );
        let step_cls = emit_val(
            module,
            b_entry,
            Op::GetLexVar {
                env: EnvBase::Value(env),
                level: 0,
                slot: 0,
                kind: LexEnvKind::Plain,
            },
        );
        let act = emit_val(module, b_entry, Op::LoadConst(action_cid));
        let res = emit_val(
            module,
            b_entry,
            Op::Call {
                callee: step_cls,
                this: None,
                args: vec![act, p_arg],
                kind: CallKind::Dynamic,
            },
        );
        emit_inst(module, b_entry, Op::Return { value: Some(res) }, None);
        if !retain_tail_capacity {
            shrink_function_data(&mut fd, module);
        }
        module.functions.push(fd);
    }

    // `[Symbol.iterator]() { return this; }`
    debug_assert_eq!(module.functions.len(), cg.iter_fn.index());
    {
        let mut fd = init_helper_fd(module, wk.helper_create_gen_iter, 1);
        let p_this = fd.params[0];
        let b_entry = add_block(module, &mut fd);
        emit_inst(
            module,
            b_entry,
            Op::Return {
                value: Some(p_this),
            },
            None,
        );
        if !retain_tail_capacity {
            shrink_function_data(&mut fd, module);
        }
        module.functions.push(fd);
    }
}

// ── 4. V1 ES6 `CreateDerivedClass` Helper ───────────────────────────────────

fn build_init_derived_class_helper(
    module: &mut Module,
    base: &SharedModuleBase,
    retain_tail_capacity: bool,
) -> FunctionData {
    let wk = base.wk;
    let mut fd = init_helper_fd(module, wk.helper_init_derived, 4);
    let p_cls = fd.params[1];
    let p_home = fd.params[2];
    let p_super = fd.params[3];

    let b_entry = add_block(module, &mut fd);
    let b_super_null = add_block(module, &mut fd);
    let b_chk_fn = add_block(module, &mut fd);
    let b_throw_not_fn = add_block(module, &mut fd);
    let b_load_sp = add_block(module, &mut fd);
    let b_chk_sp_fn = add_block(module, &mut fd);
    let b_throw_bad_sp = add_block(module, &mut fd);
    let b_super_ok = add_block(module, &mut fd);
    let b_wire = add_block(module, &mut fd);

    let s_fn_cid = module.consts.intern(Const::String(wk.typeof_function));
    let s_obj_cid = module.consts.intern(Const::String(wk.typeof_object));
    let s_ctor_cid = module.consts.intern(Const::String(wk.constructor));
    let s_proto_cid = module.consts.intern(Const::String(wk.prototype));

    let null_v = emit_val(module, b_entry, Op::LoadConst(base.common.null));
    let is_sup_null = emit_val(
        module,
        b_entry,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: p_super,
            rhs: null_v,
        },
    );
    emit_cond(module, b_entry, is_sup_null, b_super_null, b_chk_fn);

    // `extends null`: `ctorProto = Function.prototype`, `homeProto = null`.
    let fn_ctor = emit_val(
        module,
        b_super_null,
        Op::TryGetGlobal {
            name: wk.function_ctor,
            default: None,
        },
    );
    let fn_proto = emit_val(
        module,
        b_super_null,
        Op::LoadProp {
            object: fn_ctor,
            name: wk.prototype,
        },
    );
    emit_jmp(module, b_super_null, b_wire);

    // `typeof super_v === "function"` check.
    let t_sup = emit_val(
        module,
        b_chk_fn,
        Op::UnaryOp {
            op: UnOp::TypeOf,
            operand: p_super,
        },
    );
    let s_fn_v = emit_val(module, b_chk_fn, Op::LoadConst(s_fn_cid));
    let is_sup_fn = emit_val(
        module,
        b_chk_fn,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: t_sup,
            rhs: s_fn_v,
        },
    );
    emit_cond(module, b_chk_fn, is_sup_fn, b_load_sp, b_throw_not_fn);

    emit_throw_named_error(
        module,
        b_throw_not_fn,
        wk.type_error,
        "Class extends value is not a constructor or null",
    );

    // `sp = super_v.prototype`; in JS `typeof null === "object"`, so `sp` is valid
    // iff `typeof sp === "object" || typeof sp === "function"`.
    let sp = emit_val(
        module,
        b_load_sp,
        Op::LoadProp {
            object: p_super,
            name: wk.prototype,
        },
    );
    let t_sp = emit_val(
        module,
        b_load_sp,
        Op::UnaryOp {
            op: UnOp::TypeOf,
            operand: sp,
        },
    );
    let s_obj_v = emit_val(module, b_load_sp, Op::LoadConst(s_obj_cid));
    let is_sp_obj = emit_val(
        module,
        b_load_sp,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: t_sp,
            rhs: s_obj_v,
        },
    );
    emit_cond(module, b_load_sp, is_sp_obj, b_super_ok, b_chk_sp_fn);

    let is_sp_fn = emit_val(
        module,
        b_chk_sp_fn,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: t_sp,
            rhs: s_fn_v,
        },
    );
    emit_cond(module, b_chk_sp_fn, is_sp_fn, b_super_ok, b_throw_bad_sp);

    emit_throw_named_error(
        module,
        b_throw_bad_sp,
        wk.type_error,
        "Class extends value is not a constructor or null",
    );

    emit_jmp(module, b_super_ok, b_wire);

    let ctor_proto = emit_val(
        module,
        b_wire,
        Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: b_super_null,
                        kind: EdgeKind::Normal,
                    },
                    fn_proto,
                ),
                (
                    Edge {
                        from: b_super_ok,
                        kind: EdgeKind::Normal,
                    },
                    p_super,
                ),
            ],
        },
    );
    let home_proto = emit_val(
        module,
        b_wire,
        Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: b_super_null,
                        kind: EdgeKind::Normal,
                    },
                    null_v,
                ),
                (
                    Edge {
                        from: b_super_ok,
                        kind: EdgeKind::Normal,
                    },
                    sp,
                ),
            ],
        },
    );
    emit_inst(
        module,
        b_wire,
        Op::SetObjectWithProto {
            obj: p_cls,
            proto: ctor_proto,
        },
        None,
    );
    emit_inst(
        module,
        b_wire,
        Op::SetObjectWithProto {
            obj: p_home,
            proto: home_proto,
        },
        None,
    );
    let obj_ctor = emit_val(
        module,
        b_wire,
        Op::TryGetGlobal {
            name: wk.object_ctor,
            default: None,
        },
    );
    let def_fn = emit_val(
        module,
        b_wire,
        Op::LoadProp {
            object: obj_ctor,
            name: wk.define_property,
        },
    );
    let ctor_desc = emit_val(
        module,
        b_wire,
        Op::AllocObject {
            shape: base.common.non_enum_desc_shape,
        },
    );
    emit_inst(
        module,
        b_wire,
        Op::StoreOwnPropName {
            object: ctor_desc,
            name: wk.value,
            value: p_cls,
            kind: OwnStoreKind::OwnProp,
        },
        None,
    );
    let k_ctor = emit_val(module, b_wire, Op::LoadConst(s_ctor_cid));
    let _ = emit_val(
        module,
        b_wire,
        Op::Call {
            callee: def_fn,
            this: Some(obj_ctor),
            args: vec![p_home, k_ctor, ctor_desc],
            kind: CallKind::Dynamic,
        },
    );
    let proto_desc = emit_val(
        module,
        b_wire,
        Op::AllocObject {
            shape: base.common.frozen_proto_desc_shape,
        },
    );
    emit_inst(
        module,
        b_wire,
        Op::StoreOwnPropName {
            object: proto_desc,
            name: wk.value,
            value: p_home,
            kind: OwnStoreKind::OwnProp,
        },
        None,
    );
    let k_proto = emit_val(module, b_wire, Op::LoadConst(s_proto_cid));
    let _ = emit_val(
        module,
        b_wire,
        Op::Call {
            callee: def_fn,
            this: Some(obj_ctor),
            args: vec![p_cls, k_proto, proto_desc],
            kind: CallKind::Dynamic,
        },
    );
    emit_inst(module, b_wire, Op::Return { value: Some(p_cls) }, None);

    if !retain_tail_capacity {
        shrink_function_data(&mut fd, module);
    }
    fd
}

// ── 5. V1 `#private` Brand & Field Helpers (`WeakMap`-backed) ───────────────

fn build_private_in_helper(
    module: &mut Module,
    base: &SharedModuleBase,
    retain_tail_capacity: bool,
) -> FunctionData {
    let wk = base.wk;
    let mut fd = init_helper_fd(module, wk.helper_private_in, 3);
    let p_sym = fd.params[1];
    let p_obj = fd.params[2];

    let b_entry = add_block(module, &mut fd);
    let b_chk_obj = add_block(module, &mut fd);
    let b_chk_fn = add_block(module, &mut fd);
    let b_throw = add_block(module, &mut fd);
    let b_ok = add_block(module, &mut fd);

    let s_obj_cid = module.consts.intern(Const::String(wk.typeof_object));
    let s_fn_cid = module.consts.intern(Const::String(wk.typeof_function));

    let null_v = emit_val(module, b_entry, Op::LoadConst(base.common.null));
    let is_null = emit_val(
        module,
        b_entry,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: p_obj,
            rhs: null_v,
        },
    );
    emit_cond(module, b_entry, is_null, b_throw, b_chk_obj);

    let t_obj = emit_val(
        module,
        b_chk_obj,
        Op::UnaryOp {
            op: UnOp::TypeOf,
            operand: p_obj,
        },
    );
    let s_obj_v = emit_val(module, b_chk_obj, Op::LoadConst(s_obj_cid));
    let is_obj = emit_val(
        module,
        b_chk_obj,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: t_obj,
            rhs: s_obj_v,
        },
    );
    emit_cond(module, b_chk_obj, is_obj, b_ok, b_chk_fn);

    let s_fn_v = emit_val(module, b_chk_fn, Op::LoadConst(s_fn_cid));
    let is_fn = emit_val(
        module,
        b_chk_fn,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: t_obj,
            rhs: s_fn_v,
        },
    );
    emit_cond(module, b_chk_fn, is_fn, b_ok, b_throw);

    emit_throw_named_error(
        module,
        b_throw,
        wk.type_error,
        "Cannot use 'in' operator to search for private field in non-object",
    );

    let has_fn = emit_val(
        module,
        b_ok,
        Op::LoadProp {
            object: p_sym,
            name: wk.has,
        },
    );
    let res = emit_val(
        module,
        b_ok,
        Op::Call {
            callee: has_fn,
            this: Some(p_sym),
            args: vec![p_obj],
            kind: CallKind::Dynamic,
        },
    );
    emit_inst(module, b_ok, Op::Return { value: Some(res) }, None);

    if !retain_tail_capacity {
        shrink_function_data(&mut fd, module);
    }
    fd
}

fn build_get_private_helper(
    module: &mut Module,
    base: &SharedModuleBase,
    retain_tail_capacity: bool,
) -> FunctionData {
    let wk = base.wk;
    let mut fd = init_helper_fd(module, wk.helper_get_private, 3);
    let p_sym = fd.params[1];
    let p_obj = fd.params[2];

    let b_entry = add_block(module, &mut fd);
    let b_ok = add_block(module, &mut fd);
    let b_err = add_block(module, &mut fd);

    let has_fn = emit_val(
        module,
        b_entry,
        Op::LoadProp {
            object: p_sym,
            name: wk.has,
        },
    );
    let ok = emit_val(
        module,
        b_entry,
        Op::Call {
            callee: has_fn,
            this: Some(p_sym),
            args: vec![p_obj],
            kind: CallKind::Dynamic,
        },
    );
    emit_cond(module, b_entry, ok, b_ok, b_err);

    let get_fn = emit_val(
        module,
        b_ok,
        Op::LoadProp {
            object: p_sym,
            name: wk.get,
        },
    );
    let val = emit_val(
        module,
        b_ok,
        Op::Call {
            callee: get_fn,
            this: Some(p_sym),
            args: vec![p_obj],
            kind: CallKind::Dynamic,
        },
    );
    emit_inst(module, b_ok, Op::Return { value: Some(val) }, None);

    emit_throw_named_error(
        module,
        b_err,
        wk.type_error,
        "Cannot read private member from an object whose class did not declare it",
    );

    if !retain_tail_capacity {
        shrink_function_data(&mut fd, module);
    }
    fd
}

fn build_put_private_helper(
    module: &mut Module,
    base: &SharedModuleBase,
    retain_tail_capacity: bool,
) -> FunctionData {
    let wk = base.wk;
    let mut fd = init_helper_fd(module, wk.helper_put_private, 4);
    let p_sym = fd.params[1];
    let p_obj = fd.params[2];
    let p_val = fd.params[3];

    let b_entry = add_block(module, &mut fd);
    let b_ok = add_block(module, &mut fd);
    let b_err = add_block(module, &mut fd);

    let has_fn = emit_val(
        module,
        b_entry,
        Op::LoadProp {
            object: p_sym,
            name: wk.has,
        },
    );
    let ok = emit_val(
        module,
        b_entry,
        Op::Call {
            callee: has_fn,
            this: Some(p_sym),
            args: vec![p_obj],
            kind: CallKind::Dynamic,
        },
    );
    emit_cond(module, b_entry, ok, b_ok, b_err);

    let set_fn = emit_val(
        module,
        b_ok,
        Op::LoadProp {
            object: p_sym,
            name: wk.set,
        },
    );
    let _ = emit_val(
        module,
        b_ok,
        Op::Call {
            callee: set_fn,
            this: Some(p_sym),
            args: vec![p_obj, p_val],
            kind: CallKind::Dynamic,
        },
    );
    let u = emit_val(module, b_ok, Op::LoadConst(base.common.undefined));
    emit_inst(module, b_ok, Op::Return { value: Some(u) }, None);

    emit_throw_named_error(
        module,
        b_err,
        wk.type_error,
        "Cannot write private member to an object whose class did not declare it",
    );

    if !retain_tail_capacity {
        shrink_function_data(&mut fd, module);
    }
    fd
}

// ── 6. Strict `PutByValWithReceiver` & `setFunctionName` ────────────────────

fn build_put_with_receiver_helper(
    module: &mut Module,
    base: &SharedModuleBase,
    retain_tail_capacity: bool,
) -> FunctionData {
    let wk = base.wk;
    let mut fd = init_helper_fd(module, wk.helper_put_with_receiver, 5);
    let p_obj = fd.params[1];
    let p_key = fd.params[2];
    let p_val = fd.params[3];
    let p_recv = fd.params[4];

    let b_entry = add_block(module, &mut fd);
    let b_ok = add_block(module, &mut fd);
    let b_err = add_block(module, &mut fd);

    let refl = emit_val(
        module,
        b_entry,
        Op::TryGetGlobal {
            name: wk.reflect_ctor,
            default: None,
        },
    );
    let set_fn = emit_val(
        module,
        b_entry,
        Op::LoadProp {
            object: refl,
            name: wk.set,
        },
    );
    let ok = emit_val(
        module,
        b_entry,
        Op::Call {
            callee: set_fn,
            this: Some(refl),
            args: vec![p_obj, p_key, p_val, p_recv],
            kind: CallKind::Dynamic,
        },
    );
    emit_cond(module, b_entry, ok, b_ok, b_err);

    let u = emit_val(module, b_ok, Op::LoadConst(base.common.undefined));
    emit_inst(module, b_ok, Op::Return { value: Some(u) }, None);

    emit_throw_named_error(
        module,
        b_err,
        wk.type_error,
        "Cannot assign to read only property",
    );

    if !retain_tail_capacity {
        shrink_function_data(&mut fd, module);
    }
    fd
}

fn build_set_function_name_helper(
    module: &mut Module,
    base: &SharedModuleBase,
    retain_tail_capacity: bool,
) -> FunctionData {
    let wk = base.wk;
    let mut fd = init_helper_fd(module, wk.helper_set_fn_name, 4);
    let p_fn = fd.params[1];
    let p_key = fd.params[2];
    let p_prefix = fd.params[3];

    let b_entry = add_block(module, &mut fd);
    let b_sym = add_block(module, &mut fd);
    let b_sym_empty = add_block(module, &mut fd);
    let b_sym_brack = add_block(module, &mut fd);
    let b_str = add_block(module, &mut fd);
    let b_join_base = add_block(module, &mut fd);
    let b_get = add_block(module, &mut fd);
    let b_chk_set = add_block(module, &mut fd);
    let b_set = add_block(module, &mut fd);
    let b_plain = add_block(module, &mut fd);
    let b_define = add_block(module, &mut fd);

    let s_symbol_cid = module.consts.intern(Const::String(wk.typeof_symbol));
    let s_name_cid = module.consts.intern(Const::String(wk.name));
    let lb_sym = module.sym.intern("[");
    let rb_sym = module.sym.intern("]");
    let get_pre_sym = module.sym.intern("get ");
    let set_pre_sym = module.sym.intern("set ");
    let lb_cid = module.consts.intern(Const::String(lb_sym));
    let rb_cid = module.consts.intern(Const::String(rb_sym));
    let get_pre_cid = module.consts.intern(Const::String(get_pre_sym));
    let set_pre_cid = module.consts.intern(Const::String(set_pre_sym));

    let t_k = emit_val(
        module,
        b_entry,
        Op::UnaryOp {
            op: UnOp::TypeOf,
            operand: p_key,
        },
    );
    let s_sym_v = emit_val(module, b_entry, Op::LoadConst(s_symbol_cid));
    let is_sym = emit_val(
        module,
        b_entry,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: t_k,
            rhs: s_sym_v,
        },
    );
    emit_cond(module, b_entry, is_sym, b_sym, b_str);

    let desc_v = emit_val(
        module,
        b_sym,
        Op::LoadProp {
            object: p_key,
            name: wk.description,
        },
    );
    let u_v = emit_val(module, b_sym, Op::LoadConst(base.common.undefined));
    let desc_u = emit_val(
        module,
        b_sym,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: desc_v,
            rhs: u_v,
        },
    );
    emit_cond(module, b_sym, desc_u, b_sym_empty, b_sym_brack);

    let empty_s1 = emit_val(module, b_sym_empty, Op::LoadConst(base.common.empty_str));
    emit_jmp(module, b_sym_empty, b_join_base);

    let lb_v = emit_val(module, b_sym_brack, Op::LoadConst(lb_cid));
    let rb_v = emit_val(module, b_sym_brack, Op::LoadConst(rb_cid));
    let t_left = emit_val(
        module,
        b_sym_brack,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: lb_v,
            rhs: desc_v,
        },
    );
    let bracketed = emit_val(
        module,
        b_sym_brack,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: t_left,
            rhs: rb_v,
        },
    );
    emit_jmp(module, b_sym_brack, b_join_base);

    let empty_s2 = emit_val(module, b_str, Op::LoadConst(base.common.empty_str));
    let str_k = emit_val(
        module,
        b_str,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: empty_s2,
            rhs: p_key,
        },
    );
    emit_jmp(module, b_str, b_join_base);

    let base_name = emit_val(
        module,
        b_join_base,
        Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: b_sym_empty,
                        kind: EdgeKind::Normal,
                    },
                    empty_s1,
                ),
                (
                    Edge {
                        from: b_sym_brack,
                        kind: EdgeKind::Normal,
                    },
                    bracketed,
                ),
                (
                    Edge {
                        from: b_str,
                        kind: EdgeKind::Normal,
                    },
                    str_k,
                ),
            ],
        },
    );
    let one_v = emit_val(module, b_join_base, Op::LoadConst(base.common.int_one));
    let is_get = emit_val(
        module,
        b_join_base,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: p_prefix,
            rhs: one_v,
        },
    );
    emit_cond(module, b_join_base, is_get, b_get, b_chk_set);

    let gp_v = emit_val(module, b_get, Op::LoadConst(get_pre_cid));
    let g_name = emit_val(
        module,
        b_get,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: gp_v,
            rhs: base_name,
        },
    );
    emit_jmp(module, b_get, b_define);

    let two_v = emit_val(module, b_chk_set, Op::LoadConst(base.common.int_two));
    let is_set = emit_val(
        module,
        b_chk_set,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: p_prefix,
            rhs: two_v,
        },
    );
    emit_cond(module, b_chk_set, is_set, b_set, b_plain);

    let sp_v = emit_val(module, b_set, Op::LoadConst(set_pre_cid));
    let s_name = emit_val(
        module,
        b_set,
        Op::BinaryOp {
            op: BinOp::Add,
            lhs: sp_v,
            rhs: base_name,
        },
    );
    emit_jmp(module, b_set, b_define);

    emit_jmp(module, b_plain, b_define);

    let final_name = emit_val(
        module,
        b_define,
        Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: b_get,
                        kind: EdgeKind::Normal,
                    },
                    g_name,
                ),
                (
                    Edge {
                        from: b_set,
                        kind: EdgeKind::Normal,
                    },
                    s_name,
                ),
                (
                    Edge {
                        from: b_plain,
                        kind: EdgeKind::Normal,
                    },
                    base_name,
                ),
            ],
        },
    );
    let desc_obj = emit_val(
        module,
        b_define,
        Op::AllocObject {
            shape: base.common.fn_name_desc_shape,
        },
    );
    emit_inst(
        module,
        b_define,
        Op::StoreOwnPropName {
            object: desc_obj,
            name: wk.value,
            value: final_name,
            kind: OwnStoreKind::OwnProp,
        },
        None,
    );
    let obj_ctor = emit_val(
        module,
        b_define,
        Op::TryGetGlobal {
            name: wk.object_ctor,
            default: None,
        },
    );
    let def_fn = emit_val(
        module,
        b_define,
        Op::LoadProp {
            object: obj_ctor,
            name: wk.define_property,
        },
    );
    let k_name = emit_val(module, b_define, Op::LoadConst(s_name_cid));
    let _ = emit_val(
        module,
        b_define,
        Op::Call {
            callee: def_fn,
            this: Some(obj_ctor),
            args: vec![p_fn, k_name, desc_obj],
            kind: CallKind::Dynamic,
        },
    );
    let u_ret = emit_val(module, b_define, Op::LoadConst(base.common.undefined));
    emit_inst(module, b_define, Op::Return { value: Some(u_ret) }, None);

    if !retain_tail_capacity {
        shrink_function_data(&mut fd, module);
    }
    fd
}

// ── 7. V1 `makeAsyncIterator` + `awaitAsyncGenerator` + Guard Helpers ───────

fn push_make_async_iterator_helpers(
    module: &mut Module,
    base: &SharedModuleBase,
    mai: MakeAsyncIterHelpers,
    retain_tail_capacity: bool,
) {
    let wk = base.wk;

    // (1/3) `__erek_hbc_make_async_iterator(obj)`
    debug_assert_eq!(module.functions.len(), mai.entry.index());
    {
        let mut fd = init_helper_fd(module, wk.helper_make_async_iter, 2);
        let p_obj = fd.params[1];
        let b_entry = add_block(module, &mut fd);
        let b_chk_n = add_block(module, &mut fd);
        let b_call_ai = add_block(module, &mut fd);
        let b_sync = add_block(module, &mut fd);

        let sym_ctor = emit_val(
            module,
            b_entry,
            Op::TryGetGlobal {
                name: wk.symbol_ctor,
                default: None,
            },
        );
        let k_ai = emit_val(
            module,
            b_entry,
            Op::LoadProp {
                object: sym_ctor,
                name: wk.async_iterator,
            },
        );
        let m_ai = emit_val(
            module,
            b_entry,
            Op::LoadPropDyn {
                object: p_obj,
                key: k_ai,
            },
        );
        let u_v = emit_val(module, b_entry, Op::LoadConst(base.common.undefined));
        let is_u = emit_val(
            module,
            b_entry,
            Op::Compare {
                op: CmpOp::StrictEq,
                lhs: m_ai,
                rhs: u_v,
            },
        );
        emit_cond(module, b_entry, is_u, b_sync, b_chk_n);

        let n_v = emit_val(module, b_chk_n, Op::LoadConst(base.common.null));
        let is_n = emit_val(
            module,
            b_chk_n,
            Op::Compare {
                op: CmpOp::StrictEq,
                lhs: m_ai,
                rhs: n_v,
            },
        );
        emit_cond(module, b_chk_n, is_n, b_sync, b_call_ai);

        let ai_it = emit_val(
            module,
            b_call_ai,
            Op::Call {
                callee: m_ai,
                this: Some(p_obj),
                args: Vec::new(),
                kind: CallKind::Dynamic,
            },
        );
        emit_inst(module, b_call_ai, Op::Return { value: Some(ai_it) }, None);

        let sync_it = emit_val(module, b_sync, Op::GetIterator { obj: p_obj });
        let env = emit_val(
            module,
            b_sync,
            Op::NewLexEnv {
                parent: EnvBase::Current,
                num_vars: 1,
                kind: LexEnvKind::Plain,
            },
        );
        emit_inst(
            module,
            b_sync,
            Op::PutLexVar {
                env: EnvBase::Value(env),
                level: 0,
                slot: 0,
                value: sync_it,
                kind: LexEnvKind::Plain,
            },
            None,
        );
        let next_def = emit_val(
            module,
            b_sync,
            Op::DefineFunc {
                body: mai.sync_next,
                env: EnvBase::Value(env),
                captures: Vec::new(),
                length: 1,
            },
        );
        let next_cls = emit_val(module, b_sync, Op::AllocClosure { func: next_def });
        let wrap_obj = emit_val(
            module,
            b_sync,
            Op::AllocObject {
                shape: base.common.empty_obj_shape,
            },
        );
        emit_inst(
            module,
            b_sync,
            Op::StoreOwnPropName {
                object: wrap_obj,
                name: wk.next,
                value: next_cls,
                kind: OwnStoreKind::OwnProp,
            },
            None,
        );
        emit_inst(
            module,
            b_sync,
            Op::Return {
                value: Some(wrap_obj),
            },
            None,
        );

        if !retain_tail_capacity {
            shrink_function_data(&mut fd, module);
        }
        module.functions.push(fd);
    }

    // (2/3) `__erek_hbc_async_sync_next(v)`
    debug_assert_eq!(module.functions.len(), mai.sync_next.index());
    {
        let mut fd = init_helper_fd(module, wk.helper_async_sync_next, 2);
        let p_v = fd.params[1];
        let b_entry = add_block(module, &mut fd);
        let env = emit_val(
            module,
            b_entry,
            Op::GetEnv {
                env: EnvBase::Current,
                level: 0,
            },
        );
        let sync_it = emit_val(
            module,
            b_entry,
            Op::GetLexVar {
                env: EnvBase::Value(env),
                level: 0,
                slot: 0,
                kind: LexEnvKind::Plain,
            },
        );
        let next_m = emit_val(
            module,
            b_entry,
            Op::LoadProp {
                object: sync_it,
                name: wk.next,
            },
        );
        let res = emit_val(
            module,
            b_entry,
            Op::Call {
                callee: next_m,
                this: Some(sync_it),
                args: vec![p_v],
                kind: CallKind::Dynamic,
            },
        );
        let done_v = emit_val(
            module,
            b_entry,
            Op::LoadProp {
                object: res,
                name: wk.done,
            },
        );
        let raw_val = emit_val(
            module,
            b_entry,
            Op::LoadProp {
                object: res,
                name: wk.value,
            },
        );
        let w_env = emit_val(
            module,
            b_entry,
            Op::NewLexEnv {
                parent: EnvBase::Current,
                num_vars: 1,
                kind: LexEnvKind::Plain,
            },
        );
        emit_inst(
            module,
            b_entry,
            Op::PutLexVar {
                env: EnvBase::Value(w_env),
                level: 0,
                slot: 0,
                value: done_v,
                kind: LexEnvKind::Plain,
            },
            None,
        );
        let w_def = emit_val(
            module,
            b_entry,
            Op::DefineFunc {
                body: mai.sync_wrap,
                env: EnvBase::Value(w_env),
                captures: Vec::new(),
                length: 1,
            },
        );
        let w_cls = emit_val(module, b_entry, Op::AllocClosure { func: w_def });
        let prom_ctor = emit_val(
            module,
            b_entry,
            Op::TryGetGlobal {
                name: wk.promise_ctor,
                default: None,
            },
        );
        let res_m = emit_val(
            module,
            b_entry,
            Op::LoadProp {
                object: prom_ctor,
                name: wk.resolve,
            },
        );
        let p_val = emit_val(
            module,
            b_entry,
            Op::Call {
                callee: res_m,
                this: Some(prom_ctor),
                args: vec![raw_val],
                kind: CallKind::Dynamic,
            },
        );
        let then_m = emit_val(
            module,
            b_entry,
            Op::LoadProp {
                object: p_val,
                name: wk.then,
            },
        );
        let out_p = emit_val(
            module,
            b_entry,
            Op::Call {
                callee: then_m,
                this: Some(p_val),
                args: vec![w_cls],
                kind: CallKind::Dynamic,
            },
        );
        emit_inst(module, b_entry, Op::Return { value: Some(out_p) }, None);
        if !retain_tail_capacity {
            shrink_function_data(&mut fd, module);
        }
        module.functions.push(fd);
    }

    // (3/3) `__erek_hbc_async_sync_wrap(resolved_val)`
    debug_assert_eq!(module.functions.len(), mai.sync_wrap.index());
    {
        let mut fd = init_helper_fd(module, wk.helper_async_sync_wrap, 2);
        let p_resolved = fd.params[1];
        let b_entry = add_block(module, &mut fd);
        let env = emit_val(
            module,
            b_entry,
            Op::GetEnv {
                env: EnvBase::Current,
                level: 0,
            },
        );
        let done_v = emit_val(
            module,
            b_entry,
            Op::GetLexVar {
                env: EnvBase::Value(env),
                level: 0,
                slot: 0,
                kind: LexEnvKind::Plain,
            },
        );
        let out_obj = emit_val(
            module,
            b_entry,
            Op::AllocObject {
                shape: base.common.empty_obj_shape,
            },
        );
        emit_inst(
            module,
            b_entry,
            Op::StoreOwnPropName {
                object: out_obj,
                name: wk.value,
                value: p_resolved,
                kind: OwnStoreKind::OwnProp,
            },
            None,
        );
        emit_inst(
            module,
            b_entry,
            Op::StoreOwnPropName {
                object: out_obj,
                name: wk.done,
                value: done_v,
                kind: OwnStoreKind::OwnProp,
            },
            None,
        );
        emit_inst(
            module,
            b_entry,
            Op::Return {
                value: Some(out_obj),
            },
            None,
        );
        if !retain_tail_capacity {
            shrink_function_data(&mut fd, module);
        }
        module.functions.push(fd);
    }
}

fn build_await_async_gen_helper(
    module: &mut Module,
    base: &SharedModuleBase,
    retain_tail_capacity: bool,
) -> FunctionData {
    let wk = base.wk;
    let mut fd = init_helper_fd(module, wk.helper_await_async_gen, 2);
    let p_val = fd.params[1];
    let b_entry = add_block(module, &mut fd);
    let prom_ctor = emit_val(
        module,
        b_entry,
        Op::TryGetGlobal {
            name: wk.promise_ctor,
            default: None,
        },
    );
    let res_m = emit_val(
        module,
        b_entry,
        Op::LoadProp {
            object: prom_ctor,
            name: wk.resolve,
        },
    );
    let p = emit_val(
        module,
        b_entry,
        Op::Call {
            callee: res_m,
            this: Some(prom_ctor),
            args: vec![p_val],
            kind: CallKind::Dynamic,
        },
    );
    emit_inst(module, b_entry, Op::Return { value: Some(p) }, None);
    if !retain_tail_capacity {
        shrink_function_data(&mut fd, module);
    }
    fd
}

fn build_throw_if_undef_helper(
    module: &mut Module,
    base: &SharedModuleBase,
    retain_tail_capacity: bool,
) -> FunctionData {
    let wk = base.wk;
    let mut fd = init_helper_fd(module, wk.helper_throw_if_undef, 2);
    let p_val = fd.params[1];
    let b_entry = add_block(module, &mut fd);
    let b_ok = add_block(module, &mut fd);
    let b_err = add_block(module, &mut fd);

    let u_v = emit_val(module, b_entry, Op::LoadConst(base.common.undefined));
    let is_u = emit_val(
        module,
        b_entry,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: p_val,
            rhs: u_v,
        },
    );
    emit_cond(module, b_entry, is_u, b_err, b_ok);

    emit_inst(module, b_ok, Op::Return { value: Some(p_val) }, None);
    emit_throw_named_error(
        module,
        b_err,
        wk.reference_error,
        "Cannot access uninitialized variable",
    );

    if !retain_tail_capacity {
        shrink_function_data(&mut fd, module);
    }
    fd
}

fn build_check_this_uninit_helper(
    module: &mut Module,
    base: &SharedModuleBase,
    retain_tail_capacity: bool,
) -> FunctionData {
    let wk = base.wk;
    let mut fd = init_helper_fd(module, wk.helper_check_this_uninit, 2);
    let p_val = fd.params[1];
    let b_entry = add_block(module, &mut fd);
    let b_ok = add_block(module, &mut fd);
    let b_err = add_block(module, &mut fd);

    let u_v = emit_val(module, b_entry, Op::LoadConst(base.common.undefined));
    let is_u = emit_val(
        module,
        b_entry,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: p_val,
            rhs: u_v,
        },
    );
    emit_cond(module, b_entry, is_u, b_ok, b_err);

    emit_inst(module, b_ok, Op::Return { value: Some(u_v) }, None);
    emit_throw_named_error(
        module,
        b_err,
        wk.reference_error,
        "super() may only be called once",
    );

    if !retain_tail_capacity {
        shrink_function_data(&mut fd, module);
    }
    fd
}
