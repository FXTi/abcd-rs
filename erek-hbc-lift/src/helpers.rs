//! Pure-IR runtime helper synthesis for dynamic `HermesBuiltin` intrinsics
//! (`spawnAsync`, `exportAll`, and 3-argument `copyDataProperties`).

use erek_ir::{
    Block, BlockId, CallKind, ClassId, CmpOp, Const, Dialect, Edge, EdgeKind, FrameAbi, FuncRole,
    FunctionData, FunctionKind, Module, Op, OwnStoreKind, PropKey, Sym, Ty, Value, ValueDef,
    ValueId,
};
use erek_lift_core::{emit_inst, shrink_function_data};

use crate::backend::SharedModuleBase;
use crate::prescan::HelperFuncIds;

/// Append verified pure-IR helper functions reserved in `helpers` onto `module.functions`.
pub(crate) fn synthesize_helpers(
    module: &mut Module,
    base: &SharedModuleBase,
    helpers: HelperFuncIds,
    retain_tail_capacity: bool,
) {
    if let Some(fid) = helpers.spawn_async {
        debug_assert_eq!(module.functions.len(), fid.index());
        let fd = build_spawn_async_helper(module, base, retain_tail_capacity);
        module.functions.push(fd);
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

fn emit_val(module: &mut Module, bb: BlockId, op: Op) -> ValueId {
    emit_inst(module, bb, op, None)
        .1
        .expect("op produces a ValueId")
}

fn build_spawn_async_helper(
    module: &mut Module,
    base: &SharedModuleBase,
    retain_tail_capacity: bool,
) -> FunctionData {
    let wk = base.wk;
    let mut fd = init_helper_fd(module, wk.helper_spawn_async, 4);
    let p_gen_cls = fd.params[1];
    let p_this_arg = fd.params[2];
    let p_args_arr = fd.params[3];

    let entry = add_block(module, &mut fd);
    let gen_obj = emit_val(
        module,
        entry,
        Op::Call {
            callee: p_gen_cls,
            this: Some(p_this_arg),
            args: vec![p_args_arr],
            kind: CallKind::Apply,
        },
    );
    let next_fn = emit_val(
        module,
        entry,
        Op::LoadProp {
            object: gen_obj,
            name: wk.next,
        },
    );
    let step = emit_val(
        module,
        entry,
        Op::Call {
            callee: next_fn,
            this: Some(gen_obj),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
    );
    let val = emit_val(
        module,
        entry,
        Op::LoadProp {
            object: step,
            name: wk.value,
        },
    );
    let prom_ctor = emit_val(
        module,
        entry,
        Op::TryGetGlobal {
            name: wk.promise_ctor,
            default: None,
        },
    );
    let resolve_fn = emit_val(
        module,
        entry,
        Op::LoadProp {
            object: prom_ctor,
            name: wk.resolve,
        },
    );
    let prom = emit_val(
        module,
        entry,
        Op::Call {
            callee: resolve_fn,
            this: Some(prom_ctor),
            args: vec![val],
            kind: CallKind::Dynamic,
        },
    );
    emit_inst(module, entry, Op::Return { value: Some(prom) }, None);

    if !retain_tail_capacity {
        shrink_function_data(&mut fd, module);
    }
    fd
}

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
    emit_inst(module, b_entry, Op::Branch { dest: b_head }, None);
    wire_normal(module, b_entry, b_head);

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
    emit_inst(
        module,
        b_head,
        Op::CondBranch {
            cond: is_done,
            true_dest: b_exit,
            false_dest: b_body,
        },
        None,
    );
    wire_normal(module, b_head, b_exit);
    wire_normal(module, b_head, b_body);

    let is_default = emit_val(
        module,
        b_body,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: key,
            rhs: def_str_v,
        },
    );
    emit_inst(
        module,
        b_body,
        Op::CondBranch {
            cond: is_default,
            true_dest: b_head,
            false_dest: b_copy,
        },
        None,
    );
    wire_normal(module, b_body, b_head);
    wire_normal(module, b_body, b_copy);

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
    emit_inst(module, b_copy, Op::Branch { dest: b_head }, None);
    wire_normal(module, b_copy, b_head);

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
    emit_inst(
        module,
        b_entry,
        Op::CondBranch {
            cond: src_u,
            true_dest: b_exit,
            false_dest: b_chk_n,
        },
        None,
    );
    wire_normal(module, b_entry, b_exit);
    wire_normal(module, b_entry, b_chk_n);

    let src_n = emit_val(
        module,
        b_chk_n,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: p_source,
            rhs: null_v,
        },
    );
    emit_inst(
        module,
        b_chk_n,
        Op::CondBranch {
            cond: src_n,
            true_dest: b_exit,
            false_dest: b_init,
        },
        None,
    );
    wire_normal(module, b_chk_n, b_exit);
    wire_normal(module, b_chk_n, b_init);

    let iter = emit_val(module, b_init, Op::GetPropIterator { obj: p_source });
    emit_inst(module, b_init, Op::Branch { dest: b_head }, None);
    wire_normal(module, b_init, b_head);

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
    emit_inst(
        module,
        b_head,
        Op::CondBranch {
            cond: is_done,
            true_dest: b_exit,
            false_dest: b_chk_ex,
        },
        None,
    );
    wire_normal(module, b_head, b_exit);
    wire_normal(module, b_head, b_chk_ex);

    let ex_u = emit_val(
        module,
        b_chk_ex,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: p_excluded,
            rhs: undef_v,
        },
    );
    emit_inst(
        module,
        b_chk_ex,
        Op::CondBranch {
            cond: ex_u,
            true_dest: b_copy,
            false_dest: b_chk_ex_n,
        },
        None,
    );
    wire_normal(module, b_chk_ex, b_copy);
    wire_normal(module, b_chk_ex, b_chk_ex_n);

    let ex_n = emit_val(
        module,
        b_chk_ex_n,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: p_excluded,
            rhs: null_v,
        },
    );
    emit_inst(
        module,
        b_chk_ex_n,
        Op::CondBranch {
            cond: ex_n,
            true_dest: b_copy,
            false_dest: b_test_in,
        },
        None,
    );
    wire_normal(module, b_chk_ex_n, b_copy);
    wire_normal(module, b_chk_ex_n, b_test_in);

    let in_ex = emit_val(
        module,
        b_test_in,
        Op::TestProp {
            object: p_excluded,
            key: PropKey::Dynamic(key),
        },
    );
    emit_inst(
        module,
        b_test_in,
        Op::CondBranch {
            cond: in_ex,
            true_dest: b_head,
            false_dest: b_copy,
        },
        None,
    );
    wire_normal(module, b_test_in, b_head);
    wire_normal(module, b_test_in, b_copy);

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
    emit_inst(module, b_copy, Op::Branch { dest: b_head }, None);
    wire_normal(module, b_copy, b_head);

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
