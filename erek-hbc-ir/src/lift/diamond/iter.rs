//! ES6 `IteratorNext` and `IteratorClose` post-SSA diamond expansions.

use erek_ir::ssa_build::{IrArenas, emit_inst};
use erek_ir::{
    CallKind, Catch, CmpOp, Edge, EdgeKind, FunctionData, InstId, Loc, Op, TryRegion, Ty, Value,
    ValueDef, ValueId,
};

use crate::lift::backend::HbcLiftBackend;

use super::{
    alloc_sub_block, emit_branch, emit_cond_branch, emit_const_val, emit_v, finish_marker_as_phi,
    inherit_outer_try_regions, split_block_tail,
};

pub(super) fn expand_iterator_next<B: HbcLiftBackend>(
    fd: &mut FunctionData,
    marker_dst: InstId,
    marker_iter: InstId,
    iter: ValueId,
    next_fn: ValueId,
    loc: Option<Loc>,
    backend: &mut B,
) {
    let cur_blk = backend.arenas().insts()[marker_dst.index()].block;
    let check_blk = alloc_sub_block(fd, backend);
    let done_blk = alloc_sub_block(fd, backend);
    let val_blk = alloc_sub_block(fd, backend);
    let cont_blk = alloc_sub_block(fd, backend);

    let suffix = split_block_tail(
        backend.arenas_mut(),
        cur_blk,
        marker_dst,
        marker_iter,
        cont_blk,
    );

    let wk = backend.base().wk;
    let undef_cid = backend.base().common.undefined;

    let step = emit_v(
        backend,
        cur_blk,
        Op::Call {
            callee: next_fn,
            this: Some(iter),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        loc,
    );
    emit_branch(backend, cur_blk, check_blk, loc);

    let done = emit_v(
        backend,
        check_blk,
        Op::LoadProp {
            object: step,
            name: wk.done,
        },
        loc,
    );
    emit_cond_branch(backend, check_blk, done, done_blk, val_blk, loc);

    let undef_val = emit_const_val(backend, done_blk, undef_cid, loc);
    emit_branch(backend, done_blk, cont_blk, loc);

    let elem = emit_v(
        backend,
        val_blk,
        Op::LoadProp {
            object: step,
            name: wk.value,
        },
        loc,
    );
    emit_branch(backend, val_blk, cont_blk, loc);

    let e_done = Edge {
        from: done_blk,
        kind: EdgeKind::Normal,
    };
    let e_val = Edge {
        from: val_blk,
        kind: EdgeKind::Normal,
    };
    finish_marker_as_phi(
        backend.arenas_mut(),
        marker_dst,
        cont_blk,
        vec![(e_done, undef_val), (e_val, elem)],
    );
    finish_marker_as_phi(
        backend.arenas_mut(),
        marker_iter,
        cont_blk,
        vec![(e_done, undef_val), (e_val, iter)],
    );
    backend.arenas_mut().blocks_mut()[cont_blk.index()]
        .insts
        .extend(suffix);

    inherit_outer_try_regions(
        fd,
        backend.arenas_mut(),
        cur_blk,
        &[check_blk, done_blk, val_blk, cont_blk],
    );
}

pub(super) fn expand_iterator_close<B: HbcLiftBackend>(
    fd: &mut FunctionData,
    marker_void: InstId,
    iter: ValueId,
    ignore_inner_exception: bool,
    loc: Option<Loc>,
    backend: &mut B,
) {
    let cur_blk = backend.arenas().insts()[marker_void.index()].block;
    let check_null_blk = alloc_sub_block(fd, backend);
    let get_ret_blk = alloc_sub_block(fd, backend);
    let check_ret_u_blk = alloc_sub_block(fd, backend);
    let check_ret_n_blk = alloc_sub_block(fd, backend);
    let call_ret_blk = alloc_sub_block(fd, backend);
    let extra_blk = alloc_sub_block(fd, backend);
    let cont_blk = alloc_sub_block(fd, backend);

    let suffix = split_block_tail(
        backend.arenas_mut(),
        cur_blk,
        marker_void,
        marker_void,
        cont_blk,
    );

    let wk = backend.base().wk;
    let undef_cid = backend.base().common.undefined;
    let null_cid = backend.base().common.null;

    let undef_v = emit_const_val(backend, cur_blk, undef_cid, loc);
    let null_v = emit_const_val(backend, cur_blk, null_cid, loc);
    let is_u = emit_v(
        backend,
        cur_blk,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: iter,
            rhs: undef_v,
        },
        loc,
    );
    emit_cond_branch(backend, cur_blk, is_u, cont_blk, check_null_blk, loc);

    let is_n = emit_v(
        backend,
        check_null_blk,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: iter,
            rhs: null_v,
        },
        loc,
    );
    emit_cond_branch(backend, check_null_blk, is_n, cont_blk, get_ret_blk, loc);

    let ret_fn = emit_v(
        backend,
        get_ret_blk,
        Op::LoadProp {
            object: iter,
            name: wk.return_method,
        },
        loc,
    );
    emit_branch(backend, get_ret_blk, check_ret_u_blk, loc);

    let ret_u = emit_v(
        backend,
        check_ret_u_blk,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: ret_fn,
            rhs: undef_v,
        },
        loc,
    );
    emit_cond_branch(
        backend,
        check_ret_u_blk,
        ret_u,
        cont_blk,
        check_ret_n_blk,
        loc,
    );

    let ret_n = emit_v(
        backend,
        check_ret_n_blk,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: ret_fn,
            rhs: null_v,
        },
        loc,
    );
    emit_cond_branch(backend, check_ret_n_blk, ret_n, cont_blk, call_ret_blk, loc);

    let call_res = emit_v(
        backend,
        call_ret_blk,
        Op::Call {
            callee: ret_fn,
            this: Some(iter),
            args: Vec::new(),
            kind: CallKind::Dynamic,
        },
        loc,
    );

    if ignore_inner_exception {
        emit_branch(backend, call_ret_blk, cont_blk, loc);

        let ignore_catch_blk = extra_blk;
        emit_branch(backend, ignore_catch_blk, cont_blk, loc);

        inherit_outer_try_regions(
            fd,
            backend.arenas_mut(),
            cur_blk,
            &[
                check_null_blk,
                get_ret_blk,
                check_ret_u_blk,
                check_ret_n_blk,
                call_ret_blk,
                ignore_catch_blk,
                cont_blk,
            ],
        );

        let exc_val = ValueId::new(backend.arenas().values().len() as u32);
        backend.arenas_mut().values_mut().push(Value {
            def: ValueDef::ExceptionParam(ignore_catch_blk),
            ty: Ty::Any,
        });
        backend.arenas_mut().blocks_mut()[ignore_catch_blk.index()]
            .preds
            .extend([
                Edge {
                    from: get_ret_blk,
                    kind: EdgeKind::Exceptional,
                },
                Edge {
                    from: call_ret_blk,
                    kind: EdgeKind::Exceptional,
                },
            ]);
        fd.try_regions.insert(
            0,
            TryRegion {
                protected: vec![get_ret_blk, call_ret_blk],
                catches: vec![Catch {
                    handler: ignore_catch_blk,
                    exception: exc_val,
                    type_class: None,
                }],
            },
        );
    } else {
        let check_obj_blk = extra_blk;
        emit_branch(backend, call_ret_blk, check_obj_blk, loc);

        emit_inst(
            backend.arenas_mut(),
            check_obj_blk,
            Op::ThrowIfNotObject { value: call_res },
            loc,
        );
        emit_branch(backend, check_obj_blk, cont_blk, loc);

        inherit_outer_try_regions(
            fd,
            backend.arenas_mut(),
            cur_blk,
            &[
                check_null_blk,
                get_ret_blk,
                check_ret_u_blk,
                check_ret_n_blk,
                call_ret_blk,
                check_obj_blk,
                cont_blk,
            ],
        );
    }

    backend.arenas_mut().blocks_mut()[cont_blk.index()]
        .insts
        .extend(suffix);
}
