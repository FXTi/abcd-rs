//! Object/value micro-diamond expansions: escaping `CreateThis`
//! (`OrdinaryCreateFromConstructor`), standalone `SelectObject`, `CoerceThisNS`,
//! and `HermesBuiltin.getMethod`.

use erek_ir::{
    CallKind, CmpOp, Const, Edge, EdgeKind, FunctionData, InstId, Loc, Op, UnOp, ValueId,
};
use erek_lift_core::IrArenas;

use crate::backend::HbcLiftBackend;

use super::{
    alloc_sub_block, emit_branch, emit_cond_branch, emit_const_val, emit_v, finish_marker_as_phi,
    inherit_outer_try_regions, split_block_tail,
};

/// Expand escaping `CreateThis` (`OrdinaryCreateFromConstructor`):
/// `use_proto = (typeof proto === "function" || (typeof proto === "object" && proto !== null)) ? proto : Object.prototype;`
/// `dst = Object.create(use_proto);`
pub(super) fn expand_create_this<B: HbcLiftBackend>(
    fd: &mut FunctionData,
    marker_dst: InstId,
    proto: ValueId,
    loc: Option<Loc>,
    backend: &mut B,
) {
    let cur_blk = backend.arenas().insts()[marker_dst.index()].block;
    let check_obj_blk = alloc_sub_block(fd, backend);
    let check_nn_blk = alloc_sub_block(fd, backend);
    let use_given_blk = alloc_sub_block(fd, backend);
    let get_fb_obj_blk = alloc_sub_block(fd, backend);
    let load_fb_proto_blk = alloc_sub_block(fd, backend);
    let join_proto_blk = alloc_sub_block(fd, backend);
    let load_create_blk = alloc_sub_block(fd, backend);
    let call_create_blk = alloc_sub_block(fd, backend);
    let cont_blk = alloc_sub_block(fd, backend);

    let suffix = split_block_tail(
        backend.arenas_mut(),
        cur_blk,
        marker_dst,
        marker_dst,
        cont_blk,
    );

    let wk = backend.base().wk;
    let null_cid = backend.base().common.null;
    let str_fn_cid = backend.intern_const(Const::String(wk.typeof_function));
    let str_obj_cid = backend.intern_const(Const::String(wk.typeof_object));

    // `cur_blk` (0 throws): `typeof proto === "function" ? use_given_blk : check_obj_blk`
    let t_val = emit_v(
        backend,
        cur_blk,
        Op::UnaryOp {
            op: UnOp::TypeOf,
            operand: proto,
        },
        loc,
    );
    let fn_lit = emit_const_val(backend, cur_blk, str_fn_cid, loc);
    let is_fn = emit_v(
        backend,
        cur_blk,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: t_val,
            rhs: fn_lit,
        },
        loc,
    );
    emit_cond_branch(backend, cur_blk, is_fn, use_given_blk, check_obj_blk, loc);

    // `check_obj_blk` (0 throws): `typeof proto === "object" ? check_nn_blk : get_fb_obj_blk`
    let obj_lit = emit_const_val(backend, check_obj_blk, str_obj_cid, loc);
    let is_obj = emit_v(
        backend,
        check_obj_blk,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: t_val,
            rhs: obj_lit,
        },
        loc,
    );
    emit_cond_branch(
        backend,
        check_obj_blk,
        is_obj,
        check_nn_blk,
        get_fb_obj_blk,
        loc,
    );

    // `check_nn_blk` (0 throws): `proto !== null ? use_given_blk : get_fb_obj_blk`
    let null_lit = emit_const_val(backend, check_nn_blk, null_cid, loc);
    let not_null = emit_v(
        backend,
        check_nn_blk,
        Op::Compare {
            op: CmpOp::StrictNotEq,
            lhs: proto,
            rhs: null_lit,
        },
        loc,
    );
    emit_cond_branch(
        backend,
        check_nn_blk,
        not_null,
        use_given_blk,
        get_fb_obj_blk,
        loc,
    );

    // `use_given_blk` (0 throws) -> `join_proto_blk`
    emit_branch(backend, use_given_blk, join_proto_blk, loc);

    // `get_fb_obj_blk` (1 throw): `fb_obj = TryGetGlobal("Object")` -> `load_fb_proto_blk`
    let fb_obj = emit_v(
        backend,
        get_fb_obj_blk,
        Op::TryGetGlobal {
            name: wk.object_ctor,
            default: None,
        },
        loc,
    );
    emit_branch(backend, get_fb_obj_blk, load_fb_proto_blk, loc);

    // `load_fb_proto_blk` (1 throw): `fb_proto = fb_obj.prototype` -> `join_proto_blk`
    let fb_proto = emit_v(
        backend,
        load_fb_proto_blk,
        Op::LoadProp {
            object: fb_obj,
            name: wk.prototype,
        },
        loc,
    );
    emit_branch(backend, load_fb_proto_blk, join_proto_blk, loc);

    // `join_proto_blk` (1 throw): `use_proto = Phi(...)`; `obj_ctor = TryGetGlobal("Object")`
    let use_proto = emit_v(
        backend,
        join_proto_blk,
        Op::Phi {
            entries: vec![
                (
                    Edge {
                        from: use_given_blk,
                        kind: EdgeKind::Normal,
                    },
                    proto,
                ),
                (
                    Edge {
                        from: load_fb_proto_blk,
                        kind: EdgeKind::Normal,
                    },
                    fb_proto,
                ),
            ],
        },
        loc,
    );
    let obj_ctor = emit_v(
        backend,
        join_proto_blk,
        Op::TryGetGlobal {
            name: wk.object_ctor,
            default: None,
        },
        loc,
    );
    emit_branch(backend, join_proto_blk, load_create_blk, loc);

    // `load_create_blk` (1 throw): `create_fn = obj_ctor.create`
    let create_fn = emit_v(
        backend,
        load_create_blk,
        Op::LoadProp {
            object: obj_ctor,
            name: wk.create,
        },
        loc,
    );
    emit_branch(backend, load_create_blk, call_create_blk, loc);

    // `call_create_blk` (1 throw): `created = create_fn.call(obj_ctor, use_proto)`
    let created = emit_v(
        backend,
        call_create_blk,
        Op::Call {
            callee: create_fn,
            this: Some(obj_ctor),
            args: vec![use_proto],
            kind: CallKind::Dynamic,
        },
        loc,
    );
    emit_branch(backend, call_create_blk, cont_blk, loc);

    finish_marker_as_phi(
        backend.arenas_mut(),
        marker_dst,
        cont_blk,
        vec![(
            Edge {
                from: call_create_blk,
                kind: EdgeKind::Normal,
            },
            created,
        )],
    );
    backend.arenas_mut().blocks_mut()[cont_blk.index()]
        .insts
        .extend(suffix);

    inherit_outer_try_regions(
        fd,
        backend.arenas_mut(),
        cur_blk,
        &[
            check_obj_blk,
            check_nn_blk,
            use_given_blk,
            get_fb_obj_blk,
            load_fb_proto_blk,
            join_proto_blk,
            load_create_blk,
            call_create_blk,
            cont_blk,
        ],
    );
}

pub(super) fn expand_select_object<B: HbcLiftBackend>(
    fd: &mut FunctionData,
    marker_dst: InstId,
    this_obj: ValueId,
    constructed: ValueId,
    loc: Option<Loc>,
    backend: &mut B,
) {
    let cur_blk = backend.arenas().insts()[marker_dst.index()].block;
    let check_obj_blk = alloc_sub_block(fd, backend);
    let check_nn_blk = alloc_sub_block(fd, backend);
    let pick_c_blk = alloc_sub_block(fd, backend);
    let pick_t_blk = alloc_sub_block(fd, backend);
    let cont_blk = alloc_sub_block(fd, backend);

    let suffix = split_block_tail(
        backend.arenas_mut(),
        cur_blk,
        marker_dst,
        marker_dst,
        cont_blk,
    );

    let wk = backend.base().wk;
    let null_cid = backend.base().common.null;
    let str_fn_cid = backend.intern_const(Const::String(wk.typeof_function));
    let str_obj_cid = backend.intern_const(Const::String(wk.typeof_object));

    let t_val = emit_v(
        backend,
        cur_blk,
        Op::UnaryOp {
            op: UnOp::TypeOf,
            operand: constructed,
        },
        loc,
    );
    let fn_lit = emit_const_val(backend, cur_blk, str_fn_cid, loc);
    let is_fn = emit_v(
        backend,
        cur_blk,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: t_val,
            rhs: fn_lit,
        },
        loc,
    );
    emit_cond_branch(backend, cur_blk, is_fn, pick_c_blk, check_obj_blk, loc);

    let obj_lit = emit_const_val(backend, check_obj_blk, str_obj_cid, loc);
    let is_obj = emit_v(
        backend,
        check_obj_blk,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: t_val,
            rhs: obj_lit,
        },
        loc,
    );
    emit_cond_branch(
        backend,
        check_obj_blk,
        is_obj,
        check_nn_blk,
        pick_t_blk,
        loc,
    );

    let null_lit = emit_const_val(backend, check_nn_blk, null_cid, loc);
    let not_null = emit_v(
        backend,
        check_nn_blk,
        Op::Compare {
            op: CmpOp::StrictNotEq,
            lhs: constructed,
            rhs: null_lit,
        },
        loc,
    );
    emit_cond_branch(backend, check_nn_blk, not_null, pick_c_blk, pick_t_blk, loc);

    emit_branch(backend, pick_c_blk, cont_blk, loc);
    emit_branch(backend, pick_t_blk, cont_blk, loc);

    finish_marker_as_phi(
        backend.arenas_mut(),
        marker_dst,
        cont_blk,
        vec![
            (
                Edge {
                    from: pick_c_blk,
                    kind: EdgeKind::Normal,
                },
                constructed,
            ),
            (
                Edge {
                    from: pick_t_blk,
                    kind: EdgeKind::Normal,
                },
                this_obj,
            ),
        ],
    );
    backend.arenas_mut().blocks_mut()[cont_blk.index()]
        .insts
        .extend(suffix);

    inherit_outer_try_regions(
        fd,
        backend.arenas_mut(),
        cur_blk,
        &[
            check_obj_blk,
            check_nn_blk,
            pick_c_blk,
            pick_t_blk,
            cont_blk,
        ],
    );
}

pub(super) fn expand_coerce_this<B: HbcLiftBackend>(
    fd: &mut FunctionData,
    marker_dst: InstId,
    src: ValueId,
    loc: Option<Loc>,
    backend: &mut B,
) {
    let cur_blk = backend.arenas().insts()[marker_dst.index()].block;
    let check_n_blk = alloc_sub_block(fd, backend);
    let glob_blk = alloc_sub_block(fd, backend);
    let get_obj_blk = alloc_sub_block(fd, backend);
    let call_obj_blk = alloc_sub_block(fd, backend);
    let cont_blk = alloc_sub_block(fd, backend);

    let suffix = split_block_tail(
        backend.arenas_mut(),
        cur_blk,
        marker_dst,
        marker_dst,
        cont_blk,
    );

    let wk = backend.base().wk;
    let undef_v = emit_const_val(backend, cur_blk, backend.base().common.undefined, loc);
    let null_v = emit_const_val(backend, cur_blk, backend.base().common.null, loc);

    let is_u = emit_v(
        backend,
        cur_blk,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: src,
            rhs: undef_v,
        },
        loc,
    );
    emit_cond_branch(backend, cur_blk, is_u, glob_blk, check_n_blk, loc);

    let is_n = emit_v(
        backend,
        check_n_blk,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: src,
            rhs: null_v,
        },
        loc,
    );
    emit_cond_branch(backend, check_n_blk, is_n, glob_blk, get_obj_blk, loc);

    let glob_val = emit_v(backend, glob_blk, Op::LoadGlobalObject, loc);
    emit_branch(backend, glob_blk, cont_blk, loc);

    let obj_ctor = emit_v(
        backend,
        get_obj_blk,
        Op::TryGetGlobal {
            name: wk.object_ctor,
            default: None,
        },
        loc,
    );
    emit_branch(backend, get_obj_blk, call_obj_blk, loc);

    let boxed_val = emit_v(
        backend,
        call_obj_blk,
        Op::Call {
            callee: obj_ctor,
            this: None,
            args: vec![src],
            kind: CallKind::Dynamic,
        },
        loc,
    );
    emit_branch(backend, call_obj_blk, cont_blk, loc);

    finish_marker_as_phi(
        backend.arenas_mut(),
        marker_dst,
        cont_blk,
        vec![
            (
                Edge {
                    from: glob_blk,
                    kind: EdgeKind::Normal,
                },
                glob_val,
            ),
            (
                Edge {
                    from: call_obj_blk,
                    kind: EdgeKind::Normal,
                },
                boxed_val,
            ),
        ],
    );
    backend.arenas_mut().blocks_mut()[cont_blk.index()]
        .insts
        .extend(suffix);

    inherit_outer_try_regions(
        fd,
        backend.arenas_mut(),
        cur_blk,
        &[check_n_blk, glob_blk, get_obj_blk, call_obj_blk, cont_blk],
    );
}

pub(super) fn expand_get_method<B: HbcLiftBackend>(
    fd: &mut FunctionData,
    marker_dst: InstId,
    obj: ValueId,
    prop: ValueId,
    loc: Option<Loc>,
    backend: &mut B,
) {
    let cur_blk = backend.arenas().insts()[marker_dst.index()].block;
    let check_u_blk = alloc_sub_block(fd, backend);
    let check_n_blk = alloc_sub_block(fd, backend);
    let nullish_blk = alloc_sub_block(fd, backend);
    let present_blk = alloc_sub_block(fd, backend);
    let cont_blk = alloc_sub_block(fd, backend);

    let suffix = split_block_tail(
        backend.arenas_mut(),
        cur_blk,
        marker_dst,
        marker_dst,
        cont_blk,
    );

    let undef_cid = backend.base().common.undefined;
    let null_cid = backend.base().common.null;

    let m_val = emit_v(
        backend,
        cur_blk,
        Op::LoadPropDyn {
            object: obj,
            key: prop,
        },
        loc,
    );
    emit_branch(backend, cur_blk, check_u_blk, loc);

    let undef_v = emit_const_val(backend, check_u_blk, undef_cid, loc);
    let null_v = emit_const_val(backend, check_u_blk, null_cid, loc);
    let is_u = emit_v(
        backend,
        check_u_blk,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: m_val,
            rhs: undef_v,
        },
        loc,
    );
    emit_cond_branch(backend, check_u_blk, is_u, nullish_blk, check_n_blk, loc);

    let is_n = emit_v(
        backend,
        check_n_blk,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: m_val,
            rhs: null_v,
        },
        loc,
    );
    emit_cond_branch(backend, check_n_blk, is_n, nullish_blk, present_blk, loc);

    emit_branch(backend, nullish_blk, cont_blk, loc);
    emit_branch(backend, present_blk, cont_blk, loc);

    finish_marker_as_phi(
        backend.arenas_mut(),
        marker_dst,
        cont_blk,
        vec![
            (
                Edge {
                    from: nullish_blk,
                    kind: EdgeKind::Normal,
                },
                undef_v,
            ),
            (
                Edge {
                    from: present_blk,
                    kind: EdgeKind::Normal,
                },
                m_val,
            ),
        ],
    );
    backend.arenas_mut().blocks_mut()[cont_blk.index()]
        .insts
        .extend(suffix);

    inherit_outer_try_regions(
        fd,
        backend.arenas_mut(),
        cur_blk,
        &[check_u_blk, check_n_blk, nullish_blk, present_blk, cont_blk],
    );
}
