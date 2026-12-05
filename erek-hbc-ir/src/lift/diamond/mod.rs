//! Iterative post-SSA micro-diamond expander for multi-block Hermes instructions
//! (`IteratorNext`, `IteratorClose`, escaping `CreateThis`, standalone
//! `SelectObject`, `CoerceThisNS`, and `HermesBuiltin.getMethod`).
//!
//! Splits basic blocks at recorded marker [`InstId`]s while preserving `100%` of
//! [`erek_ir::verify_module`] invariants:
//! - at most one throwing [`Op`] per newly created block (`R2-D1` `SplitValueDom`);
//! - downstream normal successor `Block.preds` and `Op::Phi` `Edge.from` updates;
//! - enclosing `TryRegion.protected` membership + `EdgeKind::Exceptional` edges;
//! - inner catch-all `TryRegion` insertion for `IteratorClose { ignore_inner_exception: true }`.

mod iter;
mod value;

pub(crate) use value::{TypeOfClause, decompose_typeof_mask};

use erek_ir::cfg::normal_succs;
use erek_ir::ssa_build::{IrArenas, emit_inst};
use erek_ir::{Block, BlockId, ConstId, Edge, EdgeKind, FunctionData, InstId, Loc, Op, ValueId};

use crate::lift::backend::HbcLiftBackend;

/// Deferred multi-block control-flow expansion recorded during linear translation.
pub(crate) enum PendingDiamond {
    /// `IteratorNext`: `step = next.call(iter); step.done ? (undef, undef) : (step.value, iter)`.
    IteratorNext {
        marker_dst: InstId,
        marker_iter: InstId,
        iter: ValueId,
        next_fn: ValueId,
        loc: Option<Loc>,
    },
    /// `IteratorClose`: if `iter != null`, invoke `iter.return?.()` (suppressing
    /// inner exceptions when `ignore_inner_exception` is `true`).
    IteratorClose {
        marker_void: InstId,
        iter: ValueId,
        ignore_inner_exception: bool,
        loc: Option<Loc>,
    },
    /// Escaping `CreateThis` (`OrdinaryCreateFromConstructor`):
    /// `use_proto = (typeof p === "function" || (typeof p === "object" && p !== null)) ? p : Object.prototype; Object.create(use_proto)`.
    CreateThis {
        marker_dst: InstId,
        proto: ValueId,
        loc: Option<Loc>,
    },
    /// Standalone `SelectObject`: `(typeof c === "object" && c !== null || typeof c === "function") ? c : this_obj`.
    SelectObject {
        marker_dst: InstId,
        this_obj: ValueId,
        constructed: ValueId,
        loc: Option<Loc>,
    },
    /// `CoerceThisNS`: `(src === undefined || src === null) ? globalThis : Object(src)`.
    CoerceThisNS {
        marker_dst: InstId,
        src: ValueId,
        loc: Option<Loc>,
    },
    /// `HermesBuiltin.getMethod(obj, prop)`: `m = obj[prop]; (m == null) ? undefined : m`.
    GetMethod {
        marker_dst: InstId,
        obj: ValueId,
        prop: ValueId,
        loc: Option<Loc>,
    },
    /// V1 `TypeOfIs` / `JmpTypeOfIs` multi-clause boolean bitmask test (`Typeof.h`).
    TypeOfIs {
        marker_dst: InstId,
        src: ValueId,
        mask: u16,
        loc: Option<Loc>,
    },
}

/// Expand all `pending` diamonds in encounter order across `fd`.
pub(crate) fn expand_pending_diamonds<B: HbcLiftBackend>(
    fd: &mut FunctionData,
    pending: &[PendingDiamond],
    backend: &mut B,
) {
    for item in pending {
        match *item {
            PendingDiamond::IteratorNext {
                marker_dst,
                marker_iter,
                iter,
                next_fn,
                loc,
            } => {
                iter::expand_iterator_next(fd, marker_dst, marker_iter, iter, next_fn, loc, backend)
            }
            PendingDiamond::IteratorClose {
                marker_void,
                iter,
                ignore_inner_exception,
                loc,
            } => iter::expand_iterator_close(
                fd,
                marker_void,
                iter,
                ignore_inner_exception,
                loc,
                backend,
            ),
            PendingDiamond::CreateThis {
                marker_dst,
                proto,
                loc,
            } => value::expand_create_this(fd, marker_dst, proto, loc, backend),
            PendingDiamond::SelectObject {
                marker_dst,
                this_obj,
                constructed,
                loc,
            } => value::expand_select_object(fd, marker_dst, this_obj, constructed, loc, backend),
            PendingDiamond::CoerceThisNS {
                marker_dst,
                src,
                loc,
            } => value::expand_coerce_this(fd, marker_dst, src, loc, backend),
            PendingDiamond::GetMethod {
                marker_dst,
                obj,
                prop,
                loc,
            } => value::expand_get_method(fd, marker_dst, obj, prop, loc, backend),
            PendingDiamond::TypeOfIs {
                marker_dst,
                src,
                mask,
                loc,
            } => value::expand_typeof_is(fd, marker_dst, src, mask, loc, backend),
        }
    }
}

pub(super) fn alloc_sub_block<B: HbcLiftBackend>(
    fd: &mut FunctionData,
    backend: &mut B,
) -> BlockId {
    let bid = BlockId::new(backend.arenas().blocks().len() as u32);
    backend.arenas_mut().blocks_mut().push(Block::default());
    fd.blocks.push(bid);
    bid
}

#[inline]
pub(super) fn emit_v<B: HbcLiftBackend>(
    backend: &mut B,
    bb: BlockId,
    op: Op,
    loc: Option<Loc>,
) -> ValueId {
    emit_inst(backend.arenas_mut(), bb, op, loc)
        .1
        .expect("Op produces a ValueId")
}

#[inline]
pub(super) fn emit_const_val<B: HbcLiftBackend>(
    backend: &mut B,
    bb: BlockId,
    cid: ConstId,
    loc: Option<Loc>,
) -> ValueId {
    emit_v(backend, bb, Op::LoadConst(cid), loc)
}

pub(super) fn emit_branch<B: HbcLiftBackend>(
    backend: &mut B,
    from: BlockId,
    dest: BlockId,
    loc: Option<Loc>,
) {
    emit_inst(backend.arenas_mut(), from, Op::Branch { dest }, loc);
    add_normal_pred(backend.arenas_mut(), dest, from);
}

pub(super) fn emit_cond_branch<B: HbcLiftBackend>(
    backend: &mut B,
    from: BlockId,
    cond: ValueId,
    true_dest: BlockId,
    false_dest: BlockId,
    loc: Option<Loc>,
) {
    emit_inst(
        backend.arenas_mut(),
        from,
        Op::CondBranch {
            cond,
            true_dest,
            false_dest,
        },
        loc,
    );
    add_normal_pred(backend.arenas_mut(), true_dest, from);
    add_normal_pred(backend.arenas_mut(), false_dest, from);
}

pub(super) fn add_normal_pred<A: IrArenas>(arenas: &mut A, target: BlockId, from: BlockId) {
    let edge = Edge {
        from,
        kind: EdgeKind::Normal,
    };
    let preds = &mut arenas.blocks_mut()[target.index()].preds;
    if !preds.contains(&edge) {
        preds.push(edge);
    }
}

/// Detach instructions strictly after `last_marker` from `cur_blk` (moving them
/// to `cont_blk`) and rewrite normal successor `preds` + `Phi` `Edge.from` (`cur_blk -> cont_blk`).
pub(super) fn split_block_tail<A: IrArenas>(
    arenas: &mut A,
    cur_blk: BlockId,
    first_marker: InstId,
    last_marker: InstId,
    cont_blk: BlockId,
) -> Vec<InstId> {
    let (first_pos, last_pos) = {
        let insts = &arenas.blocks()[cur_blk.index()].insts;
        let fp = insts
            .iter()
            .position(|&i| i == first_marker)
            .unwrap_or(insts.len());
        let lp = insts.iter().position(|&i| i == last_marker).unwrap_or(fp);
        (fp, lp)
    };

    let suffix: Vec<InstId> = arenas.blocks_mut()[cur_blk.index()]
        .insts
        .drain((last_pos + 1)..)
        .collect();
    arenas.blocks_mut()[cur_blk.index()]
        .insts
        .truncate(first_pos);

    for &iid in &suffix {
        arenas.insts_mut()[iid.index()].block = cont_blk;
    }

    if let Some(&term_iid) = suffix.last() {
        let succs = normal_succs(&arenas.insts()[term_iid.index()].op);
        let (blocks, insts) = arenas.blocks_and_insts_mut();
        for &succ in succs.as_slice() {
            for edge in &mut blocks[succ.index()].preds {
                if edge.kind == EdgeKind::Normal && edge.from == cur_blk {
                    edge.from = cont_blk;
                }
            }
            for &phi_iid in &blocks[succ.index()].insts {
                if let Op::Phi { entries } = &mut insts[phi_iid.index()].op {
                    for (edge, _) in entries.iter_mut() {
                        if edge.kind == EdgeKind::Normal && edge.from == cur_blk {
                            edge.from = cont_blk;
                        }
                    }
                } else {
                    break;
                }
            }
        }
    }

    suffix
}

/// Register `new_blocks` in every existing `TryRegion` protecting `cur_blk`,
/// cloning `cur_blk`'s `Exceptional` edge and handler `Op::Phi` entries.
pub(super) fn inherit_outer_try_regions<A: IrArenas>(
    fd: &mut FunctionData,
    arenas: &mut A,
    cur_blk: BlockId,
    new_blocks: &[BlockId],
) {
    let mut handlers_to_clone: Vec<BlockId> = Vec::new();
    for region in &mut fd.try_regions {
        if region.protected.contains(&cur_blk) {
            for &nb in new_blocks {
                if !region.protected.contains(&nb) {
                    region.protected.push(nb);
                }
            }
            for catch in &region.catches {
                if !handlers_to_clone.contains(&catch.handler) {
                    handlers_to_clone.push(catch.handler);
                }
            }
        }
    }
    if handlers_to_clone.is_empty() {
        return;
    }

    let src_edge = Edge {
        from: cur_blk,
        kind: EdgeKind::Exceptional,
    };
    let (blocks, insts) = arenas.blocks_and_insts_mut();
    for h_bb in handlers_to_clone {
        if !blocks[h_bb.index()].preds.contains(&src_edge) {
            continue;
        }
        for &nb in new_blocks {
            let new_edge = Edge {
                from: nb,
                kind: EdgeKind::Exceptional,
            };
            if !blocks[h_bb.index()].preds.contains(&new_edge) {
                blocks[h_bb.index()].preds.push(new_edge);
            }
        }
        for &phi_iid in &blocks[h_bb.index()].insts {
            if let Op::Phi { entries } = &mut insts[phi_iid.index()].op {
                if let Some(&(_, val)) = entries.iter().find(|(e, _)| *e == src_edge) {
                    for &nb in new_blocks {
                        let new_edge = Edge {
                            from: nb,
                            kind: EdgeKind::Exceptional,
                        };
                        if !entries.iter().any(|(e, _)| *e == new_edge) {
                            entries.push((new_edge, val));
                        }
                    }
                }
            } else {
                break;
            }
        }
    }
}

pub(super) fn finish_marker_as_phi<A: IrArenas>(
    arenas: &mut A,
    marker_iid: InstId,
    cont_blk: BlockId,
    entries: Vec<(Edge, ValueId)>,
) {
    let inst = &mut arenas.insts_mut()[marker_iid.index()];
    inst.op = Op::Phi { entries };
    inst.block = cont_blk;
    arenas.blocks_mut()[cont_blk.index()].insts.push(marker_iid);
}
