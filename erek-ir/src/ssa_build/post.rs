//! Post-translation exceptional-edge pruning (`#100`), lexical-augmented
//! immediate-dominator computation, and dead-island sweeping (`N18`, `ADR-24` `X5`).

use std::collections::{HashMap, VecDeque};

use crate::{Block, BlockId, Edge, EdgeKind, FunctionData, IndexedDom, InstId, Op, ValueId};

use crate::ssa_build::arenas::IrArenas;
use crate::ssa_build::cfg::RegOrAcc;
use crate::ssa_build::ssa::SsaBuilder;

/// Zero-allocation `O(1)` mapper for contiguous `fd.blocks` starting at
/// `block_base`, with a sparse lookup fallback when `fd.blocks` is non-dense.
enum BlockIndexMap {
    Dense { base: usize, len: usize },
    Sparse(HashMap<BlockId, usize>),
}

impl BlockIndexMap {
    fn new(fd_blocks: &[BlockId], block_base: usize) -> Self {
        let is_dense = fd_blocks
            .iter()
            .enumerate()
            .all(|(i, &bb)| bb.index() == block_base.wrapping_add(i));
        if is_dense {
            Self::Dense {
                base: block_base,
                len: fd_blocks.len(),
            }
        } else {
            let mut map = HashMap::with_capacity(fd_blocks.len());
            for (i, &bb) in fd_blocks.iter().enumerate() {
                map.insert(bb, i);
            }
            Self::Sparse(map)
        }
    }

    #[inline]
    fn get(&self, bb: BlockId) -> Option<usize> {
        match self {
            Self::Dense { base, len } => bb.index().checked_sub(*base).filter(|&rel| rel < *len),
            Self::Sparse(map) => map.get(&bb).copied(),
        }
    }
}

/// Compute immediate dominators over `fd.blocks` (`0..fd.blocks.len()`, rooted
/// at `fd.blocks[0] == entry_block`) in the lexical-augmented CFG: all existing
/// `(edge.from -> bb)` edges in `blocks[bb].preds` plus all lexical
/// `(prot -> catch.handler)` edges from `fd.try_regions` (`#100`).
pub fn compute_lexical_augmented_idom(
    fd: &FunctionData,
    blocks: &[Block],
    block_base: usize,
) -> IndexedDom {
    let num_blocks = fd.blocks.len();
    let rel_map = BlockIndexMap::new(&fd.blocks, block_base);
    let mut succs: Vec<Vec<u32>> = vec![Vec::new(); num_blocks];
    for (dst_rel, &bb) in fd.blocks.iter().enumerate() {
        let dst_u32 = dst_rel as u32;
        for edge in &blocks[bb.index()].preds {
            if let Some(src_rel) = rel_map.get(edge.from)
                && !succs[src_rel].contains(&dst_u32)
            {
                succs[src_rel].push(dst_u32);
            }
        }
    }
    for region in &fd.try_regions {
        for &prot in &region.protected {
            let Some(src_rel) = rel_map.get(prot) else {
                continue;
            };
            for catch in &region.catches {
                if let Some(dst_rel) = rel_map.get(catch.handler) {
                    let dst_u32 = dst_rel as u32;
                    if !succs[src_rel].contains(&dst_u32) {
                        succs[src_rel].push(dst_u32);
                    }
                }
            }
        }
    }
    IndexedDom::compute(num_blocks, &succs)
}

/// Strip [`EdgeKind::Exceptional`] edges (and matching handler [`Op::Phi`] arms)
/// originating from any block in `fd` whose translated IR instructions all have
/// `Op::effects().may_throw == false` (`#100`).
///
/// Any catch handler whose `preds` or leading [`Op::Phi`] entries become empty
/// after pruning is resolved deterministically through its immediate dominator
/// in [`compute_lexical_augmented_idom`].
pub fn prune_non_throwing_exceptional_edges<A: IrArenas>(
    fd: &FunctionData,
    arenas: &mut A,
    ssa: &mut SsaBuilder,
    block_base: usize,
) {
    if fd.try_regions.is_empty() {
        return;
    }
    let Some(&entry_block) = fd.blocks.first() else {
        return;
    };
    let num_blocks = fd.blocks.len();
    let rel_map = BlockIndexMap::new(&fd.blocks, block_base);

    let mut may_throw = vec![false; num_blocks];
    {
        let blocks = arenas.blocks();
        let insts = arenas.insts();
        for &bb in &fd.blocks {
            let Some(bi) = rel_map.get(bb) else {
                continue;
            };
            may_throw[bi] = blocks[bb.index()].insts.iter().any(|&iid| {
                insts
                    .get(iid.index())
                    .is_some_and(|inst| !inst.op.is_phi() && inst.op.effects().may_throw)
            });
        }
    }

    let keep_edge = |e: &Edge| -> bool {
        e.kind != EdgeKind::Exceptional || rel_map.get(e.from).is_some_and(|pi| may_throw[pi])
    };

    let mut newly_zero_pred: Vec<BlockId> = Vec::new();
    let mut emptied_phis: Vec<(BlockId, InstId, ValueId)> = Vec::new();
    {
        let (blocks, insts) = arenas.blocks_and_insts_mut();
        for &bb in &fd.blocks {
            if blocks[bb.index()].preds.iter().all(&keep_edge) {
                continue;
            }
            blocks[bb.index()].preds.retain(&keep_edge);
            if bb != entry_block && blocks[bb.index()].preds.is_empty() {
                newly_zero_pred.push(bb);
            }
            for &iid in &blocks[bb.index()].insts {
                let Some(inst) = insts.get_mut(iid.index()) else {
                    continue;
                };
                let result = inst.result;
                if let Op::Phi { entries } = &mut inst.op {
                    entries.retain(|(e, _)| keep_edge(e));
                    if entries.is_empty()
                        && let Some(phi_val) = result
                    {
                        emptied_phis.push((bb, iid, phi_val));
                    }
                } else {
                    break;
                }
            }
        }
    }

    if newly_zero_pred.is_empty() && emptied_phis.is_empty() {
        return;
    }

    let idom_aug = compute_lexical_augmented_idom(fd, arenas.blocks(), block_base);
    for &bb in &newly_zero_pred {
        if let Some(rel) = rel_map.get(bb)
            && let Some(dom_rel) = idom_aug.idom(rel)
            && let Some(&dom_bb) = fd.blocks.get(dom_rel as usize)
        {
            ssa.set_lexical_dom_pred(bb, dom_bb);
        }
    }
    for (bb, iid, phi_val) in emptied_phis {
        let loc = ssa.phi_loc(phi_val).unwrap_or(RegOrAcc::Reg(0));
        let dom_bb = rel_map
            .get(bb)
            .and_then(|rel| idom_aug.idom(rel))
            .and_then(|dom_rel| fd.blocks.get(dom_rel as usize).copied());
        let replacement = match dom_bb {
            Some(dom_bb) => ssa.read_variable(loc, dom_bb, arenas),
            None => ssa.frame_initial(loc, arenas),
        };
        ssa.replace_empty_phi(bb, iid, phi_val, loc, replacement, arenas);
    }
}

/// `N18` dead-island sweep: remove blocks unreachable over the fixed point of
/// `Normal` terminator edges ([`crate::cfg::normal_succs`]) and lexical
/// [`crate::TryRegion`] coverage — whenever any block in `region.protected` is
/// reachable, all `region.catches` handlers stay reachable (`ADR-24` `X5`)
/// without adding non-throwing [`EdgeKind::Exceptional`] edges to `Block.preds`.
///
/// Only `TryRegion`s whose `protected` blocks are 100% unreachable are swept.
pub fn sweep_dead_blocks<A: IrArenas>(fd: &mut FunctionData, arenas: &mut A, block_base: usize) {
    let num_blocks = fd.blocks.len();
    let Some(&entry) = fd.blocks.first() else {
        return;
    };
    let rel_map = BlockIndexMap::new(&fd.blocks, block_base);

    let mut prot_regions: Vec<Vec<usize>> = vec![Vec::new(); num_blocks];
    for (r_idx, region) in fd.try_regions.iter().enumerate() {
        for &prot in &region.protected {
            if let Some(pi) = rel_map.get(prot) {
                prot_regions[pi].push(r_idx);
            }
        }
    }
    let mut region_activated = vec![false; fd.try_regions.len()];

    let mut reachable = vec![false; num_blocks];
    let mut reachable_count = 0usize;
    let mut queue: VecDeque<BlockId> = VecDeque::new();
    if let Some(ei) = rel_map.get(entry) {
        reachable[ei] = true;
        reachable_count = 1;
        queue.push_back(entry);
    }

    while let Some(bb) = queue.pop_front() {
        let normal = arenas.blocks()[bb.index()]
            .insts
            .last()
            .and_then(|&iid| arenas.insts().get(iid.index()))
            .map(|inst| crate::cfg::normal_succs(&inst.op))
            .unwrap_or_default();
        for &succ in normal.as_slice() {
            if let Some(si) = rel_map.get(succ)
                && !reachable[si]
            {
                reachable[si] = true;
                reachable_count += 1;
                queue.push_back(succ);
            }
        }
        if let Some(bi) = rel_map.get(bb) {
            for &r_idx in &prot_regions[bi] {
                if !region_activated[r_idx] {
                    region_activated[r_idx] = true;
                    for catch in &fd.try_regions[r_idx].catches {
                        if let Some(hi) = rel_map.get(catch.handler)
                            && !reachable[hi]
                        {
                            reachable[hi] = true;
                            reachable_count += 1;
                            queue.push_back(catch.handler);
                        }
                    }
                }
            }
        }
    }

    if reachable_count == num_blocks {
        return;
    }

    let is_dead = |bb: BlockId| -> bool { rel_map.get(bb).is_none_or(|ri| !reachable[ri]) };

    {
        let (blocks, insts) = arenas.blocks_and_insts_mut();
        for &bb in &fd.blocks {
            if is_dead(bb) {
                blocks[bb.index()].insts.shrink_to_fit();
                blocks[bb.index()].preds.shrink_to_fit();
                continue;
            }
            blocks[bb.index()].preds.retain(|e| !is_dead(e.from));
            for &iid in &blocks[bb.index()].insts {
                let Some(inst) = insts.get_mut(iid.index()) else {
                    continue;
                };
                if let Op::Phi { entries } = &mut inst.op {
                    entries.retain(|(e, _)| !is_dead(e.from));
                } else {
                    break;
                }
            }
        }
    }

    fd.blocks.retain(|&bb| !is_dead(bb));
    for region in &mut fd.try_regions {
        region.protected.retain(|&bb| !is_dead(bb));
        region.catches.retain(|c| !is_dead(c.handler));
    }
    fd.try_regions
        .retain(|r| !r.protected.is_empty() && !r.catches.is_empty());
}
