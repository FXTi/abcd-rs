//! RPO block ordering, phi trampoline emission, symbolic [`Label`] resolution,
//! and inner-first [`LabelExceptionHandler`] reconstruction (`N20`, `N21`).

use std::collections::HashMap;

use erek_hbc::LabelExceptionHandler;
use erek_hbc::isa::{HbcOp, Label, Reg};
use erek_ir::cfg::normal_succs;
use erek_ir::{BlockId, FuncId, FunctionData, Loc, Module};

use crate::lower::copy_resolve::{emit_reg_copy, resolve_reg_copies};
use crate::lower::error::LowerError;
use crate::lower::regalloc::{COPY_TEMP_REG, RegAlloc};

/// Emitted instruction sequence and label anchors for a single basic block.
pub(crate) struct BlockEmit {
    /// Emitted instructions in execution order.
    pub ops: Vec<HbcOp>,
    /// Source locations `(local_inst_idx, loc)` for debug-table emission.
    pub inst_locs: Vec<(usize, Loc)>,
    /// Leading instructions belonging to `Catch` + `ExceptionParam` phi moves.
    /// Normal CFG edges target `raw_start + handler_prologue_len`; exception
    /// handlers target `raw_start`.
    pub handler_prologue_len: usize,
    /// Block-internal symbolic labels `(sym_label, local_inst_idx)`.
    pub internal_labels: Vec<(Label, usize)>,
}

/// Deferred parallel-copy trampoline for a multi-successor normal CFG edge.
pub(crate) struct EdgeTrampoline {
    /// Symbolic label referenced by the branch/switch instruction.
    pub sym_label: Label,
    /// Source block ID (`N21` normal-edge verification).
    pub from_bb: BlockId,
    /// Target block ID.
    pub to_bb: BlockId,
    /// `(src, dst)` parallel register copies on `(from_bb, to_bb)`.
    pub copies: Vec<(Reg, Reg)>,
}

/// Flattened function bytecode, resolved exception handlers, and debug locations.
pub(crate) struct LayoutResult {
    /// Final instruction stream with concrete instruction-index [`Label`]s.
    pub ops: Vec<HbcOp>,
    /// Resolved symbolic exception handlers in inner-first dispatch priority.
    pub label_exception_handlers: Vec<LabelExceptionHandler>,
    /// `(final_inst_idx, loc)` pairs sorted by `final_inst_idx`.
    pub inst_locs: Vec<(usize, Loc)>,
}

/// Flatten RPO block emissions + phi trampolines, resolve symbolic [`Label`]s,
/// and coalesce inner-first [`LabelExceptionHandler`] spans.
///
/// Symbolic label namespace:
/// - `0 .. alloc.rpo.len() as u32`: normal entry label of `alloc.rpo[rpo_idx]`
///   (`raw_start + handler_prologue_len`).
/// - `alloc.rpo.len() as u32 .. num_sym_labels`: block-internal labels and
///   edge-copy trampoline labels.
pub(crate) fn finalize_function_layout(
    module: &Module,
    func_id: FuncId,
    func: &FunctionData,
    alloc: &RegAlloc,
    mut blocks_emit: Vec<BlockEmit>,
    trampolines: &[EdgeTrampoline],
    num_sym_labels: u32,
) -> Result<LayoutResult, LowerError> {
    let rpo_len = alloc.rpo.len();
    if rpo_len == 0 {
        return Err(LowerError::EmptyFunction(func_id));
    }

    let mut rpo_of_bb: HashMap<BlockId, usize> = HashMap::with_capacity(rpo_len);
    for (idx, &bb) in alloc.rpo.iter().enumerate() {
        rpo_of_bb.insert(bb, idx);
    }

    // Verify `N21`: every trampoline edge must be a normal CFG successor edge.
    for tramp in trampolines {
        let is_normal = module
            .block(tramp.from_bb)
            .and_then(|b| b.insts.last())
            .and_then(|&iid| module.inst(iid))
            .is_some_and(|inst| normal_succs(&inst.op).as_slice().contains(&tramp.to_bb));
        if !is_normal {
            return Err(LowerError::ExceptionEdgeCopy {
                func: func_id,
                pred: tramp.from_bb,
                handler: tramp.to_bb,
            });
        }
    }

    // Track which RPO blocks are protected by at least one `TryRegion` so fallthrough
    // elimination never collapses a protected block to zero instructions.
    let mut is_protected_rpo = vec![false; rpo_len];
    for tr in &func.try_regions {
        for &p_bb in &tr.protected {
            if let Some(&r_idx) = rpo_of_bb.get(&p_bb) {
                is_protected_rpo[r_idx] = true;
            }
        }
    }

    // Eliminate redundant trailing `Jmp` when it targets the immediately next RPO block's
    // normal entry AND that next block has no catch-handler prologue (`handler_prologue_len == 0`).
    for r_idx in 0..rpo_len.saturating_sub(1) {
        let next_sym = Label((r_idx + 1) as u32);
        let next_has_prologue = blocks_emit[r_idx + 1].handler_prologue_len > 0;
        if next_has_prologue {
            continue;
        }
        let can_drop = match blocks_emit[r_idx].ops.last() {
            Some(HbcOp::Jmp { target }) if *target == next_sym => {
                // Keep at least 1 instruction if protected OR if an internal label points past `ops.len() - 1`.
                let new_len = blocks_emit[r_idx].ops.len() - 1;
                (!is_protected_rpo[r_idx] || new_len >= 1)
                    && blocks_emit[r_idx]
                        .internal_labels
                        .iter()
                        .all(|&(_, l_off)| l_off <= new_len)
            }
            _ => false,
        };
        if can_drop {
            blocks_emit[r_idx].ops.pop();
            let cur_len = blocks_emit[r_idx].ops.len();
            while blocks_emit[r_idx]
                .inst_locs
                .last()
                .is_some_and(|&(li, _)| li >= cur_len)
            {
                blocks_emit[r_idx].inst_locs.pop();
            }
        }
    }

    let mut sym_to_inst: Vec<u32> = vec![u32::MAX; num_sym_labels as usize];
    let mut block_raw_start: Vec<u32> = Vec::with_capacity(rpo_len);
    let mut block_raw_end: Vec<u32> = Vec::with_capacity(rpo_len);
    let mut flat_ops: Vec<HbcOp> = Vec::new();
    let mut flat_locs: Vec<(usize, Loc)> = Vec::new();

    for (r_idx, be) in blocks_emit.into_iter().enumerate() {
        let raw_start = flat_ops.len() as u32;
        let norm_entry = raw_start + be.handler_prologue_len as u32;
        sym_to_inst[r_idx] = norm_entry;
        for (lbl, local_off) in be.internal_labels {
            sym_to_inst[lbl.0 as usize] = raw_start + local_off as u32;
        }
        let base_usize = flat_ops.len();
        for (local_idx, loc) in be.inst_locs {
            flat_locs.push((base_usize + local_idx, loc));
        }
        flat_ops.extend(be.ops);
        let raw_end = flat_ops.len() as u32;
        block_raw_start.push(raw_start);
        block_raw_end.push(raw_end);
    }

    // Append multi-successor phi-copy trampolines outside `TryRegion` spans (`Mov` cannot throw).
    for tramp in trampolines {
        let Some(&to_rpo) = rpo_of_bb.get(&tramp.to_bb) else {
            continue;
        };
        let tramp_start = flat_ops.len() as u32;
        sym_to_inst[tramp.sym_label.0 as usize] = tramp_start;
        let resolved = resolve_reg_copies(&tramp.copies, Some(COPY_TEMP_REG))
            .map_err(|_| LowerError::RegisterOverflow(func_id))?;
        for (src, dst) in resolved {
            flat_ops.push(emit_reg_copy(src, dst));
        }
        flat_ops.push(HbcOp::Jmp {
            target: Label(to_rpo as u32),
        });
    }

    if flat_ops.is_empty() {
        return Err(LowerError::EmptyFunction(func_id));
    }

    // Rewrite every symbolic `Label` inside `flat_ops` to its concrete instruction index.
    for op in &mut flat_ops {
        remap_op_labels(op, &sym_to_inst);
    }

    // Reconstruct `LabelExceptionHandler`s in exact `func.try_regions` inner-first priority.
    let mut label_exception_handlers = Vec::new();
    let mut prot_mask = vec![false; rpo_len];
    for tr in &func.try_regions {
        prot_mask.fill(false);
        for &p_bb in &tr.protected {
            if let Some(&r_idx) = rpo_of_bb.get(&p_bb)
                && block_raw_start[r_idx] < block_raw_end[r_idx]
            {
                prot_mask[r_idx] = true;
            }
        }
        let mut r_idx = 0usize;
        while r_idx < rpo_len {
            if !prot_mask[r_idx] {
                r_idx += 1;
                continue;
            }
            let span_start = block_raw_start[r_idx];
            let mut span_end = block_raw_end[r_idx];
            r_idx += 1;
            while r_idx < rpo_len && prot_mask[r_idx] {
                span_end = block_raw_end[r_idx];
                r_idx += 1;
            }
            if span_start < span_end {
                for catch in &tr.catches {
                    if let Some(&h_rpo) = rpo_of_bb.get(&catch.handler) {
                        label_exception_handlers.push(LabelExceptionHandler {
                            start: Label(span_start),
                            end: Label(span_end),
                            target: Label(block_raw_start[h_rpo]),
                        });
                    }
                }
            }
        }
    }

    // Ensure `eh.end` always anchors to an in-bounds instruction label for upstream `hbcdump`.
    let end_sentinel = flat_ops.len() as u32;
    if label_exception_handlers
        .iter()
        .any(|eh| eh.end.0 == end_sentinel)
    {
        flat_ops.push(HbcOp::Unreachable);
    }

    Ok(LayoutResult {
        ops: flat_ops,
        label_exception_handlers,
        inst_locs: flat_locs,
    })
}

fn remap_op_labels(op: &mut HbcOp, sym_to_inst: &[u32]) {
    let map = |lbl: &mut Label| {
        let resolved = sym_to_inst.get(lbl.0 as usize).copied().unwrap_or(u32::MAX);
        *lbl = Label(resolved);
    };
    match op {
        HbcOp::Jmp { target }
        | HbcOp::JmpTrue { target, .. }
        | HbcOp::JmpFalse { target, .. }
        | HbcOp::JmpUndefined { target, .. }
        | HbcOp::SaveGenerator { target }
        | HbcOp::JLess { target, .. }
        | HbcOp::JNotLess { target, .. }
        | HbcOp::JLessN { target, .. }
        | HbcOp::JNotLessN { target, .. }
        | HbcOp::JLessEqual { target, .. }
        | HbcOp::JNotLessEqual { target, .. }
        | HbcOp::JLessEqualN { target, .. }
        | HbcOp::JNotLessEqualN { target, .. }
        | HbcOp::JGreater { target, .. }
        | HbcOp::JNotGreater { target, .. }
        | HbcOp::JGreaterN { target, .. }
        | HbcOp::JNotGreaterN { target, .. }
        | HbcOp::JGreaterEqual { target, .. }
        | HbcOp::JNotGreaterEqual { target, .. }
        | HbcOp::JGreaterEqualN { target, .. }
        | HbcOp::JNotGreaterEqualN { target, .. }
        | HbcOp::JEqual { target, .. }
        | HbcOp::JNotEqual { target, .. }
        | HbcOp::JStrictEqual { target, .. }
        | HbcOp::JStrictNotEqual { target, .. }
        | HbcOp::JmpTypeOfIs { target, .. }
        | HbcOp::JmpBuiltinIs { target, .. }
        | HbcOp::JmpBuiltinIsNot { target, .. } => map(target),
        HbcOp::SwitchImm {
            default_target,
            cases,
            ..
        }
        | HbcOp::UIntSwitchImm {
            default_target,
            cases,
            ..
        } => {
            map(default_target);
            for (_, lbl) in cases {
                map(lbl);
            }
        }
        HbcOp::StringSwitchImm {
            default_target,
            cases,
            ..
        } => {
            map(default_target);
            for (_, lbl) in cases {
                map(lbl);
            }
        }
        _ => {}
    }
}
