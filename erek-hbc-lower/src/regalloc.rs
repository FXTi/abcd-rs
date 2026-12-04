//! Iterative Hack–Grund–Goos dominance-tree SSA register allocator with
//! Boissinot CSSA catch-handler isolation (`N21`) and `N20` deterministic coloring.

use std::collections::{BTreeMap, HashMap, HashSet};

use erek_hbc_isa::Reg;
use erek_ir::cfg::{DomTree, ExceptionHandlerMap, compute_rpo, normal_succs};
use erek_ir::{BlockId, EdgeKind, EnvBase, FuncId, Module, Op, ValueDef, ValueId};

use crate::error::LowerError;

/// Reserved register `r0` dedicated to breaking parallel-copy cycles (`copy_resolve`).
pub const COPY_TEMP_REG: Reg = Reg(0);

/// Reserved low `Reg8` (`< 256`) scratch registers `r1..=r5` dedicated to instruction
/// selection temporaries and `MovLong` high-register (`> 255`) staging.
pub const ISEL_SCRATCH_REGS: [Reg; 5] = [Reg(1), Reg(2), Reg(3), Reg(4), Reg(5)];

/// Base register index after `COPY_TEMP_REG` (`r0`) and `ISEL_SCRATCH_REGS` (`r1..r5`).
const BASE_RESERVED_REGS: u32 = 6;

/// Maximum local virtual register index supported before the `SHLocals` call tail (`65,535`).
const MAX_LOCAL_REGS: usize = 65_536;

/// Per-function register allocation result.
#[derive(Debug)]
pub struct RegAlloc {
    /// Reachable-first reverse post-order block sequence (`compute_rpo`).
    pub rpo: Vec<BlockId>,
    /// Assigned physical [`Reg`] home for every live/defined [`ValueId`].
    pub allocation: HashMap<ValueId, Reg>,
    /// Frame-initial [`ValueDef::Const`] values materialized in the entry block prologue.
    pub entry_consts: Vec<ValueId>,
    /// Normal-edge parallel copies (`(pred, succ) -> Vec<(src_val, dst_val)>`),
    /// stored in deterministic `BTreeMap` order (`N20`); never contains exception edges (`N21`).
    pub phi_copies: BTreeMap<(BlockId, BlockId), Vec<(ValueId, ValueId)>>,
    /// `N21` write-through stores `(pred_bb, src_val, phi_res)` for catch-handler `Op::Phi`s.
    pub handler_phi_stores: Vec<(BlockId, ValueId, ValueId)>,
    /// Optional dedicated `Reg8` holding the active `EnvBase::Current` lexical environment
    /// when the function uses stack-scoped lexical or `#private` environment ops.
    pub cur_env_reg: Option<Reg>,
    /// Optional dedicated `Reg8` holding the function-wide lazy `arguments` object
    /// (`undefined` until first `ReifyArguments*`, preserving identity across accesses).
    pub lazy_args_reg: Option<Reg>,
    /// Optional dedicated `Reg8` holding the 2-slot synthetic self / `[[HomeObject]]`
    /// closure environment (`[slot 0 = self_closure, slot 1 = home_object]`).
    pub cls_env_reg: Option<Reg>,
    /// Total local registers allocated (`0..num_local_regs`), excluding the outgoing
    /// `SHLocals` call-argument tail (`max_call_argc + 7`).
    pub num_local_regs: u32,
}

#[derive(Clone, Copy)]
enum DomStep {
    Enter(BlockId),
    Exit,
}

#[inline]
fn bit_test(words: &[u64], bit: usize) -> bool {
    (words[bit >> 6] & (1u64 << (bit & 63))) != 0
}

#[inline]
fn bit_set(words: &mut [u64], bit: usize) {
    words[bit >> 6] |= 1u64 << (bit & 63);
}

#[inline]
fn bit_clear(words: &mut [u64], bit: usize) {
    words[bit >> 6] &= !(1u64 << (bit & 63));
}

fn find_lowest_free_color(in_use: &[u64], min_color: usize) -> Option<u16> {
    let start_word = min_color >> 6;
    let start_bit = min_color & 63;
    for (offset, &word) in in_use.get(start_word..)?.iter().enumerate() {
        let w_idx = start_word + offset;
        let masked = if offset == 0 && start_bit > 0 {
            word | ((1u64 << start_bit) - 1)
        } else {
            word
        };
        if masked != u64::MAX {
            let bit = (w_idx << 6) + (!masked).trailing_zeros() as usize;
            if bit < MAX_LOCAL_REGS {
                return Some(bit as u16);
            }
            return None;
        }
    }
    None
}

/// Inspect whether `func_id` requires a mutable `cur_env_reg` slot to track
/// stack-scoped `EnvBase::Current` pushes/pops (`PopLexEnv`) or `#private` scope slots.
pub(crate) fn needs_mutable_cur_env_reg(module: &Module, rpo: &[BlockId]) -> bool {
    let mut has_pop_or_private = false;
    let mut has_cur_push = false;

    for &bb in rpo {
        let Some(block) = module.block(bb) else {
            continue;
        };
        for &iid in &block.insts {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            match &inst.op {
                Op::PopLexEnv
                | Op::CreatePrivateNames { .. }
                | Op::LoadPrivate { .. }
                | Op::StorePrivate { .. }
                | Op::DefinePrivate { .. }
                | Op::TestPrivate { .. } => {
                    has_pop_or_private = true;
                }
                Op::NewLexEnv {
                    parent: EnvBase::Current,
                    ..
                }
                | Op::NewLexEnvWithName {
                    parent: EnvBase::Current,
                    ..
                } => {
                    has_cur_push = true;
                }
                _ => {}
            }
        }
    }
    has_pop_or_private || has_cur_push
}

fn rpo_uses_lazy_args(module: &Module, rpo: &[BlockId]) -> bool {
    for &bb in rpo {
        let Some(block) = module.block(bb) else {
            continue;
        };
        for &iid in &block.insts {
            if let Some(inst) = module.inst(iid)
                && matches!(
                    inst.op,
                    Op::GetUnmappedArgs
                        | Op::Call {
                            kind: erek_ir::CallKind::SuperForwardAllArgs,
                            ..
                        }
                )
            {
                return true;
            }
        }
    }
    false
}

/// Collect per-function `ValueDef::Const` values referenced in `func_id` in deterministic order (`N20`).
fn collect_const_values(module: &Module, func_id: FuncId, rpo: &[BlockId]) -> Vec<ValueId> {
    let Some(func) = module.func(func_id) else {
        return Vec::new();
    };
    let mut out = Vec::with_capacity(func.frame_init_consts.len());
    let mut seen: HashSet<ValueId> = HashSet::with_capacity(func.frame_init_consts.len());
    for &vid in &func.frame_init_consts {
        if module
            .value(vid)
            .is_some_and(|v| matches!(v.def, ValueDef::Const(_)))
            && seen.insert(vid)
        {
            out.push(vid);
        }
    }
    for &bb in rpo {
        let Some(block) = module.block(bb) else {
            continue;
        };
        for &iid in &block.insts {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            inst.op.for_each_operand(|op_val| {
                if !seen.contains(&op_val)
                    && module
                        .value(op_val)
                        .is_some_and(|v| matches!(v.def, ValueDef::Const(_)))
                {
                    seen.insert(op_val);
                    out.push(op_val);
                }
            });
        }
    }
    out
}

/// Allocate virtual registers for `func_id` using Hack–Grund–Goos dominance-tree coloring.
pub fn allocate_registers(module: &Module, func_id: FuncId) -> Result<RegAlloc, LowerError> {
    allocate_registers_ext(module, func_id, false, false)
}

/// Allocate virtual registers for `func_id`, optionally reserving `cls_env_reg` and `cur_env_reg`.
pub(crate) fn allocate_registers_ext(
    module: &Module,
    func_id: FuncId,
    needs_cls_env: bool,
    force_cur_env: bool,
) -> Result<RegAlloc, LowerError> {
    let func = module
        .func(func_id)
        .ok_or(LowerError::EmptyFunction(func_id))?;
    if func.blocks.is_empty() {
        if func.is_external {
            return Ok(RegAlloc {
                rpo: Vec::new(),
                allocation: HashMap::new(),
                entry_consts: Vec::new(),
                phi_copies: BTreeMap::new(),
                handler_phi_stores: Vec::new(),
                cur_env_reg: None,
                lazy_args_reg: None,
                cls_env_reg: None,
                num_local_regs: BASE_RESERVED_REGS,
            });
        }
        return Err(LowerError::EmptyFunction(func_id));
    }

    let rpo = compute_rpo(module, func_id);
    let num_blocks = rpo.len();
    if num_blocks == 0 {
        return Err(LowerError::EmptyFunction(func_id));
    }

    let use_cur_env = force_cur_env || needs_mutable_cur_env_reg(module, &rpo);
    let cur_env_reg = use_cur_env.then_some(Reg(BASE_RESERVED_REGS));
    let use_lazy_args = func.frame_abi.has_extra_argc || rpo_uses_lazy_args(module, &rpo);
    let lazy_args_reg = use_lazy_args.then_some(Reg(BASE_RESERVED_REGS + u32::from(use_cur_env)));
    let cls_env_reg = needs_cls_env.then_some(Reg(BASE_RESERVED_REGS
        + u32::from(use_cur_env)
        + u32::from(use_lazy_args)));
    let first_alloc_color = (BASE_RESERVED_REGS
        + u32::from(use_cur_env)
        + u32::from(use_lazy_args)
        + u32::from(needs_cls_env)) as usize;

    let mut bb_to_idx: HashMap<BlockId, usize> = HashMap::with_capacity(num_blocks);
    for (idx, &bb) in rpo.iter().enumerate() {
        bb_to_idx.entry(bb).or_insert(idx);
    }

    let mut is_handler_idx = vec![false; num_blocks];
    let mut handler_exc_by_block: Vec<Vec<ValueId>> = vec![Vec::new(); num_blocks];
    let mut handler_exc_ordered: Vec<(BlockId, ValueId)> = Vec::new();
    for region in &func.try_regions {
        for catch in &region.catches {
            if let Some(&h_idx) = bb_to_idx.get(&catch.handler) {
                is_handler_idx[h_idx] = true;
                let list = &mut handler_exc_by_block[h_idx];
                if !list.contains(&catch.exception) {
                    list.push(catch.exception);
                }
            }
            let pair = (catch.handler, catch.exception);
            if !handler_exc_ordered.contains(&pair) {
                handler_exc_ordered.push(pair);
            }
        }
    }

    let exc_map = ExceptionHandlerMap::build(module, func_id);
    let mut normal_succ_indices: Vec<Vec<usize>> = vec![Vec::new(); num_blocks];
    let mut exc_succ_indices: Vec<Vec<usize>> = vec![Vec::new(); num_blocks];
    let mut has_normal_pred = vec![false; num_blocks];

    for (b_idx, &bb) in rpo.iter().enumerate() {
        if let Some(block) = module.block(bb) {
            if block.preds.iter().any(|e| e.kind == EdgeKind::Normal) {
                has_normal_pred[b_idx] = true;
            }
            if let Some(term_op) = block
                .insts
                .last()
                .and_then(|&iid| module.inst(iid))
                .map(|i| &i.op)
            {
                let out = &mut normal_succ_indices[b_idx];
                for &succ_bb in normal_succs(term_op).as_slice() {
                    if let Some(&si) = bb_to_idx.get(&succ_bb) {
                        has_normal_pred[si] = true;
                        if !out.contains(&si) {
                            out.push(si);
                        }
                    }
                }
            }
        }
        if let Some(ref em) = exc_map {
            let out = &mut exc_succ_indices[b_idx];
            for &h_bb in em.handlers_of(bb) {
                if let Some(&hi) = bb_to_idx.get(&h_bb)
                    && !out.contains(&hi)
                {
                    out.push(hi);
                }
            }
        }
    }

    let is_exc_phi_entry = |pred_bb: BlockId, b_idx: usize, kind: EdgeKind| -> bool {
        if kind == EdgeKind::Exceptional {
            return true;
        }
        if !is_handler_idx[b_idx] {
            return false;
        }
        if let Some(&pred_idx) = bb_to_idx.get(&pred_bb) {
            !normal_succ_indices[pred_idx].contains(&b_idx)
                && exc_succ_indices[pred_idx].contains(&b_idx)
        } else {
            false
        }
    };
    let is_own_exc_param = |b_idx: usize, bb: BlockId, v: ValueId| -> bool {
        handler_exc_by_block[b_idx].contains(&v)
            || module
                .value(v)
                .is_some_and(|val| val.def == ValueDef::ExceptionParam(bb))
    };

    let entry_consts = collect_const_values(module, func_id, &rpo);
    let mut all_values: Vec<ValueId> = Vec::new();
    let mut in_all: HashSet<ValueId> = HashSet::new();

    for &p in &func.params {
        if in_all.insert(p) {
            all_values.push(p);
        }
    }
    for &c in &entry_consts {
        if in_all.insert(c) {
            all_values.push(c);
        }
    }
    for &(_, exc) in &handler_exc_ordered {
        if in_all.insert(exc) {
            all_values.push(exc);
        }
    }
    for &bb in &rpo {
        let Some(block) = module.block(bb) else {
            continue;
        };
        for &iid in &block.insts {
            if let Some(res) = module.inst(iid).and_then(|i| i.result)
                && in_all.insert(res)
            {
                all_values.push(res);
            }
        }
    }

    let mut used: HashSet<ValueId> = HashSet::new();
    for (b_idx, &bb) in rpo.iter().enumerate() {
        let Some(block) = module.block(bb) else {
            continue;
        };
        for &iid in &block.insts {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            if let Op::Phi { entries } = &inst.op {
                for &(edge, v) in entries {
                    if is_exc_phi_entry(edge.from, b_idx, edge.kind)
                        && is_own_exc_param(b_idx, bb, v)
                    {
                        continue;
                    }
                    used.insert(v);
                }
            } else {
                inst.op.for_each_operand(|v| {
                    used.insert(v);
                });
            }
        }
    }

    if all_values.is_empty() {
        return Ok(RegAlloc {
            rpo,
            allocation: HashMap::new(),
            entry_consts,
            phi_copies: BTreeMap::new(),
            handler_phi_stores: Vec::new(),
            cur_env_reg,
            lazy_args_reg,
            cls_env_reg,
            num_local_regs: first_alloc_color as u32,
        });
    }

    let num_vals = all_values.len();
    let mut val_to_bit: HashMap<ValueId, usize> = HashMap::with_capacity(num_vals);
    for (bit, &v) in all_values.iter().enumerate() {
        val_to_bit.insert(v, bit);
    }
    let val_words = num_vals.div_ceil(64).max(1);

    let mut def_b_idx: Vec<Option<usize>> = vec![None; num_vals];
    let mut def_is_non_phi_in_block: Vec<Option<usize>> = vec![None; num_vals];
    for &p in &func.params {
        if let Some(&bit) = val_to_bit.get(&p) {
            def_b_idx[bit] = Some(0);
        }
    }
    for &c in &entry_consts {
        if let Some(&bit) = val_to_bit.get(&c) {
            def_b_idx[bit] = Some(0);
            def_is_non_phi_in_block[bit] = Some(0);
        }
    }
    for (b_idx, &bb) in rpo.iter().enumerate() {
        for &exc in &handler_exc_by_block[b_idx] {
            if let Some(&bit) = val_to_bit.get(&exc) {
                def_b_idx[bit] = Some(b_idx);
            }
        }
        let Some(block) = module.block(bb) else {
            continue;
        };
        for &iid in &block.insts {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            if let Some(res) = inst.result
                && let Some(&bit) = val_to_bit.get(&res)
            {
                def_b_idx[bit] = Some(b_idx);
                if !inst.op.is_phi() {
                    def_is_non_phi_in_block[bit] = Some(b_idx);
                }
            }
        }
    }

    // Boissinot CSSA handler-phi isolation (`N21`): pin dedicated slots for catch-handler `Phi`s.
    let mut is_pinned_handler_phi = vec![false; num_vals];
    let mut handler_phi_stores: Vec<(BlockId, ValueId, ValueId)> = Vec::new();
    let mut block_start_store_srcs: Vec<Vec<usize>> = vec![Vec::new(); num_blocks];

    for (b_idx, &bb) in rpo.iter().enumerate() {
        if !is_handler_idx[b_idx]
            && !module
                .block(bb)
                .is_some_and(|b| b.preds.iter().any(|e| e.kind == EdgeKind::Exceptional))
        {
            continue;
        }
        let Some(block) = module.block(bb) else {
            continue;
        };
        for &iid in &block.insts {
            let Some(inst) = module.inst(iid) else {
                break;
            };
            let Op::Phi { entries } = &inst.op else {
                break;
            };
            let Some(res) = inst.result else {
                continue;
            };
            if !used.contains(&res) {
                continue;
            }
            let Some(&res_bit) = val_to_bit.get(&res) else {
                continue;
            };
            let has_prethrow_exc = entries.iter().any(|&(edge, src)| {
                src != res
                    && !is_own_exc_param(b_idx, bb, src)
                    && is_exc_phi_entry(edge.from, b_idx, edge.kind)
                    && bb_to_idx.contains_key(&edge.from)
                    && val_to_bit.contains_key(&src)
            });
            if !has_prethrow_exc {
                continue;
            }
            is_pinned_handler_phi[res_bit] = true;
            for &(edge, src) in entries {
                if src == res
                    || is_own_exc_param(b_idx, bb, src)
                    || !is_exc_phi_entry(edge.from, b_idx, edge.kind)
                {
                    continue;
                }
                let Some(&pred_idx) = bb_to_idx.get(&edge.from) else {
                    continue;
                };
                let Some(&src_bit) = val_to_bit.get(&src) else {
                    continue;
                };
                handler_phi_stores.push((edge.from, src, res));
                if def_is_non_phi_in_block[src_bit] != Some(pred_idx)
                    && !block_start_store_srcs[pred_idx].contains(&src_bit)
                {
                    block_start_store_srcs[pred_idx].push(src_bit);
                }
            }
        }
    }
    handler_phi_stores.sort_unstable();
    handler_phi_stores.dedup();

    // Backward `[u64]` bitset liveness (`O(iter * B * ceil(V / 64))`).
    let mut handler_exc_bits = vec![vec![0u64; val_words]; num_blocks];
    let mut block_use = vec![vec![0u64; val_words]; num_blocks];
    let mut block_def = vec![vec![0u64; val_words]; num_blocks];
    let mut phi_out_bits: Vec<Vec<usize>> = vec![Vec::new(); num_blocks];

    for (b_idx, &bb) in rpo.iter().enumerate() {
        for &exc in &handler_exc_by_block[b_idx] {
            if let Some(&bit) = val_to_bit.get(&exc) {
                bit_set(&mut handler_exc_bits[b_idx], bit);
                if !has_normal_pred[b_idx] {
                    bit_set(&mut block_def[b_idx], bit);
                }
            }
        }
        for &src_bit in &block_start_store_srcs[b_idx] {
            if def_b_idx[src_bit] != Some(b_idx) {
                bit_set(&mut block_use[b_idx], src_bit);
            }
        }
        if b_idx == 0 {
            for &p in &func.params {
                if let Some(&bit) = val_to_bit.get(&p) {
                    bit_set(&mut block_def[0], bit);
                }
            }
            for &c in &entry_consts {
                if let Some(&bit) = val_to_bit.get(&c) {
                    bit_set(&mut block_def[0], bit);
                }
            }
        }
        let Some(block) = module.block(bb) else {
            continue;
        };
        for &iid in &block.insts {
            let Some(node) = module.inst(iid) else {
                continue;
            };
            if let Op::Phi { entries } = &node.op {
                if let Some(res) = node.result
                    && let Some(&r_bit) = val_to_bit.get(&res)
                {
                    bit_set(&mut block_def[b_idx], r_bit);
                    if entries.iter().any(|&(edge, src)| {
                        is_exc_phi_entry(edge.from, b_idx, edge.kind)
                            && is_own_exc_param(b_idx, bb, src)
                    }) {
                        bit_set(&mut handler_exc_bits[b_idx], r_bit);
                    }
                }
                if node.result.is_some_and(|r| used.contains(&r)) {
                    for &(edge, val) in entries {
                        if is_exc_phi_entry(edge.from, b_idx, edge.kind) {
                            continue;
                        }
                        if let (Some(&pred_idx), Some(&v_bit)) =
                            (bb_to_idx.get(&edge.from), val_to_bit.get(&val))
                            && normal_succ_indices[pred_idx].contains(&b_idx)
                        {
                            phi_out_bits[pred_idx].push(v_bit);
                        }
                    }
                }
                continue;
            }
            node.op.for_each_operand(|val| {
                if let Some(&bit) = val_to_bit.get(&val)
                    && !bit_test(&block_def[b_idx], bit)
                {
                    bit_set(&mut block_use[b_idx], bit);
                }
            });
            if let Some(res) = node.result
                && let Some(&r_bit) = val_to_bit.get(&res)
            {
                bit_set(&mut block_def[b_idx], r_bit);
            }
        }
    }

    for pred_idx in 0..num_blocks {
        phi_out_bits[pred_idx].sort_unstable();
        phi_out_bits[pred_idx].dedup();
        for &bit in &phi_out_bits[pred_idx] {
            if !bit_test(&block_def[pred_idx], bit) {
                bit_set(&mut block_use[pred_idx], bit);
            }
        }
    }

    let mut live_in_bits = vec![vec![0u64; val_words]; num_blocks];
    let mut live_out_bits = vec![vec![0u64; val_words]; num_blocks];
    let mut scratch_out = vec![0u64; val_words];
    let mut scratch_in = vec![0u64; val_words];

    let mut changed = true;
    while changed {
        changed = false;
        for b_idx in (0..num_blocks).rev() {
            scratch_out.fill(0);
            for &si in &normal_succ_indices[b_idx] {
                for (dst_w, &src_w) in scratch_out.iter_mut().zip(&live_in_bits[si]) {
                    *dst_w |= src_w;
                }
            }
            for &hi in &exc_succ_indices[b_idx] {
                for (dst_w, (&in_w, &exc_w)) in scratch_out
                    .iter_mut()
                    .zip(live_in_bits[hi].iter().zip(&handler_exc_bits[hi]))
                {
                    *dst_w |= in_w & !exc_w;
                }
            }
            for &bit in &phi_out_bits[b_idx] {
                bit_set(&mut scratch_out, bit);
            }
            for w in 0..val_words {
                scratch_in[w] = block_use[b_idx][w] | (scratch_out[w] & !block_def[b_idx][w]);
            }
            if scratch_in != live_in_bits[b_idx] || scratch_out != live_out_bits[b_idx] {
                live_in_bits[b_idx].copy_from_slice(&scratch_in);
                live_out_bits[b_idx].copy_from_slice(&scratch_out);
                changed = true;
            }
        }
    }

    // Biased coalescing mate hints (`Phi` normal operands, `Mov`, `AllocClosure`).
    let mut copy_mate_hints: Vec<Vec<usize>> = vec![Vec::new(); num_vals];
    let mut add_mate_hint = |a_bit: usize, b_bit: usize| {
        if a_bit != b_bit && !is_pinned_handler_phi[a_bit] && !is_pinned_handler_phi[b_bit] {
            if !copy_mate_hints[a_bit].contains(&b_bit) {
                copy_mate_hints[a_bit].push(b_bit);
            }
            if !copy_mate_hints[b_bit].contains(&a_bit) {
                copy_mate_hints[b_bit].push(a_bit);
            }
        }
    };
    for (b_idx, &bb) in rpo.iter().enumerate() {
        let Some(block) = module.block(bb) else {
            continue;
        };
        for &iid in &block.insts {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            let Some(res) = inst.result else {
                continue;
            };
            if !used.contains(&res) {
                continue;
            }
            let Some(&res_bit) = val_to_bit.get(&res) else {
                continue;
            };
            match &inst.op {
                Op::Phi { entries } => {
                    for &(edge, src) in entries {
                        if !is_exc_phi_entry(edge.from, b_idx, edge.kind)
                            && let Some(&src_bit) = val_to_bit.get(&src)
                        {
                            add_mate_hint(res_bit, src_bit);
                        }
                    }
                }
                Op::Mov { src } | Op::AllocClosure { func: src } => {
                    if let Some(&src_bit) = val_to_bit.get(src) {
                        add_mate_hint(res_bit, src_bit);
                    }
                }
                _ => {}
            }
        }
    }

    let color_words = MAX_LOCAL_REGS.div_ceil(64);
    let mut base_forbidden_colors = vec![0u64; color_words];
    for c in 0..first_alloc_color {
        bit_set(&mut base_forbidden_colors, c);
    }

    let mut val_color: Vec<Option<u16>> = vec![None; num_vals];
    let mut max_reg_plus_one: u32 = first_alloc_color as u32;

    // Pre-assign dedicated pinned slots for catch-handler `Phi`s (`N21`).
    let mut pin_forbidden = base_forbidden_colors.clone();
    for bit in 0..num_vals {
        if !is_pinned_handler_phi[bit] {
            continue;
        }
        let slot = find_lowest_free_color(&pin_forbidden, first_alloc_color)
            .ok_or(LowerError::RegisterOverflow(func_id))?;
        val_color[bit] = Some(slot);
        bit_set(&mut pin_forbidden, usize::from(slot));
        bit_set(&mut base_forbidden_colors, usize::from(slot));
        max_reg_plus_one = max_reg_plus_one.max(u32::from(slot) + 1);
    }

    let dom = DomTree::compute_augmented(module, func_id);
    if let Some(ref dt) = dom {
        for (b_idx, &bb) in rpo.iter().enumerate() {
            if !dt.is_reachable(bb) {
                continue;
            }
            for (w_idx, &word) in live_in_bits[b_idx].iter().enumerate() {
                let mut w = word;
                while w != 0 {
                    let tz = w.trailing_zeros() as usize;
                    let bit = (w_idx << 6) + tz;
                    w &= w - 1;
                    if val_color[bit].is_some() {
                        continue;
                    }
                    let dominates_use = match def_b_idx[bit] {
                        Some(def_idx) => {
                            let def_bb = rpo[def_idx];
                            def_idx != b_idx && dt.is_reachable(def_bb) && dt.dominates(def_bb, bb)
                        }
                        None => false,
                    };
                    if !dominates_use {
                        let slot = find_lowest_free_color(&pin_forbidden, first_alloc_color)
                            .ok_or(LowerError::RegisterOverflow(func_id))?;
                        val_color[bit] = Some(slot);
                        bit_set(&mut pin_forbidden, usize::from(slot));
                        bit_set(&mut base_forbidden_colors, usize::from(slot));
                        max_reg_plus_one = max_reg_plus_one.max(u32::from(slot) + 1);
                    }
                }
            }
        }
    }

    let mut colorer = DomColorer {
        func_id,
        module,
        first_alloc_color,
        entry_consts: &entry_consts,
        func_params: &func.params,
        handler_exc_by_block: &handler_exc_by_block,
        block_start_store_srcs: &block_start_store_srcs,
        used: &used,
        val_to_bit: &val_to_bit,
        live_in_bits: &live_in_bits,
        live_out_bits: &live_out_bits,
        copy_mate_hints: &copy_mate_hints,
        def_b_idx: &def_b_idx,
        in_use: base_forbidden_colors.clone(),
        undo_log: Vec::with_capacity(64),
        last_use_in_block: vec![0u32; num_vals],
        is_active_val: vec![false; num_vals],
        touched_vals: Vec::with_capacity(64),
        step_zero_bits: Vec::with_capacity(16),
        hint_candidates: Vec::with_capacity(8),
        val_color: &mut val_color,
        max_reg_plus_one: &mut max_reg_plus_one,
    };

    let entry = rpo[0];
    let mut visited_blocks = vec![false; num_blocks];
    if let Some(ref dt) = dom
        && dt.is_reachable(entry)
    {
        let mut dom_stack: Vec<DomStep> = vec![DomStep::Enter(entry)];
        let mut children_buf: Vec<(usize, BlockId)> = Vec::new();
        while let Some(step) = dom_stack.pop() {
            match step {
                DomStep::Enter(bb) => {
                    let Some(&b_idx) = bb_to_idx.get(&bb) else {
                        continue;
                    };
                    if visited_blocks[b_idx] {
                        continue;
                    }
                    visited_blocks[b_idx] = true;
                    let undo_mark = colorer.undo_log.len();
                    colorer.color_block(b_idx, bb)?;
                    colorer.unwind_to(undo_mark);

                    dom_stack.push(DomStep::Exit);
                    children_buf.clear();
                    for &child in dt.dom_children(bb) {
                        if let Some(&c_idx) = bb_to_idx.get(&child) {
                            children_buf.push((c_idx, child));
                        }
                    }
                    children_buf.sort_unstable_by_key(|&(c_idx, _)| c_idx);
                    for &(_, child) in children_buf.iter().rev() {
                        dom_stack.push(DomStep::Enter(child));
                    }
                }
                DomStep::Exit => {}
            }
        }
    }

    for (b_idx, &bb) in rpo.iter().enumerate() {
        if !visited_blocks[b_idx] {
            visited_blocks[b_idx] = true;
            let undo_mark = colorer.undo_log.len();
            colorer.color_block(b_idx, bb)?;
            colorer.unwind_to(undo_mark);
        }
    }

    for slot in &mut val_color {
        if slot.is_none() {
            let reg = find_lowest_free_color(&base_forbidden_colors, first_alloc_color)
                .ok_or(LowerError::RegisterOverflow(func_id))?;
            *slot = Some(reg);
            max_reg_plus_one = max_reg_plus_one.max(u32::from(reg) + 1);
        }
    }

    let mut allocation: HashMap<ValueId, Reg> = HashMap::with_capacity(num_vals);
    for (bit, &val) in all_values.iter().enumerate() {
        let reg = val_color[bit].ok_or(LowerError::RegisterOverflow(func_id))?;
        allocation.insert(val, Reg(u32::from(reg)));
    }

    // Collect normal-edge parallel copies (`BTreeMap` for `N20`).
    let mut phi_copies: BTreeMap<(BlockId, BlockId), Vec<(ValueId, ValueId)>> = BTreeMap::new();
    for (b_idx, &bb) in rpo.iter().enumerate() {
        let Some(block) = module.block(bb) else {
            continue;
        };
        for &iid in &block.insts {
            let Some(inst) = module.inst(iid) else {
                break;
            };
            let Op::Phi { entries } = &inst.op else {
                break;
            };
            let Some(dst_val) = inst.result else {
                continue;
            };
            if !used.contains(&dst_val) {
                continue;
            }
            let Some(&dst_reg) = allocation.get(&dst_val) else {
                continue;
            };
            for &(edge, src_val) in entries {
                if is_exc_phi_entry(edge.from, b_idx, edge.kind) {
                    continue;
                }
                if !bb_to_idx.contains_key(&edge.from) {
                    continue;
                }
                let Some(&src_reg) = allocation.get(&src_val) else {
                    continue;
                };
                if src_reg != dst_reg {
                    phi_copies
                        .entry((edge.from, bb))
                        .or_default()
                        .push((src_val, dst_val));
                }
            }
        }
    }

    Ok(RegAlloc {
        rpo,
        allocation,
        entry_consts,
        phi_copies,
        handler_phi_stores,
        cur_env_reg,
        lazy_args_reg,
        cls_env_reg,
        num_local_regs: max_reg_plus_one.max(first_alloc_color as u32),
    })
}

struct DomColorer<'a> {
    func_id: FuncId,
    module: &'a Module,
    first_alloc_color: usize,
    entry_consts: &'a [ValueId],
    func_params: &'a [ValueId],
    handler_exc_by_block: &'a [Vec<ValueId>],
    block_start_store_srcs: &'a [Vec<usize>],
    used: &'a HashSet<ValueId>,
    val_to_bit: &'a HashMap<ValueId, usize>,
    live_in_bits: &'a [Vec<u64>],
    live_out_bits: &'a [Vec<u64>],
    copy_mate_hints: &'a [Vec<usize>],
    def_b_idx: &'a [Option<usize>],
    in_use: Vec<u64>,
    undo_log: Vec<(usize, bool)>,
    last_use_in_block: Vec<u32>,
    is_active_val: Vec<bool>,
    touched_vals: Vec<usize>,
    step_zero_bits: Vec<usize>,
    hint_candidates: Vec<u16>,
    val_color: &'a mut [Option<u16>],
    max_reg_plus_one: &'a mut u32,
}

impl DomColorer<'_> {
    #[inline]
    fn set_color_in_use(&mut self, color: u16) {
        let idx = usize::from(color);
        if !bit_test(&self.in_use, idx) {
            self.undo_log.push((idx, false));
            bit_set(&mut self.in_use, idx);
        }
    }

    #[inline]
    fn clear_color_in_use(&mut self, color: u16) {
        let idx = usize::from(color);
        if bit_test(&self.in_use, idx) {
            self.undo_log.push((idx, true));
            bit_clear(&mut self.in_use, idx);
        }
    }

    fn unwind_to(&mut self, mark: usize) {
        while self.undo_log.len() > mark {
            if let Some((idx, prev)) = self.undo_log.pop() {
                if prev {
                    bit_set(&mut self.in_use, idx);
                } else {
                    bit_clear(&mut self.in_use, idx);
                }
            }
        }
    }

    #[inline]
    fn record_local_use(&mut self, bit: usize, step: u32) {
        if self.last_use_in_block[bit] == 0 {
            self.touched_vals.push(bit);
        }
        if step > self.last_use_in_block[bit] {
            self.last_use_in_block[bit] = step;
        }
    }

    #[inline]
    fn mark_active_val(&mut self, bit: usize, color: u16) {
        if !self.is_active_val[bit] {
            if self.last_use_in_block[bit] == 0 {
                self.touched_vals.push(bit);
            }
            self.is_active_val[bit] = true;
            self.set_color_in_use(color);
        }
    }

    #[inline]
    fn release_active_val(&mut self, bit: usize) {
        if self.is_active_val[bit] {
            self.is_active_val[bit] = false;
            if let Some(c) = self.val_color[bit] {
                self.clear_color_in_use(c);
            }
        }
    }

    #[inline]
    fn stays_live_past(&self, b_idx: usize, bit: usize, step: u32) -> bool {
        bit_test(&self.live_out_bits[b_idx], bit) || self.last_use_in_block[bit] > step
    }

    fn pick_color_for(&mut self, d_bit: usize) -> Result<u16, LowerError> {
        if let Some(existing) = self.val_color[d_bit] {
            return Ok(existing);
        }
        self.hint_candidates.clear();
        for &mate_bit in &self.copy_mate_hints[d_bit] {
            if let Some(c) = self.val_color[mate_bit]
                && !bit_test(&self.in_use, usize::from(c))
            {
                let safe = match self.def_b_idx[mate_bit] {
                    Some(m_blk) => !bit_test(&self.live_in_bits[m_blk], d_bit),
                    None => true,
                };
                if safe && !self.hint_candidates.contains(&c) {
                    self.hint_candidates.push(c);
                }
            }
        }
        let chosen = if let Some(&hint_c) = self.hint_candidates.first() {
            hint_c
        } else {
            find_lowest_free_color(&self.in_use, self.first_alloc_color)
                .ok_or(LowerError::RegisterOverflow(self.func_id))?
        };
        self.val_color[d_bit] = Some(chosen);
        let next_reg = u32::from(chosen) + 1;
        if next_reg > *self.max_reg_plus_one {
            *self.max_reg_plus_one = next_reg;
        }
        Ok(chosen)
    }

    fn color_block(&mut self, b_idx: usize, bb: BlockId) -> Result<(), LowerError> {
        let Some(block) = self.module.block(bb) else {
            return Ok(());
        };

        for &src_bit in &self.block_start_store_srcs[b_idx] {
            self.record_local_use(src_bit, 1);
        }
        let mut step: u32 = 2;
        if b_idx == 0 {
            step += self.entry_consts.len() as u32;
        }
        for &iid in &block.insts {
            let Some(inst) = self.module.inst(iid) else {
                continue;
            };
            if inst.op.is_phi() {
                continue;
            }
            let cur_step = step;
            step += 1;
            inst.op.for_each_operand(|v| {
                if let Some(&u_bit) = self.val_to_bit.get(&v) {
                    self.record_local_use(u_bit, cur_step);
                }
            });
        }

        for (w_idx, &word) in self.live_in_bits[b_idx].iter().enumerate() {
            let mut w = word;
            while w != 0 {
                let tz = w.trailing_zeros() as usize;
                let bit = (w_idx << 6) + tz;
                w &= w - 1;
                if let Some(c) = self.val_color[bit] {
                    self.mark_active_val(bit, c);
                }
            }
        }

        self.step_zero_bits.clear();
        if b_idx == 0 {
            for &pval in self.func_params {
                if let Some(&p_bit) = self.val_to_bit.get(&pval) {
                    let c = self.pick_color_for(p_bit)?;
                    self.mark_active_val(p_bit, c);
                    self.step_zero_bits.push(p_bit);
                }
            }
        }
        for &exc in &self.handler_exc_by_block[b_idx] {
            if let Some(&e_bit) = self.val_to_bit.get(&exc) {
                let c = self.pick_color_for(e_bit)?;
                self.mark_active_val(e_bit, c);
                self.step_zero_bits.push(e_bit);
            }
        }
        for &iid in &block.insts {
            let Some(inst) = self.module.inst(iid) else {
                break;
            };
            if !inst.op.is_phi() {
                break;
            }
            let Some(res) = inst.result else {
                continue;
            };
            let Some(&r_bit) = self.val_to_bit.get(&res) else {
                continue;
            };
            if self.used.contains(&res) {
                let c = self.pick_color_for(r_bit)?;
                self.mark_active_val(r_bit, c);
                self.step_zero_bits.push(r_bit);
            } else {
                let _ = self.pick_color_for(r_bit)?;
            }
        }
        for idx in 0..self.step_zero_bits.len() {
            let bit = self.step_zero_bits[idx];
            if !self.stays_live_past(b_idx, bit, 0) {
                self.release_active_val(bit);
            }
        }

        for &src_bit in &self.block_start_store_srcs[b_idx] {
            if self.last_use_in_block[src_bit] == 1
                && !bit_test(&self.live_out_bits[b_idx], src_bit)
            {
                self.release_active_val(src_bit);
            }
        }

        let mut cur_step: u32 = 2;
        if b_idx == 0 {
            for &cval in self.entry_consts {
                let s = cur_step;
                cur_step += 1;
                if let Some(&c_bit) = self.val_to_bit.get(&cval) {
                    let c = self.pick_color_for(c_bit)?;
                    if self.stays_live_past(b_idx, c_bit, s) {
                        self.mark_active_val(c_bit, c);
                    }
                }
            }
        }

        for &iid in &block.insts {
            let Some(inst) = self.module.inst(iid) else {
                continue;
            };
            if inst.op.is_phi() {
                continue;
            }
            let s = cur_step;
            cur_step += 1;

            // Release operands whose last use in `bb` is this step and are not live-out,
            // allowing `inst.result` to reuse a dead operand's register immediately!
            inst.op.for_each_operand(|v| {
                if let Some(&u_bit) = self.val_to_bit.get(&v)
                    && self.last_use_in_block[u_bit] == s
                    && !bit_test(&self.live_out_bits[b_idx], u_bit)
                {
                    self.release_active_val(u_bit);
                }
            });

            if let Some(res) = inst.result
                && let Some(&r_bit) = self.val_to_bit.get(&res)
            {
                let c = self.pick_color_for(r_bit)?;
                if self.used.contains(&res) && self.stays_live_past(b_idx, r_bit, s) {
                    self.mark_active_val(r_bit, c);
                }
            }
        }

        for idx in 0..self.touched_vals.len() {
            let bit = self.touched_vals[idx];
            self.last_use_in_block[bit] = 0;
            self.is_active_val[bit] = false;
        }
        self.touched_vals.clear();
        Ok(())
    }
}
