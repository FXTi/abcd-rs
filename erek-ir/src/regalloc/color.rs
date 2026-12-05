//! Exception-augmented `[u64]` bitset backward liveness, Boissinot CSSA `N21`
//! catch-handler phi pinning, and iterative Hack–Grund–Goos dominance-tree
//! preorder coloring (`DomColorer`).

use std::collections::BTreeMap;

use crate::cfg::{DomTree, ExceptionHandlerMap, compute_rpo, normal_succs};
use crate::collections::{
    DetHashMap, DetHashSet, det_hash_map_with_capacity, det_hash_set_with_capacity,
};
use crate::function::{EdgeKind, FunctionData, ValueDef};
use crate::id::{BlockId, FuncId, InstId, ValueId};
use crate::module::Module;
use crate::op::Op;

use super::types::{
    ColorConfig, ColorError, DefaultRegAllocHooks, FnSkipHooks, HandlerStorePlan, RegAllocHooks,
    ValueOrder, partition_handler_phi_stores_with_options,
};

#[derive(Clone, Copy)]
enum DomStep {
    Enter(BlockId),
    Exit,
}

#[inline]
pub(super) fn bit_test(words: &[u64], bit: usize) -> bool {
    (words[bit >> 6] & (1u64 << (bit & 63))) != 0
}

#[inline]
pub(super) fn bit_set(words: &mut [u64], bit: usize) {
    words[bit >> 6] |= 1u64 << (bit & 63);
}

#[inline]
pub(super) fn bit_clear(words: &mut [u64], bit: usize) {
    words[bit >> 6] &= !(1u64 << (bit & 63));
}

fn find_lowest_free_color(
    in_use: &[u64],
    min_color: usize,
    max_colors: u32,
) -> Result<u16, ColorError> {
    let limit = max_colors.min(65_536) as usize;
    if min_color >= limit {
        return Err(ColorError::RegisterOverflow {
            needed: (min_color as u32).saturating_add(1),
            max: max_colors,
        });
    }
    let start_word = min_color >> 6;
    let start_bit = min_color & 63;
    if let Some(slice) = in_use.get(start_word..) {
        for (offset, &word) in slice.iter().enumerate() {
            let w_idx = start_word + offset;
            let masked = if offset == 0 && start_bit > 0 {
                word | ((1u64 << start_bit) - 1)
            } else {
                word
            };
            if masked != u64::MAX {
                let bit = (w_idx << 6) + (!masked).trailing_zeros() as usize;
                if bit < limit {
                    return Ok(bit as u16);
                }
                return Err(ColorError::RegisterOverflow {
                    needed: (bit as u32).saturating_add(1),
                    max: max_colors,
                });
            }
        }
    }
    Err(ColorError::RegisterOverflow {
        needed: max_colors.saturating_add(1),
        max: max_colors,
    })
}

/// Collect per-function [`ValueDef::Const`] values referenced by `func_id` in
/// deterministic block/instruction/operand order (`N20`).
#[must_use]
pub fn collect_entry_consts(
    module: &Module,
    func_id: FuncId,
    scan_blocks: &[BlockId],
) -> Vec<ValueId> {
    let Some(func) = module.func(func_id) else {
        return Vec::new();
    };
    let mut out = Vec::with_capacity(func.frame_init_consts.len());
    let mut seen: DetHashSet<ValueId> = det_hash_set_with_capacity(func.frame_init_consts.len());
    for &vid in &func.frame_init_consts {
        if module
            .value(vid)
            .is_some_and(|v| matches!(v.def, ValueDef::Const(_)))
            && seen.insert(vid)
        {
            out.push(vid);
        }
    }
    for &bb in scan_blocks {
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

/// Internal liveness and dense bit-table snapshot retained for [`super::verify_coloring`].
#[derive(Clone, Debug, Default)]
pub(super) struct LivenessSnapshot {
    pub(super) all_values: Vec<ValueId>,
    pub(super) val_to_bit: DetHashMap<ValueId, usize>,
    pub(super) used: DetHashSet<ValueId>,
    pub(super) handler_exc_by_block: Vec<Vec<ValueId>>,
    pub(super) block_start_store_srcs: Vec<Vec<usize>>,
    pub(super) live_out_bits: Vec<Vec<u64>>,
}

/// Complete VM-neutral register allocation and `N21` store-planning output for one function.
#[derive(Clone, Debug)]
pub struct ColorResult {
    /// Reachable-first Reverse Post-Order block sequence (`compute_rpo`).
    pub rpo: Vec<BlockId>,
    /// Assigned register color (`0..max_colors`) for every allocatable [`ValueId`].
    pub allocation: DetHashMap<ValueId, u16>,
    /// Ordered [`ValueDef::Const`] values materialized in the entry block prologue.
    pub entry_consts: Vec<ValueId>,
    /// Normal-edge parallel copies `(pred, succ) -> [(src_val, dst_val)]` in
    /// deterministic `BTreeMap` order (`N20`). Never carries exception edges (`N21`).
    pub phi_copies: BTreeMap<(BlockId, BlockId), Vec<(ValueId, ValueId)>>,
    /// Sorted, deduplicated `N21` `(pred_bb, src_val, phi_res)` write-through stores
    /// for catch-handler [`Op::Phi`]s along [`EdgeKind::Exceptional`] edges.
    pub handler_phi_stores: Vec<(BlockId, ValueId, ValueId)>,
    /// Partitioned post-definition vs block-entry `N21` write-through schedule.
    pub store_plan: HandlerStorePlan,
    /// Minimum register count spanning all assigned colors (`max(chosen + 1)` and `first_alloc_color`).
    pub num_colors_used: u32,
    /// `true` when `phi_copies` is non-empty or same-block `handler_phi_stores`
    /// may form a slot-level cycle/WAR hazard requiring a `copy_temp` register.
    pub needs_copy_temp: bool,
    pub(super) liveness: LivenessSnapshot,
}

impl ColorResult {
    /// Look up the assigned register color of `val`, if present.
    #[must_use]
    #[inline]
    pub fn color_of(&self, val: ValueId) -> Option<u16> {
        self.allocation.get(&val).copied()
    }
}

/// Alias for [`ColorResult`].
pub type RegAllocResult = ColorResult;

/// Iterative Hack–Grund–Goos dominance-tree SSA colorer (`O(1)` call stack,
/// `O(V + E)` memory, zero quadratic interference graph).
pub struct DomColorer;

impl DomColorer {
    /// Allocate registers for `func_id` under `config` with default hooks.
    pub fn allocate(
        module: &Module,
        func_id: FuncId,
        config: &ColorConfig<'_>,
    ) -> Result<ColorResult, ColorError> {
        allocate_registers_with_hooks(module, func_id, config, &DefaultRegAllocHooks)
    }

    /// Allocate registers for `func_id` under `config` and custom [`RegAllocHooks`].
    pub fn allocate_with_hooks<H: RegAllocHooks>(
        module: &Module,
        func_id: FuncId,
        config: &ColorConfig<'_>,
        hooks: &H,
    ) -> Result<ColorResult, ColorError> {
        allocate_registers_with_hooks(module, func_id, config, hooks)
    }
}

/// Allocate registers for `func_id` using default instruction hooks.
pub fn allocate_registers(
    module: &Module,
    func_id: FuncId,
    config: &ColorConfig<'_>,
) -> Result<ColorResult, ColorError> {
    allocate_registers_with_hooks(module, func_id, config, &DefaultRegAllocHooks)
}

/// Allocate registers for `func_id` skipping instructions matched by `skip_inst`.
pub fn allocate_registers_with_skip<F: Fn(InstId) -> bool>(
    module: &Module,
    func_id: FuncId,
    config: &ColorConfig<'_>,
    skip_inst: F,
) -> Result<ColorResult, ColorError> {
    allocate_registers_with_hooks(module, func_id, config, &FnSkipHooks(skip_inst))
}

struct RpoTopology {
    bb_to_idx: DetHashMap<BlockId, usize>,
    is_handler_idx: Vec<bool>,
    handler_exc_by_block: Vec<Vec<ValueId>>,
    handler_exc_ordered: Vec<(BlockId, ValueId)>,
    exc_map: Option<ExceptionHandlerMap>,
    normal_succ_indices: Vec<Vec<usize>>,
    exc_succ_indices: Vec<Vec<usize>>,
    has_normal_pred: Vec<bool>,
}

impl RpoTopology {
    fn build(module: &Module, func: &FunctionData, func_id: FuncId, rpo: &[BlockId]) -> Self {
        let num_blocks = rpo.len();
        let mut bb_to_idx: DetHashMap<BlockId, usize> = det_hash_map_with_capacity(num_blocks);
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

        Self {
            bb_to_idx,
            is_handler_idx,
            handler_exc_by_block,
            handler_exc_ordered,
            exc_map,
            normal_succ_indices,
            exc_succ_indices,
            has_normal_pred,
        }
    }

    #[inline]
    fn is_exc_phi_entry(&self, pred_bb: BlockId, b_idx: usize, kind: EdgeKind) -> bool {
        if kind == EdgeKind::Exceptional {
            return true;
        }
        if !self.is_handler_idx[b_idx] {
            return false;
        }
        if let Some(&pred_idx) = self.bb_to_idx.get(&pred_bb) {
            !self.normal_succ_indices[pred_idx].contains(&b_idx)
                && self.exc_succ_indices[pred_idx].contains(&b_idx)
        } else {
            false
        }
    }

    #[inline]
    fn is_own_exc_param(&self, module: &Module, b_idx: usize, bb: BlockId, v: ValueId) -> bool {
        self.handler_exc_by_block[b_idx].contains(&v)
            || module
                .value(v)
                .is_some_and(|val| val.def == ValueDef::ExceptionParam(bb))
    }
}

fn collect_used_values<H: RegAllocHooks>(
    module: &Module,
    rpo: &[BlockId],
    topo: &RpoTopology,
    hooks: &H,
) -> DetHashSet<ValueId> {
    let mut used: DetHashSet<ValueId> = DetHashSet::default();
    for (b_idx, &bb) in rpo.iter().enumerate() {
        let Some(block) = module.block(bb) else {
            continue;
        };
        for &iid in &block.insts {
            if hooks.skip_inst(iid) {
                continue;
            }
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            if let Op::Phi { entries } = &inst.op {
                for &(edge, v) in entries {
                    if hooks.skip_value(v)
                        || (topo.is_exc_phi_entry(edge.from, b_idx, edge.kind)
                            && topo.is_own_exc_param(module, b_idx, bb, v))
                    {
                        continue;
                    }
                    used.insert(v);
                }
            } else {
                hooks.for_each_effective_operand(module, iid, &mut |v| {
                    used.insert(v);
                });
            }
        }
    }
    used
}

struct ColorableValueInputs<'a> {
    rpo: &'a [BlockId],
    const_values: &'a [ValueId],
    entry_consts: &'a [ValueId],
    handler_exc_ordered: &'a [(BlockId, ValueId)],
    used: Option<&'a DetHashSet<ValueId>>,
    color_all_exception_params: bool,
    value_order: ValueOrder,
}

fn collect_colorable_values_ordered<H: RegAllocHooks>(
    module: &Module,
    func: &FunctionData,
    inp: ColorableValueInputs<'_>,
    hooks: &H,
) -> Vec<ValueId> {
    let mut all_values: Vec<ValueId> = Vec::new();
    let mut in_all: DetHashSet<ValueId> = DetHashSet::default();
    let include_exc = |exc: ValueId| -> bool {
        inp.color_all_exception_params || inp.used.is_some_and(|u| u.contains(&exc))
    };
    match inp.value_order {
        ValueOrder::ParamsConstsExcsInsts => {
            for &p in &func.params {
                if in_all.insert(p) {
                    all_values.push(p);
                }
            }
            for &c in inp.entry_consts {
                if in_all.insert(c) {
                    all_values.push(c);
                }
            }
            for &(_, exc) in inp.handler_exc_ordered {
                if include_exc(exc) && in_all.insert(exc) {
                    all_values.push(exc);
                }
            }
            for &bb in inp.rpo {
                let Some(block) = module.block(bb) else {
                    continue;
                };
                for &iid in &block.insts {
                    if hooks.skip_inst(iid) {
                        continue;
                    }
                    if let Some(res) = module.inst(iid).and_then(|i| i.result)
                        && in_all.insert(res)
                    {
                        all_values.push(res);
                    }
                }
            }
        }
        ValueOrder::ConstsInstsParamsExcs => {
            for &c in inp.const_values.iter().rev() {
                if in_all.insert(c) {
                    all_values.push(c);
                }
            }
            for &bb in inp.rpo {
                let Some(block) = module.block(bb) else {
                    continue;
                };
                for &iid in &block.insts {
                    if hooks.skip_inst(iid) {
                        continue;
                    }
                    if let Some(res) = module.inst(iid).and_then(|i| i.result)
                        && in_all.insert(res)
                    {
                        all_values.push(res);
                    }
                }
            }
            for &p in &func.params {
                if in_all.insert(p) {
                    all_values.push(p);
                }
            }
            for &(_, exc) in inp.handler_exc_ordered {
                if include_exc(exc) && in_all.insert(exc) {
                    all_values.push(exc);
                }
            }
        }
    }
    all_values
}

/// Count distinct colorable SSA values in `func_id` using default zero-suppression hooks.
#[must_use]
pub fn count_colorable_values(
    module: &Module,
    func_id: FuncId,
    rpo: &[BlockId],
    color_all_exception_params: bool,
) -> usize {
    count_colorable_values_with_hooks(
        module,
        func_id,
        rpo,
        color_all_exception_params,
        &DefaultRegAllocHooks,
    )
}

/// Count distinct colorable SSA values in `func_id` (`frame_init_consts` /
/// [`ValueDef::Const`] operands, non-skipped instruction results in `rpo`,
/// `func.params`, and either all or used-only handler [`ValueDef::ExceptionParam`]s),
/// sharing the exact value-collection rules of [`DomColorer`].
#[must_use]
pub fn count_colorable_values_with_hooks<H: RegAllocHooks>(
    module: &Module,
    func_id: FuncId,
    rpo: &[BlockId],
    color_all_exception_params: bool,
    hooks: &H,
) -> usize {
    let Some(func) = module.func(func_id) else {
        return 0;
    };
    if func.blocks.is_empty() || rpo.is_empty() {
        return 0;
    }
    let scan_blocks = if color_all_exception_params {
        rpo
    } else {
        func.blocks.as_slice()
    };
    let const_values = collect_entry_consts(module, func_id, scan_blocks);
    if func.try_regions.is_empty() {
        return collect_colorable_values_ordered(
            module,
            func,
            ColorableValueInputs {
                rpo,
                const_values: &const_values,
                entry_consts: &const_values,
                handler_exc_ordered: &[],
                used: None,
                color_all_exception_params,
                value_order: ValueOrder::ConstsInstsParamsExcs,
            },
            hooks,
        )
        .len();
    }
    if color_all_exception_params {
        let mut handler_exc_ordered: Vec<(BlockId, ValueId)> = Vec::new();
        for region in &func.try_regions {
            for catch in &region.catches {
                let pair = (catch.handler, catch.exception);
                if !handler_exc_ordered.contains(&pair) {
                    handler_exc_ordered.push(pair);
                }
            }
        }
        return collect_colorable_values_ordered(
            module,
            func,
            ColorableValueInputs {
                rpo,
                const_values: &const_values,
                entry_consts: &const_values,
                handler_exc_ordered: &handler_exc_ordered,
                used: None,
                color_all_exception_params: true,
                value_order: ValueOrder::ConstsInstsParamsExcs,
            },
            hooks,
        )
        .len();
    }

    let topo = RpoTopology::build(module, func, func_id, rpo);
    let used = collect_used_values(module, rpo, &topo, hooks);
    collect_colorable_values_ordered(
        module,
        func,
        ColorableValueInputs {
            rpo,
            const_values: &const_values,
            entry_consts: &const_values,
            handler_exc_ordered: &topo.handler_exc_ordered,
            used: Some(&used),
            color_all_exception_params: false,
            value_order: ValueOrder::ConstsInstsParamsExcs,
        },
        hooks,
    )
    .len()
}

/// Allocate registers for `func_id` under `config` and custom [`RegAllocHooks`].
pub fn allocate_registers_with_hooks<H: RegAllocHooks>(
    module: &Module,
    func_id: FuncId,
    config: &ColorConfig<'_>,
    hooks: &H,
) -> Result<ColorResult, ColorError> {
    let func = module
        .func(func_id)
        .ok_or(ColorError::EmptyFunction(func_id))?;
    if func.blocks.is_empty() {
        if func.is_external {
            return Ok(ColorResult {
                rpo: Vec::new(),
                allocation: DetHashMap::default(),
                entry_consts: Vec::new(),
                phi_copies: BTreeMap::new(),
                handler_phi_stores: Vec::new(),
                store_plan: HandlerStorePlan::default(),
                num_colors_used: u32::from(config.first_alloc_color),
                needs_copy_temp: false,
                liveness: LivenessSnapshot::default(),
            });
        }
        return Err(ColorError::EmptyFunction(func_id));
    }

    let rpo = compute_rpo(module, func_id);
    let num_blocks = rpo.len();
    if num_blocks == 0 {
        return Err(ColorError::EmptyFunction(func_id));
    }

    let topo = RpoTopology::build(module, func, func_id, &rpo);
    let used = collect_used_values(module, &rpo, &topo, hooks);
    let RpoTopology {
        bb_to_idx,
        is_handler_idx,
        handler_exc_by_block,
        handler_exc_ordered,
        exc_map,
        normal_succ_indices,
        exc_succ_indices,
        has_normal_pred,
    } = topo;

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

    let scan_blocks = if config.scan_consts_in_func_block_order {
        func.blocks.as_slice()
    } else {
        rpo.as_slice()
    };
    let const_values = collect_entry_consts(module, func_id, scan_blocks);
    let mut entry_consts = const_values.clone();
    if config.reverse_sort_entry_consts {
        entry_consts.sort_unstable_by(|a, b| b.cmp(a));
    }

    let all_values = collect_colorable_values_ordered(
        module,
        func,
        ColorableValueInputs {
            rpo: &rpo,
            const_values: &const_values,
            entry_consts: &entry_consts,
            handler_exc_ordered: &handler_exc_ordered,
            used: Some(&used),
            color_all_exception_params: config.color_all_exception_params,
            value_order: config.value_order,
        },
        hooks,
    );

    if all_values.is_empty() {
        return Ok(ColorResult {
            rpo,
            allocation: DetHashMap::default(),
            entry_consts,
            phi_copies: BTreeMap::new(),
            handler_phi_stores: Vec::new(),
            store_plan: HandlerStorePlan::default(),
            num_colors_used: u32::from(config.first_alloc_color),
            needs_copy_temp: false,
            liveness: LivenessSnapshot::default(),
        });
    }

    let num_vals = all_values.len();
    let mut val_to_bit: DetHashMap<ValueId, usize> = det_hash_map_with_capacity(num_vals);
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
    for &c in &const_values {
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
            if hooks.skip_inst(iid) {
                continue;
            }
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

    // Boissinot CSSA handler-phi isolation (`N21`).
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
            if config.params_in_entry_block_def && !has_normal_pred[0] {
                for &p in &func.params {
                    if let Some(&bit) = val_to_bit.get(&p) {
                        bit_set(&mut block_def[0], bit);
                    }
                }
            }
            for &c in &const_values {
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
            hooks.for_each_effective_operand(module, iid, &mut |val| {
                if let Some(&bit) = val_to_bit.get(&val)
                    && !bit_test(&block_def[b_idx], bit)
                {
                    bit_set(&mut block_use[b_idx], bit);
                }
            });
            if !hooks.skip_inst(iid)
                && let Some(res) = node.result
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

    // Biased coalescing mate hints (`Phi` normal operands, `Mov`, `AllocClosure`, + extra hints).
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
            if hooks.skip_inst(iid) {
                continue;
            }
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
                Op::Mov { src } => {
                    if let Some(&src_bit) = val_to_bit.get(src) {
                        add_mate_hint(res_bit, src_bit);
                    }
                }
                Op::AllocClosure { func: src } if !hooks.skip_value(*src) => {
                    if let Some(&src_bit) = val_to_bit.get(src) {
                        add_mate_hint(res_bit, src_bit);
                    }
                }
                _ => {}
            }
        }
    }
    for &(va, vb) in config.extra_coalesce_hints {
        if let (Some(&ab), Some(&bb)) = (val_to_bit.get(&va), val_to_bit.get(&vb)) {
            add_mate_hint(ab, bb);
        }
    }

    let color_words = 65_536usize.div_ceil(64);
    let mut base_forbidden_colors = vec![0u64; color_words];
    let first_alloc = usize::from(config.first_alloc_color);
    for c in 0..first_alloc.min(65_536) {
        bit_set(&mut base_forbidden_colors, c);
    }
    for c in (config.max_colors.min(65_536) as usize)..65_536 {
        bit_set(&mut base_forbidden_colors, c);
    }
    for &c in config.initial_in_use {
        bit_set(&mut base_forbidden_colors, usize::from(c));
    }
    for &(start, len) in config.forbidden_ranges {
        let end = u32::from(start).saturating_add(u32::from(len)).min(65_536) as usize;
        for c in usize::from(start)..end {
            bit_set(&mut base_forbidden_colors, c);
        }
    }

    let mut val_color: Vec<Option<u16>> = vec![None; num_vals];
    let mut max_reg_plus_one: u32 = u32::from(config.first_alloc_color);

    let mut pin_forbidden = base_forbidden_colors.clone();
    for &(val, r) in config.precolored {
        if u32::from(r) >= config.max_colors {
            return Err(ColorError::RegisterOverflow {
                needed: u32::from(r) + 1,
                max: config.max_colors,
            });
        }
        if let Some(&bit) = val_to_bit.get(&val)
            && val_color[bit].is_none()
        {
            val_color[bit] = Some(r);
            bit_set(&mut pin_forbidden, usize::from(r));
            max_reg_plus_one = max_reg_plus_one.max(u32::from(r) + 1);
        }
    }

    for bit in 0..num_vals {
        if !is_pinned_handler_phi[bit] || val_color[bit].is_some() {
            continue;
        }
        let slot = find_lowest_free_color(&pin_forbidden, first_alloc, config.max_colors)?;
        val_color[bit] = Some(slot);
        bit_set(&mut pin_forbidden, usize::from(slot));
        bit_set(&mut base_forbidden_colors, usize::from(slot));
        max_reg_plus_one = max_reg_plus_one.max(u32::from(slot) + 1);
    }

    let dom = match &exc_map {
        Some(em) => DomTree::compute_augmented_with_map(module, func_id, em),
        None => DomTree::compute_augmented(module, func_id),
    };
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
                        let slot =
                            find_lowest_free_color(&pin_forbidden, first_alloc, config.max_colors)?;
                        val_color[bit] = Some(slot);
                        bit_set(&mut pin_forbidden, usize::from(slot));
                        bit_set(&mut base_forbidden_colors, usize::from(slot));
                        max_reg_plus_one = max_reg_plus_one.max(u32::from(slot) + 1);
                    }
                }
            }
        }
    }

    let mut worker = DomColorWorker {
        module,
        hooks,
        first_alloc_color: first_alloc,
        max_colors: config.max_colors,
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
        inst_release_bits: Vec::with_capacity(8),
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
                    let undo_mark = worker.undo_log.len();
                    worker.color_block(b_idx, bb)?;
                    worker.unwind_to(undo_mark);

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
            let undo_mark = worker.undo_log.len();
            worker.color_block(b_idx, bb)?;
            worker.unwind_to(undo_mark);
        }
    }

    for slot in &mut val_color {
        if slot.is_none() {
            let reg =
                find_lowest_free_color(&base_forbidden_colors, first_alloc, config.max_colors)?;
            *slot = Some(reg);
            max_reg_plus_one = max_reg_plus_one.max(u32::from(reg) + 1);
        }
    }

    let mut allocation: DetHashMap<ValueId, u16> = det_hash_map_with_capacity(num_vals);
    for (bit, &val) in all_values.iter().enumerate() {
        let reg = val_color[bit].ok_or(ColorError::RegisterOverflow {
            needed: config.max_colors.saturating_add(1),
            max: config.max_colors,
        })?;
        allocation.insert(val, reg);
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
            let dst_reg = allocation.get(&dst_val).copied();
            for &(edge, src_val) in entries {
                if is_exc_phi_entry(edge.from, b_idx, edge.kind) {
                    continue;
                }
                if !bb_to_idx.contains_key(&edge.from) {
                    continue;
                }
                let src_reg = allocation.get(&src_val).copied();
                if src_reg != dst_reg {
                    phi_copies
                        .entry((edge.from, bb))
                        .or_default()
                        .push((src_val, dst_val));
                }
            }
        }
    }

    let handler_store_cycle_possible =
        handler_phi_stores
            .iter()
            .enumerate()
            .any(|(i, &(p1, s1, d1))| {
                let s1_slot = allocation.get(&s1);
                let d1_slot = allocation.get(&d1);
                handler_phi_stores[i + 1..].iter().any(|&(p2, s2, d2)| {
                    p1 == p2 && (allocation.get(&s2) == d1_slot || allocation.get(&d2) == s1_slot)
                })
            });
    let needs_copy_temp =
        phi_copies.values().any(|copies| !copies.is_empty()) || handler_store_cycle_possible;

    let store_plan = partition_handler_phi_stores_with_options(
        module,
        func_id,
        &entry_consts,
        &handler_phi_stores,
        config.params_inline_in_entry,
    );

    Ok(ColorResult {
        rpo,
        allocation,
        entry_consts,
        phi_copies,
        handler_phi_stores,
        store_plan,
        num_colors_used: max_reg_plus_one,
        needs_copy_temp,
        liveness: LivenessSnapshot {
            all_values,
            val_to_bit,
            used,
            handler_exc_by_block,
            block_start_store_srcs,
            live_out_bits,
        },
    })
}

struct DomColorWorker<'a, H: RegAllocHooks> {
    module: &'a Module,
    hooks: &'a H,
    first_alloc_color: usize,
    max_colors: u32,
    entry_consts: &'a [ValueId],
    func_params: &'a [ValueId],
    handler_exc_by_block: &'a [Vec<ValueId>],
    block_start_store_srcs: &'a [Vec<usize>],
    used: &'a DetHashSet<ValueId>,
    val_to_bit: &'a DetHashMap<ValueId, usize>,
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
    inst_release_bits: Vec<usize>,
    hint_candidates: Vec<u16>,
    val_color: &'a mut [Option<u16>],
    max_reg_plus_one: &'a mut u32,
}

impl<H: RegAllocHooks> DomColorWorker<'_, H> {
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

    fn pick_color_for(&mut self, d_bit: usize) -> Result<u16, ColorError> {
        if let Some(existing) = self.val_color[d_bit] {
            return Ok(existing);
        }
        self.hint_candidates.clear();
        for &mate_bit in &self.copy_mate_hints[d_bit] {
            if let Some(c) = self.val_color[mate_bit]
                && u32::from(c) < self.max_colors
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
            find_lowest_free_color(&self.in_use, self.first_alloc_color, self.max_colors)?
        };
        self.val_color[d_bit] = Some(chosen);
        let next_reg = u32::from(chosen) + 1;
        if next_reg > *self.max_reg_plus_one {
            *self.max_reg_plus_one = next_reg;
        }
        Ok(chosen)
    }

    fn color_block(&mut self, b_idx: usize, bb: BlockId) -> Result<(), ColorError> {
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
            if self.hooks.skip_inst(iid) {
                continue;
            }
            let Some(inst) = self.module.inst(iid) else {
                continue;
            };
            if inst.op.is_phi() {
                continue;
            }
            let cur_step = step;
            step += 1;
            let module = self.module;
            let hooks = self.hooks;
            let val_to_bit = self.val_to_bit;
            hooks.for_each_effective_operand(module, iid, &mut |v| {
                if let Some(&u_bit) = val_to_bit.get(&v) {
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
            if self.hooks.skip_inst(iid) {
                continue;
            }
            let Some(inst) = self.module.inst(iid) else {
                continue;
            };
            if inst.op.is_phi() {
                continue;
            }
            let s = cur_step;
            cur_step += 1;

            let module = self.module;
            let hooks = self.hooks;
            let val_to_bit = self.val_to_bit;
            let last_use = &self.last_use_in_block;
            let live_out = &self.live_out_bits[b_idx];
            let release_buf = &mut self.inst_release_bits;
            release_buf.clear();
            hooks.for_each_effective_operand(module, iid, &mut |v| {
                if let Some(&u_bit) = val_to_bit.get(&v)
                    && last_use[u_bit] == s
                    && !bit_test(live_out, u_bit)
                {
                    release_buf.push(u_bit);
                }
            });
            for r_idx in 0..self.inst_release_bits.len() {
                let u_bit = self.inst_release_bits[r_idx];
                self.release_active_val(u_bit);
            }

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
