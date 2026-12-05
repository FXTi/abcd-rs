//! Configuration, hooks, `N21` catch-handler store partitioning (`HandlerStorePlan`),
//! and `N43` protected `TryRegion` span merging for VM-neutral register allocation.

use std::collections::BTreeMap;

use crate::collections::DetHashSet;
use crate::function::ValueDef;
use crate::id::{BlockId, FuncId, InstId, ValueId};
use crate::module::Module;

/// Deterministic value-table ordering mode controlling dense `val_to_bit` assignment.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ValueOrder {
    /// Parameters first, then entry constants, then handler `ExceptionParam`s,
    /// then instruction results in RPO order (matches register-VM lowering).
    #[default]
    ParamsConstsExcsInsts,
    /// Reversed `frame_init_consts` first, then instruction results in RPO order,
    /// then parameters, then used handler `ExceptionParam`s (matches accumulator+register lowering).
    ConstsInstsParamsExcs,
}

/// Configuration and physical register-frame constraints for [`super::DomColorer`].
#[derive(Clone, Debug)]
pub struct ColorConfig<'a> {
    /// Lowest register color available for general allocation (`0..first_alloc_color`
    /// is marked permanently in-use unless explicitly assigned via `precolored`).
    pub first_alloc_color: u16,
    /// Exclusive upper bound on valid register colors (`<= 65,536`). Exceeding
    /// `max_colors` returns [`ColorError::RegisterOverflow`].
    pub max_colors: u32,
    /// Pre-assigned `(value, color)` homes (e.g. entry parameter registers).
    /// Precolored slots are excluded from function-wide handler-phi pinning while
    /// remaining reusable by downstream instructions once the precolored value dies.
    pub precolored: &'a [(ValueId, u16)],
    /// Individual colors inside `0..max_colors` permanently reserved across the
    /// entire function body (never assigned by general coloring or handler-phi pinning).
    pub initial_in_use: &'a [u16],
    /// Contiguous `(start_color, count)` half-open `[start, start + count)` ranges
    /// permanently reserved across the entire function body (e.g. call windows or low scratches).
    pub forbidden_ranges: &'a [(u16, u16)],
    /// Extra `(a, b)` biased copy-coalescing hint pairs in addition to normal
    /// `Phi` arms, `Mov`, and `AllocClosure`.
    pub extra_coalesce_hints: &'a [(ValueId, ValueId)],
    /// When `true`, every handler [`ValueDef::ExceptionParam`] receives a color
    /// even if unused (required when handler entry emits an explicit `Catch rDst`).
    /// When `false`, unused handler `ExceptionParam`s are omitted from coloring.
    pub color_all_exception_params: bool,
    /// When `true`, `entry_consts` are sorted in descending `ValueId` order before
    /// Step-2 materialization; when `false`, RPO encounter order is preserved.
    pub reverse_sort_entry_consts: bool,
    /// When `true`, `ValueDef::Const` discovery scans `func.blocks` in declaration
    /// order; when `false`, scans reachable-first `rpo` order.
    pub scan_consts_in_func_block_order: bool,
    /// Dense bit-assignment order for `all_values`.
    pub value_order: ValueOrder,
    /// When `true`, `func.params` are included in `block_def[0]` whenever entry
    /// block `0` has no incoming normal back-edge.
    pub params_in_entry_block_def: bool,
    /// Controls [`HandlerStorePlan`] classification of `(entry_block, param)`
    /// `N21` write-throughs (`true` = `value_write_through`; `false` = `block_entry_write_through`).
    pub params_inline_in_entry: bool,
}

impl Default for ColorConfig<'_> {
    fn default() -> Self {
        Self {
            first_alloc_color: 0,
            max_colors: 65_536,
            precolored: &[],
            initial_in_use: &[],
            forbidden_ranges: &[],
            extra_coalesce_hints: &[],
            color_all_exception_params: true,
            reverse_sort_entry_consts: false,
            scan_consts_in_func_block_order: false,
            value_order: ValueOrder::ParamsConstsExcsInsts,
            params_in_entry_block_def: true,
            params_inline_in_entry: false,
        }
    }
}

impl<'a> ColorConfig<'a> {
    /// Preset matching pure-register VM lowering (`first_alloc_color`, `max_colors`,
    /// all handler `ExceptionParam`s colored, RPO `entry_consts`).
    #[must_use]
    pub const fn register_vm(first_alloc_color: u16, max_colors: u32) -> Self {
        Self {
            first_alloc_color,
            max_colors,
            precolored: &[],
            initial_in_use: &[],
            forbidden_ranges: &[],
            extra_coalesce_hints: &[],
            color_all_exception_params: true,
            reverse_sort_entry_consts: false,
            scan_consts_in_func_block_order: false,
            value_order: ValueOrder::ParamsConstsExcsInsts,
            params_in_entry_block_def: true,
            params_inline_in_entry: true,
        }
    }

    /// Preset matching accumulator+register VM lowering (`first_alloc_color = 0`,
    /// `max_colors`, precolored parameters, reserved scratch/call windows, and
    /// unused handler `ExceptionParam` omission).
    #[must_use]
    pub const fn accumulator_vm(
        max_colors: u32,
        precolored: &'a [(ValueId, u16)],
        forbidden_ranges: &'a [(u16, u16)],
    ) -> Self {
        Self {
            first_alloc_color: 0,
            max_colors,
            precolored,
            initial_in_use: &[],
            forbidden_ranges,
            extra_coalesce_hints: &[],
            color_all_exception_params: false,
            reverse_sort_entry_consts: true,
            scan_consts_in_func_block_order: true,
            value_order: ValueOrder::ConstsInstsParamsExcs,
            params_in_entry_block_def: false,
            params_inline_in_entry: false,
        }
    }
}

/// Alias for [`ColorConfig`].
pub type RegAllocConfig<'a> = ColorConfig<'a>;

/// Failure modes returned by the shared VM-neutral register allocator.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum ColorError {
    /// Target function is absent from `Module::functions` or owns zero basic blocks.
    #[error("function {0} is missing or has no basic blocks")]
    EmptyFunction(FuncId),
    /// Coloring required at least `needed` register slots, exceeding `max`.
    #[error("register allocation required at least {needed} colors, exceeding limit {max}")]
    RegisterOverflow {
        /// Minimum color count required (`chosen + 1`).
        needed: u32,
        /// Configured upper limit (`ColorConfig::max_colors`).
        max: u32,
    },
}

/// Alias for [`ColorError`].
pub type RegAllocCoreError = ColorError;

/// Optional per-instruction suppression and effective-operand remapping hooks
/// (used by instruction-fusion passes that elide single-use condition ops).
pub trait RegAllocHooks {
    /// Return `true` if `inst_id` is suppressed (not emitted as a standalone instruction).
    #[inline]
    fn skip_inst(&self, _inst_id: InstId) -> bool {
        false
    }

    /// Return `true` if `val` is suppressed and must not participate in
    /// `Op::AllocClosure` mate coalescing or `Op::Phi` `used`-set marking.
    #[inline]
    fn skip_value(&self, _val: ValueId) -> bool {
        false
    }

    /// Visit effective non-suppressed SSA operands read when emitting `inst_id`.
    #[inline]
    fn for_each_effective_operand(
        &self,
        module: &Module,
        inst_id: InstId,
        f: &mut dyn FnMut(ValueId),
    ) {
        if !self.skip_inst(inst_id)
            && let Some(inst) = module.inst(inst_id)
        {
            inst.op.for_each_operand(f);
        }
    }
}

/// Default zero-suppression [`RegAllocHooks`] implementation.
#[derive(Clone, Copy, Debug, Default)]
pub struct DefaultRegAllocHooks;

impl RegAllocHooks for DefaultRegAllocHooks {}

/// Closure adapter implementing [`RegAllocHooks`] from a `Fn(InstId) -> bool`
/// instruction-skip predicate.
#[derive(Clone, Copy, Debug)]
pub struct FnSkipHooks<F>(
    /// Predicate returning `true` for suppressed `InstId`s.
    pub F,
);

impl<F: Fn(InstId) -> bool> RegAllocHooks for FnSkipHooks<F> {
    #[inline]
    fn skip_inst(&self, inst_id: InstId) -> bool {
        (self.0)(inst_id)
    }
}

/// Partitioned `N21` catch-handler phi write-through store schedule.
///
/// Every `(pred_bb, src_val, phi_res)` triple in `handler_phi_stores` is
/// classified either as an **after-definition write-through** (when `src_val` is
/// materialized inside `pred_bb` itself) or as a **block-entry write-through**
/// (emitted at the start of `pred_bb` prior to any throwing instruction).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HandlerStorePlan {
    /// Write-throughs keyed by defining non-phi [`InstId`] (`inst_id -> [(src_val, phi_res)]`),
    /// sorted deterministically (`N20`).
    pub inst_write_through: BTreeMap<InstId, Vec<(ValueId, ValueId)>>,
    /// Write-throughs keyed by `(defining_block, src_val) -> [phi_res]` (covers
    /// non-phi instruction defs in `pred_bb`, `entry_consts` in `entry_block`,
    /// and `func.params` in `entry_block` when `params_inline_in_entry` is `true`).
    pub value_write_through: BTreeMap<(BlockId, ValueId), Vec<ValueId>>,
    /// Block-entry write-throughs keyed by `pred_block -> [(src_val, phi_res)]`
    /// for values defined outside `pred_block` (or by a `Phi` at `pred_block` entry).
    pub block_entry_write_through: BTreeMap<BlockId, Vec<(ValueId, ValueId)>>,
}

impl HandlerStorePlan {
    /// Borrow post-definition `(src_val, phi_res)` write-throughs for `inst_id`.
    #[must_use]
    #[inline]
    pub fn after_inst(&self, inst_id: InstId) -> &[(ValueId, ValueId)] {
        self.inst_write_through
            .get(&inst_id)
            .map_or(&[], Vec::as_slice)
    }

    /// Borrow post-definition `phi_res` targets for `(block, src_val)`.
    #[must_use]
    #[inline]
    pub fn after_def(&self, block: BlockId, src_val: ValueId) -> &[ValueId] {
        self.value_write_through
            .get(&(block, src_val))
            .map_or(&[], Vec::as_slice)
    }

    /// Borrow block-entry `(src_val, phi_res)` write-throughs for `pred_block`.
    #[must_use]
    #[inline]
    pub fn at_block_entry(&self, pred_block: BlockId) -> &[(ValueId, ValueId)] {
        self.block_entry_write_through
            .get(&pred_block)
            .map_or(&[], Vec::as_slice)
    }
}

/// Partition `handler_phi_stores` into post-definition vs block-entry write-throughs
/// using default entry semantics (`params_inline_in_entry = false`).
#[must_use]
pub fn partition_handler_phi_stores(
    module: &Module,
    func_id: FuncId,
    handler_phi_stores: &[(BlockId, ValueId, ValueId)],
) -> HandlerStorePlan {
    partition_handler_phi_stores_with_options(module, func_id, &[], handler_phi_stores, false)
}

/// Partition `handler_phi_stores` into post-definition vs block-entry write-throughs
/// with explicit `entry_consts` and `params_inline_in_entry` control.
#[must_use]
pub fn partition_handler_phi_stores_with_options(
    module: &Module,
    func_id: FuncId,
    entry_consts: &[ValueId],
    handler_phi_stores: &[(BlockId, ValueId, ValueId)],
    params_inline_in_entry: bool,
) -> HandlerStorePlan {
    let mut plan = HandlerStorePlan::default();
    if handler_phi_stores.is_empty() {
        return plan;
    }
    let Some(func) = module.func(func_id) else {
        return plan;
    };
    let Some(entry_bb) = func.entry() else {
        return plan;
    };

    let mut entry_const_set: DetHashSet<ValueId> = DetHashSet::default();
    for &cv in entry_consts {
        entry_const_set.insert(cv);
    }
    let mut param_set: DetHashSet<ValueId> = DetHashSet::default();
    if params_inline_in_entry {
        for &pv in &func.params {
            param_set.insert(pv);
        }
    }

    for &(pred_bb, src_val, phi_res) in handler_phi_stores {
        let mut defining_inst_in_pred: Option<InstId> = None;
        let defined_inline = match module.value(src_val).map(|v| v.def) {
            Some(ValueDef::Inst(iid)) => {
                if let Some(inst) = module.inst(iid)
                    && !inst.op.is_phi()
                    && inst.block == pred_bb
                {
                    defining_inst_in_pred = Some(iid);
                    true
                } else {
                    false
                }
            }
            Some(ValueDef::Const(_)) => {
                pred_bb == entry_bb
                    && (entry_consts.is_empty() || entry_const_set.contains(&src_val))
            }
            Some(ValueDef::Param(_)) => pred_bb == entry_bb && param_set.contains(&src_val),
            None | Some(ValueDef::ExceptionParam(_)) => false,
        };

        if defined_inline {
            if let Some(iid) = defining_inst_in_pred {
                plan.inst_write_through
                    .entry(iid)
                    .or_default()
                    .push((src_val, phi_res));
            }
            plan.value_write_through
                .entry((pred_bb, src_val))
                .or_default()
                .push(phi_res);
        } else {
            plan.block_entry_write_through
                .entry(pred_bb)
                .or_default()
                .push((src_val, phi_res));
        }
    }

    for list in plan.inst_write_through.values_mut() {
        list.sort_unstable();
        list.dedup();
    }
    for list in plan.value_write_through.values_mut() {
        list.sort_unstable();
        list.dedup();
    }
    for list in plan.block_entry_write_through.values_mut() {
        list.sort_unstable();
        list.dedup();
    }
    plan
}

/// Sort non-empty `(start_pc, end_pc)` half-open instruction spans and merge
/// contiguous or overlapping intervals (`start <= prev_end`), skipping empty
/// `start >= end` spans (`N43`, `N20`).
#[must_use]
pub fn merge_pc_spans(spans: &[(u32, u32)]) -> Vec<(u32, u32)> {
    let mut extents: Vec<(u32, u32)> = spans
        .iter()
        .copied()
        .filter(|&(start, end)| start < end)
        .collect();
    if extents.is_empty() {
        return Vec::new();
    }
    extents.sort_unstable();
    let mut runs: Vec<(u32, u32)> = Vec::with_capacity(extents.len());
    for (start, end) in extents {
        match runs.last_mut() {
            Some((_, cur_end)) if start <= *cur_end => {
                *cur_end = (*cur_end).max(end);
            }
            _ => runs.push((start, end)),
        }
    }
    runs
}

/// Resolve each block in `protected` via `span_of`, skipping blocks absent from
/// `span_of` (`None`) or carrying empty spans (`start >= end`), and coalesce
/// contiguous or overlapping `(start_pc, end_pc)` ranges while splitting
/// non-adjacent non-empty spans into separate merged ranges (`N43`, `N20`).
#[must_use]
pub fn merge_try_block_ranges<F>(protected: &[BlockId], mut span_of: F) -> Vec<(u32, u32)>
where
    F: FnMut(BlockId) -> Option<(u32, u32)>,
{
    let raw: Vec<(u32, u32)> = protected.iter().filter_map(|&bb| span_of(bb)).collect();
    merge_pc_spans(&raw)
}
