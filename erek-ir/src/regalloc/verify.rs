//! Soundness verifier for VM-neutral dominance-tree register allocations.

use crate::id::{BlockId, FuncId, ValueId};
use crate::module::Module;

use super::color::{ColorResult, bit_clear, bit_set, bit_test};
use super::types::{ColorConfig, DefaultRegAllocHooks, RegAllocHooks};

/// Soundness violation detected by [`verify_coloring`].
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum ColoringConflict {
    /// An allocatable SSA value was left without a physical register color.
    #[error("value {value} was not assigned a register color")]
    UncoloredValue {
        /// Uncolored SSA value.
        value: ValueId,
    },
    /// A value received a color `>= max_colors` or inside a permanently reserved range.
    #[error("value {value} assigned out-of-bounds or reserved color r{color}")]
    ForbiddenColor {
        /// Offending SSA value.
        value: ValueId,
        /// Assigned color.
        color: u16,
    },
    /// Two simultaneously live used SSA values occupy the same register color.
    #[error(
        "live-range collision in {block} ({context}): {value_a} and {value_b} both occupy r{color}"
    )]
    LiveRangeCollision {
        /// Basic block where the collision was observed.
        block: BlockId,
        /// Program-point phase (`"live_out"`, `"inst_use"`, `"inst_def"`, `"entry_const"`, `"block_start_store"`, `"phi_def"`, `"exc_param"`, `"func_param"`).
        context: &'static str,
        /// Colliding register color.
        color: u16,
        /// First live SSA value.
        value_a: ValueId,
        /// Second live SSA value.
        value_b: ValueId,
    },
}

/// Verify that `result` assigns a valid non-reserved color `< config.max_colors`
/// to every value in `func_id` and that **no two simultaneously live used values**
/// share a register at any program point in any block.
pub fn verify_coloring(
    module: &Module,
    func_id: FuncId,
    result: &ColorResult,
    config: &ColorConfig<'_>,
) -> Result<(), ColoringConflict> {
    verify_coloring_with_hooks(module, func_id, result, config, &DefaultRegAllocHooks)
}

/// [`verify_coloring`] parameterized by custom [`RegAllocHooks`].
pub fn verify_coloring_with_hooks<H: RegAllocHooks>(
    module: &Module,
    func_id: FuncId,
    result: &ColorResult,
    config: &ColorConfig<'_>,
    hooks: &H,
) -> Result<(), ColoringConflict> {
    let Some(func) = module.func(func_id) else {
        return Ok(());
    };
    let snap = &result.liveness;
    let num_vals = snap.all_values.len();
    if num_vals == 0 {
        return Ok(());
    }

    let max_colors = config.max_colors.min(65_536) as usize;
    let mut precolored_pairs: Vec<(ValueId, u16)> = config.precolored.to_vec();
    precolored_pairs.sort_unstable();

    let is_reserved = |val: ValueId, c: u16| -> bool {
        if usize::from(c) >= max_colors {
            return true;
        }
        let is_exact_precolored = precolored_pairs.binary_search(&(val, c)).is_ok();
        if !is_exact_precolored && c < config.first_alloc_color {
            // Note: once a precolored < first_alloc_color value dies, only colors >= first_alloc_color
            // are in the general pool because `0..first_alloc_color` stays in `base_forbidden_colors`.
            return true;
        }
        if config.initial_in_use.contains(&c) {
            return true;
        }
        config
            .forbidden_ranges
            .iter()
            .any(|&(start, len)| c >= start && u32::from(c) < u32::from(start) + u32::from(len))
    };

    let mut val_color = vec![0u16; num_vals];
    let mut is_used_bit = vec![false; num_vals];
    for (bit, &v) in snap.all_values.iter().enumerate() {
        let Some(&c) = result.allocation.get(&v) else {
            return Err(ColoringConflict::UncoloredValue { value: v });
        };
        if is_reserved(v, c) {
            return Err(ColoringConflict::ForbiddenColor { value: v, color: c });
        }
        val_color[bit] = c;
        if snap.used.contains(&v) {
            is_used_bit[bit] = true;
        }
    }

    let val_words = num_vals.div_ceil(64).max(1);
    let mut color_owner: Vec<Option<usize>> = vec![None; 65_536];
    let mut active_colors: Vec<usize> = Vec::with_capacity(64);
    let mut live = vec![0u64; val_words];

    let insert_live = |bb: BlockId,
                       bit: usize,
                       live: &mut [u64],
                       color_owner: &mut [Option<usize>],
                       active_colors: &mut Vec<usize>,
                       ctx: &'static str|
     -> Result<(), ColoringConflict> {
        if !is_used_bit[bit] || bit_test(live, bit) {
            return Ok(());
        }
        bit_set(live, bit);
        let c = usize::from(val_color[bit]);
        if let Some(other_bit) = color_owner[c]
            && other_bit != bit
        {
            return Err(ColoringConflict::LiveRangeCollision {
                block: bb,
                context: ctx,
                color: val_color[bit],
                value_a: snap.all_values[bit],
                value_b: snap.all_values[other_bit],
            });
        }
        color_owner[c] = Some(bit);
        active_colors.push(c);
        Ok(())
    };

    let remove_def = |bb: BlockId,
                      bit: usize,
                      live: &mut [u64],
                      color_owner: &mut [Option<usize>],
                      ctx: &'static str|
     -> Result<(), ColoringConflict> {
        if !is_used_bit[bit] {
            return Ok(());
        }
        let c = usize::from(val_color[bit]);
        if let Some(other_bit) = color_owner[c]
            && other_bit != bit
        {
            return Err(ColoringConflict::LiveRangeCollision {
                block: bb,
                context: ctx,
                color: val_color[bit],
                value_a: snap.all_values[bit],
                value_b: snap.all_values[other_bit],
            });
        }
        if bit_test(live, bit) {
            bit_clear(live, bit);
            color_owner[c] = None;
        }
        Ok(())
    };

    for (b_idx, &bb) in result.rpo.iter().enumerate() {
        let Some(block) = module.block(bb) else {
            continue;
        };
        live.fill(0);
        for &c in &active_colors {
            color_owner[c] = None;
        }
        active_colors.clear();

        for (w_idx, &word) in snap.live_out_bits[b_idx].iter().enumerate() {
            let mut w = word;
            while w != 0 {
                let tz = w.trailing_zeros() as usize;
                let bit = (w_idx << 6) + tz;
                w &= w - 1;
                insert_live(
                    bb,
                    bit,
                    &mut live,
                    &mut color_owner,
                    &mut active_colors,
                    "live_out",
                )?;
            }
        }

        for &iid in block.insts.iter().rev() {
            if hooks.skip_inst(iid) {
                continue;
            }
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            if inst.op.is_phi() {
                continue;
            }
            if let Some(res) = inst.result
                && let Some(&d_bit) = snap.val_to_bit.get(&res)
            {
                remove_def(bb, d_bit, &mut live, &mut color_owner, "inst_def")?;
            }
            let mut operand_err: Option<ColoringConflict> = None;
            hooks.for_each_effective_operand(module, iid, &mut |u| {
                if operand_err.is_none()
                    && let Some(&u_bit) = snap.val_to_bit.get(&u)
                    && let Err(e) = insert_live(
                        bb,
                        u_bit,
                        &mut live,
                        &mut color_owner,
                        &mut active_colors,
                        "inst_use",
                    )
                {
                    operand_err = Some(e);
                }
            });
            if let Some(e) = operand_err {
                return Err(e);
            }
        }

        if b_idx == 0 {
            for &cval in result.entry_consts.iter().rev() {
                if let Some(&c_bit) = snap.val_to_bit.get(&cval) {
                    remove_def(bb, c_bit, &mut live, &mut color_owner, "entry_const")?;
                }
            }
        }

        for &src_bit in &snap.block_start_store_srcs[b_idx] {
            insert_live(
                bb,
                src_bit,
                &mut live,
                &mut color_owner,
                &mut active_colors,
                "block_start_store",
            )?;
        }

        for &iid in &block.insts {
            let Some(inst) = module.inst(iid) else {
                break;
            };
            if !inst.op.is_phi() {
                break;
            }
            if let Some(res) = inst.result
                && let Some(&r_bit) = snap.val_to_bit.get(&res)
            {
                remove_def(bb, r_bit, &mut live, &mut color_owner, "phi_def")?;
            }
        }
        for &exc in &snap.handler_exc_by_block[b_idx] {
            if let Some(&e_bit) = snap.val_to_bit.get(&exc) {
                remove_def(bb, e_bit, &mut live, &mut color_owner, "exc_param")?;
            }
        }
        if b_idx == 0 {
            for &pval in &func.params {
                if let Some(&p_bit) = snap.val_to_bit.get(&pval) {
                    remove_def(bb, p_bit, &mut live, &mut color_owner, "func_param")?;
                }
            }
        }
    }

    Ok(())
}
