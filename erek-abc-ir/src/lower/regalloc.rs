//! Panda `.abc` register allocation wrapper around [`erek_ir::regalloc`]
//! (`design/ir.md` §5, `design/decisions.md` `ADR-03`, `ADR-04`, `D7 = B`).
//!
//! Core exception-augmented `[u64]` bitset liveness, Boissinot CSSA `N21`
//! catch-handler phi pinning, Hack–Grund–Goos iterative `DomTree` preorder
//! coloring, and debug soundness verification live in [`erek_ir::regalloc`]
//! ([`ColorConfig::accumulator_vm`], [`allocate_registers_with_hooks`],
//! [`allocate_registers_with_skip`], [`verify_coloring_with_hooks`]).
//!
//! This module owns the Panda `.abc`-specific frame ABI layout and fusion hooks:
//! - Pre-coloring function parameters (`param_base .. param_base + param_count`);
//! - Reserving consecutive `*range` call argument windows (`<= 255`, `S2` / `N4`);
//! - Reserving `v0..v255` low operand/accumulator routing scratches in
//!   high-register mode (`>= 256` virtual registers);
//! - Reserving the post-coloring `copy_temp` slot (`< TEMP_REG_BASE`) when
//!   normal-edge `phi_copies` or same-block `handler_phi_stores` require
//!   slot-level parallel-copy sequentialization;
//! - Adapting [`Suppression`] (including fused `JumpEqz`/`JumpNez` condition
//!   operand unwrapping) onto [`RegAllocHooks`].

use std::collections::HashMap;

use erek_ir::cfg::compute_rpo as ir_compute_rpo;
#[cfg(debug_assertions)]
use erek_ir::regalloc::verify_coloring_with_hooks;
use erek_ir::regalloc::{
    ColorConfig, ColorError, HandlerStorePlan, RegAllocHooks, allocate_registers_with_hooks,
    allocate_registers_with_skip, collect_entry_consts, count_colorable_values_with_hooks,
};
use erek_ir::{BlockId, CallKind, FuncId, InstId, Module, Op, UnOp, ValueDef, ValueId};

use crate::lower::fusion::Suppression;

/// The result of register allocation for a function.
#[derive(Debug, Default)]
pub struct RegAlloc {
    /// Value → allocated register home. Every value lives in a register;
    /// the accumulator is a physical emission-time resource tracked by
    /// isel (acc-as-cache, B4), never a coloring class.
    pub allocation: HashMap<ValueId, RegSlot>,
    /// Parallel copies for phi elimination on `EdgeKind::Normal` edges.
    /// Key: `(predecessor, successor)`. Value: `(src, dst)` copies.
    /// Never carries exception-edge copies (`N21`).
    pub phi_copies: HashMap<(BlockId, BlockId), Vec<(ValueId, ValueId)>>,
    /// `N21` write-through stores for handler-block phis along
    /// `EdgeKind::Exceptional` edges, as `(pred, incoming value, phi result)`
    /// triples sorted deterministically.
    pub handler_phi_stores: Vec<(BlockId, ValueId, ValueId)>,
    /// Partitioned post-definition vs block-entry `N21` write-through schedule
    /// produced directly by [`erek_ir::regalloc`] (`ColorResult::store_plan`).
    pub store_plan: HandlerStorePlan,
    /// Total registers used, including the reserved `copy_temp` register
    /// when present.
    pub num_regs: u16,
    /// Reserved real register for breaking slot-level copy cycles in layout
    /// and same-block handler-phi store cycles in isel.
    pub copy_temp: Option<RegSlot>,
    /// Base of the reserved consecutive range-call argument window (`<= 255`).
    pub call_window_base: Option<u16>,
    /// Base of the [`LOW_SCRATCH_COUNT`] consecutive reserved low (`<= 255`)
    /// scratch registers in high-register mode.
    pub low_scratch_base: Option<u16>,
}

/// Number of low scratch registers reserved in high-register mode for
/// routing register OPERANDS of one instruction (`definegettersetterbyvalue`,
/// `callthis3`).
pub const LOW_OPERAND_SCRATCHES: u16 = 4;

/// Total size of the reserved low scratch block: operand scratches plus one
/// acc-routing scratch at index [`LOW_OPERAND_SCRATCHES`].
pub const LOW_SCRATCH_COUNT: u16 = LOW_OPERAND_SCRATCHES + 1;

/// Register allocation failure modes.
#[derive(Debug, thiserror::Error)]
pub enum RegAllocError {
    /// The function requires more registers than the frame can hold.
    #[error("function requires more than 65535 registers")]
    RegisterOverflow,
    /// The range-call window cannot start low enough.
    #[error(
        "range-call argument window needs a start register <= 255 (u8 in every vendored \
         callrange form, narrow and wide), but the parameter/scratch area already extends past it"
    )]
    WindowBaseOverflow,
    /// A same-slot result/incoming handler-phi pair interferes.
    #[error(
        "a catch-handler phi has a same-slot result/incoming pair that interferes — SSA \
         coloring never assigns one slot to an interfering pair, so this is inconsistent \
         (hand-crafted) input"
    )]
    HandlerPhiSlotConflict,
    /// A handler-phi result or incoming value was never colored.
    #[error("a catch-handler phi result or one of its incoming values was never colored")]
    HandlerPhiUncoalesced,
}

/// Where a value lives after allocation (`ADR-03` / `B4`: virtual register home).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RegSlot {
    /// A virtual register home.
    Reg(u16),
}

/// Ceiling for allocated (and reserved) registers. Slots at or above this
/// base are outside the declared frame; nothing may be assigned there.
pub const TEMP_REG_BASE: u16 = 0xfff0;

/// Compute reachable-first reverse post-order block sequence via `erek_ir::cfg`.
pub fn compute_rpo(module: &Module, func_id: FuncId) -> Vec<BlockId> {
    ir_compute_rpo(module, func_id)
}

/// Per-function frame-initial constant values (`ValueDef::Const`, #30).
pub fn frame_init_consts(module: &Module, func_id: FuncId) -> Vec<ValueId> {
    let Some(func) = module.func(func_id) else {
        return Vec::new();
    };
    collect_entry_consts(module, func_id, &func.blocks)
}

/// [`RegAllocHooks`] adapter over Panda emission [`Suppression`]: skips fused
/// expansion instructions/values and unwraps fused single-use `JumpEqz`/`JumpNez`
/// operands at their consuming `CondBranch`.
struct SuppressionHooks<'a>(&'a Suppression);

impl RegAllocHooks for SuppressionHooks<'_> {
    #[inline]
    fn skip_inst(&self, inst_id: InstId) -> bool {
        self.0.insts.contains(&inst_id)
    }

    #[inline]
    fn skip_value(&self, val: ValueId) -> bool {
        self.0.values.contains(&val)
    }

    #[inline]
    fn for_each_effective_operand(
        &self,
        module: &Module,
        inst_id: InstId,
        f: &mut dyn FnMut(ValueId),
    ) {
        if self.0.insts.contains(&inst_id) {
            return;
        }
        let Some(inst) = module.inst(inst_id) else {
            return;
        };
        inst.op.for_each_operand(|v| {
            if self.0.values.contains(&v) {
                if let Some(ValueDef::Inst(def_iid)) = module.value(v).map(|val| val.def)
                    && let Some(Op::UnaryOp {
                        op: UnOp::JumpEqz | UnOp::JumpNez,
                        operand,
                    }) = module.inst(def_iid).map(|i| &i.op)
                    && !self.0.values.contains(operand)
                {
                    f(*operand);
                }
            } else {
                f(v);
            }
        });
    }
}

/// Allocate registers for a function using Hack–Grund–Goos dominance-tree SSA
/// coloring and Boissinot CSSA isolation via [`erek_ir::regalloc`].
pub fn allocate(
    module: &Module,
    func_id: FuncId,
    suppression: &Suppression,
) -> Result<RegAlloc, RegAllocError> {
    allocate_with_options(
        module,
        func_id,
        suppression,
        crate::lower::LowerOptions::default(),
    )
}

/// [`allocate`] with explicit [`crate::lower::LowerOptions`].
pub fn allocate_with_options(
    module: &Module,
    func_id: FuncId,
    suppression: &Suppression,
    _options: crate::lower::LowerOptions,
) -> Result<RegAlloc, RegAllocError> {
    let Some(func) = module.func(func_id) else {
        return Ok(empty_regalloc());
    };
    let rpo = compute_rpo(module, func_id);
    if rpo.is_empty() {
        return Ok(empty_regalloc());
    }

    let hooks = SuppressionHooks(suppression);
    let n_values = count_colorable_values_with_hooks(module, func_id, &rpo, false, &hooks) as u64;
    if n_values == 0 {
        return Ok(empty_regalloc());
    }

    // S2 / N4 / R3-M7: Reserve call window and low scratch registers up front.
    let window = range_call_window_size(module, &rpo) as u64;
    let param_count = func.params.len() as u64;
    let low_mode_fits = param_count + window + n_values < 256;
    let low_scratches = if low_mode_fits {
        0
    } else {
        LOW_SCRATCH_COUNT as u64
    };

    let params_at_bottom =
        param_count + low_scratches <= 256 && (window == 0 || param_count + low_scratches <= 255);

    let (param_base, reserved_start, reserved_len, window_base, low_scratch_base) =
        if params_at_bottom {
            let wb = param_count + low_scratches;
            if window > 0 && wb + window > u64::from(u16::MAX) {
                return Err(RegAllocError::RegisterOverflow);
            }
            (
                0u16,
                param_count as u16,
                (low_scratches + window) as u16,
                wb as u16,
                (low_scratches > 0).then_some(param_count as u16),
            )
        } else {
            let wb = low_scratches;
            if window > 0 && wb + window > u64::from(u16::MAX) {
                return Err(RegAllocError::RegisterOverflow);
            }
            let res_len = low_scratches + window;
            if res_len + param_count > u64::from(TEMP_REG_BASE) {
                return Err(RegAllocError::RegisterOverflow);
            }
            (
                res_len as u16,
                0u16,
                res_len as u16,
                wb as u16,
                (low_scratches > 0).then_some(0u16),
            )
        };

    let mut precolored: Vec<(ValueId, u16)> = Vec::with_capacity(func.params.len());
    for (i, &val) in func.params.iter().enumerate() {
        let r_u32 = u32::from(param_base) + i as u32;
        if r_u32 >= u32::from(TEMP_REG_BASE) {
            return Err(RegAllocError::RegisterOverflow);
        }
        precolored.push((val, r_u32 as u16));
    }

    let forbidden_buf = [(reserved_start, reserved_len)];
    let forbidden_ranges: &[(u16, u16)] = if reserved_len > 0 {
        &forbidden_buf
    } else {
        &[]
    };
    let config =
        ColorConfig::accumulator_vm(u32::from(TEMP_REG_BASE), &precolored, forbidden_ranges);

    let colored = if suppression.values.is_empty() {
        allocate_registers_with_skip(module, func_id, &config, |iid| {
            suppression.insts.contains(&iid)
        })
    } else {
        allocate_registers_with_hooks(module, func_id, &config, &hooks)
    }
    .map_err(|e| match e {
        ColorError::EmptyFunction(_) | ColorError::RegisterOverflow { .. } => {
            RegAllocError::RegisterOverflow
        }
    })?;

    #[cfg(debug_assertions)]
    debug_assert_eq!(
        verify_coloring_with_hooks(module, func_id, &colored, &config, &hooks),
        Ok(())
    );

    let allocation: HashMap<ValueId, RegSlot> = colored
        .allocation
        .into_iter()
        .map(|(val, reg)| (val, RegSlot::Reg(reg)))
        .collect();
    let phi_copies: HashMap<(BlockId, BlockId), Vec<(ValueId, ValueId)>> =
        colored.phi_copies.into_iter().collect();

    let min_param_end = if func.params.is_empty() {
        0
    } else {
        param_base + func.params.len() as u16
    };
    let mut num_regs = (colored.num_colors_used as u16)
        .max(reserved_start + reserved_len)
        .max(min_param_end);

    let copy_temp = if colored.needs_copy_temp {
        let temp = num_regs;
        if temp >= TEMP_REG_BASE {
            return Err(RegAllocError::RegisterOverflow);
        }
        num_regs += 1;
        Some(RegSlot::Reg(temp))
    } else {
        None
    };

    Ok(RegAlloc {
        allocation,
        phi_copies,
        handler_phi_stores: colored.handler_phi_stores,
        store_plan: colored.store_plan,
        num_regs,
        copy_temp,
        call_window_base: (window > 0).then_some(window_base),
        low_scratch_base,
    })
}

fn empty_regalloc() -> RegAlloc {
    RegAlloc::default()
}

/// Largest operand count among the function's range-form instructions (`S2` / `N4`).
fn range_call_window_size(module: &Module, rpo: &[BlockId]) -> usize {
    let mut window = 0usize;
    for &bb in rpo {
        let Some(block) = module.block(bb) else {
            continue;
        };
        for &inst_id in &block.insts {
            let Some(inst) = module.inst(inst_id) else {
                continue;
            };
            match &inst.op {
                Op::Call {
                    kind, this, args, ..
                } => {
                    let range_argc = match kind {
                        CallKind::Dynamic | CallKind::Direct if this.is_none() => {
                            (args.len() > 3).then_some(args.len())
                        }
                        CallKind::Dynamic | CallKind::Direct => {
                            (args.len() + 1 > 4).then_some(args.len() + 1)
                        }
                        CallKind::Super | CallKind::SuperArrow => Some(args.len()),
                        CallKind::New => Some(args.len() + 1),
                        CallKind::Apply
                        | CallKind::SuperSpread
                        | CallKind::SuperForwardAllArgs
                        | CallKind::NewSpread
                        | CallKind::ClassInit => None,
                    };
                    if let Some(argc) = range_argc {
                        window = window.max(argc);
                    }
                }
                Op::CreateObjectWithExcludedKeys { keys, .. } => {
                    window = window.max(keys.len().max(1));
                }
                _ => {}
            }
        }
    }
    window
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower::lower_function;
    use erek_abc::isa::Bytecode;
    use erek_ir::{
        BinOp, Block, Catch, ClassData, ClassId, Const, Edge, EdgeKind, FunctionData, FunctionKind,
        Inst, TryRegion, Ty, Value,
    };

    fn mk_module_and_func() -> (Module, FuncId) {
        let mut m = Module::new();
        let desc = m.sym.intern("Ltest;");
        m.classes.push(ClassData::new(desc, desc));
        let fname = m.sym.intern("f");
        let fid = FuncId::new(0);
        m.functions.push(FunctionData::new(
            ClassId::new(0),
            fname,
            FunctionKind::Function,
        ));
        (m, fid)
    }

    fn push_block(m: &mut Module, fid: FuncId) -> BlockId {
        let bb = BlockId::new(m.blocks.len() as u32);
        m.blocks.push(Block::default());
        m.functions[fid.index()].blocks.push(bb);
        bb
    }

    fn emit_val(m: &mut Module, bb: BlockId, op: Op) -> ValueId {
        let vid = ValueId::new(m.values.len() as u32);
        let iid = InstId::new(m.insts.len() as u32);
        m.values.push(Value {
            def: ValueDef::Inst(iid),
            ty: Ty::Any,
        });
        m.insts.push(Inst {
            op,
            result: Some(vid),
            block: bb,
            loc: None,
        });
        m.blocks[bb.index()].insts.push(iid);
        vid
    }

    fn emit_void(m: &mut Module, bb: BlockId, op: Op) {
        let iid = InstId::new(m.insts.len() as u32);
        m.insts.push(Inst {
            op,
            result: None,
            block: bb,
            loc: None,
        });
        m.blocks[bb.index()].insts.push(iid);
    }

    /// Mixed `Normal + Exceptional` catch-handler `Phi` regression:
    /// When a protected block `try_bb` has BOTH an `EdgeKind::Exceptional` edge
    /// to `handler` (`v_exc = 10` before throwing op, then `v_norm = 20` on the
    /// normal path) AND an `EdgeKind::Normal` edge (`CondBranch` -> `handler` or `exit`),
    /// the `Normal` edge MUST copy `v_norm` on the `Normal -> handler` trampoline
    /// without overwriting `slot(p)` inside `try_bb`, while the `Exceptional` edge
    /// has ZERO copies and observes `v_exc = 10` if `try_bb` throws!
    #[test]
    fn mixed_normal_and_exceptional_handler_phi_preserves_both_paths() {
        let (mut m, fid) = mk_module_and_func();
        let entry = push_block(&mut m, fid);
        let exit = push_block(&mut m, fid);
        let handler = push_block(&mut m, fid);

        let p_cond = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::Param(0),
            ty: Ty::Any,
        });
        m.functions[0].params.push(p_cond);

        let exc_val = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::ExceptionParam(handler),
            ty: Ty::Any,
        });

        let c10 = m.consts.intern(Const::number(10.0));
        let c20 = m.consts.intern(Const::number(20.0));
        let v_exc = emit_val(&mut m, entry, Op::LoadConst(c10));
        let v_norm = emit_val(&mut m, entry, Op::LoadConst(c20));
        // Potentially throwing call/add between v_exc/v_norm and normal branch!
        let _sum = emit_val(
            &mut m,
            entry,
            Op::BinaryOp {
                op: BinOp::Add,
                lhs: v_exc,
                rhs: v_norm,
            },
        );
        emit_void(
            &mut m,
            entry,
            Op::CondBranch {
                cond: p_cond,
                true_dest: handler,
                false_dest: exit,
            },
        );

        m.blocks[exit.index()].preds.push(Edge {
            from: entry,
            kind: EdgeKind::Normal,
        });
        emit_void(&mut m, exit, Op::Return { value: Some(v_exc) });

        m.blocks[handler.index()].preds.push(Edge {
            from: entry,
            kind: EdgeKind::Exceptional,
        });
        m.blocks[handler.index()].preds.push(Edge {
            from: entry,
            kind: EdgeKind::Normal,
        });
        let phi = emit_val(
            &mut m,
            handler,
            Op::Phi {
                entries: vec![
                    (
                        Edge {
                            from: entry,
                            kind: EdgeKind::Exceptional,
                        },
                        v_exc,
                    ),
                    (
                        Edge {
                            from: entry,
                            kind: EdgeKind::Normal,
                        },
                        v_norm,
                    ),
                ],
            },
        );
        let res = emit_val(
            &mut m,
            handler,
            Op::BinaryOp {
                op: BinOp::Add,
                lhs: phi,
                rhs: exc_val,
            },
        );
        emit_void(&mut m, handler, Op::Return { value: Some(res) });

        m.functions[0].try_regions.push(TryRegion {
            protected: vec![entry],
            catches: vec![Catch {
                handler,
                exception: exc_val,
                type_class: None,
            }],
        });

        let sup = crate::lower::fusion::analyze(&m, &m.functions[0].blocks);
        let alloc = allocate(&m, fid, &sup).expect("mixed handler phi must allocate");

        // `Exceptional` input `v_exc` writes through via `handler_phi_stores`;
        // `Normal` input `v_norm` does NOT appear in `handler_phi_stores`, and
        // instead lowers via `phi_copies` on `(entry, handler)`!
        assert_eq!(alloc.handler_phi_stores, vec![(entry, v_exc, phi)]);
        assert_eq!(
            alloc.phi_copies.get(&(entry, handler)).cloned(),
            Some(vec![(v_norm, phi)])
        );

        let lowered = lower_function(&m, fid).expect("mixed handler phi must lower cleanly");
        assert_eq!(lowered.try_blocks.len(), 1);
        let tb = &lowered.try_blocks[0];
        let RegSlot::Reg(phi_slot) = alloc.allocation[&phi];
        let RegSlot::Reg(v_norm_slot) = alloc.allocation[&v_norm];
        assert_ne!(phi_slot, v_norm_slot);

        // Verify that NO instruction inside the protected `try` span writes `v_norm` into `phi_slot`!
        let try_slice = &lowered.bytecodes[tb.start as usize..(tb.start + tb.len) as usize];
        assert!(
            !try_slice.iter().any(
                |bc| matches!(bc, Bytecode::Mov(d, s) if d.0 == phi_slot && s.0 == v_norm_slot)
            ),
            "protected try body must never clobber handler phi slot with normal-edge value: {try_slice:?}"
        );
    }

    /// `ValueDef::ExceptionParam` liveness kill: an exception parameter is
    /// defined at handler entry and must NOT inflate register pressure inside
    /// the protected `try` block!
    #[test]
    fn exception_param_killed_at_handler_entry_not_live_in_try() {
        let (mut m, fid) = mk_module_and_func();
        let entry = push_block(&mut m, fid);
        let handler = push_block(&mut m, fid);

        let exc = ValueId::new(m.values.len() as u32);
        m.values.push(Value {
            def: ValueDef::ExceptionParam(handler),
            ty: Ty::Any,
        });

        let c1 = m.consts.intern(Const::number(1.0));
        let v1 = emit_val(&mut m, entry, Op::LoadConst(c1));
        emit_void(&mut m, entry, Op::Return { value: Some(v1) });

        m.blocks[handler.index()].preds.push(Edge {
            from: entry,
            kind: EdgeKind::Exceptional,
        });
        emit_void(&mut m, handler, Op::Return { value: Some(exc) });

        m.functions[0].try_regions.push(TryRegion {
            protected: vec![entry],
            catches: vec![Catch {
                handler,
                exception: exc,
                type_class: None,
            }],
        });

        let sup = crate::lower::fusion::analyze(&m, &m.functions[0].blocks);
        let alloc = allocate(&m, fid, &sup).expect("allocation must succeed");
        // Since `exc` is killed at handler entry (never live across `entry`),
        // `v1` and `exc` have disjoint live ranges and share `v0` (`num_regs == 1`)!
        assert_eq!(alloc.allocation[&v1], RegSlot::Reg(0));
        assert_eq!(alloc.allocation[&exc], RegSlot::Reg(0));
        assert_eq!(alloc.num_regs, 1);
    }

    /// Biased coalescing eliminates `Mov` and normal `Phi` copies when live
    /// ranges do not overlap.
    #[test]
    fn biased_coalescing_coalesces_mov_and_diamond_phi() {
        let (mut m, fid) = mk_module_and_func();
        let entry = push_block(&mut m, fid);
        let left = push_block(&mut m, fid);
        let right = push_block(&mut m, fid);
        let join = push_block(&mut m, fid);

        let c_true = m.consts.intern(Const::Bool(true));
        let cond = emit_val(&mut m, entry, Op::LoadConst(c_true));
        emit_void(
            &mut m,
            entry,
            Op::CondBranch {
                cond,
                true_dest: left,
                false_dest: right,
            },
        );

        m.blocks[left.index()].preds.push(Edge {
            from: entry,
            kind: EdgeKind::Normal,
        });
        let c1 = m.consts.intern(Const::number(1.0));
        let a0 = emit_val(&mut m, left, Op::LoadConst(c1));
        let a1 = emit_val(&mut m, left, Op::Mov { src: a0 });
        emit_void(&mut m, left, Op::Branch { dest: join });

        m.blocks[right.index()].preds.push(Edge {
            from: entry,
            kind: EdgeKind::Normal,
        });
        let c2 = m.consts.intern(Const::number(2.0));
        let b0 = emit_val(&mut m, right, Op::LoadConst(c2));
        emit_void(&mut m, right, Op::Branch { dest: join });

        m.blocks[join.index()].preds.push(Edge {
            from: left,
            kind: EdgeKind::Normal,
        });
        m.blocks[join.index()].preds.push(Edge {
            from: right,
            kind: EdgeKind::Normal,
        });
        let phi = emit_val(
            &mut m,
            join,
            Op::Phi {
                entries: vec![
                    (
                        Edge {
                            from: left,
                            kind: EdgeKind::Normal,
                        },
                        a1,
                    ),
                    (
                        Edge {
                            from: right,
                            kind: EdgeKind::Normal,
                        },
                        b0,
                    ),
                ],
            },
        );
        emit_void(&mut m, join, Op::Return { value: Some(phi) });

        let sup = crate::lower::fusion::analyze(&m, &m.functions[0].blocks);
        let alloc = allocate(&m, fid, &sup).expect("allocation must succeed");
        assert_eq!(alloc.allocation[&a0], alloc.allocation[&a1]);
        assert_eq!(alloc.allocation[&a1], alloc.allocation[&phi]);
        assert_eq!(alloc.allocation[&b0], alloc.allocation[&phi]);
        assert!(alloc.phi_copies.is_empty(), "all phi inputs coalesced");
    }

    /// Zero-recursion `256 KiB`-stack regression test on a deep 2,000-block
    /// dominance chain with carried `Phi`s!
    #[test]
    fn regalloc_2000_block_deep_cfg_succeeds_on_256kib_stack() {
        let handle = std::thread::Builder::new()
            .name("regalloc-256k".into())
            .stack_size(256 * 1024)
            .spawn(|| {
                let (mut m, fid) = mk_module_and_func();
                let count = 2_000usize;
                let mut blocks = Vec::with_capacity(count);
                for _ in 0..count {
                    blocks.push(push_block(&mut m, fid));
                }
                let c1 = m.consts.intern(Const::number(1.0));
                let mut prev_val = emit_val(&mut m, blocks[0], Op::LoadConst(c1));
                emit_void(&mut m, blocks[0], Op::Branch { dest: blocks[1] });

                for i in 1..count {
                    let bb = blocks[i];
                    let pred = blocks[i - 1];
                    m.blocks[bb.index()].preds.push(Edge {
                        from: pred,
                        kind: EdgeKind::Normal,
                    });
                    let p = emit_val(
                        &mut m,
                        bb,
                        Op::Phi {
                            entries: vec![(
                                Edge {
                                    from: pred,
                                    kind: EdgeKind::Normal,
                                },
                                prev_val,
                            )],
                        },
                    );
                    let one = emit_val(&mut m, bb, Op::LoadConst(c1));
                    let sum = emit_val(
                        &mut m,
                        bb,
                        Op::BinaryOp {
                            op: BinOp::Add,
                            lhs: p,
                            rhs: one,
                        },
                    );
                    prev_val = sum;
                    if i + 1 < count {
                        emit_void(
                            &mut m,
                            bb,
                            Op::Branch {
                                dest: blocks[i + 1],
                            },
                        );
                    } else {
                        emit_void(&mut m, bb, Op::Return { value: Some(sum) });
                    }
                }

                let sup = crate::lower::fusion::analyze(&m, &m.functions[0].blocks);
                let alloc = allocate(&m, fid, &sup).expect("2,000-block allocation must succeed");
                // 6,000 SSA values >= 256 reserves `LOW_SCRATCH_COUNT` (5) low scratches
                // plus O(1) registers (2 SSA slots + 1 copy_temp at most) across 2,000 blocks.
                assert!(
                    alloc.num_regs <= LOW_SCRATCH_COUNT + 4,
                    "linear 2,000-block chain must use O(1) registers, got {}",
                    alloc.num_regs
                );
            })
            .expect("spawn 256 KiB thread");
        handle
            .join()
            .expect("256 KiB regalloc thread must not overflow stack");
    }
}
