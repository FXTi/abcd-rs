//! HBC register frame reservation (`COPY_TEMP_REG`, `ISEL_SCRATCH_REGS`, lexical /
//! lazy-`arguments` / synthetic self-closure slots, and `SHLocals` call-tail sizing)
//! backed by [`erek_ir::regalloc`]'s Hack–Grund–Goos dominance-tree SSA colorer (`N20`, `N21`).

use std::collections::BTreeMap;

use erek_hbc::isa::{CALLER_EXTRA_REGISTERS_AT_END_V98, Reg};
use erek_ir::cfg::compute_rpo;
use erek_ir::collections::{DetHashMap, det_hash_map_with_capacity};
use erek_ir::regalloc::{ColorConfig, ColorError, HandlerStorePlan};
use erek_ir::{BlockId, CallKind, EnvBase, FuncId, Module, Op, ValueId};

use crate::lower::error::LowerError;

/// Reserved register `r0` dedicated to breaking parallel-copy cycles (`copy_resolve`).
pub const COPY_TEMP_REG: Reg = Reg(0);

/// Reserved low `Reg8` (`< 256`) scratch registers `r1..=r5` dedicated to instruction
/// selection temporaries and `MovLong` high-register (`> 255`) staging.
pub const ISEL_SCRATCH_REGS: [Reg; 5] = [Reg(1), Reg(2), Reg(3), Reg(4), Reg(5)];

/// Base register index after `COPY_TEMP_REG` (`r0`) and `ISEL_SCRATCH_REGS` (`r1..=r5`).
const BASE_RESERVED_REGS: u16 = 6;

/// Maximum local virtual register count supported before the `SHLocals` call tail (`65,536`).
const MAX_LOCAL_REGS: u32 = 65_536;

/// Per-function register allocation result.
#[derive(Debug)]
pub struct RegAlloc {
    /// Reachable-first reverse post-order block sequence (`compute_rpo`).
    pub rpo: Vec<BlockId>,
    /// Assigned physical [`Reg`] home for every live/defined [`ValueId`].
    pub allocation: DetHashMap<ValueId, Reg>,
    /// Frame-initial [`erek_ir::ValueDef::Const`] values materialized in the entry block prologue.
    pub entry_consts: Vec<ValueId>,
    /// Normal-edge parallel copies (`(pred, succ) -> Vec<(src_val, dst_val)>`),
    /// stored in deterministic `BTreeMap` order (`N20`); never contains exception edges (`N21`).
    pub phi_copies: BTreeMap<(BlockId, BlockId), Vec<(ValueId, ValueId)>>,
    /// Partitioned post-definition vs block-entry `N21` catch-handler `Op::Phi` write-through schedule.
    pub store_plan: HandlerStorePlan,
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

impl RegAlloc {
    /// Compute total Hermes V1 (`v99`) `frame_size = max(1, num_local_regs + call_tail)`,
    /// reserving the `SHLocals` outgoing call-argument tail (`max_call_argc + 7` when
    /// `max_call_argc > 0`, `0` otherwise).
    #[inline]
    pub(crate) fn sh_locals_frame_size(
        &self,
        func_id: FuncId,
        max_call_argc: u32,
    ) -> Result<u32, LowerError> {
        let call_tail = if max_call_argc > 0 {
            max_call_argc
                .checked_add(CALLER_EXTRA_REGISTERS_AT_END_V98)
                .ok_or(LowerError::RegisterOverflow(func_id))?
        } else {
            0
        };
        self.num_local_regs
            .checked_add(call_tail)
            .ok_or(LowerError::RegisterOverflow(func_id))
            .map(|n| n.max(1))
    }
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
                            kind: CallKind::SuperForwardAllArgs,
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

/// Allocate virtual registers for `func_id` using [`erek_ir::regalloc`]'s dominance-tree colorer.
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
                allocation: DetHashMap::default(),
                entry_consts: Vec::new(),
                phi_copies: BTreeMap::new(),
                store_plan: HandlerStorePlan::default(),
                cur_env_reg: None,
                lazy_args_reg: None,
                cls_env_reg: None,
                num_local_regs: u32::from(BASE_RESERVED_REGS),
            });
        }
        return Err(LowerError::EmptyFunction(func_id));
    }

    let rpo = compute_rpo(module, func_id);
    if rpo.is_empty() {
        return Err(LowerError::EmptyFunction(func_id));
    }

    let use_cur_env = force_cur_env || needs_mutable_cur_env_reg(module, &rpo);
    let cur_env_reg = use_cur_env.then_some(Reg(u32::from(BASE_RESERVED_REGS)));
    let use_lazy_args = func.frame_abi.has_extra_argc || rpo_uses_lazy_args(module, &rpo);
    let lazy_args_reg =
        use_lazy_args.then_some(Reg(u32::from(BASE_RESERVED_REGS) + u32::from(use_cur_env)));
    let cls_env_reg = needs_cls_env.then_some(Reg(u32::from(BASE_RESERVED_REGS)
        + u32::from(use_cur_env)
        + u32::from(use_lazy_args)));
    let first_alloc_color = BASE_RESERVED_REGS
        + u16::from(use_cur_env)
        + u16::from(use_lazy_args)
        + u16::from(needs_cls_env);

    let config = ColorConfig::register_vm(first_alloc_color, MAX_LOCAL_REGS);
    let colored = erek_ir::regalloc::allocate_registers(module, func_id, &config).map_err(
        |err| match err {
            ColorError::EmptyFunction(fid) => LowerError::EmptyFunction(fid),
            ColorError::RegisterOverflow { .. } => LowerError::RegisterOverflow(func_id),
        },
    )?;
    debug_assert!(erek_ir::regalloc::verify_coloring(module, func_id, &colored, &config).is_ok());

    let mut allocation = det_hash_map_with_capacity(colored.allocation.len());
    for (&val, &slot) in &colored.allocation {
        allocation.insert(val, Reg(u32::from(slot)));
    }

    Ok(RegAlloc {
        rpo: colored.rpo,
        allocation,
        entry_consts: colored.entry_consts,
        phi_copies: colored.phi_copies,
        store_plan: colored.store_plan,
        cur_env_reg,
        lazy_args_reg,
        cls_env_reg,
        num_local_regs: colored.num_colors_used.max(u32::from(first_alloc_color)),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use erek_ir::{
        BinOp, Catch, Dialect, Edge, EdgeKind, FrameAbi, FuncBuilder, FunctionKind, LexEnvKind,
        TryRegion, Ty,
    };

    #[test]
    fn reserved_regs_and_sh_locals_tail_calculation() {
        let mut module = Module::new();
        let name = module.sym.intern("scoped_args");
        let mut b = FuncBuilder::new(
            &mut module,
            name,
            FunctionKind::Function,
            Dialect::DynamicEcma,
            FrameAbi::HERMES_DEFAULT,
            &[Ty::Any, Ty::Any],
        );
        let p0 = b.param(0).unwrap();
        let p1 = b.param(1).unwrap();
        let _ = b.emit_val(
            Op::NewLexEnv {
                parent: EnvBase::Current,
                num_vars: 1,
                kind: LexEnvKind::Plain,
            },
            Ty::Any,
        );
        let args_obj = b.emit_val(Op::GetUnmappedArgs, Ty::Any);
        let sum = b.emit_val(
            Op::BinaryOp {
                op: BinOp::Add,
                lhs: p1,
                rhs: args_obj,
            },
            Ty::Any,
        );
        b.emit_void(Op::PopLexEnv);
        b.ret(Some(sum));
        let fid = b.finish();
        let _ = p0;

        let alloc = allocate_registers_ext(&module, fid, true, false).unwrap();
        assert_eq!(COPY_TEMP_REG, Reg(0));
        assert_eq!(ISEL_SCRATCH_REGS, [Reg(1), Reg(2), Reg(3), Reg(4), Reg(5)]);
        assert_eq!(alloc.cur_env_reg, Some(Reg(6)));
        assert_eq!(alloc.lazy_args_reg, Some(Reg(7)));
        assert_eq!(alloc.cls_env_reg, Some(Reg(8)));
        assert!(alloc.allocation.values().all(|r| r.0 >= 9));

        assert_eq!(
            alloc.sh_locals_frame_size(fid, 0).unwrap(),
            alloc.num_local_regs
        );
        assert_eq!(
            alloc.sh_locals_frame_size(fid, 4).unwrap(),
            alloc.num_local_regs + 4 + CALLER_EXTRA_REGISTERS_AT_END_V98
        );
        assert!(matches!(
            alloc.sh_locals_frame_size(fid, u32::MAX),
            Err(LowerError::RegisterOverflow(f)) if f == fid
        ));
    }

    #[test]
    fn catch_handler_phi_delegates_n21_stores_and_verifies_coloring() {
        let mut module = Module::new();
        let name = module.sym.intern("try_catch_phi");
        let mut b = FuncBuilder::new(
            &mut module,
            name,
            FunctionKind::Function,
            Dialect::DynamicEcma,
            FrameAbi::HERMES_DEFAULT,
            &[Ty::Any, Ty::Any],
        );
        let entry = b.entry_block();
        let handler = b.new_block();
        let p0 = b.param(0).unwrap();
        let p1 = b.param(1).unwrap();
        let v_mov = b.emit_val(Op::Mov { src: p1 }, Ty::Any);
        let _ = b.emit_val(
            Op::Call {
                kind: CallKind::Dynamic,
                callee: p1,
                this: Some(p0),
                args: vec![v_mov],
            },
            Ty::Any,
        );
        b.ret(Some(v_mov));

        b.switch_to_block(handler);
        let exc = b.exception_param(Ty::Any);
        b.add_try_region(TryRegion {
            protected: vec![entry],
            catches: vec![Catch {
                handler,
                exception: exc,
                type_class: None,
            }],
        });
        b.switch_to_block(handler);
        let phi = b.emit_phi_edges(
            vec![(
                Edge {
                    from: entry,
                    kind: EdgeKind::Exceptional,
                },
                v_mov,
            )],
            Ty::Any,
        );
        let res = b.emit_val(
            Op::BinaryOp {
                op: BinOp::Add,
                lhs: phi,
                rhs: exc,
            },
            Ty::Any,
        );
        b.ret(Some(res));
        let fid = b.finish();

        let alloc = allocate_registers(&module, fid).unwrap();
        assert_eq!(alloc.store_plan.after_def(entry, v_mov), &[phi]);
        assert!(alloc.store_plan.at_block_entry(entry).is_empty());
        assert_ne!(alloc.allocation[&phi], alloc.allocation[&exc]);
    }
}
