//! Hermes `.hbc` (`v84`–`v99`) → `erek_ir::ssa_build` CFG adapter, version-aware
//! frame-tail call validation (`SHLocals` slot in `v98`–`v99`), `try`-region
//! post-throw splitting (`R2-D1`), and local pattern pre-analysis.

use erek_hbc::isa::{HbcBuiltin, HbcOp, HbcVersion, Reg, call_arg_reg_for, call_this_reg_for};
use erek_hbc::{HbcFile, HbcFunction};
use erek_ir::ssa_build::{
    CfgError, CfgInsn, InsnControl, RawCatch, RawCfg, RawTryBlock, RegOrAcc, build_raw_cfg,
};

use crate::lift::error::LiftError;

/// Lowering classification for V1 generator/async inner lexical environments
/// (`CreateTopLevelEnvironment` / `CreateInnerEnvironment` / `CreateEnvironmentV98`)
/// stored as values into outer environment slots (`Store*ToEnvironment`) across
/// suspension points.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum ReifiedEnvOp {
    /// Standard lexical environment (`NewLexEnv` / `GetLexVar` / `PutLexVar`).
    #[default]
    None,
    /// Allocate reified slot array (`Op::AllocArray { shape: None }`, `may_throw = false`).
    Alloc,
    /// Read reified slot (`Op::LoadPropDyn`, `may_throw = true`).
    LoadSlot,
    /// Write reified slot (`Op::StorePropDyn`, `may_throw = true`).
    StoreSlot,
}

/// Per-function pre-CFG facts and validation results.
pub(crate) struct FuncBytecodeFacts {
    /// Built `erek_ir::ssa_build` basic-block CFG.
    pub raw_cfg: RawCfg,
    /// Grouped `try` blocks in inner-first dispatch priority (`R2-M7`).
    pub raw_try_blocks: Vec<RawTryBlock>,
    /// Whether block `0` has any incoming branch or catch handler edge (requiring
    /// a dedicated zero-predecessor `pre_entry` trampoline block).
    pub needs_pre_entry: bool,
    /// Whether any lexical environment opcode requiring `entry_env` appears in this function.
    pub has_env_ops: bool,
    /// Minimum slot count required by `LoadFromEnvironment` / `Store*ToEnvironment`.
    pub min_env_slots: u16,
    /// Synthetic Braun SSA slot carrying yielded/awaited coroutine resume values.
    pub coro_reg: Option<RegOrAcc>,
    /// For `SaveGenerator` at `pc` immediately followed by `Ret { value }`, stores `Some(value)`.
    pub save_gen_yield_reg: Vec<Option<Reg>>,
    /// `true` when `CreateThis` / `CreateThisForNew` at `pc` never escapes outside its paired
    /// `Construct` / `CallWithNewTarget` + `SelectObject`.
    pub non_escaping_create_this: Vec<bool>,
    /// `true` when `NewArray` / `NewFastArray` at `pc` has `size == 0` or is densely filled up to `size - 1`.
    pub dense_new_array: Vec<bool>,
    /// For `JmpTrue` / `JmpFalse` on `ResumeGenerator::is_return` at `pc` inside
    /// Legacy `async` functions (`spawnAsync`), stores `Some(dest_pc)`.
    pub folded_resume_jmp: Vec<Option<usize>>,
    /// Resolved straight-line constant `u32` `argc` for `CallWithNewTargetLong` at `pc`.
    pub resolved_long_argc: Vec<Option<u32>>,
    /// `true` when `ThrowIfThisInitialized` at `pc` statically checks a `LoadConstEmpty` register.
    pub folded_empty_this_check: Vec<bool>,
    /// Reified array-environment classification per instruction index.
    pub reified_env_op: Vec<ReifiedEnvOp>,
    /// Exact IR-level `may_throw` flag per instruction index.
    pub insn_may_throw: Vec<bool>,
}

struct HbcCfgInsn<'a> {
    version: HbcVersion,
    op: &'a HbcOp,
    frame_size: u32,
    long_argc: Option<u32>,
    may_throw: bool,
    is_protected: bool,
    force_split_after: bool,
    insns_len: usize,
    coro_reg: Option<RegOrAcc>,
    save_gen_yield: Option<Reg>,
    folded_jump: Option<usize>,
}

/// Whether `op` is a `NoReturn` `CallBuiltin` (`HermesBuiltin.throwTypeError` /
/// `HermesBuiltin.throwReferenceError`) that terminates fallthrough without a trailing `Ret`.
#[inline]
pub(crate) fn is_noreturn_call_builtin(version: HbcVersion, op: &HbcOp) -> bool {
    matches!(
        *op,
        HbcOp::CallBuiltin { builtin_idx, .. }
            if matches!(
                HbcBuiltin::from_index(version, builtin_idx),
                Some(
                    HbcBuiltin::HermesBuiltinThrowTypeError
                        | HbcBuiltin::HermesBuiltinThrowReferenceError
                )
            )
    )
}

impl CfgInsn for HbcCfgInsn<'_> {
    fn control(&self, pc: usize) -> InsnControl {
        if let Some(dest_pc) = self.folded_jump {
            return InsnControl::Jump {
                target: dest_pc,
                conditional: false,
            };
        }
        if is_noreturn_call_builtin(self.version, self.op) {
            return InsnControl::Terminal;
        }
        match *self.op {
            HbcOp::Unreachable | HbcOp::Ret { .. } | HbcOp::Throw { .. } => InsnControl::Terminal,
            HbcOp::Jmp { target } => InsnControl::Jump {
                target: target.0 as usize,
                conditional: false,
            },
            HbcOp::JmpTrue { target, .. }
            | HbcOp::JmpFalse { target, .. }
            | HbcOp::JmpUndefined { target, .. }
            | HbcOp::JmpTypeOfIs { target, .. }
            | HbcOp::JmpBuiltinIs { target, .. }
            | HbcOp::JmpBuiltinIsNot { target, .. }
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
            | HbcOp::JStrictNotEqual { target, .. } => InsnControl::Jump {
                target: target.0 as usize,
                conditional: true,
            },
            HbcOp::SwitchImm {
                default_target,
                ref cases,
                ..
            }
            | HbcOp::UIntSwitchImm {
                default_target,
                ref cases,
                ..
            } => InsnControl::Switch {
                default_target: default_target.0 as usize,
                case_targets: cases.iter().map(|&(_, lbl)| lbl.0 as usize).collect(),
            },
            HbcOp::StringSwitchImm {
                default_target,
                ref cases,
                ..
            } => InsnControl::Switch {
                default_target: default_target.0 as usize,
                case_targets: cases.iter().map(|&(_, lbl)| lbl.0 as usize).collect(),
            },
            HbcOp::SaveGenerator { target } if self.save_gen_yield.is_some() => InsnControl::Jump {
                target: target.0 as usize,
                conditional: false,
            },
            _ => {
                // Force `pc + 1` to be a block leader at exact `try_start`/`try_end`
                // boundaries (`force_split_after`) and after every `may_throw_ir`
                // instruction inside `try`-protected regions (`R2-D1`).
                if (self.force_split_after || (self.is_protected && self.may_throw))
                    && pc + 1 < self.insns_len
                {
                    InsnControl::Jump {
                        target: pc + 1,
                        conditional: false,
                    }
                } else {
                    InsnControl::Fallthrough
                }
            }
        }
    }

    #[inline]
    fn may_throw_ir(&self) -> bool {
        self.may_throw
    }

    fn for_each_loc_read<F: FnMut(RegOrAcc)>(&self, mut f: F) {
        self.op
            .for_each_reg_read_with_frame_for(self.version, self.frame_size, |r| {
                f(RegOrAcc::Reg(r.0 as u16))
            });
        if let HbcOp::CacheNewObject { dst, .. } = *self.op {
            f(RegOrAcc::Reg(dst.0 as u16));
        }
        if matches!(self.op, HbcOp::CallWithNewTargetLong { .. })
            && let Some(argc) = self.long_argc
        {
            for k in 0..argc {
                let Some(r) = call_arg_reg_for(self.version, self.frame_size, k) else {
                    break;
                };
                f(RegOrAcc::Reg(r.0 as u16));
            }
        }
        if let Some(y_reg) = self.save_gen_yield {
            f(RegOrAcc::Reg(y_reg.0 as u16));
        }
        if matches!(self.op, HbcOp::ResumeGenerator { .. })
            && let Some(creg) = self.coro_reg
        {
            f(creg);
        }
    }

    fn for_each_loc_write<F: FnMut(RegOrAcc)>(&self, mut f: F) {
        self.op.for_each_reg_write(|r| f(RegOrAcc::Reg(r.0 as u16)));
        if self.save_gen_yield.is_some()
            && let Some(creg) = self.coro_reg
        {
            f(creg);
        }
    }

    #[inline]
    fn is_handler_exc_seed_write(&self) -> bool {
        matches!(self.op, HbcOp::Catch { .. })
    }
}

/// Validate `func` register/call-frame/exception bounds and construct [`FuncBytecodeFacts`].
pub(crate) fn build_hbc_cfg(
    file: &HbcFile,
    func: &HbcFunction,
    has_coro_semantics: bool,
    is_async_fn: bool,
) -> Result<FuncBytecodeFacts, LiftError> {
    if func.instructions.is_empty() && func.forensic_unlinked.is_some() {
        return Err(LiftError::UnlinkedForensicFunction { func_id: func.id });
    }
    if func.param_count_incl_this > u32::from(u16::MAX) {
        return Err(LiftError::ParamCountOverflow {
            func_id: func.id,
            count: func.param_count_incl_this,
        });
    }
    let max_valid_frame_size =
        u32::from(u16::MAX) + 1 + erek_hbc::isa::caller_extra_registers_at_end(file.version);
    if func.frame_size > max_valid_frame_size {
        return Err(LiftError::RegIndexOverflow {
            func_id: func.id,
            reg: func.frame_size,
        });
    }
    let insns = &func.instructions;
    let n = insns.len();
    if n == 0 {
        return Err(LiftError::Cfg {
            func_id: func.id,
            source: CfgError::EmptyBytecode,
        });
    }

    let version = file.version;
    let mut needs_pre_entry = false;
    let mut jump_targets = vec![false; n];

    for inst in insns {
        inst.op.for_each_label(|lbl| {
            let t = lbl.0 as usize;
            if t == 0 {
                needs_pre_entry = true;
            }
            if let Some(slot) = jump_targets.get_mut(t) {
                *slot = true;
            }
        });
    }

    // Convert and group `ExceptionHandlerInfo` byte offsets into `RawTryBlock`s first
    // so straight-line register facts also respect `try_start`/`try_end`/`target` leaders.
    let mut is_protected = vec![false; n];
    let mut force_split_after = vec![false; n];
    let mut raw_try_blocks: Vec<RawTryBlock> = Vec::new();
    for eh in &func.exception_handlers {
        if eh.start > eh.end {
            return Err(LiftError::InvalidExceptionHandler {
                func_id: func.id,
                start: eh.start,
                end: eh.end,
                target: eh.target,
                bytecode_size: func.bytecode_size_in_bytes,
            });
        }
        let (Some(start_pc), Some(end_pc), Some(target_pc)) = (
            func.instruction_index_at_offset(eh.start),
            func.instruction_index_at_offset(eh.end),
            func.instruction_index_at_offset(eh.target),
        ) else {
            return Err(LiftError::InvalidExceptionHandler {
                func_id: func.id,
                start: eh.start,
                end: eh.end,
                target: eh.target,
                bytecode_size: func.bytecode_size_in_bytes,
            });
        };
        if target_pc >= n || end_pc > n || start_pc > end_pc {
            return Err(LiftError::InvalidExceptionHandler {
                func_id: func.id,
                start: eh.start,
                end: eh.end,
                target: eh.target,
                bytecode_size: func.bytecode_size_in_bytes,
            });
        }
        if target_pc == 0 || start_pc == 0 {
            needs_pre_entry = true;
        }
        jump_targets[target_pc] = true;
        if start_pc == end_pc {
            continue;
        }
        if start_pc > 0 {
            force_split_after[start_pc - 1] = true;
            jump_targets[start_pc] = true;
        }
        if end_pc < n {
            force_split_after[end_pc - 1] = true;
            jump_targets[end_pc] = true;
        }
        for flag in &mut is_protected[start_pc..end_pc] {
            *flag = true;
        }
        let start_u32 = start_pc as u32;
        let len_u32 = (end_pc - start_pc) as u32;
        if let Some(last) = raw_try_blocks.last_mut()
            && last.start == start_u32
            && last.len == len_u32
        {
            last.catches.push(RawCatch {
                handler: target_pc as u32,
                len: None,
            });
        } else {
            raw_try_blocks.push(RawTryBlock {
                start: start_u32,
                len: len_u32,
                catches: vec![RawCatch {
                    handler: target_pc as u32,
                    len: None,
                }],
            });
        }
    }

    // Track straight-line constant `u32` registers (`CallWithNewTargetLong`) and
    // `LoadConstEmpty` registers (`ThrowIfThisInitialized`).
    let reg_track_cap = (func.frame_size as usize).min(4096);
    let mut const_u32_regs: Vec<Option<u32>> = vec![None; reg_track_cap];
    let mut empty_regs: Vec<bool> = vec![false; reg_track_cap];
    let mut resolved_long_argc = vec![None; n];
    let mut folded_empty_this_check = vec![false; n];

    let mut max_reg: u16 = 0;
    let mut has_env_ops = false;
    let mut min_env_slots: u16 = 0;
    let mut saw_coro_op = has_coro_semantics;

    for (pc, inst) in insns.iter().enumerate() {
        if jump_targets[pc] {
            const_u32_regs.fill(None);
            empty_regs.fill(false);
        }

        // Validate outgoing call frame-tail slots before reading them.
        match inst.op {
            HbcOp::Call { argc, .. }
            | HbcOp::Construct { argc, .. }
            | HbcOp::CallBuiltin { argc, .. } => {
                if argc == 0 || call_arg_reg_for(version, func.frame_size, argc - 1).is_none() {
                    return Err(LiftError::InvalidCallFrameSlot {
                        func_id: func.id,
                        pc,
                        argc,
                        frame_size: func.frame_size,
                    });
                }
            }
            HbcOp::CallDirect { argc, .. } => {
                let argc_u32 = u32::from(argc);
                if argc_u32 == 0
                    || call_arg_reg_for(version, func.frame_size, argc_u32 - 1).is_none()
                {
                    return Err(LiftError::InvalidCallFrameSlot {
                        func_id: func.id,
                        pc,
                        argc: argc_u32,
                        frame_size: func.frame_size,
                    });
                }
            }
            HbcOp::CallWithNewTarget { argc, .. } => {
                let argc_u32 = u32::from(argc);
                if argc_u32 == 0
                    || call_arg_reg_for(version, func.frame_size, argc_u32 - 1).is_none()
                {
                    return Err(LiftError::InvalidCallFrameSlot {
                        func_id: func.id,
                        pc,
                        argc: argc_u32,
                        frame_size: func.frame_size,
                    });
                }
            }
            HbcOp::CallWithNewTargetLong { argc_reg, .. } => {
                if let Some(Some(argc_u32)) = const_u32_regs.get(argc_reg.0 as usize) {
                    let argc = *argc_u32;
                    if argc == 0 || call_arg_reg_for(version, func.frame_size, argc - 1).is_none() {
                        return Err(LiftError::InvalidCallFrameSlot {
                            func_id: func.id,
                            pc,
                            argc,
                            frame_size: func.frame_size,
                        });
                    }
                    resolved_long_argc[pc] = Some(argc);
                }
            }
            HbcOp::ThrowIfThisInitialized { checked_this }
                if empty_regs
                    .get(checked_this.0 as usize)
                    .copied()
                    .unwrap_or(false) =>
            {
                folded_empty_this_check[pc] = true;
            }
            _ => {}
        }

        let mut bad_reg: Option<u32> = None;
        let mut observe_reg = |r: Reg| {
            if let Ok(r16) = u16::try_from(r.0) {
                if r16 > max_reg {
                    max_reg = r16;
                }
            } else if bad_reg.is_none() {
                bad_reg = Some(r.0);
            }
        };
        inst.op
            .for_each_reg_read_with_frame_for(version, func.frame_size, &mut observe_reg);
        if let HbcOp::CacheNewObject { dst, .. } = inst.op {
            observe_reg(dst);
        }
        if let Some(argc) = resolved_long_argc[pc] {
            for k in 0..argc {
                let Some(r) = call_arg_reg_for(version, func.frame_size, k) else {
                    break;
                };
                observe_reg(r);
            }
        }
        inst.op.for_each_reg_write(&mut observe_reg);
        if let Some(reg) = bad_reg {
            return Err(LiftError::RegIndexOverflow {
                func_id: func.id,
                reg,
            });
        }

        // Update straight-line register facts after reading operands.
        match inst.op {
            HbcOp::LoadConstZero { dst } => {
                if let Some(slot) = const_u32_regs.get_mut(dst.0 as usize) {
                    *slot = Some(0);
                }
                if let Some(slot) = empty_regs.get_mut(dst.0 as usize) {
                    *slot = false;
                }
            }
            HbcOp::LoadConstInt { dst, value } => {
                if let Some(slot) = const_u32_regs.get_mut(dst.0 as usize) {
                    *slot = u32::try_from(value).ok();
                }
                if let Some(slot) = empty_regs.get_mut(dst.0 as usize) {
                    *slot = false;
                }
            }
            HbcOp::LoadConstEmpty { dst } => {
                if let Some(slot) = const_u32_regs.get_mut(dst.0 as usize) {
                    *slot = None;
                }
                if let Some(slot) = empty_regs.get_mut(dst.0 as usize) {
                    *slot = true;
                }
            }
            HbcOp::Mov { dst, src } => {
                let c_val = const_u32_regs.get(src.0 as usize).copied().flatten();
                let e_val = empty_regs.get(src.0 as usize).copied().unwrap_or(false);
                if let Some(slot) = const_u32_regs.get_mut(dst.0 as usize) {
                    *slot = c_val;
                }
                if let Some(slot) = empty_regs.get_mut(dst.0 as usize) {
                    *slot = e_val;
                }
            }
            _ => {
                inst.op.for_each_reg_write(|w| {
                    if let Some(slot) = const_u32_regs.get_mut(w.0 as usize) {
                        *slot = None;
                    }
                    if let Some(slot) = empty_regs.get_mut(w.0 as usize) {
                        *slot = false;
                    }
                });
            }
        }
        if inst.op.is_terminator() {
            const_u32_regs.fill(None);
            empty_regs.fill(false);
        }

        match inst.op {
            HbcOp::CreateEnvironment { .. }
            | HbcOp::GetEnvironment { .. }
            | HbcOp::CreateFunctionEnvironment { .. }
            | HbcOp::GetParentEnvironment { .. }
            | HbcOp::GetEnvironmentV98 { .. }
            | HbcOp::GetClosureEnvironment { .. } => {
                has_env_ops = true;
            }
            HbcOp::LoadFromEnvironment { slot, .. }
            | HbcOp::StoreToEnvironment { slot, .. }
            | HbcOp::StoreNPToEnvironment { slot, .. } => {
                min_env_slots = min_env_slots.max(slot.saturating_add(1));
            }
            HbcOp::StartGenerator
            | HbcOp::SaveGenerator { .. }
            | HbcOp::ResumeGenerator { .. }
            | HbcOp::CompleteGenerator => {
                saw_coro_op = true;
            }
            _ => {}
        }
    }

    let coro_reg = if saw_coro_op {
        let creg = max_reg.checked_add(1).ok_or(LiftError::RegIndexOverflow {
            func_id: func.id,
            reg: u32::from(max_reg) + 1,
        })?;
        Some(RegOrAcc::Reg(creg))
    } else {
        None
    };

    let mut save_gen_yield_reg = vec![None; n];
    for pc in 0..n {
        if matches!(insns[pc].op, HbcOp::SaveGenerator { .. })
            && let Some(next_inst) = insns.get(pc + 1)
            && let HbcOp::Ret { value } = next_inst.op
        {
            save_gen_yield_reg[pc] = Some(value);
        }
    }

    let mut folded_resume_jmp = vec![None; n];
    if is_async_fn {
        for pc in 1..n {
            if !jump_targets[pc]
                && let HbcOp::ResumeGenerator { is_return, .. } = insns[pc - 1].op
            {
                match insns[pc].op {
                    HbcOp::JmpTrue { cond, .. } if cond == is_return && pc + 1 < n => {
                        folded_resume_jmp[pc] = Some(pc + 1);
                    }
                    HbcOp::JmpFalse { target, cond } if cond == is_return => {
                        folded_resume_jmp[pc] = Some(target.0 as usize);
                    }
                    _ => {}
                }
            }
        }
    }

    let reified_env_op = compute_reified_env_ops(
        version,
        insns,
        func.frame_size,
        max_reg,
        &raw_try_blocks,
        &resolved_long_argc,
    );

    let param_slots = func.param_count_incl_this.max(1);
    let non_escaping_create_this = compute_non_escaping_create_this(
        version,
        insns,
        func.frame_size,
        param_slots,
        &jump_targets,
        &raw_try_blocks,
        &save_gen_yield_reg,
        &folded_resume_jmp,
        &resolved_long_argc,
        &folded_empty_this_check,
        &reified_env_op,
    );
    let dense_new_array = compute_dense_new_array(insns, &jump_targets);

    let mut insn_may_throw = Vec::with_capacity(n);
    for pc in 0..n {
        insn_may_throw.push(compute_ir_may_throw(
            version,
            &insns[pc].op,
            param_slots,
            save_gen_yield_reg[pc].is_some(),
            non_escaping_create_this[pc],
            dense_new_array[pc],
            folded_empty_this_check[pc],
            reified_env_op[pc],
        ));
    }

    let mut cfg_insns = Vec::with_capacity(n);
    for pc in 0..n {
        cfg_insns.push(HbcCfgInsn {
            version,
            op: &insns[pc].op,
            frame_size: func.frame_size,
            long_argc: resolved_long_argc[pc],
            may_throw: insn_may_throw[pc],
            is_protected: is_protected[pc],
            force_split_after: force_split_after[pc],
            insns_len: n,
            coro_reg,
            save_gen_yield: save_gen_yield_reg[pc],
            folded_jump: folded_resume_jmp[pc],
        });
    }

    let raw_cfg = build_raw_cfg(&cfg_insns, &raw_try_blocks).map_err(|source| LiftError::Cfg {
        func_id: func.id,
        source,
    })?;

    Ok(FuncBytecodeFacts {
        raw_cfg,
        raw_try_blocks,
        needs_pre_entry,
        has_env_ops,
        min_env_slots,
        coro_reg,
        save_gen_yield_reg,
        non_escaping_create_this,
        dense_new_array,
        folded_resume_jmp,
        resolved_long_argc,
        folded_empty_this_check,
        reified_env_op,
        insn_may_throw,
    })
}

/// Pure-closure builtin predicate (`DefineFunc` + `AllocClosure` with `may_throw == false`).
#[inline]
fn is_pure_helper_builtin(version: HbcVersion, builtin_idx: u8) -> bool {
    matches!(
        HbcBuiltin::from_index(version, builtin_idx),
        Some(
            HbcBuiltin::HermesBuiltinSpawnAsync
                | HbcBuiltin::HermesBuiltinExportAll
                | HbcBuiltin::HermesBuiltinCopyDataProperties
                | HbcBuiltin::HermesBuiltinSetFunctionName
                | HbcBuiltin::HermesBuiltinMakeAsyncIterator
                | HbcBuiltin::HermesBuiltinAwaitAsyncGenerator
        )
    )
}

/// Exact IR-level `may_throw` predicate matching the `erek_ir::Op` sequence emitted
/// by `translate` (`R2-C2`, `R2-D1`).
#[allow(
    clippy::too_many_arguments,
    reason = "scalar per-pc flags avoiding intermediate struct allocation"
)]
fn compute_ir_may_throw(
    version: HbcVersion,
    op: &HbcOp,
    param_slots: u32,
    is_save_gen_suspend: bool,
    is_pure_create_this: bool,
    is_dense_new_array: bool,
    is_folded_empty_this_check: bool,
    reified_env: ReifiedEnvOp,
) -> bool {
    match *op {
        HbcOp::Unreachable
        | HbcOp::NewObject { .. }
        | HbcOp::NewObjectWithBuffer { .. }
        | HbcOp::NewObjectWithBufferV98 { .. }
        | HbcOp::CacheNewObject { .. }
        | HbcOp::Mov { .. }
        | HbcOp::Not { .. }
        | HbcOp::TypeOf { .. }
        | HbcOp::TypeOfIs { .. }
        | HbcOp::StrictEq { .. }
        | HbcOp::StrictNeq { .. }
        | HbcOp::GetEnvironment { .. }
        | HbcOp::GetParentEnvironment { .. }
        | HbcOp::GetEnvironmentV98 { .. }
        | HbcOp::GetClosureEnvironment { .. }
        | HbcOp::GetGlobalObject { .. }
        | HbcOp::GetNewTarget { .. }
        | HbcOp::CreateEnvironment { .. }
        | HbcOp::CreateInnerEnvironment { .. }
        | HbcOp::CreateFunctionEnvironment { .. }
        | HbcOp::CreateTopLevelEnvironment { .. }
        | HbcOp::CreateEnvironmentV98 { .. }
        | HbcOp::CreateThisForSuper { .. }
        | HbcOp::DeclareGlobalVar { .. }
        | HbcOp::Ret { .. }
        | HbcOp::Catch { .. }
        | HbcOp::Debugger
        | HbcOp::AsyncBreakCheck
        | HbcOp::ProfilePoint { .. }
        | HbcOp::CreateClosure { .. }
        | HbcOp::CreateGeneratorClosure { .. }
        | HbcOp::CreateAsyncClosure { .. }
        | HbcOp::SelectObject { .. }
        | HbcOp::LoadConstInt { .. }
        | HbcOp::LoadConstDouble { .. }
        | HbcOp::LoadConstBigInt { .. }
        | HbcOp::LoadConstString { .. }
        | HbcOp::LoadConstEmpty { .. }
        | HbcOp::LoadConstUndefined { .. }
        | HbcOp::LoadConstNull { .. }
        | HbcOp::LoadConstTrue { .. }
        | HbcOp::LoadConstFalse { .. }
        | HbcOp::LoadConstZero { .. }
        | HbcOp::LoadThisNS { .. }
        | HbcOp::ReifyArguments { .. }
        | HbcOp::ReifyArgumentsLoose { .. }
        | HbcOp::ReifyArgumentsStrict { .. }
        | HbcOp::SwitchImm { .. }
        | HbcOp::UIntSwitchImm { .. }
        | HbcOp::StringSwitchImm { .. }
        | HbcOp::StartGenerator
        | HbcOp::ResumeGenerator { .. }
        | HbcOp::CompleteGenerator
        | HbcOp::Jmp { .. }
        | HbcOp::JmpTrue { .. }
        | HbcOp::JmpFalse { .. }
        | HbcOp::JmpUndefined { .. }
        | HbcOp::JmpTypeOfIs { .. }
        | HbcOp::JStrictEqual { .. }
        | HbcOp::JStrictNotEqual { .. } => false,

        HbcOp::LoadFromEnvironment { .. }
        | HbcOp::StoreToEnvironment { .. }
        | HbcOp::StoreNPToEnvironment { .. } => reified_env != ReifiedEnvOp::None,

        HbcOp::LoadParam { param_idx, .. } => param_idx >= param_slots,
        HbcOp::NewArray { size, .. } | HbcOp::NewFastArray { size, .. } => {
            size > 0 && !is_dense_new_array
        }
        HbcOp::NewArrayWithBuffer {
            size_hint,
            static_elements,
            ..
        } => size_hint > static_elements,
        HbcOp::CreateThis { .. } | HbcOp::CreateThisForNew { .. } => !is_pure_create_this,
        HbcOp::ThrowIfThisInitialized { .. } => !is_folded_empty_this_check,
        HbcOp::SaveGenerator { .. } => is_save_gen_suspend,
        HbcOp::GetBuiltinClosure { builtin_idx, .. }
        | HbcOp::JmpBuiltinIs { builtin_idx, .. }
        | HbcOp::JmpBuiltinIsNot { builtin_idx, .. } => {
            !is_pure_helper_builtin(version, builtin_idx)
        }
        HbcOp::CallBuiltin { builtin_idx, .. } => !matches!(
            HbcBuiltin::from_index(version, builtin_idx),
            Some(HbcBuiltin::HermesBuiltinGeneratorSetDelegated)
        ),
        _ => true,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum EnvTag {
    Bottom,
    NonEnv,
    OuterEnv,
    ReifiedEnv,
    ReifiedElem,
    Conflict,
}

impl EnvTag {
    #[inline]
    fn meet(self, other: Self) -> Self {
        if self == other {
            return self;
        }
        match (self, other) {
            (Self::Bottom, x) | (x, Self::Bottom) => x,
            (Self::Conflict, _) | (_, Self::Conflict) => Self::Conflict,
            (Self::ReifiedEnv, _) | (_, Self::ReifiedEnv) => Self::Conflict,
            (Self::ReifiedElem, _) | (_, Self::ReifiedElem) => Self::ReifiedElem,
            (Self::OuterEnv, Self::NonEnv) | (Self::NonEnv, Self::OuterEnv) => Self::NonEnv,
            _ => Self::NonEnv,
        }
    }
}

/// Flow-sensitive per-PC forward dataflow detecting inner `CreateTopLevelEnvironment`
/// / `CreateInnerEnvironment` / `CreateEnvironmentV98` handles stored as values into
/// outer environment slots (`LowerGeneratorFunction.cpp`) that never escape to
/// closures or child environments, accurately handling virtual register reuse across
/// basic blocks.
fn compute_reified_env_ops(
    version: HbcVersion,
    insns: &[erek_hbc::isa::DecodedInst],
    frame_size: u32,
    max_reg: u16,
    raw_try_blocks: &[RawTryBlock],
    resolved_long_argc: &[Option<u32>],
) -> Vec<ReifiedEnvOp> {
    let n = insns.len();
    let mut out = vec![ReifiedEnvOp::None; n];
    if !version.is_v1() {
        return out;
    }

    let has_any_cand = insns.iter().any(|i| {
        matches!(
            i.op,
            HbcOp::CreateTopLevelEnvironment { .. }
                | HbcOp::CreateInnerEnvironment { .. }
                | HbcOp::CreateEnvironmentV98 { .. }
        )
    });
    if !has_any_cand {
        return out;
    }

    let num_regs = usize::from(max_reg) + 1;
    if num_regs > 512 || n.saturating_mul(num_regs) > 250_000 {
        return out;
    }

    // Pass 1: discover outer-env registers (`GetParentEnvironment(0)` /
    // `CreateFunctionEnvironment`) and which outer `slot`s are written by
    // `CreateTopLevelEnvironment` / `CreateEnvironmentV98` allocations.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum DiscTag {
        Bottom,
        Other,
        Outer,
        Alloc(u32),
    }

    let mut disc_in = vec![DiscTag::Bottom; n * num_regs];
    disc_in[..num_regs].fill(DiscTag::Other);
    let mut in_queue = vec![false; n];
    let mut worklist: Vec<usize> = vec![0];
    in_queue[0] = true;
    let mut after_disc = vec![DiscTag::Other; num_regs];

    let merge_disc = |target: usize,
                      src: &[DiscTag],
                      disc_in: &mut [DiscTag],
                      in_queue: &mut [bool],
                      worklist: &mut Vec<usize>| {
        if target >= n {
            return;
        }
        let base = target * num_regs;
        let mut changed = false;
        for (idx, &s) in src.iter().enumerate() {
            let cur = disc_in[base + idx];
            let next = if cur == s {
                cur
            } else {
                match (cur, s) {
                    (DiscTag::Bottom, x) | (x, DiscTag::Bottom) => x,
                    _ => DiscTag::Other,
                }
            };
            if next != cur {
                disc_in[base + idx] = next;
                changed = true;
            }
        }
        if changed && !in_queue[target] {
            in_queue[target] = true;
            worklist.push(target);
        }
    };

    while let Some(pc) = worklist.pop() {
        in_queue[pc] = false;
        let row = &disc_in[(pc * num_regs)..((pc + 1) * num_regs)];
        after_disc.copy_from_slice(row);

        // Pre-throw state reaches covering catch handlers.
        for rtb in raw_try_blocks {
            let s = rtb.start as usize;
            let e = s.saturating_add(rtb.len as usize);
            if s <= pc && pc < e {
                for rc in &rtb.catches {
                    merge_disc(
                        rc.handler as usize,
                        &after_disc,
                        &mut disc_in,
                        &mut in_queue,
                        &mut worklist,
                    );
                }
            }
        }

        let op = &insns[pc].op;
        match *op {
            HbcOp::GetParentEnvironment { dst, level: 0 }
            | HbcOp::CreateFunctionEnvironment { dst, .. } => {
                after_disc[dst.0 as usize] = DiscTag::Outer;
            }
            HbcOp::CreateTopLevelEnvironment { dst, .. }
            | HbcOp::CreateInnerEnvironment { dst, .. }
            | HbcOp::CreateEnvironmentV98 { dst, .. } => {
                after_disc[dst.0 as usize] = DiscTag::Alloc(pc as u32);
            }
            HbcOp::Mov { dst, src } => {
                after_disc[dst.0 as usize] = after_disc[src.0 as usize];
            }
            _ => {
                op.for_each_reg_write(|w| {
                    after_disc[w.0 as usize] = DiscTag::Other;
                });
            }
        }

        if is_noreturn_call_builtin(version, op) {
            continue;
        }
        for_each_normal_succ(op, pc, n, |succ| {
            merge_disc(
                succ,
                &after_disc,
                &mut disc_in,
                &mut in_queue,
                &mut worklist,
            );
        });
    }

    let mut cand_slots: std::collections::BTreeSet<u16> = std::collections::BTreeSet::new();
    let mut poisoned_slots: std::collections::BTreeSet<u16> = std::collections::BTreeSet::new();
    let mut slot_alloc_pcs: std::collections::BTreeMap<u16, Vec<usize>> =
        std::collections::BTreeMap::new();
    for (pc, inst) in insns.iter().enumerate() {
        let row = &disc_in[(pc * num_regs)..((pc + 1) * num_regs)];
        if row[0] == DiscTag::Bottom {
            continue;
        }
        if let HbcOp::StoreToEnvironment { env, slot, value }
        | HbcOp::StoreNPToEnvironment { env, slot, value } = inst.op
            && row[env.0 as usize] == DiscTag::Outer
        {
            if let DiscTag::Alloc(alloc_pc) = row[value.0 as usize] {
                cand_slots.insert(slot);
                slot_alloc_pcs
                    .entry(slot)
                    .or_default()
                    .push(alloc_pc as usize);
            } else {
                poisoned_slots.insert(slot);
            }
        }
    }
    cand_slots.retain(|s| !poisoned_slots.contains(s));
    if cand_slots.is_empty() || cand_slots.len() > 32 {
        return out;
    }

    // Pass 2: validate each candidate outer slot independently with flow-sensitive `EnvTag`.
    let mut accepted_slots: Vec<u16> = Vec::new();
    let mut accepted_alloc_pcs = vec![false; n];
    let mut in_tags = vec![EnvTag::Bottom; n * num_regs];
    let mut after_tags = vec![EnvTag::NonEnv; num_regs];

    for &cand_slot in &cand_slots {
        let mut active_allocs = vec![false; n];
        if let Some(apcs) = slot_alloc_pcs.get(&cand_slot) {
            for &apc in apcs {
                active_allocs[apc] = true;
            }
        }

        in_tags.fill(EnvTag::Bottom);
        for tag in in_tags.iter_mut().take(num_regs) {
            *tag = EnvTag::NonEnv;
        }
        in_queue.fill(false);
        worklist.clear();
        worklist.push(0);
        in_queue[0] = true;

        let merge_env = |target: usize,
                         src: &[EnvTag],
                         in_tags: &mut [EnvTag],
                         in_queue: &mut [bool],
                         worklist: &mut Vec<usize>| {
            if target >= n {
                return;
            }
            let base = target * num_regs;
            let mut changed = false;
            for (idx, &s) in src.iter().enumerate() {
                let cur = in_tags[base + idx];
                let next = cur.meet(s);
                if next != cur {
                    in_tags[base + idx] = next;
                    changed = true;
                }
            }
            if changed && !in_queue[target] {
                in_queue[target] = true;
                worklist.push(target);
            }
        };

        while let Some(pc) = worklist.pop() {
            in_queue[pc] = false;
            let row = &in_tags[(pc * num_regs)..((pc + 1) * num_regs)];
            after_tags.copy_from_slice(row);

            for rtb in raw_try_blocks {
                let s = rtb.start as usize;
                let e = s.saturating_add(rtb.len as usize);
                if s <= pc && pc < e {
                    for rc in &rtb.catches {
                        merge_env(
                            rc.handler as usize,
                            &after_tags,
                            &mut in_tags,
                            &mut in_queue,
                            &mut worklist,
                        );
                    }
                }
            }

            let op = &insns[pc].op;
            match *op {
                HbcOp::GetParentEnvironment { dst, level: 0 }
                | HbcOp::CreateFunctionEnvironment { dst, .. } => {
                    after_tags[dst.0 as usize] = EnvTag::OuterEnv;
                }
                HbcOp::CreateTopLevelEnvironment { dst, .. }
                | HbcOp::CreateInnerEnvironment { dst, .. }
                | HbcOp::CreateEnvironmentV98 { dst, .. }
                    if active_allocs[pc] =>
                {
                    after_tags[dst.0 as usize] = EnvTag::ReifiedEnv;
                }
                HbcOp::LoadFromEnvironment { dst, env, slot } => {
                    after_tags[dst.0 as usize] =
                        if after_tags[env.0 as usize] == EnvTag::OuterEnv && slot == cand_slot {
                            EnvTag::ReifiedEnv
                        } else if after_tags[env.0 as usize] == EnvTag::ReifiedEnv {
                            EnvTag::ReifiedElem
                        } else {
                            EnvTag::NonEnv
                        };
                }
                HbcOp::Mov { dst, src } => {
                    after_tags[dst.0 as usize] = after_tags[src.0 as usize];
                }
                _ => {
                    op.for_each_reg_write(|w| {
                        after_tags[w.0 as usize] = EnvTag::NonEnv;
                    });
                }
            }

            if is_noreturn_call_builtin(version, op) {
                continue;
            }
            for_each_normal_succ(op, pc, n, |succ| {
                merge_env(
                    succ,
                    &after_tags,
                    &mut in_tags,
                    &mut in_queue,
                    &mut worklist,
                );
            });
        }

        // Verify all reachable instructions for `cand_slot`.
        let mut valid = true;
        for (pc, inst) in insns.iter().enumerate() {
            let row = &in_tags[(pc * num_regs)..((pc + 1) * num_regs)];
            if row[0] == EnvTag::Bottom {
                continue;
            }
            let op = &inst.op;

            if let HbcOp::ThrowIfEmpty { src, .. } = *op
                && row[src.0 as usize] == EnvTag::ReifiedElem
            {
                valid = false;
                break;
            }

            if let HbcOp::StoreToEnvironment { env, slot, value }
            | HbcOp::StoreNPToEnvironment { env, slot, value } = *op
                && row[env.0 as usize] == EnvTag::OuterEnv
                && slot == cand_slot
                && row[value.0 as usize] != EnvTag::ReifiedEnv
            {
                valid = false;
                break;
            }

            // If `CreateEnvironmentV98` is reified, its `parent_env` must not be an outer/non-empty env
            // whose parent chain is traversed (`GetEnvironmentV98` on `ReifiedEnv` is rejected below).
            let mut bad_read = false;
            let mut check_read = |r: Reg| {
                let tag = row[r.0 as usize];
                if tag == EnvTag::Conflict {
                    bad_read = true;
                    return;
                }
                if tag != EnvTag::ReifiedEnv {
                    return;
                }
                let allowed = match *op {
                    HbcOp::LoadFromEnvironment { env, .. } => env == r,
                    HbcOp::StoreToEnvironment { env, slot, value }
                    | HbcOp::StoreNPToEnvironment { env, slot, value } => {
                        (env == r && row[value.0 as usize] != EnvTag::ReifiedEnv)
                            || (value == r
                                && row[env.0 as usize] == EnvTag::OuterEnv
                                && slot == cand_slot)
                    }
                    HbcOp::Mov { src, .. } => src == r,
                    _ => false,
                };
                if !allowed {
                    bad_read = true;
                }
            };
            op.for_each_reg_read_with_frame_for(version, frame_size, &mut check_read);
            if let HbcOp::CacheNewObject { dst, .. } = *op {
                check_read(dst);
            }
            if let Some(argc) = resolved_long_argc[pc] {
                for k in 0..argc {
                    let Some(r) = call_arg_reg_for(version, frame_size, k) else {
                        break;
                    };
                    check_read(r);
                }
            }
            if bad_read {
                valid = false;
                break;
            }
        }

        if valid {
            accepted_slots.push(cand_slot);
            for (pc, &a) in active_allocs.iter().enumerate() {
                if a {
                    accepted_alloc_pcs[pc] = true;
                }
            }
        }
    }

    if accepted_slots.is_empty() {
        return out;
    }

    // Final combined forward pass over all `accepted_slots` to emit `ReifiedEnvOp` per `pc`.
    in_tags.fill(EnvTag::Bottom);
    for tag in in_tags.iter_mut().take(num_regs) {
        *tag = EnvTag::NonEnv;
    }
    in_queue.fill(false);
    worklist.clear();
    worklist.push(0);
    in_queue[0] = true;

    while let Some(pc) = worklist.pop() {
        in_queue[pc] = false;
        let row = &in_tags[(pc * num_regs)..((pc + 1) * num_regs)];
        after_tags.copy_from_slice(row);

        for rtb in raw_try_blocks {
            let s = rtb.start as usize;
            let e = s.saturating_add(rtb.len as usize);
            if s <= pc && pc < e {
                for rc in &rtb.catches {
                    let target = rc.handler as usize;
                    if target < n {
                        let base = target * num_regs;
                        let mut changed = false;
                        for (idx, &st) in after_tags.iter().enumerate() {
                            let cur = in_tags[base + idx];
                            let next = cur.meet(st);
                            if next != cur {
                                in_tags[base + idx] = next;
                                changed = true;
                            }
                        }
                        if changed && !in_queue[target] {
                            in_queue[target] = true;
                            worklist.push(target);
                        }
                    }
                }
            }
        }

        let op = &insns[pc].op;
        match *op {
            HbcOp::GetParentEnvironment { dst, level: 0 }
            | HbcOp::CreateFunctionEnvironment { dst, .. } => {
                after_tags[dst.0 as usize] = EnvTag::OuterEnv;
            }
            HbcOp::CreateTopLevelEnvironment { dst, .. }
            | HbcOp::CreateInnerEnvironment { dst, .. }
            | HbcOp::CreateEnvironmentV98 { dst, .. }
                if accepted_alloc_pcs[pc] =>
            {
                after_tags[dst.0 as usize] = EnvTag::ReifiedEnv;
            }
            HbcOp::LoadFromEnvironment { dst, env, slot } => {
                after_tags[dst.0 as usize] = if after_tags[env.0 as usize] == EnvTag::OuterEnv
                    && accepted_slots.contains(&slot)
                {
                    EnvTag::ReifiedEnv
                } else {
                    EnvTag::NonEnv
                };
            }
            HbcOp::Mov { dst, src } => {
                after_tags[dst.0 as usize] = after_tags[src.0 as usize];
            }
            _ => {
                op.for_each_reg_write(|w| {
                    after_tags[w.0 as usize] = EnvTag::NonEnv;
                });
            }
        }

        if is_noreturn_call_builtin(version, op) {
            continue;
        }
        for_each_normal_succ(op, pc, n, |succ| {
            if succ < n {
                let base = succ * num_regs;
                let mut changed = false;
                for (idx, &st) in after_tags.iter().enumerate() {
                    let cur = in_tags[base + idx];
                    let next = cur.meet(st);
                    if next != cur {
                        in_tags[base + idx] = next;
                        changed = true;
                    }
                }
                if changed && !in_queue[succ] {
                    in_queue[succ] = true;
                    worklist.push(succ);
                }
            }
        });
    }

    for (pc, inst) in insns.iter().enumerate() {
        let row = &in_tags[(pc * num_regs)..((pc + 1) * num_regs)];
        if row[0] == EnvTag::Bottom {
            continue;
        }
        match inst.op {
            HbcOp::CreateTopLevelEnvironment { .. }
            | HbcOp::CreateInnerEnvironment { .. }
            | HbcOp::CreateEnvironmentV98 { .. }
                if accepted_alloc_pcs[pc] =>
            {
                out[pc] = ReifiedEnvOp::Alloc;
            }
            HbcOp::LoadFromEnvironment { env, .. } if row[env.0 as usize] == EnvTag::ReifiedEnv => {
                out[pc] = ReifiedEnvOp::LoadSlot;
            }
            HbcOp::StoreToEnvironment { env, .. } | HbcOp::StoreNPToEnvironment { env, .. }
                if row[env.0 as usize] == EnvTag::ReifiedEnv =>
            {
                out[pc] = ReifiedEnvOp::StoreSlot;
            }
            _ => {}
        }
    }

    out
}

fn for_each_normal_succ(op: &HbcOp, pc: usize, insns_len: usize, mut f: impl FnMut(usize)) {
    match *op {
        HbcOp::Unreachable | HbcOp::Ret { .. } | HbcOp::Throw { .. } => {}
        HbcOp::Jmp { target } => f(target.0 as usize),
        HbcOp::JmpTrue { target, .. }
        | HbcOp::JmpFalse { target, .. }
        | HbcOp::JmpUndefined { target, .. }
        | HbcOp::JmpTypeOfIs { target, .. }
        | HbcOp::JmpBuiltinIs { target, .. }
        | HbcOp::JmpBuiltinIsNot { target, .. }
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
        | HbcOp::JStrictNotEqual { target, .. } => {
            f(target.0 as usize);
            if pc + 1 < insns_len {
                f(pc + 1);
            }
        }
        HbcOp::SwitchImm {
            default_target,
            ref cases,
            ..
        }
        | HbcOp::UIntSwitchImm {
            default_target,
            ref cases,
            ..
        } => {
            f(default_target.0 as usize);
            for &(_, lbl) in cases {
                f(lbl.0 as usize);
            }
        }
        HbcOp::StringSwitchImm {
            default_target,
            ref cases,
            ..
        } => {
            f(default_target.0 as usize);
            for &(_, lbl) in cases {
                f(lbl.0 as usize);
            }
        }
        _ => {
            if pc + 1 < insns_len {
                f(pc + 1);
            }
        }
    }
}

/// Identify `CreateThis` / `CreateThisForNew { dst: r_this }` instructions whose live
/// range is strictly confined to `Mov -> r_{this_arg}` before `Construct` or
/// `CallWithNewTarget(callee == new_target)` and `SelectObject` in the same straight-line
/// segment, with zero escaping reads along post-`SelectObject` normal edges or covering
/// exception-handler edges.
#[allow(
    clippy::too_many_arguments,
    reason = "per-function pre-CFG slice views passed directly without wrapper allocation"
)]
fn compute_non_escaping_create_this(
    version: HbcVersion,
    insns: &[erek_hbc::isa::DecodedInst],
    frame_size: u32,
    param_slots: u32,
    jump_targets: &[bool],
    raw_try_blocks: &[RawTryBlock],
    save_gen_yield_reg: &[Option<Reg>],
    folded_resume_jmp: &[Option<usize>],
    resolved_long_argc: &[Option<u32>],
    folded_empty_this_check: &[bool],
    reified_env_op: &[ReifiedEnvOp],
) -> Vec<bool> {
    let n = insns.len();
    let mut out = vec![false; n];
    let Some(this_arg_reg) = call_this_reg_for(version, frame_size) else {
        return out;
    };

    let mut visited = vec![false; n];
    let mut workstack: Vec<usize> = Vec::new();

    for pc in 0..n {
        let r_this = match insns[pc].op {
            HbcOp::CreateThis { dst, .. } | HbcOp::CreateThisForNew { dst, .. } => dst,
            _ => continue,
        };
        if r_this == this_arg_reg {
            continue;
        }

        let mut mov_pc: Option<usize> = None;
        let mut construct_info: Option<(usize, Reg)> = None;
        let mut sel_info: Option<(usize, Reg)> = None;

        for step in (pc + 1)..n {
            if jump_targets[step] {
                break;
            }
            let op = &insns[step].op;
            if mov_pc.is_none() {
                if let HbcOp::Mov { dst, src } = *op
                    && src == r_this
                    && dst == this_arg_reg
                {
                    mov_pc = Some(step);
                    continue;
                }
                if op.is_terminator()
                    || insn_reads_reg(
                        version,
                        op,
                        frame_size,
                        resolved_long_argc[step],
                        save_gen_yield_reg[step],
                        r_this,
                    )
                    || insn_writes_reg(op, r_this)
                {
                    break;
                }
            } else if construct_info.is_none() {
                let matched_ctor_dst = match *op {
                    HbcOp::Construct { dst: r_c, .. } => Some(r_c),
                    HbcOp::CallWithNewTarget {
                        dst: r_c,
                        callee,
                        new_target,
                        ..
                    } if callee == new_target => Some(r_c),
                    _ => None,
                };
                if let Some(r_c) = matched_ctor_dst {
                    if r_c != r_this
                        && !insn_reads_reg(
                            version,
                            op,
                            frame_size,
                            resolved_long_argc[step],
                            save_gen_yield_reg[step],
                            r_this,
                        )
                    {
                        construct_info = Some((step, r_c));
                        continue;
                    }
                    break;
                }
                if op.is_terminator()
                    || insn_reads_reg(
                        version,
                        op,
                        frame_size,
                        resolved_long_argc[step],
                        save_gen_yield_reg[step],
                        r_this,
                    )
                    || insn_writes_reg(op, r_this)
                    || insn_reads_reg(
                        version,
                        op,
                        frame_size,
                        resolved_long_argc[step],
                        save_gen_yield_reg[step],
                        this_arg_reg,
                    )
                    || insn_writes_reg(op, this_arg_reg)
                {
                    break;
                }
            } else if let Some((_, r_c)) = construct_info {
                if let HbcOp::SelectObject {
                    dst: sel_dst,
                    this_obj,
                    constructed,
                } = *op
                {
                    if this_obj == r_this && constructed == r_c {
                        sel_info = Some((step, sel_dst));
                    }
                    break;
                }
                if op.is_terminator()
                    || insn_reads_reg(
                        version,
                        op,
                        frame_size,
                        resolved_long_argc[step],
                        save_gen_yield_reg[step],
                        r_this,
                    )
                    || insn_writes_reg(op, r_this)
                    || insn_writes_reg(op, r_c)
                {
                    break;
                }
            }
        }

        let Some((sel_pc, sel_dst)) = sel_info else {
            continue;
        };

        visited.fill(false);
        workstack.clear();

        let push_seed = |target: usize, visited: &mut [bool], stack: &mut Vec<usize>| {
            if target < n && !visited[target] {
                visited[target] = true;
                stack.push(target);
            }
        };

        for step in (pc + 1)..sel_pc {
            if compute_ir_may_throw(
                version,
                &insns[step].op,
                param_slots,
                save_gen_yield_reg[step].is_some(),
                false,
                false,
                folded_empty_this_check[step],
                reified_env_op[step],
            ) {
                push_covering_handlers(step, raw_try_blocks, &mut visited, &mut workstack, n);
            }
        }
        if sel_dst != r_this && sel_pc + 1 < n && !insns[sel_pc].op.is_terminator() {
            push_seed(sel_pc + 1, &mut visited, &mut workstack);
        }

        let mut escapes = false;
        while let Some(cur) = workstack.pop() {
            let op = &insns[cur].op;
            if insn_reads_reg(
                version,
                op,
                frame_size,
                resolved_long_argc[cur],
                save_gen_yield_reg[cur],
                r_this,
            ) {
                escapes = true;
                break;
            }
            if cur != pc
                && compute_ir_may_throw(
                    version,
                    op,
                    param_slots,
                    save_gen_yield_reg[cur].is_some(),
                    false,
                    false,
                    folded_empty_this_check[cur],
                    reified_env_op[cur],
                )
            {
                push_covering_handlers(cur, raw_try_blocks, &mut visited, &mut workstack, n);
            }
            if insn_writes_reg(op, r_this) {
                continue;
            }
            if let Some(dest_pc) = folded_resume_jmp[cur] {
                push_seed(dest_pc, &mut visited, &mut workstack);
                continue;
            }
            if is_noreturn_call_builtin(version, op) {
                continue;
            }
            match *op {
                HbcOp::Unreachable | HbcOp::Ret { .. } | HbcOp::Throw { .. } => {}
                HbcOp::Jmp { target } => push_seed(target.0 as usize, &mut visited, &mut workstack),
                HbcOp::JmpTrue { target, .. }
                | HbcOp::JmpFalse { target, .. }
                | HbcOp::JmpUndefined { target, .. }
                | HbcOp::JmpTypeOfIs { target, .. }
                | HbcOp::JmpBuiltinIs { target, .. }
                | HbcOp::JmpBuiltinIsNot { target, .. }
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
                | HbcOp::JStrictNotEqual { target, .. } => {
                    push_seed(target.0 as usize, &mut visited, &mut workstack);
                    push_seed(cur + 1, &mut visited, &mut workstack);
                }
                HbcOp::SwitchImm {
                    default_target,
                    ref cases,
                    ..
                }
                | HbcOp::UIntSwitchImm {
                    default_target,
                    ref cases,
                    ..
                } => {
                    push_seed(default_target.0 as usize, &mut visited, &mut workstack);
                    for &(_, lbl) in cases {
                        push_seed(lbl.0 as usize, &mut visited, &mut workstack);
                    }
                }
                HbcOp::StringSwitchImm {
                    default_target,
                    ref cases,
                    ..
                } => {
                    push_seed(default_target.0 as usize, &mut visited, &mut workstack);
                    for &(_, lbl) in cases {
                        push_seed(lbl.0 as usize, &mut visited, &mut workstack);
                    }
                }
                HbcOp::SaveGenerator { target } if save_gen_yield_reg[cur].is_some() => {
                    push_seed(target.0 as usize, &mut visited, &mut workstack);
                }
                _ => {
                    push_seed(cur + 1, &mut visited, &mut workstack);
                }
            }
        }

        if !escapes {
            out[pc] = true;
        }
    }
    out
}

fn push_covering_handlers(
    pc: usize,
    raw_try_blocks: &[RawTryBlock],
    visited: &mut [bool],
    workstack: &mut Vec<usize>,
    insns_len: usize,
) {
    for rtb in raw_try_blocks {
        let start = rtb.start as usize;
        let end = start.saturating_add(rtb.len as usize);
        if start <= pc && pc < end {
            for rc in &rtb.catches {
                let h = rc.handler as usize;
                if h < insns_len && !visited[h] {
                    visited[h] = true;
                    workstack.push(h);
                }
            }
        }
    }
}

#[inline]
fn insn_reads_reg(
    version: HbcVersion,
    op: &HbcOp,
    frame_size: u32,
    long_argc: Option<u32>,
    save_yield: Option<Reg>,
    target: Reg,
) -> bool {
    if save_yield == Some(target) {
        return true;
    }
    if let HbcOp::CacheNewObject { dst, .. } = *op
        && dst == target
    {
        return true;
    }
    if matches!(op, HbcOp::CallWithNewTargetLong { .. })
        && let Some(argc) = long_argc
    {
        for k in 0..argc {
            let Some(r) = call_arg_reg_for(version, frame_size, k) else {
                break;
            };
            if r == target {
                return true;
            }
        }
    }
    let mut found = false;
    op.for_each_reg_read_with_frame_for(version, frame_size, |r| {
        if r == target {
            found = true;
        }
    });
    found
}

#[inline]
fn insn_writes_reg(op: &HbcOp, target: Reg) -> bool {
    let mut found = false;
    op.for_each_reg_write(|w| {
        if w == target {
            found = true;
        }
    });
    found
}

/// Check whether `NewArray` / `NewFastArray { dst, size }` is either `size == 0`
/// or has an explicit `PutOwnByIndex` / `DefineOwnByIndex` / `DefineOwnInDenseArray`
/// writing `index == size - 1` on `dst` in the same straight-line segment before
/// `dst` is overwritten or control transfers.
fn compute_dense_new_array(
    insns: &[erek_hbc::isa::DecodedInst],
    jump_targets: &[bool],
) -> Vec<bool> {
    let n = insns.len();
    let mut out = vec![false; n];
    for pc in 0..n {
        let (dst, size) = match insns[pc].op {
            HbcOp::NewArray { dst, size } | HbcOp::NewFastArray { dst, size } => (dst, size),
            _ => continue,
        };
        if size == 0 {
            out[pc] = true;
            continue;
        }
        let needed_last = u32::from(size - 1);
        for step in (pc + 1)..n {
            if jump_targets[step] {
                break;
            }
            let fills_last = match insns[step].op {
                HbcOp::PutOwnByIndex { obj, index, .. }
                | HbcOp::DefineOwnByIndex { obj, index, .. } => obj == dst && index == needed_last,
                HbcOp::DefineOwnInDenseArray { array, index, .. } => {
                    array == dst && u32::from(index) == needed_last
                }
                _ => false,
            };
            if fills_last {
                out[pc] = true;
                break;
            }
            let mut overwritten = false;
            insns[step].op.for_each_reg_write(|w| {
                if w == dst {
                    overwritten = true;
                }
            });
            if overwritten || insns[step].op.is_terminator() {
                break;
            }
        }
    }
    out
}
