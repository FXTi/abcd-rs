//! Hermes `.hbc` → `erek-lift-core` CFG adapter, frame-tail call validation,
//! `try`-region post-throw splitting (`R2-D1`), and local pattern pre-analysis.

use erek_hbc_file::{HbcFile, HbcFunction};
use erek_hbc_isa::{HbcBuiltin, HbcOp, HbcVersion, Reg, call_arg_reg, call_this_reg};
use erek_lift_core::{
    CfgInsn, InsnControl, RawCatch, RawCfg, RawTryBlock, RegOrAcc, build_raw_cfg,
};

use crate::error::LiftError;

/// Per-function pre-CFG facts and validation results.
pub(crate) struct FuncBytecodeFacts {
    /// Built `erek-lift-core` basic-block CFG.
    pub raw_cfg: RawCfg,
    /// Grouped `try` blocks in inner-first dispatch priority (`R2-M7`).
    pub raw_try_blocks: Vec<RawTryBlock>,
    /// Whether block `0` has any incoming branch or catch handler edge (requiring
    /// a dedicated zero-predecessor `pre_entry` trampoline block).
    pub needs_pre_entry: bool,
    /// Whether `CreateEnvironment` or `GetEnvironment` appears in this function.
    pub has_env_ops: bool,
    /// Minimum slot count required by `LoadFromEnvironment` / `Store*ToEnvironment`.
    pub min_env_slots: u16,
    /// Synthetic Braun SSA slot carrying yielded/awaited coroutine resume values.
    pub coro_reg: Option<RegOrAcc>,
    /// For `SaveGenerator` at `pc` immediately followed by `Ret { value }`, stores `Some(value)`.
    pub save_gen_yield_reg: Vec<Option<Reg>>,
    /// `true` when `CreateThis` at `pc` never escapes outside its paired `Construct` + `SelectObject`.
    pub non_escaping_create_this: Vec<bool>,
    /// `true` when `NewArray` at `pc` has `size == 0` or is densely filled up to `size - 1`.
    pub dense_new_array: Vec<bool>,
    /// For `JmpTrue` / `JmpFalse` on `ResumeGenerator::is_return` at `pc` inside
    /// `async` functions (`spawnAsync`), stores `Some(dest_pc)`.
    pub folded_resume_jmp: Vec<Option<usize>>,
    /// Exact IR-level `may_throw` flag per instruction index.
    pub insn_may_throw: Vec<bool>,
}

struct HbcCfgInsn<'a> {
    op: &'a HbcOp,
    frame_size: u32,
    may_throw: bool,
    is_protected: bool,
    force_split_after: bool,
    insns_len: usize,
    coro_reg: Option<RegOrAcc>,
    save_gen_yield: Option<Reg>,
    folded_jump: Option<usize>,
}

impl CfgInsn for HbcCfgInsn<'_> {
    fn control(&self, pc: usize) -> InsnControl {
        if let Some(dest_pc) = self.folded_jump {
            return InsnControl::Jump {
                target: dest_pc,
                conditional: false,
            };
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
            .for_each_reg_read_with_frame(self.frame_size, |r| f(RegOrAcc::Reg(r.0 as u16)));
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
    let insns = &func.instructions;
    let n = insns.len();
    if n == 0 {
        return Err(LiftError::Cfg {
            func_id: func.id,
            source: erek_lift_core::CfgError::EmptyBytecode,
        });
    }

    let mut max_reg: u16 = 0;
    let mut has_env_ops = false;
    let mut min_env_slots: u16 = 0;
    let mut saw_coro_op = has_coro_semantics;
    let mut needs_pre_entry = false;
    let mut jump_targets = vec![false; n];

    for (pc, inst) in insns.iter().enumerate() {
        // Validate outgoing call frame-tail slots before reading them.
        match inst.op {
            HbcOp::Call { argc, .. }
            | HbcOp::Construct { argc, .. }
            | HbcOp::CallBuiltin { argc, .. } => {
                if argc == 0 || call_arg_reg(func.frame_size, argc - 1).is_none() {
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
                if argc_u32 == 0 || call_arg_reg(func.frame_size, argc_u32 - 1).is_none() {
                    return Err(LiftError::InvalidCallFrameSlot {
                        func_id: func.id,
                        pc,
                        argc: argc_u32,
                        frame_size: func.frame_size,
                    });
                }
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
            .for_each_reg_read_with_frame(func.frame_size, &mut observe_reg);
        inst.op.for_each_reg_write(&mut observe_reg);
        if let Some(reg) = bad_reg {
            return Err(LiftError::RegIndexOverflow {
                func_id: func.id,
                reg,
            });
        }

        match inst.op {
            HbcOp::CreateEnvironment { .. } | HbcOp::GetEnvironment { .. } => {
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

    let coro_reg = if saw_coro_op {
        let creg = max_reg.checked_add(1).ok_or(LiftError::RegIndexOverflow {
            func_id: func.id,
            reg: u32::from(max_reg) + 1,
        })?;
        Some(RegOrAcc::Reg(creg))
    } else {
        None
    };

    // Convert and group `ExceptionHandlerInfo` byte offsets into `RawTryBlock`s.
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

    let param_slots = func.param_count_incl_this.max(1);
    let non_escaping_create_this = compute_non_escaping_create_this(
        file.version,
        insns,
        func.frame_size,
        param_slots,
        &jump_targets,
        &raw_try_blocks,
        &save_gen_yield_reg,
        &folded_resume_jmp,
    );
    let dense_new_array = compute_dense_new_array(insns, &jump_targets);

    let mut insn_may_throw = Vec::with_capacity(n);
    for pc in 0..n {
        insn_may_throw.push(compute_ir_may_throw(
            file.version,
            &insns[pc].op,
            param_slots,
            save_gen_yield_reg[pc].is_some(),
            non_escaping_create_this[pc],
            dense_new_array[pc],
        ));
    }

    let mut cfg_insns = Vec::with_capacity(n);
    for pc in 0..n {
        cfg_insns.push(HbcCfgInsn {
            op: &insns[pc].op,
            frame_size: func.frame_size,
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
        insn_may_throw,
    })
}

/// Exact IR-level `may_throw` predicate matching the `erek_ir::Op` sequence emitted
/// by `translate` (`R2-C2`, `R2-D1`).
fn compute_ir_may_throw(
    version: HbcVersion,
    op: &HbcOp,
    param_slots: u32,
    is_save_gen_suspend: bool,
    is_pure_create_this: bool,
    is_dense_new_array: bool,
) -> bool {
    match *op {
        HbcOp::Unreachable
        | HbcOp::NewObject { .. }
        | HbcOp::NewObjectWithBuffer { .. }
        | HbcOp::Mov { .. }
        | HbcOp::Not { .. }
        | HbcOp::TypeOf { .. }
        | HbcOp::StrictEq { .. }
        | HbcOp::StrictNeq { .. }
        | HbcOp::GetEnvironment { .. }
        | HbcOp::StoreToEnvironment { .. }
        | HbcOp::StoreNPToEnvironment { .. }
        | HbcOp::LoadFromEnvironment { .. }
        | HbcOp::GetGlobalObject { .. }
        | HbcOp::GetNewTarget { .. }
        | HbcOp::CreateEnvironment { .. }
        | HbcOp::CreateInnerEnvironment { .. }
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
        | HbcOp::SwitchImm { .. }
        | HbcOp::StartGenerator
        | HbcOp::ResumeGenerator { .. }
        | HbcOp::CompleteGenerator
        | HbcOp::Jmp { .. }
        | HbcOp::JmpTrue { .. }
        | HbcOp::JmpFalse { .. }
        | HbcOp::JmpUndefined { .. }
        | HbcOp::JStrictEqual { .. }
        | HbcOp::JStrictNotEqual { .. } => false,

        HbcOp::LoadParam { param_idx, .. } => param_idx >= param_slots,
        HbcOp::NewArray { size, .. } => size > 0 && !is_dense_new_array,
        HbcOp::NewArrayWithBuffer {
            size_hint,
            static_elements,
            ..
        } => size_hint > static_elements,
        HbcOp::CreateThis { .. } => !is_pure_create_this,
        HbcOp::SaveGenerator { .. } => is_save_gen_suspend,
        HbcOp::GetBuiltinClosure { builtin_idx, .. } => !matches!(
            HbcBuiltin::from_index(version, builtin_idx),
            Some(
                HbcBuiltin::HermesBuiltinSpawnAsync
                    | HbcBuiltin::HermesBuiltinExportAll
                    | HbcBuiltin::HermesBuiltinCopyDataProperties
            )
        ),
        HbcOp::CallBuiltin { builtin_idx, .. } => !matches!(
            HbcBuiltin::from_index(version, builtin_idx),
            Some(HbcBuiltin::HermesBuiltinGeneratorSetDelegated)
        ),
        _ => true,
    }
}

/// Identify `CreateThis { dst: r_this }` instructions whose live range is strictly
/// confined to `Mov -> r_{this_arg}` before `Construct` and `SelectObject` in the
/// same straight-line segment, with zero escaping reads along post-`SelectObject`
/// normal edges or covering exception-handler edges.
#[allow(
    clippy::too_many_arguments,
    reason = "per-function pre-CFG slice views passed directly without wrapper allocation"
)]
fn compute_non_escaping_create_this(
    version: HbcVersion,
    insns: &[erek_hbc_isa::DecodedInst],
    frame_size: u32,
    param_slots: u32,
    jump_targets: &[bool],
    raw_try_blocks: &[RawTryBlock],
    save_gen_yield_reg: &[Option<Reg>],
    folded_resume_jmp: &[Option<usize>],
) -> Vec<bool> {
    let n = insns.len();
    let mut out = vec![false; n];
    let Some(this_arg_reg) = call_this_reg(frame_size) else {
        return out;
    };

    let mut visited = vec![false; n];
    let mut workstack: Vec<usize> = Vec::new();

    for pc in 0..n {
        let HbcOp::CreateThis { dst: r_this, .. } = insns[pc].op else {
            continue;
        };
        if r_this == this_arg_reg {
            continue;
        }

        // 1. Straight-line pattern match in `(pc + 1)..=sel_pc`:
        //    Mov { dst: this_arg_reg, src: r_this }
        //    ...
        //    Construct { dst: r_c, .. }   (with r_c != r_this)
        //    ...
        //    SelectObject { dst: sel_dst, this_obj: r_this, constructed: r_c }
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
                    || insn_reads_reg(op, frame_size, save_gen_yield_reg[step], r_this)
                    || insn_writes_reg(op, r_this)
                {
                    break;
                }
            } else if construct_info.is_none() {
                if let HbcOp::Construct { dst: r_c, .. } = *op {
                    if r_c != r_this
                        && !insn_reads_reg(op, frame_size, save_gen_yield_reg[step], r_this)
                    {
                        construct_info = Some((step, r_c));
                        continue;
                    }
                    break;
                }
                if op.is_terminator()
                    || insn_reads_reg(op, frame_size, save_gen_yield_reg[step], r_this)
                    || insn_writes_reg(op, r_this)
                    || insn_reads_reg(op, frame_size, save_gen_yield_reg[step], this_arg_reg)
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
                    || insn_reads_reg(op, frame_size, save_gen_yield_reg[step], r_this)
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

        // 2. Iterative workstack reachability check for `r_this` escaping along:
        //    - exception handlers covering any throwing `step in (pc + 1)..sel_pc`;
        //    - normal fallthrough after `sel_pc` when `sel_dst != r_this`.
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
            if insn_reads_reg(op, frame_size, save_gen_yield_reg[cur], r_this) {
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
            match *op {
                HbcOp::Unreachable | HbcOp::Ret { .. } | HbcOp::Throw { .. } => {}
                HbcOp::Jmp { target } => push_seed(target.0 as usize, &mut visited, &mut workstack),
                HbcOp::JmpTrue { target, .. }
                | HbcOp::JmpFalse { target, .. }
                | HbcOp::JmpUndefined { target, .. }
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
fn insn_reads_reg(op: &HbcOp, frame_size: u32, save_yield: Option<Reg>, target: Reg) -> bool {
    if save_yield == Some(target) {
        return true;
    }
    let mut found = false;
    op.for_each_reg_read_with_frame(frame_size, |r| {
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

/// Check whether `NewArray { dst, size }` is either `size == 0` or has an
/// explicit `PutOwnByIndex { obj: dst, index: size - 1 }` in the same straight-line
/// segment before `dst` is overwritten or control transfers.
fn compute_dense_new_array(
    insns: &[erek_hbc_isa::DecodedInst],
    jump_targets: &[bool],
) -> Vec<bool> {
    let n = insns.len();
    let mut out = vec![false; n];
    for pc in 0..n {
        let HbcOp::NewArray { dst, size } = insns[pc].op else {
            continue;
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
            if let HbcOp::PutOwnByIndex { obj, index, .. } = insns[step].op
                && obj == dst
                && index == needed_last
            {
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
