//! Hermes V1 (`v99`) instruction selection (`ADR-26` §2.2, `#111`).
//!
//! Lowers register-allocated [`erek_ir::FunctionData`] CFGs into `v99`-valid
//! [`erek_hbc_isa::HbcOp`] streams with:
//! - exhaustive `97`-variant `match &inst.op` coverage (**zero** `_ =>` wildcard);
//! - `Reg8` (`0..=255`) staging via [`ISEL_SCRATCH_REGS`] + `MovLong`;
//! - `SHLocals` outgoing call-tail staging via [`call_this_reg_for`] / [`call_arg_reg_for`];
//! - dense inline-cache (`IC`) slot allocation (`0..=254`, saturating at `0xFF`);
//! - `N21` catch-handler prologue & CSSA write-through stores.

mod calls_cls;
mod compute;
mod control_iter;
mod prop_env;

use std::collections::{BTreeMap, HashMap, HashSet};

use erek_hbc_file::V1_PROPERTY_CACHING_DISABLED;
use erek_hbc_isa::{
    HbcBuiltin, HbcOp, HbcVersion, Label, Reg, call_arg_reg_for, call_this_reg_for,
};
use erek_ir::{
    BinOp, BlockId, CallKind, Const, EdgeKind, FuncId, FunctionData, Loc, Modifiers, Module, Op,
    OwnStoreKind, Sym, ValueDef, ValueId,
};

use crate::copy_resolve::{emit_reg_copy, resolve_reg_copies};
use crate::error::LowerError;
use crate::layout::{BlockEmit, EdgeTrampoline, LayoutResult, finalize_function_layout};
use crate::pool::PoolInterner;
use crate::regalloc::{COPY_TEMP_REG, ISEL_SCRATCH_REGS, RegAlloc};

pub(crate) use calls_cls::extract_class_member_fids;

/// Immutable module-wide metadata shared across per-function instruction selection.
pub(crate) struct ModuleLowerInfo<'a> {
    /// `true` for root functions invoked without a closure environment (`global` & CJS entries).
    pub is_root_func: &'a [bool],
    /// `true` when function `fi` is an `Op::DefineClass` base constructor (`heritage` absent/`Hole`).
    pub is_ir_base_class_ctor: &'a [bool],
    /// `true` when function `fi` requires a valid parent `Environment` (`cur_env_reg` or `EnvBase::Current`).
    pub func_needs_parent_env: &'a [bool],
    /// `true` when function `fi` receives a 2-slot synthetic `[self, home_object]` closure environment.
    pub has_self_env: &'a [bool],
    /// `true` when `slot 1` of `fi`'s synthetic closure environment holds a guaranteed `[[HomeObject]]`.
    pub has_home_obj: &'a [bool],
    /// Function IDs representing `__erek_hbc_create_generator` or `MARKER_CREATE_GEN`.
    pub create_gen_fids: &'a [FuncId],
    /// Function IDs representing `__erek_hbc_spawn_async` or `MARKER_SPAWN_ASYNC`.
    pub spawn_async_fids: &'a [FuncId],
    /// Function IDs representing `__erek_hbc_check_this_uninit` (`ThrowIfThisInitialized`).
    pub check_this_uninit_fids: &'a [FuncId],
    /// Static Metro module name (`"cjs_module_{id}"`) → numeric `module_id` map.
    pub metro_module_ids: &'a BTreeMap<Sym, u32>,
}

/// Mutable per-function instruction-selection state.
pub(crate) struct IselCtx<'a, 'm> {
    pub module: &'m Module,
    pub info: &'m ModuleLowerInfo<'m>,
    pub pool: &'a mut PoolInterner,
    pub func_id: FuncId,
    pub func: &'m FunctionData,
    pub alloc: &'m RegAlloc,
    pub is_root: bool,
    pub is_strict: bool,
    pub frame_size: u32,
    pub rpo_of_bb: HashMap<BlockId, usize>,
    /// Values referenced as operands by at least one reachable instruction in `func_id`.
    pub used_vals: HashSet<ValueId>,
    /// Single-use `DefineFunc` ValueId -> inner `step_fid` elided into `CreateGenerator`.
    pub elided_gen_step_defs: HashMap<ValueId, FuncId>,
    /// Single-use `AllocClosure` ValueId -> inner `step_fid` elided into `CreateGenerator`.
    pub elided_gen_step_cls: HashMap<ValueId, FuncId>,
    /// Single-use `DefineFunc` ValueIds of `__erek_hbc_create_generator` / `MARKER_CREATE_GEN`.
    pub elided_cg_defs: HashSet<ValueId>,
    /// Values produced by `Op::AllocRegExp`.
    pub regexp_vals: HashSet<ValueId>,
    /// Next symbolic label ID (`>= alloc.rpo.len() as u32`).
    pub next_sym_label: u32,
    /// Deferred multi-successor normal-edge copy trampolines.
    pub trampolines: Vec<EdgeTrampoline>,
    /// Deduplicated `(from_bb, to_bb) -> sym_label` map for trampolines.
    pub tramp_cache: BTreeMap<(BlockId, BlockId), Label>,
    /// Property read IC counter (`0..=254`, saturating at `0xFF`).
    pub next_read_ic: u8,
    /// Property write IC counter (`0..=254`, saturating at `0xFF`).
    pub next_write_ic: u8,
    /// Private-name IC counter (`0..=254`, saturating at `0xFF`).
    pub next_private_ic: u8,
    /// Module-unique `GetTemplateObject` site counter.
    pub next_template_id: &'a mut u32,
    /// Module-unique `StringSwitchImm` table counter.
    pub next_string_switch_id: &'a mut u32,
    /// Current basic block being lowered.
    pub cur_bb: BlockId,
    /// Current instruction source location.
    pub cur_loc: Option<Loc>,
    /// Emitted instructions for `cur_bb`.
    pub cur_ops: Vec<HbcOp>,
    /// `(local_inst_idx, loc)` debug entries for `cur_bb`.
    pub cur_inst_locs: Vec<(usize, Loc)>,
    /// Block-internal symbolic labels `(sym_label, local_inst_idx)` for `cur_bb`.
    pub cur_internal_labels: Vec<(Label, usize)>,
}

impl<'m> IselCtx<'_, 'm> {
    /// Look up the allocated physical [`Reg`] of `val`.
    #[inline]
    pub fn reg_of(&self, val: ValueId) -> Result<Reg, LowerError> {
        self.alloc
            .allocation
            .get(&val)
            .copied()
            .ok_or(LowerError::UnallocatedOperand {
                func: self.func_id,
                value: val,
            })
    }

    /// Emit one `v99` [`HbcOp`] into `cur_bb`, recording `cur_loc` at its local index.
    #[inline]
    pub fn emit(&mut self, op: HbcOp) {
        let local_idx = self.cur_ops.len();
        if let Some(loc) = self.cur_loc {
            let already = self
                .cur_inst_locs
                .last()
                .is_some_and(|&(li, _)| li == local_idx);
            if !already {
                self.cur_inst_locs.push((local_idx, loc));
            }
        }
        self.cur_ops.push(op);
    }

    /// Emit `HbcOp::Mov { dst, src }` (`MovLong` when `> 255`), eliding identity copies.
    #[inline]
    pub fn emit_mov(&mut self, dst: Reg, src: Reg) {
        if dst != src {
            self.emit(HbcOp::Mov { dst, src });
        }
    }

    /// Allocate a fresh block-internal or trampoline symbolic [`Label`].
    #[inline]
    pub fn alloc_sym_label(&mut self) -> Label {
        let lbl = Label(self.next_sym_label);
        self.next_sym_label += 1;
        lbl
    }

    /// Bind `lbl` to the current instruction offset inside `cur_bb`.
    #[inline]
    pub fn bind_internal_label(&mut self, lbl: Label) {
        self.cur_internal_labels.push((lbl, self.cur_ops.len()));
    }

    /// Read `val` into a `Reg8` (`0..=255`), staging through `ISEL_SCRATCH_REGS[slot]` via
    /// `MovLong` only when `reg_of(val).0 > 255`.
    #[inline]
    pub fn read_reg8(&mut self, val: ValueId, slot: usize) -> Result<Reg, LowerError> {
        let r = self.reg_of(val)?;
        if r.0 <= 255 {
            Ok(r)
        } else {
            let s = ISEL_SCRATCH_REGS[slot];
            self.emit(HbcOp::Mov { dst: s, src: r });
            Ok(s)
        }
    }

    /// Copy `val` unconditionally into `ISEL_SCRATCH_REGS[slot]` (for in/out mutated operands).
    #[inline]
    pub fn copy_to_scratch(&mut self, val: ValueId, slot: usize) -> Result<Reg, LowerError> {
        let r = self.reg_of(val)?;
        let s = ISEL_SCRATCH_REGS[slot];
        self.emit_mov(s, r);
        Ok(s)
    }

    /// Prepare a `Reg8` destination for single-instruction emission, returning `(dst_reg8, writeback_high_reg)`.
    #[inline]
    pub fn prepare_dst_reg8(
        &self,
        res: Option<ValueId>,
        slot: usize,
    ) -> Result<(Reg, Option<Reg>), LowerError> {
        let Some(val) = res else {
            return Ok((ISEL_SCRATCH_REGS[slot], None));
        };
        let r = self.reg_of(val)?;
        if r.0 <= 255 {
            Ok((r, None))
        } else {
            Ok((ISEL_SCRATCH_REGS[slot], Some(r)))
        }
    }

    /// Complete a [`Self::prepare_dst_reg8`] writeback if `dst` lived above `r255`.
    #[inline]
    pub fn finish_dst(&mut self, wb: Option<Reg>, dst8: Reg) {
        if let Some(high) = wb {
            self.emit_mov(high, dst8);
        }
    }

    /// Write `src_reg` into `res` (`MovLong`-capable) at the end of a multi-instruction sequence.
    #[inline]
    pub fn write_result_reg(
        &mut self,
        res: Option<ValueId>,
        src_reg: Reg,
    ) -> Result<(), LowerError> {
        if let Some(dst_val) = res {
            let dst_reg = self.reg_of(dst_val)?;
            self.emit_mov(dst_reg, src_reg);
        }
        Ok(())
    }
    /// Allocate a dense property-read inline-cache index (`0..=254`, saturating at `0xFF`).
    #[inline]
    pub fn alloc_read_ic(&mut self) -> u8 {
        let idx = self.next_read_ic;
        if self.next_read_ic < V1_PROPERTY_CACHING_DISABLED {
            self.next_read_ic += 1;
        }
        idx
    }

    /// Allocate a dense property-write inline-cache index (`0..=254`, saturating at `0xFF`).
    #[inline]
    pub fn alloc_write_ic(&mut self) -> u8 {
        let idx = self.next_write_ic;
        if self.next_write_ic < V1_PROPERTY_CACHING_DISABLED {
            self.next_write_ic += 1;
        }
        idx
    }

    /// Allocate a dense private-name inline-cache index (`0..=254`, saturating at `0xFF`).
    #[inline]
    pub fn alloc_private_ic(&mut self) -> u8 {
        let idx = self.next_private_ic;
        if self.next_private_ic < V1_PROPERTY_CACHING_DISABLED {
            self.next_private_ic += 1;
        }
        idx
    }

    /// Stage `src_reg` into `SHLocals` outgoing `this` slot (`call_this_reg_for(V99, frame_size)`).
    #[inline]
    pub fn stage_call_this(&mut self, src_reg: Reg) -> Result<(), LowerError> {
        let slot = call_this_reg_for(HbcVersion::V99, self.frame_size)
            .ok_or(LowerError::RegisterOverflow(self.func_id))?;
        self.emit_mov(slot, src_reg);
        Ok(())
    }

    /// Stage `src_reg` into `SHLocals` outgoing argument slot `k` (`0` = `this`, `1..` = explicit args).
    #[inline]
    pub fn stage_call_arg(&mut self, k: u32, src_reg: Reg) -> Result<(), LowerError> {
        let slot = call_arg_reg_for(HbcVersion::V99, self.frame_size, k)
            .ok_or(LowerError::RegisterOverflow(self.func_id))?;
        self.emit_mov(slot, src_reg);
        Ok(())
    }

    /// Stage `val` into `SHLocals` outgoing argument slot `k`.
    #[inline]
    pub fn stage_call_val(&mut self, k: u32, val: ValueId) -> Result<(), LowerError> {
        let r = self.reg_of(val)?;
        self.stage_call_arg(k, r)
    }

    /// Look up the `v99` `u8` index of `builtin`.
    #[inline]
    pub fn builtin_idx(&self, builtin: HbcBuiltin) -> Result<u8, LowerError> {
        builtin
            .to_index(HbcVersion::V99)
            .ok_or_else(|| LowerError::UnsupportedInstruction {
                func: self.func_id,
                message: format!("HbcBuiltin {:?} unavailable in v99", builtin),
            })
    }

    /// Stage `args` into `k = 1..=args.len()` and invoke native `builtin` via `HbcOp::CallBuiltin`.
    pub fn emit_call_builtin_regs(
        &mut self,
        res: Option<ValueId>,
        builtin: HbcBuiltin,
        args: &[Reg],
        dst_scratch: usize,
    ) -> Result<(), LowerError> {
        let b_idx = self.builtin_idx(builtin)?;
        let argc = u32::try_from(args.len().saturating_add(1))
            .map_err(|_| LowerError::RegisterOverflow(self.func_id))?;
        for (i, &arg_reg) in args.iter().enumerate() {
            self.stage_call_arg((i + 1) as u32, arg_reg)?;
        }
        let s_out = ISEL_SCRATCH_REGS[dst_scratch];
        self.emit(HbcOp::CallBuiltin {
            dst: s_out,
            builtin_idx: b_idx,
            argc,
        });
        self.write_result_reg(res, s_out)
    }

    /// Symbolic normal-entry [`Label`] of reachable block `bb`.
    #[inline]
    pub fn block_sym_label(&self, bb: BlockId) -> Result<Label, LowerError> {
        let r_idx = self
            .rpo_of_bb
            .get(&bb)
            .copied()
            .ok_or(LowerError::EmptyFunction(self.func_id))?;
        Ok(Label(r_idx as u32))
    }

    /// Emit inline parallel register copies for single-successor `Branch { dest }` on `(from_bb, to_bb)`.
    pub fn emit_inline_edge_copies(
        &mut self,
        from_bb: BlockId,
        to_bb: BlockId,
    ) -> Result<(), LowerError> {
        let Some(val_pairs) = self.alloc.phi_copies.get(&(from_bb, to_bb)) else {
            return Ok(());
        };
        let mut reg_pairs = Vec::with_capacity(val_pairs.len());
        for &(src_v, dst_v) in val_pairs {
            reg_pairs.push((self.reg_of(src_v)?, self.reg_of(dst_v)?));
        }
        let resolved = resolve_reg_copies(&reg_pairs, Some(COPY_TEMP_REG))
            .map_err(|_| LowerError::RegisterOverflow(self.func_id))?;
        for (src_r, dst_r) in resolved {
            self.emit(emit_reg_copy(src_r, dst_r));
        }
        Ok(())
    }

    /// Resolve a multi-successor normal CFG edge `(from_bb, to_bb)` to either `to_bb`'s direct
    /// symbolic label or a deduplicated parallel-copy [`EdgeTrampoline`].
    pub fn edge_target_label(
        &mut self,
        from_bb: BlockId,
        to_bb: BlockId,
    ) -> Result<Label, LowerError> {
        let Some(val_pairs) = self.alloc.phi_copies.get(&(from_bb, to_bb)) else {
            return self.block_sym_label(to_bb);
        };
        if val_pairs.is_empty() {
            return self.block_sym_label(to_bb);
        }
        if let Some(&cached) = self.tramp_cache.get(&(from_bb, to_bb)) {
            return Ok(cached);
        }
        let mut reg_pairs = Vec::with_capacity(val_pairs.len());
        for &(src_v, dst_v) in val_pairs {
            let s = self.reg_of(src_v)?;
            let d = self.reg_of(dst_v)?;
            if s != d {
                reg_pairs.push((s, d));
            }
        }
        if reg_pairs.is_empty() {
            return self.block_sym_label(to_bb);
        }
        let sym_label = self.alloc_sym_label();
        self.tramp_cache.insert((from_bb, to_bb), sym_label);
        self.trampolines.push(EdgeTrampoline {
            sym_label,
            from_bb,
            to_bb,
            copies: reg_pairs,
        });
        Ok(sym_label)
    }

    /// Return constant `Const` of `val` when `val` is `ValueDef::Const` or `Op::LoadConst`.
    pub fn const_of_val(&self, val: ValueId) -> Option<&'m Const> {
        let v = self.module.value(val)?;
        let cid = match v.def {
            ValueDef::Const(cid) => cid,
            ValueDef::Inst(iid) => match &self.module.inst(iid)?.op {
                Op::LoadConst(cid) => *cid,
                _ => return None,
            },
            _ => return None,
        };
        self.module.consts.get(cid)
    }

    /// Return `Some(u32)` if `val` is a constant integer in `0..=u32::MAX`.
    pub fn const_u32_of_val(&self, val: ValueId) -> Option<u32> {
        match *self.const_of_val(val)? {
            Const::Int8(b) => Some(u32::from(b)),
            Const::Int32(raw) => ((raw as i32) >= 0).then_some(raw),
            Const::Number(bits) => {
                let f = f64::from_bits(bits);
                if f.is_finite() && f >= 0.0 && f <= f64::from(u32::MAX) && (f as u32 as f64) == f {
                    Some(f as u32)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Return `true` when `fid` receives a 2-slot synthetic `[self, home_object]` closure env.
    #[inline]
    pub fn has_self_env(&self, fid: FuncId) -> bool {
        self.info
            .has_self_env
            .get(fid.index())
            .copied()
            .unwrap_or(false)
    }

    /// Return `true` when `fid`'s synthetic closure env holds a guaranteed `[[HomeObject]]` in `slot 1`.
    #[inline]
    pub fn has_home_obj(&self, fid: FuncId) -> bool {
        self.info
            .has_home_obj
            .get(fid.index())
            .copied()
            .unwrap_or(false)
    }
}
/// Trace an SSA `ValueId` through `Mov`s to `(AllocClosure_id, DefineFunc_id, body_fid, has_captures)`.
pub(super) fn trace_closure_def(
    module: &Module,
    root: ValueId,
) -> Option<(ValueId, ValueId, FuncId, bool)> {
    let mut cur = root;
    let mut guard = 0usize;
    while guard < 16 {
        guard += 1;
        let ValueDef::Inst(iid) = module.value(cur)?.def else {
            return None;
        };
        match &module.inst(iid)?.op {
            Op::Mov { src } => cur = *src,
            Op::AllocClosure { func } => {
                let mut def_cur = *func;
                let mut d_guard = 0usize;
                while d_guard < 16 {
                    d_guard += 1;
                    let ValueDef::Inst(diid) = module.value(def_cur)?.def else {
                        return None;
                    };
                    match &module.inst(diid)?.op {
                        Op::Mov { src } => def_cur = *src,
                        Op::DefineFunc { body, captures, .. } => {
                            return Some((cur, def_cur, *body, !captures.is_empty()));
                        }
                        _ => return None,
                    }
                }
                return None;
            }
            Op::DefineFunc { body, captures, .. } => {
                return Some((cur, cur, *body, !captures.is_empty()));
            }
            _ => return None,
        }
    }
    None
}

fn const_tree_has_proto_key(module: &Module, root: erek_ir::ConstId) -> bool {
    let mut stack = vec![root];
    let mut visited: HashSet<erek_ir::ConstId> = HashSet::new();
    while let Some(cid) = stack.pop() {
        if !visited.insert(cid) {
            continue;
        }
        match module.consts.get(cid) {
            Some(Const::ObjectLiteral { keys, values }) => {
                if keys.iter().any(|&kc| {
                    matches!(
                        module.consts.get(kc),
                        Some(Const::String(s)) if module.sym.as_str(*s) == Some("__proto__")
                    )
                }) {
                    return true;
                }
                stack.extend(values.iter().copied());
            }
            Some(Const::ArrayLiteral(elems)) => {
                stack.extend(elems.iter().copied());
            }
            _ => {}
        }
    }
    false
}

struct PreScanFacts {
    max_call_argc: u32,
    used_vals: HashSet<ValueId>,
    elided_gen_step_defs: HashMap<ValueId, FuncId>,
    elided_gen_step_cls: HashMap<ValueId, FuncId>,
    elided_cg_defs: HashSet<ValueId>,
    regexp_vals: HashSet<ValueId>,
    declared_globals: Vec<Sym>,
}

fn prescan_function_for_isel(
    module: &Module,
    info: &ModuleLowerInfo<'_>,
    rpo: &[BlockId],
    entry_consts: &[ValueId],
    is_root: bool,
) -> PreScanFacts {
    let mut use_counts: HashMap<ValueId, u32> = HashMap::new();
    let mut regexp_vals = HashSet::new();
    let mut declared_globals = Vec::new();
    let mut seen_globals = HashSet::new();

    for &bb in rpo {
        let Some(block) = module.block(bb) else {
            continue;
        };
        for &iid in &block.insts {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            inst.op.for_each_operand(|v| {
                *use_counts.entry(v).or_insert(0) += 1;
            });
            if matches!(inst.op, Op::AllocRegExp { .. })
                && let Some(r) = inst.result
            {
                regexp_vals.insert(r);
            }
            if is_root
                && let Op::TryStoreGlobal { name, .. } = inst.op
                && seen_globals.insert(name)
            {
                declared_globals.push(name);
            }
        }
    }

    let mut elided_gen_step_defs = HashMap::new();
    let mut elided_gen_step_cls = HashMap::new();
    let mut elided_cg_defs = HashSet::new();
    let mut max_argc = 0u32;
    let mut bump = |argc: u32| {
        if argc > max_argc {
            max_argc = argc;
        }
    };

    for &cval in entry_consts {
        if let Some(ValueDef::Const(cid)) = module.value(cval).map(|v| v.def)
            && const_tree_has_proto_key(module, cid)
        {
            bump(3);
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
            match &inst.op {
                Op::Call {
                    callee, args, kind, ..
                } => {
                    if matches!(kind, CallKind::Direct | CallKind::Dynamic)
                        && args.len() == 1
                        && let Some((cg_cls_v, cg_def_v, cg_fid, false)) =
                            trace_closure_def(module, *callee)
                        && info.create_gen_fids.contains(&cg_fid)
                        && let Some((st_cls_v, st_def_v, step_fid, false)) =
                            trace_closure_def(module, args[0])
                    {
                        if use_counts.get(&st_cls_v).copied() == Some(1)
                            && use_counts.get(&st_def_v).copied() == Some(1)
                        {
                            elided_gen_step_defs.insert(st_def_v, step_fid);
                            elided_gen_step_cls.insert(st_cls_v, step_fid);
                        }
                        if use_counts.get(&cg_cls_v).copied() == Some(1)
                            && use_counts.get(&cg_def_v).copied() == Some(1)
                        {
                            elided_cg_defs.insert(cg_def_v);
                        }
                        continue;
                    }
                    match kind {
                        CallKind::Direct
                        | CallKind::Dynamic
                        | CallKind::New
                        | CallKind::Super
                        | CallKind::SuperArrow => {
                            bump(1 + args.len() as u32);
                        }
                        CallKind::ClassInit => bump(1),
                        CallKind::Apply | CallKind::NewSpread => bump(3),
                        CallKind::SuperSpread | CallKind::SuperForwardAllArgs => bump(4),
                    }
                }
                Op::BinaryOp { op: BinOp::Exp, .. }
                | Op::AllocRegExp { .. }
                | Op::CopyDataProps { .. }
                | Op::SetObjectWithProto { .. }
                | Op::GetIterator { .. }
                | Op::IteratorNext { .. }
                | Op::IteratorReturn { .. }
                | Op::IteratorThrow { .. }
                | Op::ThrowIfNotObject { .. } => bump(3),
                Op::ArraySpread { .. } | Op::CreateObjectWithExcludedKeys { .. } => bump(4),
                Op::StoreOwnPropName { kind, .. }
                | Op::StoreOwnPropDyn { kind, .. }
                | Op::StoreOwnPropIdx { kind, .. }
                    if *kind == OwnStoreKind::OwnPropWithNameSet =>
                {
                    bump(4);
                }
                Op::AllocObject { shape: cid }
                | Op::LoadConst(cid)
                | Op::AllocArray { shape: Some(cid) } => {
                    if const_tree_has_proto_key(module, *cid) {
                        bump(3);
                    }
                }
                Op::CopyRestArgs { .. }
                | Op::GetAsyncIterator { .. }
                | Op::DynamicImport { .. }
                | Op::ThrowNotExists
                | Op::ThrowPatternNonCoercible
                | Op::ThrowDeleteSuperProperty
                | Op::ThrowConstAssignment { .. }
                | Op::RequireModule { .. } => bump(2),
                Op::CreateGenerator { .. } => bump(1),
                Op::GetTemplateObject { literal } => {
                    let n = prop_env::estimate_template_strings_argc(module, *literal);
                    if n > 0 {
                        bump(n);
                    }
                }
                _ => {}
            }
        }
    }

    let used_vals = use_counts.into_keys().collect();
    PreScanFacts {
        max_call_argc: max_argc,
        used_vals,
        elided_gen_step_defs,
        elided_gen_step_cls,
        elided_cg_defs,
        regexp_vals,
        declared_globals,
    }
}
/// Output of [`lower_function`]: finalized layout + computed `v99` `frame_size` & `param_count_incl_this`.
pub(crate) struct FunctionLowerOut {
    pub layout: LayoutResult,
    pub frame_size: u32,
    pub param_count_incl_this: u32,
}

fn emit_entry_prologue(
    ctx: &mut IselCtx<'_, '_>,
    declared_globals: &[Sym],
    inline_phi_stores: &HashMap<(BlockId, ValueId), Vec<ValueId>>,
) -> Result<(), LowerError> {
    if let Some(cls_reg) = ctx.alloc.cls_env_reg {
        ctx.emit(HbcOp::GetParentEnvironment {
            dst: cls_reg,
            level: 0,
        });
    }

    let slots = ctx.func.frame_abi.slots;
    let params = &ctx.func.params;
    let mut cursor = 0usize;

    if slots.func {
        if let Some(&pval) = params.get(cursor) {
            let (d8, wb) = ctx.prepare_dst_reg8(Some(pval), 0)?;
            if ctx.used_vals.contains(&pval) {
                let Some(cls_reg) = ctx.alloc.cls_env_reg else {
                    return Err(LowerError::UnsupportedInstruction {
                        func: ctx.func_id,
                        message:
                            "active function self-reference (slots.func) outside bound closure"
                                .into(),
                    });
                };
                ctx.emit(HbcOp::LoadFromEnvironment {
                    dst: d8,
                    env: cls_reg,
                    slot: 0,
                });
            } else {
                ctx.emit(HbcOp::LoadConstUndefined { dst: d8 });
            }
            ctx.finish_dst(wb, d8);
            emit_post_def_phi_stores(ctx, ctx.cur_bb, pval, inline_phi_stores)?;
        }
        cursor += 1;
    }
    if slots.new_target {
        if let Some(&pval) = params.get(cursor) {
            let (d8, wb) = ctx.prepare_dst_reg8(Some(pval), 0)?;
            ctx.emit(HbcOp::GetNewTarget { dst: d8 });
            ctx.finish_dst(wb, d8);
            emit_post_def_phi_stores(ctx, ctx.cur_bb, pval, inline_phi_stores)?;
        }
        cursor += 1;
    }
    if slots.this {
        if let Some(&pval) = params.get(cursor) {
            let is_ir_base_ctor = ctx
                .info
                .is_ir_base_class_ctor
                .get(ctx.func_id.index())
                .copied()
                .unwrap_or(false);
            if is_ir_base_ctor {
                let s_nt = ISEL_SCRATCH_REGS[1];
                let proto_name = ctx.pool.intern_str_lit(ctx.module, "prototype", true);
                let ic = ctx.alloc_read_ic();
                ctx.emit(HbcOp::GetNewTarget { dst: s_nt });
                ctx.emit(HbcOp::GetById {
                    dst: s_nt,
                    obj: s_nt,
                    cache_idx: ic,
                    name_id: proto_name,
                });
                let (d8, wb) = ctx.prepare_dst_reg8(Some(pval), 0)?;
                ctx.emit(HbcOp::NewObjectWithParent {
                    dst: d8,
                    parent: s_nt,
                });
                ctx.finish_dst(wb, d8);
            } else {
                let (d8, wb) = ctx.prepare_dst_reg8(Some(pval), 0)?;
                ctx.emit(HbcOp::LoadParam {
                    dst: d8,
                    param_idx: 0,
                });
                ctx.finish_dst(wb, d8);
            }
            emit_post_def_phi_stores(ctx, ctx.cur_bb, pval, inline_phi_stores)?;
        }
        cursor += 1;
    }

    let formal_end = params
        .len()
        .saturating_sub(usize::from(ctx.func.frame_abi.has_extra_argc));
    let mut formal_idx = 1u32;
    while cursor < formal_end {
        let pval = params[cursor];
        let (d8, wb) = ctx.prepare_dst_reg8(Some(pval), 0)?;
        ctx.emit(HbcOp::LoadParam {
            dst: d8,
            param_idx: formal_idx,
        });
        ctx.finish_dst(wb, d8);
        emit_post_def_phi_stores(ctx, ctx.cur_bb, pval, inline_phi_stores)?;
        cursor += 1;
        formal_idx += 1;
    }

    if let Some(la_reg) = ctx.alloc.lazy_args_reg {
        ctx.emit(HbcOp::LoadConstUndefined { dst: la_reg });
    }

    if ctx.func.frame_abi.has_extra_argc && cursor < params.len() {
        let argc_val = params[params.len() - 1];
        let s_lazy = ctx.alloc.lazy_args_reg.unwrap_or_else(|| {
            let s = ISEL_SCRATCH_REGS[1];
            ctx.emit(HbcOp::LoadConstUndefined { dst: s });
            s
        });
        let (d8, wb) = ctx.prepare_dst_reg8(Some(argc_val), 0)?;
        ctx.emit(HbcOp::GetArgumentsLength {
            dst: d8,
            lazy_reg: s_lazy,
        });
        ctx.finish_dst(wb, d8);
        emit_post_def_phi_stores(ctx, ctx.cur_bb, argc_val, inline_phi_stores)?;
    }

    if let Some(ce_reg) = ctx.alloc.cur_env_reg {
        if ctx.is_root {
            ctx.emit(HbcOp::CreateTopLevelEnvironment {
                dst: ce_reg,
                size: 0,
            });
        } else if let Some(cls_reg) = ctx.alloc.cls_env_reg {
            ctx.emit(HbcOp::GetEnvironmentV98 {
                dst: ce_reg,
                env: cls_reg,
                level: 1,
            });
        } else {
            ctx.emit(HbcOp::GetParentEnvironment {
                dst: ce_reg,
                level: 0,
            });
        }
    }

    for &g_sym in declared_globals {
        let name_id = ctx.pool.intern_sym(ctx.module, g_sym, true);
        ctx.emit(HbcOp::DeclareGlobalVar { name_id });
    }

    let entry_consts = ctx.alloc.entry_consts.clone();
    for cval in entry_consts {
        if let Some(ValueDef::Const(cid)) = ctx.module.value(cval).map(|v| v.def) {
            compute::lower_load_const(ctx, Some(cval), cid)?;
            emit_post_def_phi_stores(ctx, ctx.cur_bb, cval, inline_phi_stores)?;
        }
    }

    Ok(())
}

fn emit_post_def_phi_stores(
    ctx: &mut IselCtx<'_, '_>,
    bb: BlockId,
    val: ValueId,
    inline_phi_stores: &HashMap<(BlockId, ValueId), Vec<ValueId>>,
) -> Result<(), LowerError> {
    if let Some(phi_targets) = inline_phi_stores.get(&(bb, val)) {
        let src_r = ctx.reg_of(val)?;
        for &phi_res in phi_targets {
            let dst_r = ctx.reg_of(phi_res)?;
            ctx.emit_mov(dst_r, src_r);
        }
    }
    Ok(())
}
/// Lower one register-allocated [`FunctionData`] into a finalized [`FunctionLowerOut`].
#[allow(
    clippy::too_many_arguments,
    reason = "cohesive per-function instruction-selection entry passing module tables and counters"
)]
pub(crate) fn lower_function(
    module: &Module,
    info: &ModuleLowerInfo<'_>,
    pool: &mut PoolInterner,
    func_id: FuncId,
    func: &FunctionData,
    alloc: &RegAlloc,
    next_template_id: &mut u32,
    next_string_switch_id: &mut u32,
) -> Result<FunctionLowerOut, LowerError> {
    if alloc.rpo.is_empty() {
        return Err(LowerError::EmptyFunction(func_id));
    }

    let is_root = info
        .is_root_func
        .get(func_id.index())
        .copied()
        .unwrap_or(false);
    let is_strict = func.modifiers.contains(Modifiers::STRICT);
    let facts = prescan_function_for_isel(module, info, &alloc.rpo, &alloc.entry_consts, is_root);

    let call_tail = if facts.max_call_argc > 0 {
        facts
            .max_call_argc
            .checked_add(7)
            .ok_or(LowerError::RegisterOverflow(func_id))?
    } else {
        0
    };
    let frame_size = alloc
        .num_local_regs
        .checked_add(call_tail)
        .ok_or(LowerError::RegisterOverflow(func_id))?
        .max(1);

    let formal_start = func.frame_abi.slots.formal_offset();
    let formal_end = func
        .params
        .len()
        .saturating_sub(usize::from(func.frame_abi.has_extra_argc));
    let param_count_incl_this = (1 + formal_end.saturating_sub(formal_start)) as u32;

    let rpo_len = alloc.rpo.len();
    let mut rpo_of_bb: HashMap<BlockId, usize> = HashMap::with_capacity(rpo_len);
    for (idx, &bb) in alloc.rpo.iter().enumerate() {
        rpo_of_bb.insert(bb, idx);
    }

    // Partition `alloc.handler_phi_stores` into block-start stores vs post-definition stores (`N21`).
    let mut def_in_bb: HashSet<(BlockId, ValueId)> = HashSet::new();
    let entry_bb = alloc.rpo[0];
    for &pv in &func.params {
        def_in_bb.insert((entry_bb, pv));
    }
    for &cv in &alloc.entry_consts {
        def_in_bb.insert((entry_bb, cv));
    }
    for &bb in &alloc.rpo {
        if let Some(blk) = module.block(bb) {
            for &iid in &blk.insts {
                if let Some(inst) = module.inst(iid)
                    && !inst.op.is_phi()
                    && let Some(res) = inst.result
                {
                    def_in_bb.insert((bb, res));
                }
            }
        }
    }

    let mut block_start_phi_stores: HashMap<BlockId, Vec<(ValueId, ValueId)>> = HashMap::new();
    let mut inline_phi_stores: HashMap<(BlockId, ValueId), Vec<ValueId>> = HashMap::new();
    for &(pred_bb, src_v, phi_res) in &alloc.handler_phi_stores {
        if def_in_bb.contains(&(pred_bb, src_v)) {
            inline_phi_stores
                .entry((pred_bb, src_v))
                .or_default()
                .push(phi_res);
        } else {
            block_start_phi_stores
                .entry(pred_bb)
                .or_default()
                .push((src_v, phi_res));
        }
    }

    let mut handler_excs_by_bb: HashMap<BlockId, Vec<ValueId>> = HashMap::new();
    for tr in &func.try_regions {
        for c in &tr.catches {
            let list = handler_excs_by_bb.entry(c.handler).or_default();
            if !list.contains(&c.exception) {
                list.push(c.exception);
            }
        }
    }

    let mut ctx = IselCtx {
        module,
        info,
        pool,
        func_id,
        func,
        alloc,
        is_root,
        is_strict,
        frame_size,
        rpo_of_bb,
        used_vals: facts.used_vals,
        elided_gen_step_defs: facts.elided_gen_step_defs,
        elided_gen_step_cls: facts.elided_gen_step_cls,
        elided_cg_defs: facts.elided_cg_defs,
        regexp_vals: facts.regexp_vals,
        next_sym_label: rpo_len as u32,
        trampolines: Vec::new(),
        tramp_cache: BTreeMap::new(),
        next_read_ic: 0,
        next_write_ic: 0,
        next_private_ic: 0,
        next_template_id,
        next_string_switch_id,
        cur_bb: entry_bb,
        cur_loc: None,
        cur_ops: Vec::new(),
        cur_inst_locs: Vec::new(),
        cur_internal_labels: Vec::new(),
    };

    let mut blocks_emit = Vec::with_capacity(rpo_len);

    for (r_idx, &bb) in alloc.rpo.iter().enumerate() {
        ctx.cur_bb = bb;
        ctx.cur_loc = None;
        ctx.cur_ops.clear();
        ctx.cur_inst_locs.clear();
        ctx.cur_internal_labels.clear();

        let mut handler_prologue_len = 0usize;
        if let Some(excs) = handler_excs_by_bb.get(&bb)
            && let Some(&first_exc) = excs.first()
        {
            let (d8, wb) = ctx.prepare_dst_reg8(Some(first_exc), 0)?;
            ctx.emit(HbcOp::Catch { dst: d8 });
            ctx.finish_dst(wb, d8);
            let first_r = ctx.reg_of(first_exc)?;
            for &other_exc in &excs[1..] {
                let other_r = ctx.reg_of(other_exc)?;
                ctx.emit_mov(other_r, first_r);
            }
            if let Some(blk) = module.block(bb) {
                for &iid in &blk.insts {
                    let Some(inst) = module.inst(iid) else {
                        break;
                    };
                    let Op::Phi { ref entries } = inst.op else {
                        break;
                    };
                    let Some(phi_res) = inst.result else {
                        continue;
                    };
                    let Some(&phi_r) = alloc.allocation.get(&phi_res) else {
                        continue;
                    };
                    for &(edge, src_v) in entries {
                        let is_own = excs.contains(&src_v)
                            || module
                                .value(src_v)
                                .is_some_and(|v| v.def == ValueDef::ExceptionParam(bb));
                        if is_own && (edge.kind == EdgeKind::Exceptional || excs.contains(&src_v)) {
                            let src_r = ctx.reg_of(src_v)?;
                            ctx.emit_mov(phi_r, src_r);
                            break;
                        }
                    }
                }
            }
            handler_prologue_len = ctx.cur_ops.len();
        }

        if r_idx == 0 {
            emit_entry_prologue(&mut ctx, &facts.declared_globals, &inline_phi_stores)?;
        }

        if let Some(start_stores) = block_start_phi_stores.get(&bb) {
            for &(src_v, phi_res) in start_stores {
                let src_r = ctx.reg_of(src_v)?;
                let dst_r = ctx.reg_of(phi_res)?;
                ctx.emit_mov(dst_r, src_r);
            }
        }

        if let Some(blk) = module.block(bb) {
            for &iid in &blk.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                ctx.cur_loc = inst.loc;
                select_inst(&mut ctx, inst.result, &inst.op)?;
                if !inst.op.is_phi()
                    && let Some(res_v) = inst.result
                {
                    emit_post_def_phi_stores(&mut ctx, bb, res_v, &inline_phi_stores)?;
                }
            }
        }

        if ctx.cur_ops.is_empty() {
            let s0 = ISEL_SCRATCH_REGS[0];
            ctx.emit(HbcOp::LoadConstUndefined { dst: s0 });
            ctx.emit(HbcOp::Ret { value: s0 });
        }

        blocks_emit.push(BlockEmit {
            ops: std::mem::take(&mut ctx.cur_ops),
            inst_locs: std::mem::take(&mut ctx.cur_inst_locs),
            handler_prologue_len,
            internal_labels: std::mem::take(&mut ctx.cur_internal_labels),
        });
    }

    let layout = finalize_function_layout(
        module,
        func_id,
        func,
        alloc,
        blocks_emit,
        &ctx.trampolines,
        ctx.next_sym_label,
    )?;

    let mut actual_max_argc = 0u32;
    let mut saw_long_call = false;
    for op in &layout.ops {
        let argc = match op {
            HbcOp::Call1 { .. } => 1,
            HbcOp::Call2 { .. } => 2,
            HbcOp::Call3 { .. } => 3,
            HbcOp::Call4 { .. } => 4,
            HbcOp::Call { argc, .. }
            | HbcOp::Construct { argc, .. }
            | HbcOp::CallBuiltin { argc, .. } => *argc,
            HbcOp::CallWithNewTarget { argc, .. } | HbcOp::CallDirect { argc, .. } => {
                u32::from(*argc)
            }
            HbcOp::CallWithNewTargetLong { .. } => {
                saw_long_call = true;
                0
            }
            _ => 0,
        };
        if argc > actual_max_argc {
            actual_max_argc = argc;
        }
    }
    let min_required_argc = actual_max_argc.max(if saw_long_call {
        facts.max_call_argc.max(1)
    } else {
        0
    });
    if min_required_argc > 0 {
        let min_tail = min_required_argc
            .checked_add(7)
            .ok_or(LowerError::RegisterOverflow(func_id))?;
        let min_frame = alloc
            .num_local_regs
            .checked_add(min_tail)
            .ok_or(LowerError::RegisterOverflow(func_id))?;
        if frame_size < min_frame {
            return Err(LowerError::RegisterOverflow(func_id));
        }
    }

    Ok(FunctionLowerOut {
        layout,
        frame_size,
        param_count_incl_this,
    })
}
/// Exhaustive 97-variant `erek_ir::Op` instruction selector (zero `_ =>` wildcard).
fn select_inst(ctx: &mut IselCtx<'_, '_>, res: Option<ValueId>, op: &Op) -> Result<(), LowerError> {
    match op {
        // ── Compute, Allocations & Frame Loaders (`compute.rs`) ──────────────
        Op::BinaryOp { op: bop, lhs, rhs } => compute::lower_binary_op(ctx, res, *bop, *lhs, *rhs),
        Op::UnaryOp { op: uop, operand } => compute::lower_unary_op(ctx, res, *uop, *operand),
        Op::Compare { op: cop, lhs, rhs } => compute::lower_compare(ctx, res, *cop, *lhs, *rhs),
        Op::Mov { src } => compute::lower_mov(ctx, res, *src),
        Op::LoadConst(cid) => compute::lower_load_const(ctx, res, *cid),
        Op::AllocObject { shape } => compute::lower_alloc_object(ctx, res, *shape),
        Op::AllocArray { shape } => compute::lower_alloc_array(ctx, res, *shape),
        Op::AllocRegExp { pattern, flags } => {
            compute::lower_alloc_regexp(ctx, res, *pattern, *flags)
        }
        Op::CreateIterResultObj { value, done } => {
            compute::lower_create_iter_result(ctx, res, *value, *done)
        }
        Op::LoadSymbol => compute::lower_load_symbol(ctx, res),
        Op::LoadNewTarget => compute::lower_load_new_target(ctx, res),
        Op::LoadGlobalObject => compute::lower_load_global_object(ctx, res),
        Op::LoadFunction => compute::lower_load_function(ctx, res),
        Op::GetUnmappedArgs => compute::lower_get_unmapped_args(ctx, res),
        Op::CopyRestArgs { start_index } => compute::lower_copy_rest_args(ctx, res, *start_index),

        // ── Properties, Scopes, Globals, Modules & Super (`prop_env.rs`) ─────
        Op::LoadProp { object, name } => prop_env::lower_load_prop(ctx, res, *object, *name),
        Op::StoreProp {
            object,
            name,
            value,
        } => prop_env::lower_store_prop(ctx, *object, *name, *value),
        Op::LoadPropIdx { object, index } => {
            prop_env::lower_load_prop_dyn(ctx, res, *object, *index)
        }
        Op::StorePropIdx {
            object,
            index,
            value,
        } => prop_env::lower_store_prop_dyn(ctx, *object, *index, *value),
        Op::LoadPropDyn { object, key } => prop_env::lower_load_prop_dyn(ctx, res, *object, *key),
        Op::StorePropDyn { object, key, value } => {
            prop_env::lower_store_prop_dyn(ctx, *object, *key, *value)
        }
        Op::StoreOwnPropName {
            object,
            name,
            value,
            kind,
        } => prop_env::lower_store_own_prop_name(ctx, *object, *name, *value, *kind),
        Op::StoreOwnPropDyn {
            object,
            key,
            value,
            kind,
        } => prop_env::lower_store_own_prop_dyn(ctx, *object, *key, *value, *kind),
        Op::StoreOwnPropIdx {
            object,
            index,
            value,
            kind,
        } => prop_env::lower_store_own_prop_idx(ctx, *object, *index, *value, *kind),
        Op::DefineMethod {
            object,
            name,
            func,
            length,
        } => prop_env::lower_define_method(ctx, *object, *name, *func, *length),
        Op::DeleteProp { object, key } => prop_env::lower_delete_prop(ctx, res, *object, *key),
        Op::TestProp { object, key } => prop_env::lower_test_prop(ctx, res, *object, *key),
        Op::CopyDataProps { dst, src } => prop_env::lower_copy_data_props(ctx, res, *dst, *src),
        Op::SetObjectWithProto { proto, obj } => {
            prop_env::lower_set_object_with_proto(ctx, *proto, *obj)
        }
        Op::ArraySpread { dst, index, src } => {
            prop_env::lower_array_spread(ctx, res, *dst, *index, *src)
        }
        Op::CreateObjectWithExcludedKeys { obj, keys } => {
            prop_env::lower_create_object_excluded_keys(ctx, res, *obj, keys)
        }
        Op::DefineGetterSetterByValue {
            obj,
            key,
            getter,
            setter,
            set_name,
        } => prop_env::lower_define_getter_setter(ctx, *obj, *key, *getter, *setter, *set_name),
        Op::GetTemplateObject { literal } => {
            prop_env::lower_get_template_object(ctx, res, *literal)
        }
        Op::NewLexEnv {
            parent,
            num_vars,
            kind,
        } => prop_env::lower_new_lex_env(ctx, res, *parent, *num_vars, *kind),
        Op::NewLexEnvWithName {
            parent,
            num_vars,
            scope_names: _,
        } => prop_env::lower_new_lex_env(ctx, res, *parent, *num_vars, erek_ir::LexEnvKind::Plain),
        Op::PopLexEnv => prop_env::lower_pop_lex_env(ctx),
        Op::GetEnv { env, level } => prop_env::lower_get_env(ctx, res, *env, *level),
        Op::GetLexVar {
            env,
            level,
            slot,
            kind,
        } => prop_env::lower_get_lex_var(ctx, res, *env, *level, *slot, *kind),
        Op::PutLexVar {
            env,
            level,
            slot,
            value,
            kind,
        } => prop_env::lower_put_lex_var(ctx, *env, *level, *slot, *value, *kind),
        Op::TryGetGlobal { name, default } => {
            prop_env::lower_try_get_global(ctx, res, *name, *default)
        }
        Op::StoreGlobal { name, value } => prop_env::lower_store_global(ctx, *name, *value),
        Op::StoreGlobalRecord {
            name,
            value,
            is_const: _,
        } => prop_env::lower_try_store_global(ctx, *name, *value),
        Op::TryStoreGlobal { name, value } => prop_env::lower_try_store_global(ctx, *name, *value),
        Op::LoadModuleVar { index, kind } => {
            prop_env::lower_load_module_var(ctx, res, *index, *kind)
        }
        Op::StoreModuleVar { index, value } => {
            prop_env::lower_store_module_var(ctx, *index, *value)
        }
        Op::GetModuleNamespace { index } => prop_env::lower_get_module_namespace(ctx, res, *index),
        Op::DynamicImport { specifier } => prop_env::lower_dynamic_import(ctx, res, *specifier),
        Op::RequireModule { specifier } => prop_env::lower_require_module(ctx, res, *specifier),
        Op::LoadSuper { key, this_value } => {
            prop_env::lower_load_super(ctx, res, *key, *this_value)
        }
        Op::StoreSuper {
            key,
            this_value,
            value,
        } => prop_env::lower_store_super(ctx, *key, *this_value, *value),

        // ── Calls, Closures, Classes, `#private` & Exceptions (`calls_cls.rs`) ──
        Op::AllocClosure { func } => calls_cls::lower_alloc_closure(ctx, res, *func),
        Op::Call {
            callee,
            this,
            args,
            kind,
        } => calls_cls::lower_call(ctx, res, *callee, *this, args, *kind),
        Op::DefineFunc {
            body,
            env,
            captures,
            length,
        } => calls_cls::lower_define_func(ctx, res, *body, *env, captures, *length),
        Op::DefineClass(data) | Op::DefineSendableClass(data) => {
            calls_cls::lower_define_class(ctx, res, data)
        }
        Op::LoadPrivate { level, slot, obj } => {
            calls_cls::lower_load_private(ctx, res, *level, *slot, *obj)
        }
        Op::StorePrivate {
            level,
            slot,
            obj,
            value,
        } => calls_cls::lower_store_private(ctx, *level, *slot, *obj, *value),
        Op::DefinePrivate {
            level,
            slot,
            obj,
            value,
        } => calls_cls::lower_define_private(ctx, *level, *slot, *obj, *value),
        Op::TestPrivate { level, slot, obj } => {
            calls_cls::lower_test_private(ctx, res, *level, *slot, *obj)
        }
        Op::CreatePrivateNames { count, names } => {
            calls_cls::lower_create_private_names(ctx, *count, *names)
        }
        Op::Throw { value } => calls_cls::lower_throw(ctx, *value),
        Op::ThrowIfSuperNotCalled { value, kind } => {
            calls_cls::lower_throw_if_super_not_called(ctx, res, *value, *kind)
        }
        Op::ThrowUndefinedIfHole { name: _, value }
        | Op::ThrowUndefinedIfHoleWithName { name: _, value } => {
            calls_cls::lower_throw_if_hole(ctx, res, *value)
        }
        Op::ThrowNotExists => calls_cls::lower_throw_builtin_error(
            ctx,
            HbcBuiltin::HermesBuiltinThrowReferenceError,
            "variable is not defined",
        ),
        Op::ThrowPatternNonCoercible => calls_cls::lower_throw_builtin_error(
            ctx,
            HbcBuiltin::HermesBuiltinThrowTypeError,
            "Cannot destructure undefined or null",
        ),
        Op::ThrowDeleteSuperProperty => calls_cls::lower_throw_builtin_error(
            ctx,
            HbcBuiltin::HermesBuiltinThrowReferenceError,
            "Cannot delete super property",
        ),
        Op::ThrowConstAssignment { name: _ } => calls_cls::lower_throw_builtin_error(
            ctx,
            HbcBuiltin::HermesBuiltinThrowTypeError,
            "Assignment to constant variable",
        ),
        Op::ThrowIfNotObject { value } => calls_cls::lower_throw_if_not_object(ctx, *value),

        // ── Iteration, Coroutines & Control Flow (`control_iter.rs`) ─────────
        Op::GetIterator { obj } => control_iter::lower_get_iterator(ctx, res, *obj),
        Op::GetAsyncIterator { obj } => control_iter::lower_get_async_iterator(ctx, res, *obj),
        Op::IteratorNext { iterator } => control_iter::lower_iterator_next(ctx, res, *iterator),
        Op::IteratorReturn { iterator } => control_iter::lower_iterator_return(ctx, res, *iterator),
        Op::IteratorThrow { iterator } => control_iter::lower_iterator_throw(ctx, res, *iterator),
        Op::GetPropIterator { obj } => control_iter::lower_get_prop_iterator(ctx, res, *obj),
        Op::NextPropName { iterator } => control_iter::lower_next_prop_name(ctx, res, *iterator),
        Op::CreateGenerator { func } => control_iter::lower_create_generator_op(ctx, res, *func),
        Op::NotifyConcurrentResult { value } => compute::lower_mov(ctx, res, *value),
        Op::CreateAsyncGenerator { .. }
        | Op::SetGeneratorState { .. }
        | Op::SuspendGenerator { .. }
        | Op::ResumeGenerator { .. }
        | Op::GetResumeMode { .. }
        | Op::Await { .. }
        | Op::AwaitUncaught { .. }
        | Op::AsyncFunctionEnter
        | Op::AsyncResolve { .. }
        | Op::AsyncReject { .. }
        | Op::AsyncGeneratorResolve { .. }
        | Op::AsyncGeneratorReject { .. } => Err(LowerError::UnsupportedInstruction {
            func: ctx.func_id,
            message: format!("unlowered coroutine instruction {:?}", op),
        }),
        Op::Branch { dest } => control_iter::lower_branch(ctx, *dest),
        Op::CondBranch {
            cond,
            true_dest,
            false_dest,
        } => control_iter::lower_cond_branch(ctx, *cond, *true_dest, *false_dest),
        Op::Switch(sw) => control_iter::lower_switch(ctx, sw),
        Op::Return { value } => control_iter::lower_return(ctx, *value),
        Op::Phi { .. } => Ok(()),
        Op::Unreachable => {
            ctx.emit(HbcOp::Unreachable);
            Ok(())
        }
        Op::Debugger => {
            ctx.emit(HbcOp::Debugger);
            Ok(())
        }
    }
}
