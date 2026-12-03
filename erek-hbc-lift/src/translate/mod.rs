//! Per-function bytecode-to-SSA translation driver (`ADR-26` §2).
//!
//! Coordinates CFG partitioning (`cfg`), `FrameAbi::HERMES_DEFAULT` parameter
//! allocation, `try`-protected `commit_bb` post-throw write isolation (`R2-D1`),
//! iterative Braun SSA construction, post-SSA micro-diamond expansion (`diamond`),
//! exceptional-edge pruning, dead-block sweeping, and `DebugData` attachment.

mod arith_cmp;
mod calls_builtins;
mod iter_coro;
mod prop_env;

use std::collections::{BTreeSet, HashMap, HashSet};

use erek_hbc_file::{HbcFile, HbcFunction};
use erek_hbc_isa::{HbcOp, Label, Reg};
use erek_ir::{
    Block, BlockId, Catch, ConstId, Dialect, Edge, EdgeKind, EnvBase, FrameAbi, FuncRole,
    FunctionData, FunctionKind, InstId, Loc, Modifiers, Op, TryRegion, Ty, Value, ValueDef,
    ValueId,
};
use erek_lift_core::{
    IrArenas, RegOrAcc, SsaBuilder, compute_lexical_augmented_idom, emit_inst,
    prune_non_throwing_exceptional_edges, shrink_function_data, sweep_dead_blocks,
};

use crate::backend::HbcLiftBackend;
use crate::cfg::{FuncBytecodeFacts, build_hbc_cfg};
use crate::debug::FuncDebugCtx;
use crate::diamond::{PendingDiamond, expand_pending_diamonds};
use crate::error::LiftError;
use crate::prescan::ModulePreScan;

/// Per-function translation state shared across domain opcode translators.
pub(crate) struct FnLiftCtx<'a, B: HbcLiftBackend> {
    pub file: &'a HbcFile,
    pub func: &'a HbcFunction,
    pub prescan: &'a ModulePreScan,
    pub facts: FuncBytecodeFacts,
    pub dbg_ctx: FuncDebugCtx<'a>,
    pub backend: &'a mut B,
    pub fd: FunctionData,
    pub ssa: SsaBuilder,
    pub block_map: Vec<BlockId>,
    pub out_block_map: Vec<BlockId>,
    pub handler_exc_params: HashMap<BlockId, ValueId>,
    pub entry_env: Option<ValueId>,
    pub dummy_gen_obj: Option<ValueId>,
    pub outer_scope_names_cid: Option<ConstId>,
    pub global_obj_vals: HashSet<ValueId>,
    pub constructed_new_vals: HashSet<ValueId>,
    pub spawn_async_closures: HashSet<ValueId>,
    pub async_wrapper_closures: HashSet<ValueId>,
    pub fresh_plain_objects: HashMap<ValueId, InstId>,
    pub null_proto_key_sets: HashMap<ValueId, Vec<prop_env::TrackedExclKey>>,
    pub pending_diamonds: Vec<PendingDiamond>,
    pub cur_raw_bi: usize,
    pub cur_pc: usize,
    pub cur_bb: BlockId,
    pub write_bb: BlockId,
    pub cur_loc: Option<Loc>,
}

impl<B: HbcLiftBackend> FnLiftCtx<'_, B> {
    /// Read the SSA value currently bound to virtual register `r` in `cur_bb`.
    #[inline]
    pub fn read_reg(&mut self, r: Reg) -> ValueId {
        self.ssa.read_variable(
            RegOrAcc::Reg(r.0 as u16),
            self.cur_bb,
            self.backend.arenas_mut(),
        )
    }

    /// Bind virtual register `r` to `val` in `write_bb` (`commit_bb` when at the
    /// end of a `try`-protected throwing block, else `cur_bb`).
    #[inline]
    pub fn write_reg(&mut self, r: Reg, val: ValueId) {
        self.ssa
            .write_variable(RegOrAcc::Reg(r.0 as u16), self.write_bb, val);
    }

    /// Emit a void or value-producing `op` into `cur_bb` at `cur_loc`.
    #[inline]
    pub fn emit(&mut self, op: Op) -> (InstId, Option<ValueId>) {
        emit_inst(self.backend.arenas_mut(), self.cur_bb, op, self.cur_loc)
    }

    /// Emit a value-producing `op` into `cur_bb` at `cur_loc` and return its [`ValueId`].
    #[inline]
    pub fn emit_val(&mut self, op: Op) -> ValueId {
        self.emit(op).1.expect("emitted Op must produce a ValueId")
    }

    /// Emit `Op::LoadConst(cid)` into `cur_bb` at `cur_loc`.
    #[inline]
    pub fn emit_const_val(&mut self, cid: ConstId) -> ValueId {
        self.emit_val(Op::LoadConst(cid))
    }

    /// Emit a placeholder `Op::Mov` instruction in `cur_bb` to anchor a [`PendingDiamond`].
    pub fn emit_diamond_marker(&mut self) -> (InstId, ValueId) {
        let undef_v = self
            .ssa
            .frame_initial(RegOrAcc::Reg(0), self.backend.arenas_mut());
        let (iid, val) = emit_inst(
            self.backend.arenas_mut(),
            self.cur_bb,
            Op::Mov { src: undef_v },
            self.cur_loc,
        );
        (iid, val.expect("Mov produces a ValueId"))
    }

    /// Resolve an instruction [`Label`] to its IR basic block [`BlockId`].
    #[inline]
    pub fn target_block(&self, lbl: Label) -> BlockId {
        let raw_bi = self.facts.raw_cfg.leader_to_block[&(lbl.0 as usize)];
        self.block_map[raw_bi]
    }

    /// Resolve the fallthrough [`BlockId`] (`cur_pc + 1`) of a conditional jump.
    #[inline]
    pub fn fallthrough_block(&self) -> BlockId {
        let raw_bi = self.facts.raw_cfg.leader_to_block[&(self.cur_pc + 1)];
        self.block_map[raw_bi]
    }

    /// Drop tracked fresh-object / excluded-key-set state if `val` escapes.
    #[inline]
    pub fn invalidate_tracked_obj(&mut self, val: ValueId) {
        self.fresh_plain_objects.remove(&val);
        self.null_proto_key_sets.remove(&val);
    }
}

/// Lift one [`HbcFunction`] (`func_idx`) into a verified [`FunctionData`].
pub(crate) fn lift_function<B: HbcLiftBackend>(
    file: &HbcFile,
    func_idx: usize,
    prescan: &ModulePreScan,
    backend: &mut B,
    retain_tail_capacity: bool,
) -> Result<FunctionData, LiftError> {
    let func = &file.functions[func_idx];
    let fn_name = backend.base().sym_of_str_id(func.name_id)?;
    let kind = prescan.func_kinds[func_idx];
    let class_id = prescan.func_classes[func_idx];
    let has_coro_semantics = matches!(kind, FunctionKind::Generator | FunctionKind::Async);
    let is_async_fn = kind == FunctionKind::Async;

    let facts = build_hbc_cfg(file, func, has_coro_semantics, is_async_fn)?;
    let source_code = prescan.func_sources[func_idx]
        .and_then(|sid| backend.base().source_text_arcs.get(&sid).cloned());
    let dbg_ctx = FuncDebugCtx::new(file, func, prescan.cjs_filenames[func_idx], source_code);

    let mut fd = FunctionData::with_dialect(class_id, fn_name, kind, Dialect::DynamicEcma);
    fd.frame_abi = FrameAbi::HERMES_DEFAULT;
    if func.flags.strict_mode {
        fd.modifiers |= Modifiers::STRICT;
    }
    if func_idx == file.header.global_code_index as usize {
        fd.role = FuncRole::ModuleInit;
    }

    // `FrameAbi::HERMES_DEFAULT` (`FrameSlots::THIS_ONLY`, `H = 1`): `params[0]` is `this`,
    // `params[1..]` are explicit formal parameters. Ensure `>= 1` param even on malformed `0`.
    let param_cnt = (func.param_count_incl_this as u16).max(1);
    fd.params.reserve(usize::from(param_cnt));
    for p_idx in 0..param_cnt {
        let vid = ValueId::new(backend.arenas().values().len() as u32);
        backend.arenas_mut().values_mut().push(Value {
            def: ValueDef::Param(p_idx),
            ty: Ty::Any,
        });
        fd.params.push(vid);
    }

    let block_base = backend.arenas().blocks().len();
    let num_raw_blocks = facts.raw_cfg.blocks.len();

    let mut pre_entry_bb: Option<BlockId> = None;
    if facts.needs_pre_entry {
        let bid = alloc_block(&mut fd, backend);
        pre_entry_bb = Some(bid);
    }

    let mut block_map = Vec::with_capacity(num_raw_blocks);
    let mut out_block_map = Vec::with_capacity(num_raw_blocks);
    for rb in &facts.raw_cfg.blocks {
        let ir_bb = alloc_block(&mut fd, backend);
        block_map.push(ir_bb);
        if needs_commit_block(func, &facts, rb) {
            let commit_bb = alloc_block(&mut fd, backend);
            out_block_map.push(commit_bb);
        } else {
            out_block_map.push(ir_bb);
        }
    }

    let total_initial_blocks = fd.blocks.len();
    wire_initial_block_preds(
        &facts,
        pre_entry_bb,
        &block_map,
        &out_block_map,
        backend.arenas_mut(),
    );

    let mut handler_exc_params: HashMap<BlockId, ValueId> = HashMap::new();
    build_try_regions(
        &facts,
        &block_map,
        &out_block_map,
        &mut fd,
        &mut handler_exc_params,
        backend,
    );

    let undef_cid = backend.base().common.undefined;
    let hole_cid = backend.base().common.hole;
    let mut ssa = SsaBuilder::with_blocks(undef_cid, hole_cid, block_base, total_initial_blocks);

    // Register lexical-augmented dominators for any zero-predecessor catch handlers
    // in deterministic `try_regions` / `catches` order (`N20`).
    if !fd.try_regions.is_empty() {
        let idom_aug = compute_lexical_augmented_idom(&fd, backend.arenas().blocks(), block_base);
        let mut seen_handlers: BTreeSet<BlockId> = BTreeSet::new();
        for tr in &fd.try_regions {
            for c in &tr.catches {
                let h_bb = c.handler;
                if !seen_handlers.insert(h_bb) || !handler_exc_params.contains_key(&h_bb) {
                    continue;
                }
                if backend.arenas().blocks()[h_bb.index()].preds.is_empty()
                    && let Some(rel) = h_bb.index().checked_sub(block_base)
                    && let Some(dom_rel) = idom_aug.idom(rel)
                    && let Some(&dom_bb) = fd.blocks.get(dom_rel as usize)
                {
                    ssa.set_lexical_dom_pred(h_bb, dom_bb);
                }
            }
        }
    }

    let entry_bb = fd.blocks[0];
    ssa.seal_block(entry_bb, backend.arenas_mut());

    let prologue_loc = dbg_ctx.loc_for_offset(0);
    let entry_env = if facts.has_env_ops {
        Some(
            emit_inst(
                backend.arenas_mut(),
                entry_bb,
                Op::GetEnv {
                    env: EnvBase::Current,
                    level: 0,
                },
                prologue_loc,
            )
            .1
            .expect("GetEnv produces a ValueId"),
        )
    } else {
        None
    };

    let dummy_gen_obj = if facts.coro_reg.is_some() && kind != FunctionKind::Async {
        let fn_val = emit_inst(
            backend.arenas_mut(),
            entry_bb,
            Op::LoadFunction,
            prologue_loc,
        )
        .1
        .expect("LoadFunction produces a ValueId");
        Some(
            emit_inst(
                backend.arenas_mut(),
                entry_bb,
                Op::CreateGenerator { func: fn_val },
                prologue_loc,
            )
            .1
            .expect("CreateGenerator produces a ValueId"),
        )
    } else {
        None
    };

    if let Some(creg) = facts.coro_reg {
        let init_u = ssa.frame_initial(RegOrAcc::Reg(0), backend.arenas_mut());
        ssa.write_variable(creg, entry_bb, init_u);
    }

    if let Some(pre_bb) = pre_entry_bb {
        emit_inst(
            backend.arenas_mut(),
            pre_bb,
            Op::Branch { dest: block_map[0] },
            prologue_loc,
        );
        ssa.seal_lexical_dom_children(pre_bb, backend.arenas_mut());
        if backend.arenas().blocks()[block_map[0].index()]
            .preds
            .iter()
            .all(|e| e.from.index() <= pre_bb.index())
        {
            ssa.seal_block(block_map[0], backend.arenas_mut());
        }
    }

    let mut ctx = FnLiftCtx {
        file,
        func,
        prescan,
        facts,
        dbg_ctx,
        backend,
        fd,
        ssa,
        block_map,
        out_block_map,
        handler_exc_params,
        entry_env,
        dummy_gen_obj,
        outer_scope_names_cid: None,
        global_obj_vals: HashSet::new(),
        constructed_new_vals: HashSet::new(),
        spawn_async_closures: HashSet::new(),
        async_wrapper_closures: HashSet::new(),
        fresh_plain_objects: HashMap::new(),
        null_proto_key_sets: HashMap::new(),
        pending_diamonds: Vec::new(),
        cur_raw_bi: 0,
        cur_pc: 0,
        cur_bb: entry_bb,
        write_bb: entry_bb,
        cur_loc: None,
    };

    for raw_bi in 0..num_raw_blocks {
        translate_raw_block(&mut ctx, raw_bi)?;
    }

    let all_initial_blocks = ctx.fd.blocks.clone();
    ctx.ssa
        .seal_remaining_blocks(&all_initial_blocks, ctx.backend.arenas_mut());

    if !ctx.pending_diamonds.is_empty() {
        expand_pending_diamonds(&mut ctx.fd, &ctx.pending_diamonds, ctx.backend);
    }

    prune_non_throwing_exceptional_edges(
        &ctx.fd,
        ctx.backend.arenas_mut(),
        &mut ctx.ssa,
        block_base,
    );
    sweep_dead_blocks(&mut ctx.fd, ctx.backend.arenas_mut(), block_base);
    ctx.fd.frame_init_consts = std::mem::take(&mut ctx.ssa.frame_init_consts);
    ctx.ssa
        .finalize_function_data(ctx.backend.arenas_mut(), &mut ctx.fd);

    ctx.dbg_ctx
        .attach_to_function(&mut ctx.fd, ctx.outer_scope_names_cid, ctx.backend);

    if !retain_tail_capacity {
        shrink_function_data(&mut ctx.fd, ctx.backend.arenas_mut());
    }

    Ok(ctx.fd)
}

fn alloc_block<B: HbcLiftBackend>(fd: &mut FunctionData, backend: &mut B) -> BlockId {
    let bid = BlockId::new(backend.arenas().blocks().len() as u32);
    backend.arenas_mut().blocks_mut().push(Block::default());
    fd.blocks.push(bid);
    bid
}

fn needs_commit_block(
    func: &HbcFunction,
    facts: &FuncBytecodeFacts,
    rb: &erek_lift_core::RawBlock,
) -> bool {
    if rb.catch_succs.is_empty() || rb.end <= rb.start {
        return false;
    }
    let last_pc = rb.end - 1;
    let last_op = &func.instructions[last_pc].op;
    if !facts.insn_may_throw[last_pc] || last_op.is_terminator() || rb.succs.len() != 1 {
        return false;
    }
    let mut writes_any = facts.save_gen_yield_reg[last_pc].is_some();
    if !writes_any {
        last_op.for_each_reg_write(|_| writes_any = true);
    }
    writes_any
}

fn wire_initial_block_preds<A: IrArenas>(
    facts: &FuncBytecodeFacts,
    pre_entry_bb: Option<BlockId>,
    block_map: &[BlockId],
    out_block_map: &[BlockId],
    arenas: &mut A,
) {
    let blocks = arenas.blocks_mut();
    if let Some(pre_bb) = pre_entry_bb {
        blocks[block_map[0].index()].preds.push(Edge {
            from: pre_bb,
            kind: EdgeKind::Normal,
        });
    }
    for (raw_bi, rb) in facts.raw_cfg.blocks.iter().enumerate() {
        let ir_bb = block_map[raw_bi];
        let out_bb = out_block_map[raw_bi];
        if out_bb != ir_bb {
            blocks[out_bb.index()].preds.push(Edge {
                from: ir_bb,
                kind: EdgeKind::Normal,
            });
        }
        for &succ_bi in &rb.succs {
            let edge = Edge {
                from: out_bb,
                kind: EdgeKind::Normal,
            };
            let preds = &mut blocks[block_map[succ_bi].index()].preds;
            if !preds.contains(&edge) {
                preds.push(edge);
            }
        }
        for &catch_bi in &rb.catch_succs {
            let edge = Edge {
                from: ir_bb,
                kind: EdgeKind::Exceptional,
            };
            let preds = &mut blocks[block_map[catch_bi].index()].preds;
            if !preds.contains(&edge) {
                preds.push(edge);
            }
        }
    }
}

fn build_try_regions<B: HbcLiftBackend>(
    facts: &FuncBytecodeFacts,
    block_map: &[BlockId],
    out_block_map: &[BlockId],
    fd: &mut FunctionData,
    handler_exc_params: &mut HashMap<BlockId, ValueId>,
    backend: &mut B,
) {
    for rtb in &facts.raw_try_blocks {
        let try_start = rtb.start as usize;
        let try_end = try_start.saturating_add(rtb.len as usize);
        let first_bi = facts.raw_cfg.blocks.partition_point(|b| b.end <= try_start);
        let end_bi = facts.raw_cfg.blocks.partition_point(|b| b.start < try_end);
        if first_bi >= end_bi {
            continue;
        }
        let mut protected = Vec::with_capacity((end_bi - first_bi) * 2);
        for bi in first_bi..end_bi {
            let ir_bb = block_map[bi];
            let out_bb = out_block_map[bi];
            protected.push(ir_bb);
            if out_bb != ir_bb {
                protected.push(out_bb);
            }
        }
        let mut catches = Vec::with_capacity(rtb.catches.len());
        for rc in &rtb.catches {
            let h_bi = facts.raw_cfg.leader_to_block[&(rc.handler as usize)];
            let h_bb = block_map[h_bi];
            let exc_val = *handler_exc_params.entry(h_bb).or_insert_with(|| {
                let vid = ValueId::new(backend.arenas().values().len() as u32);
                backend.arenas_mut().values_mut().push(Value {
                    def: ValueDef::ExceptionParam(h_bb),
                    ty: Ty::Any,
                });
                vid
            });
            catches.push(Catch {
                handler: h_bb,
                exception: exc_val,
                type_class: None,
            });
        }
        if let Some(prev_idx) = find_mergeable_try_region(&fd.try_regions, &protected, &catches) {
            let prev = &mut fd.try_regions[prev_idx].protected;
            for &b in &protected {
                if !prev.contains(&b) {
                    prev.push(b);
                }
            }
            prev.sort_unstable();
        } else {
            fd.try_regions.push(TryRegion { protected, catches });
        }
    }
}

/// Find an earlier [`TryRegion`] with identical `catches` into which `protected`
/// can be merged while preserving:
/// 1. no self-protection (`handler` not in `protected` or `prev.protected`),
/// 2. inner-first dispatch priority (`R2-M7`: no intermediate region `(prev_idx + 1)..`
///    intersects `protected`), and
/// 3. laminar non-interleaving (`merged` is disjoint, subset, or superset of every
///    other region's `protected`).
fn find_mergeable_try_region(
    existing: &[TryRegion],
    protected: &[BlockId],
    catches: &[Catch],
) -> Option<usize> {
    if catches.iter().any(|c| protected.contains(&c.handler)) {
        return None;
    }
    for (prev_idx, prev) in existing.iter().enumerate() {
        if prev.catches != catches {
            continue;
        }
        if catches.iter().any(|c| prev.protected.contains(&c.handler)) {
            continue;
        }
        if existing[(prev_idx + 1)..]
            .iter()
            .any(|mid| protected.iter().any(|b| mid.protected.contains(b)))
        {
            continue;
        }
        let mut merged = prev.protected.clone();
        for &b in protected {
            if !merged.contains(&b) {
                merged.push(b);
            }
        }
        let laminar = existing
            .iter()
            .enumerate()
            .filter(|&(idx, _)| idx != prev_idx)
            .all(|(_, r)| {
                let any_shared = merged.iter().any(|b| r.protected.contains(b));
                !any_shared
                    || merged.iter().all(|b| r.protected.contains(b))
                    || r.protected.iter().all(|b| merged.contains(b))
            });
        if laminar {
            return Some(prev_idx);
        }
    }
    None
}

fn translate_raw_block<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    raw_bi: usize,
) -> Result<(), LiftError> {
    let rb_start = ctx.facts.raw_cfg.blocks[raw_bi].start;
    let rb_end = ctx.facts.raw_cfg.blocks[raw_bi].end;
    let ir_bb = ctx.block_map[raw_bi];
    let out_bb = ctx.out_block_map[raw_bi];

    ctx.cur_raw_bi = raw_bi;
    ctx.cur_bb = ir_bb;
    if ctx.backend.arenas().blocks()[ir_bb.index()].preds.len() > 1 {
        ctx.fresh_plain_objects.clear();
        ctx.null_proto_key_sets.clear();
    }

    for pc in rb_start..rb_end {
        ctx.cur_pc = pc;
        ctx.write_bb = if pc + 1 == rb_end { out_bb } else { ir_bb };
        let inst = &ctx.func.instructions[pc];
        ctx.cur_loc = ctx.dbg_ctx.loc_for_offset(inst.byte_offset);
        translate_inst(ctx, &inst.op)?;
    }

    if out_bb != ir_bb {
        let succ_bb = ctx.block_map[ctx.facts.raw_cfg.blocks[raw_bi].succs[0]];
        emit_inst(
            ctx.backend.arenas_mut(),
            ir_bb,
            Op::Branch { dest: out_bb },
            ctx.cur_loc,
        );
        ctx.ssa.seal_block(out_bb, ctx.backend.arenas_mut());
        emit_inst(
            ctx.backend.arenas_mut(),
            out_bb,
            Op::Branch { dest: succ_bb },
            ctx.cur_loc,
        );
        let rb = &ctx.facts.raw_cfg.blocks[raw_bi];
        ctx.ssa
            .seal_ready_successors(out_bb, rb, &ctx.block_map, ctx.backend.arenas_mut());
        ctx.ssa
            .seal_lexical_dom_children(ir_bb, ctx.backend.arenas_mut());
    } else {
        let ends_with_term = ctx.backend.arenas().blocks()[ir_bb.index()]
            .insts
            .last()
            .and_then(|&iid| ctx.backend.arenas().insts().get(iid.index()))
            .is_some_and(|i| i.op.is_terminator());
        if !ends_with_term {
            if let Some(&succ_bi) = ctx.facts.raw_cfg.blocks[raw_bi].succs.first() {
                let succ_bb = ctx.block_map[succ_bi];
                emit_inst(
                    ctx.backend.arenas_mut(),
                    ir_bb,
                    Op::Branch { dest: succ_bb },
                    ctx.cur_loc,
                );
            } else {
                emit_inst(
                    ctx.backend.arenas_mut(),
                    ir_bb,
                    Op::Unreachable,
                    ctx.cur_loc,
                );
            }
        }
        let rb = &ctx.facts.raw_cfg.blocks[raw_bi];
        ctx.ssa
            .seal_ready_successors(ir_bb, rb, &ctx.block_map, ctx.backend.arenas_mut());
    }

    Ok(())
}

/// Exhaustive 139-variant [`HbcOp`] dispatch without a `_` wildcard so adding
/// any future ISA variant fails compilation immediately.
fn translate_inst<B: HbcLiftBackend>(
    ctx: &mut FnLiftCtx<'_, B>,
    op: &HbcOp,
) -> Result<(), LiftError> {
    match op {
        // ── Constants, frame/receiver loaders, compute, args & control (`arith_cmp`) ──
        HbcOp::Unreachable
        | HbcOp::Mov { .. }
        | HbcOp::Negate { .. }
        | HbcOp::Not { .. }
        | HbcOp::BitNot { .. }
        | HbcOp::TypeOf { .. }
        | HbcOp::Eq { .. }
        | HbcOp::StrictEq { .. }
        | HbcOp::Neq { .. }
        | HbcOp::StrictNeq { .. }
        | HbcOp::Less { .. }
        | HbcOp::LessEq { .. }
        | HbcOp::Greater { .. }
        | HbcOp::GreaterEq { .. }
        | HbcOp::Add { .. }
        | HbcOp::AddN { .. }
        | HbcOp::Mul { .. }
        | HbcOp::MulN { .. }
        | HbcOp::Div { .. }
        | HbcOp::DivN { .. }
        | HbcOp::Mod { .. }
        | HbcOp::Sub { .. }
        | HbcOp::SubN { .. }
        | HbcOp::LShift { .. }
        | HbcOp::RShift { .. }
        | HbcOp::URshift { .. }
        | HbcOp::BitAnd { .. }
        | HbcOp::BitXor { .. }
        | HbcOp::BitOr { .. }
        | HbcOp::Inc { .. }
        | HbcOp::Dec { .. }
        | HbcOp::InstanceOf { .. }
        | HbcOp::IsIn { .. }
        | HbcOp::GetNewTarget { .. }
        | HbcOp::Ret { .. }
        | HbcOp::Catch { .. }
        | HbcOp::Throw { .. }
        | HbcOp::ThrowIfEmpty { .. }
        | HbcOp::Debugger
        | HbcOp::AsyncBreakCheck
        | HbcOp::ProfilePoint { .. }
        | HbcOp::LoadParam { .. }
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
        | HbcOp::CoerceThisNS { .. }
        | HbcOp::LoadThisNS { .. }
        | HbcOp::ToNumber { .. }
        | HbcOp::ToNumeric { .. }
        | HbcOp::ToInt32 { .. }
        | HbcOp::AddEmptyString { .. }
        | HbcOp::GetArgumentsPropByVal { .. }
        | HbcOp::GetArgumentsLength { .. }
        | HbcOp::ReifyArguments { .. }
        | HbcOp::CreateRegExp { .. }
        | HbcOp::SwitchImm { .. }
        | HbcOp::Jmp { .. }
        | HbcOp::JmpTrue { .. }
        | HbcOp::JmpFalse { .. }
        | HbcOp::JmpUndefined { .. }
        | HbcOp::JLess { .. }
        | HbcOp::JNotLess { .. }
        | HbcOp::JLessN { .. }
        | HbcOp::JNotLessN { .. }
        | HbcOp::JLessEqual { .. }
        | HbcOp::JNotLessEqual { .. }
        | HbcOp::JLessEqualN { .. }
        | HbcOp::JNotLessEqualN { .. }
        | HbcOp::JGreater { .. }
        | HbcOp::JNotGreater { .. }
        | HbcOp::JGreaterN { .. }
        | HbcOp::JNotGreaterN { .. }
        | HbcOp::JGreaterEqual { .. }
        | HbcOp::JNotGreaterEqual { .. }
        | HbcOp::JGreaterEqualN { .. }
        | HbcOp::JNotGreaterEqualN { .. }
        | HbcOp::JEqual { .. }
        | HbcOp::JNotEqual { .. }
        | HbcOp::JStrictEqual { .. }
        | HbcOp::JStrictNotEqual { .. } => arith_cmp::translate_arith_cmp(ctx, op),

        // ── Objects, arrays, properties, lexical envs & closures (`prop_env`) ──
        HbcOp::NewObjectWithBuffer { .. }
        | HbcOp::NewObject { .. }
        | HbcOp::NewObjectWithParent { .. }
        | HbcOp::NewArrayWithBuffer { .. }
        | HbcOp::NewArray { .. }
        | HbcOp::GetEnvironment { .. }
        | HbcOp::StoreToEnvironment { .. }
        | HbcOp::StoreNPToEnvironment { .. }
        | HbcOp::LoadFromEnvironment { .. }
        | HbcOp::GetGlobalObject { .. }
        | HbcOp::CreateEnvironment { .. }
        | HbcOp::CreateInnerEnvironment { .. }
        | HbcOp::DeclareGlobalVar { .. }
        | HbcOp::ThrowIfHasRestrictedGlobalProperty { .. }
        | HbcOp::GetById { .. }
        | HbcOp::TryGetById { .. }
        | HbcOp::PutById { .. }
        | HbcOp::TryPutById { .. }
        | HbcOp::PutNewOwnById { .. }
        | HbcOp::PutNewOwnNEById { .. }
        | HbcOp::PutOwnByIndex { .. }
        | HbcOp::PutOwnByVal { .. }
        | HbcOp::DelById { .. }
        | HbcOp::GetByVal { .. }
        | HbcOp::PutByVal { .. }
        | HbcOp::DelByVal { .. }
        | HbcOp::PutOwnGetterSetterByVal { .. }
        | HbcOp::CreateClosure { .. }
        | HbcOp::CreateGeneratorClosure { .. }
        | HbcOp::CreateAsyncClosure { .. } => prop_env::translate_prop_env(ctx, op),

        // ── Calls, construction, `DirectEval` & `HermesBuiltin`s (`calls_builtins`) ──
        HbcOp::Call { .. }
        | HbcOp::Construct { .. }
        | HbcOp::Call1 { .. }
        | HbcOp::CallDirect { .. }
        | HbcOp::Call2 { .. }
        | HbcOp::Call3 { .. }
        | HbcOp::Call4 { .. }
        | HbcOp::CallBuiltin { .. }
        | HbcOp::GetBuiltinClosure { .. }
        | HbcOp::DirectEval { .. }
        | HbcOp::CreateThis { .. }
        | HbcOp::SelectObject { .. } => calls_builtins::translate_calls_builtins(ctx, op),

        // ── Iteration (`for..of`, `for..in`) & coroutines (`iter_coro`) ──
        HbcOp::GetPNameList { .. }
        | HbcOp::GetNextPName { .. }
        | HbcOp::StartGenerator
        | HbcOp::ResumeGenerator { .. }
        | HbcOp::CompleteGenerator
        | HbcOp::CreateGenerator { .. }
        | HbcOp::IteratorBegin { .. }
        | HbcOp::IteratorNext { .. }
        | HbcOp::IteratorClose { .. }
        | HbcOp::SaveGenerator { .. } => iter_coro::translate_iter_coro(ctx, op),
    }
}
