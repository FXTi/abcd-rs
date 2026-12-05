//! Coroutine-to-Hermes-V1 (`v99`) state-machine lowering (`ADR-26` §6, `#111`).
//!
//! Transforms Legacy HBC (`v84`–`v96`) and standalone IR `Generator` / `Async`
//! functions into Hermes V1 `CreateGenerator` + `(this, action, value)` state
//! machines (and `HermesBuiltin.spawnAsync` wrappers for `async` functions),
//! while leaving V1-lifted coroutines (`__erek_hbc_create_generator` /
//! `__erek_hbc_spawn_async`) zero-copy in `Cow::Borrowed`.

use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap, HashSet};

use erek_hbc::{FuncKind, ProhibitInvoke};
use erek_ir::frame::this_param_index;
use erek_ir::{
    Block, BlockId, CallKind, Catch, ClassId, CmpOp, Const, ConstId, Dialect, Edge, EdgeKind,
    EnvBase, FrameAbi, FuncId, FuncRole, FunctionData, FunctionKind, Inst, InstId, LexEnvKind, Loc,
    Modifiers, Module, Op, Sym, TryRegion, Ty, Value, ValueDef, ValueId,
};

use crate::lower::error::LowerError;

/// Internal marker function name lowered directly to `HbcOp::CreateGenerator` in `isel`.
pub(crate) const MARKER_CREATE_GEN: &str = "__erek_v1_create_gen_marker";

/// Internal marker function name lowered directly to `HermesBuiltin.spawnAsync` in `isel`.
pub(crate) const MARKER_SPAWN_ASYNC: &str = "__erek_v1_spawn_async_marker";

// Fixed control slots inside `r_coro_env`:
const SLOT_EXEC_STATE: u16 = 0; // 0=SuspendedStart, 1=SuspendedYield, 2=Executing, 3=Completed
const SLOT_PC_STATE: u16 = 1; // 0=initial entry, 1..=K=resume after k-th yield/await
const SLOT_LAST_RESUMED: u16 = 2; // last resumed `value` argument
const SLOT_RESUME_MODE: u16 = 3; // mapped `erek_ir::ResumeMode` (0=Return, 1=Throw, 2=Next)
const SLOT_ASYNC_RESOLVED: u16 = 4; // payload captured by `Op::AsyncResolve`
const SLOT_SAVED_THIS: u16 = 5; // outer `this` receiver
const SLOT_SAVED_ARGS: u16 = 6; // outer `GetUnmappedArgs` (when used)
const FIXED_CORO_SLOTS: u16 = 7;

/// Per-module coroutine lowering output (`Cow<Module>` + per-function V1 header overrides).
pub(crate) struct PreparedModule<'a> {
    /// Borrowed original module (when zero Legacy/standalone coroutines exist) or lowered clone.
    pub module: Cow<'a, Module>,
    /// Explicit `(FuncKind, ProhibitInvoke)` header overrides keyed by `FuncId::index()`.
    pub func_overrides: HashMap<usize, (FuncKind, ProhibitInvoke)>,
    /// Number of Legacy/standalone coroutine functions transformed into V1 state machines.
    pub lowered_coro_count: usize,
    /// Optional marker `FuncId`s suppressed to tiny return-undefined stubs in the container.
    pub marker_create_gen_fid: Option<FuncId>,
    /// Optional `spawnAsync` marker `FuncId`.
    pub marker_spawn_async_fid: Option<FuncId>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CoroFlavor {
    None,
    Generator,
    Async,
}

fn classify_coro_func(
    module: &Module,
    func_id: FuncId,
    fd: &FunctionData,
) -> Result<CoroFlavor, LowerError> {
    if fd.kind == FunctionKind::AsyncGenerator {
        return Err(LowerError::UnsupportedInstruction {
            func: func_id,
            message: "ECMAScript async generators (FunctionKind::AsyncGenerator) are unsupported in Hermes v99".to_owned(),
        });
    }
    let mut saw_gen_op = fd.kind == FunctionKind::Generator;
    let mut saw_async_op = matches!(fd.kind, FunctionKind::Async | FunctionKind::AsyncArrow);

    for &bb in &fd.blocks {
        let Some(block) = module.block(bb) else {
            continue;
        };
        for &iid in &block.insts {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            match &inst.op {
                Op::CreateAsyncGenerator { .. }
                | Op::AsyncGeneratorResolve { .. }
                | Op::AsyncGeneratorReject { .. } => {
                    return Err(LowerError::UnsupportedInstruction {
                        func: func_id,
                        message: "async generator instructions are unsupported in Hermes v99"
                            .to_owned(),
                    });
                }
                Op::SuspendGenerator { .. } | Op::GetResumeMode { .. } => {
                    if !saw_async_op {
                        saw_gen_op = true;
                    }
                }
                Op::Await { .. }
                | Op::AwaitUncaught { .. }
                | Op::AsyncFunctionEnter
                | Op::AsyncResolve { .. }
                | Op::AsyncReject { .. } => {
                    saw_async_op = true;
                }
                _ => {}
            }
        }
    }

    if saw_async_op {
        Ok(CoroFlavor::Async)
    } else if saw_gen_op {
        Ok(CoroFlavor::Generator)
    } else {
        Ok(CoroFlavor::None)
    }
}

/// Prepare `module` for `v99` lowering, transforming any Legacy/standalone `Generator`
/// or `Async` functions into Hermes V1 state machines.
pub(crate) fn lower_coroutines(module: &Module) -> Result<PreparedModule<'_>, LowerError> {
    let orig_fn_count = module.functions.len();
    let mut flavors = Vec::with_capacity(orig_fn_count);
    let mut any_coro = false;

    for (fi, fd) in module.functions.iter().enumerate() {
        let fl = classify_coro_func(module, FuncId::new(fi as u32), fd)?;
        if fl != CoroFlavor::None {
            any_coro = true;
        }
        flavors.push(fl);
    }

    if !any_coro {
        return Ok(PreparedModule {
            module: Cow::Borrowed(module),
            func_overrides: HashMap::new(),
            lowered_coro_count: 0,
            marker_create_gen_fid: None,
            marker_spawn_async_fid: None,
        });
    }

    let mut m = module.clone();
    if m.classes.is_empty() {
        let g_sym = m.sym.intern("global");
        let mut cls = erek_ir::ClassData::new(g_sym, g_sym);
        cls.role = erek_ir::ClassRole::Global;
        m.classes.push(cls);
    }

    let cg_sym = m.sym.intern(MARKER_CREATE_GEN);
    let marker_cg = push_stub_func(&mut m, cg_sym, 2);
    let any_async = flavors.contains(&CoroFlavor::Async);
    let marker_sa = if any_async {
        let sa_sym = m.sym.intern(MARKER_SPAWN_ASYNC);
        Some(push_stub_func(&mut m, sa_sym, 4))
    } else {
        None
    };

    let mut func_overrides: HashMap<usize, (FuncKind, ProhibitInvoke)> = HashMap::new();
    let mut lowered_coro_count = 0usize;

    for (fi, &fl) in flavors.iter().enumerate() {
        if fl == CoroFlavor::None {
            continue;
        }
        lowered_coro_count += 1;
        transform_single_coroutine(
            &mut m,
            FuncId::new(fi as u32),
            fl == CoroFlavor::Async,
            marker_cg,
            marker_sa,
            &mut func_overrides,
        )?;
    }

    // Propagate `FuncKind::{Generator, Async}` onto Legacy `.apply(this, GetUnmappedArgs)`
    // outer forwarding wrappers (`NCFunction<gen>` / `NCFunction<afn>`).
    propagate_forwarding_wrapper_kinds(&m, orig_fn_count, &mut func_overrides);

    Ok(PreparedModule {
        module: Cow::Owned(m),
        func_overrides,
        lowered_coro_count,
        marker_create_gen_fid: Some(marker_cg),
        marker_spawn_async_fid: marker_sa,
    })
}

fn push_stub_func(m: &mut Module, name: Sym, param_cnt: u16) -> FuncId {
    let fid = FuncId::new(m.functions.len() as u32);
    let cid = ClassId::new(0);
    let mut fd =
        FunctionData::with_dialect(cid, name, FunctionKind::Function, Dialect::DynamicEcma);
    fd.frame_abi = FrameAbi::HERMES_DEFAULT;
    for idx in 0..param_cnt {
        let vid = alloc_val(m, ValueDef::Param(idx));
        fd.params.push(vid);
    }
    let bb = alloc_block_for(m, &mut fd);
    let u_cid = m.consts.intern(Const::Undefined);
    let u_val = ir_emit_val(m, bb, Op::LoadConst(u_cid), None);
    ir_emit_void(m, bb, Op::Return { value: Some(u_val) }, None);
    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);
    fid
}

fn alloc_val(m: &mut Module, def: ValueDef) -> ValueId {
    let vid = ValueId::new(m.values.len() as u32);
    m.values.push(Value { def, ty: Ty::Any });
    vid
}

fn alloc_block_for(m: &mut Module, fd: &mut FunctionData) -> BlockId {
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    fd.blocks.push(bid);
    bid
}

fn wire_edge(m: &mut Module, from: BlockId, to: BlockId, kind: EdgeKind) {
    let edge = Edge { from, kind };
    let preds = &mut m.blocks[to.index()].preds;
    if !preds.contains(&edge) {
        preds.push(edge);
    }
}

fn ir_emit_void(m: &mut Module, bb: BlockId, op: Op, loc: Option<Loc>) -> InstId {
    let iid = InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op,
        result: None,
        block: bb,
        loc,
    });
    m.blocks[bb.index()].insts.push(iid);
    iid
}

fn ir_emit_val(m: &mut Module, bb: BlockId, op: Op, loc: Option<Loc>) -> ValueId {
    let iid = InstId::new(m.insts.len() as u32);
    let vid = alloc_val(m, ValueDef::Inst(iid));
    m.insts.push(Inst {
        op,
        result: Some(vid),
        block: bb,
        loc,
    });
    m.blocks[bb.index()].insts.push(iid);
    vid
}

fn ir_branch(m: &mut Module, from: BlockId, dest: BlockId) {
    ir_emit_void(m, from, Op::Branch { dest }, None);
    wire_edge(m, from, dest, EdgeKind::Normal);
}

fn ir_cond_branch(
    m: &mut Module,
    from: BlockId,
    cond: ValueId,
    true_dest: BlockId,
    false_dest: BlockId,
) {
    ir_emit_void(
        m,
        from,
        Op::CondBranch {
            cond,
            true_dest,
            false_dest,
        },
        None,
    );
    wire_edge(m, from, true_dest, EdgeKind::Normal);
    wire_edge(m, from, false_dest, EdgeKind::Normal);
}

fn ir_put_coro_slot(m: &mut Module, bb: BlockId, env: ValueId, slot: u16, val: ValueId) {
    ir_emit_void(
        m,
        bb,
        Op::PutLexVar {
            env: EnvBase::Value(env),
            level: 0,
            slot,
            value: val,
            kind: LexEnvKind::Plain,
        },
        None,
    );
}

fn ir_get_coro_slot(m: &mut Module, bb: BlockId, env: ValueId, slot: u16) -> ValueId {
    ir_emit_val(
        m,
        bb,
        Op::GetLexVar {
            env: EnvBase::Value(env),
            level: 0,
            slot,
            kind: LexEnvKind::Plain,
        },
        None,
    )
}

fn ir_emit_iter_result(m: &mut Module, bb: BlockId, val: ValueId, done_bool: bool) -> ValueId {
    let done_cid = m.consts.intern(Const::Bool(done_bool));
    let done_v = ir_emit_val(m, bb, Op::LoadConst(done_cid), None);
    ir_emit_val(
        m,
        bb,
        Op::CreateIterResultObj {
            value: val,
            done: done_v,
        },
        None,
    )
}

/// Detect pure `.apply(this, GetUnmappedArgs)` outer forwarding wrappers in Legacy HBC
/// (`NCFunction<gen>` / `NCFunction<afn>`) and propagate `FuncKind::{Generator, Async}`.
fn propagate_forwarding_wrapper_kinds(
    m: &Module,
    orig_fn_count: usize,
    overrides: &mut HashMap<usize, (FuncKind, ProhibitInvoke)>,
) {
    for _ in 0..3 {
        let mut changed = false;
        for fi in 0..orig_fn_count {
            if overrides.contains_key(&fi) {
                continue;
            }
            let fd = &m.functions[fi];
            if fd.kind != FunctionKind::Function || fd.blocks.len() != 1 {
                continue;
            }
            if let Some(target_fid) = detect_apply_forward_target(m, fd.blocks[0])
                && let Some(&(kind, prohibit)) = overrides.get(&target_fid.index())
            {
                overrides.insert(fi, (kind, prohibit));
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

fn detect_apply_forward_target(m: &Module, bb: BlockId) -> Option<FuncId> {
    let insts = &m.block(bb)?.insts;
    let ret_iid = *insts.last()?;
    let Op::Return {
        value: Some(ret_val),
    } = m.inst(ret_iid)?.op
    else {
        return None;
    };
    let ValueDef::Inst(call_iid) = m.value(ret_val)?.def else {
        return None;
    };
    let Op::Call {
        callee,
        ref args,
        kind: CallKind::Apply,
        ..
    } = m.inst(call_iid)?.op
    else {
        return None;
    };
    if args.len() != 1 {
        return None;
    }
    let ValueDef::Inst(args_iid) = m.value(args[0])?.def else {
        return None;
    };
    if !matches!(m.inst(args_iid)?.op, Op::GetUnmappedArgs) {
        return None;
    }
    let ValueDef::Inst(cls_iid) = m.value(callee)?.def else {
        return None;
    };
    let Op::AllocClosure { func: def_val } = m.inst(cls_iid)?.op else {
        return None;
    };
    let ValueDef::Inst(def_iid) = m.value(def_val)?.def else {
        return None;
    };
    let Op::DefineFunc { body, .. } = m.inst(def_iid)?.op else {
        return None;
    };
    Some(body)
}

struct SubBlockInfo {
    orig_bb: BlockId,
    insts: Vec<InstId>,
    suspend_idx: Option<usize>, // 1..=K if this sub-block ends with suspension `k`
    is_delegated_yield: bool,
}

fn transform_single_coroutine(
    m: &mut Module,
    orig_fid: FuncId,
    is_async: bool,
    marker_cg: FuncId,
    marker_sa: Option<FuncId>,
    overrides: &mut HashMap<usize, (FuncKind, ProhibitInvoke)>,
) -> Result<(), LowerError> {
    let orig_fd = m.functions[orig_fid.index()].clone();
    if orig_fd.blocks.is_empty() {
        return Err(LowerError::EmptyFunction(orig_fid));
    }

    // Scan original function for `GetResumeMode`, `GetUnmappedArgs`/`CopyRestArgs`,
    // `EnvBase::Current`, and `yield*` delegated `IterResult` markers.
    let mut has_get_resume_mode = false;
    let mut resume_mode_vals: HashSet<ValueId> = HashSet::new();
    let mut checks_throw_mode = false;
    let mut uses_args_obj = orig_fd.frame_abi.has_extra_argc;
    let mut uses_outer_env = false;
    let mut done_tested_objs: HashSet<ValueId> = HashSet::new();
    let mut ensure_obj_vals: HashSet<ValueId> = HashSet::new();
    let mut iter_result_vals: HashSet<ValueId> = HashSet::new();
    let mut load_fn_vals: HashSet<ValueId> = HashSet::new();

    let done_sym_opt = m.sym.get("done");
    let unpeel_mov = |mut v: ValueId| -> ValueId {
        let mut guard = 0usize;
        while guard < 16 {
            guard += 1;
            let Some(ValueDef::Inst(iid)) = m.value(v).map(|val| val.def) else {
                break;
            };
            let Some(Op::Mov { src }) = m.inst(iid).map(|i| &i.op) else {
                break;
            };
            v = *src;
        }
        v
    };

    for &bb in &orig_fd.blocks {
        let Some(block) = m.block(bb) else {
            continue;
        };
        for &iid in &block.insts {
            let Some(inst) = m.inst(iid) else {
                continue;
            };
            match &inst.op {
                Op::LoadFunction => {
                    if let Some(r) = inst.result {
                        load_fn_vals.insert(r);
                    }
                }
                Op::GetResumeMode { .. } => {
                    has_get_resume_mode = true;
                    if let Some(r) = inst.result {
                        resume_mode_vals.insert(r);
                    }
                }
                Op::GetUnmappedArgs | Op::CopyRestArgs { .. } => {
                    uses_args_obj = true;
                }
                Op::GetEnv {
                    env: EnvBase::Current,
                    ..
                }
                | Op::GetLexVar {
                    env: EnvBase::Current,
                    ..
                }
                | Op::PutLexVar {
                    env: EnvBase::Current,
                    ..
                }
                | Op::NewLexEnv {
                    parent: EnvBase::Current,
                    ..
                }
                | Op::NewLexEnvWithName {
                    parent: EnvBase::Current,
                    ..
                }
                | Op::DefineFunc {
                    env: EnvBase::Current,
                    ..
                } => {
                    uses_outer_env = true;
                }
                Op::CreateIterResultObj { .. } => {
                    if let Some(r) = inst.result {
                        iter_result_vals.insert(r);
                    }
                }
                Op::LoadProp { object, name } if Some(*name) == done_sym_opt => {
                    done_tested_objs.insert(unpeel_mov(*object));
                }
                Op::ThrowIfNotObject { value } => {
                    ensure_obj_vals.insert(unpeel_mov(*value));
                }
                _ => {}
            }
        }
    }

    if !load_fn_vals.is_empty() {
        for &bb in &orig_fd.blocks {
            let Some(block) = m.block(bb) else {
                continue;
            };
            for &iid in &block.insts {
                let Some(inst) = m.inst(iid) else {
                    continue;
                };
                if matches!(&inst.op, Op::CreateGenerator { func } if load_fn_vals.contains(func)) {
                    continue;
                }
                let mut refs_self = false;
                inst.op.for_each_operand(|v| {
                    if load_fn_vals.contains(&v) {
                        refs_self = true;
                    }
                });
                if refs_self {
                    return Err(LowerError::UnsupportedInstruction {
                        func: orig_fid,
                        message: "Op::LoadFunction self-reference inside lowered coroutine".into(),
                    });
                }
            }
        }
    }

    if has_get_resume_mode {
        for &bb in &orig_fd.blocks {
            let Some(block) = m.block(bb) else {
                continue;
            };
            for &iid in &block.insts {
                let Some(inst) = m.inst(iid) else {
                    continue;
                };
                let mut refs_mode = false;
                inst.op.for_each_operand(|v| {
                    if resume_mode_vals.contains(&v) {
                        refs_mode = true;
                    }
                });
                if !refs_mode {
                    continue;
                }
                // Legacy HBC only checks `mode === 0` (`StrictEq` / `StrictNeq` against `0`).
                let is_zero_cmp = match &inst.op {
                    Op::Compare {
                        op: CmpOp::StrictEq | CmpOp::StrictNotEq,
                        lhs,
                        rhs,
                    } => {
                        let other = if resume_mode_vals.contains(lhs) {
                            *rhs
                        } else {
                            *lhs
                        };
                        is_const_int_val(m, other, 0)
                    }
                    _ => false,
                };
                if !is_zero_cmp {
                    checks_throw_mode = true;
                }
            }
        }
    }

    // Split original blocks at suspension ops (`SuspendGenerator` where `value != genobj`,
    // `Await`, `AwaitUncaught`).
    let mut sub_blocks: Vec<SubBlockInfo> = Vec::new();
    let mut orig_first_sub: HashMap<BlockId, usize> = HashMap::new();
    let mut orig_last_sub: HashMap<BlockId, usize> = HashMap::new();
    let mut orig_subs: HashMap<BlockId, Vec<usize>> = HashMap::new();
    let mut suspend_sub_indices: Vec<usize> = Vec::new(); // k-1 -> sub_idx whose continuation is sub_idx + 1

    for &bb in &orig_fd.blocks {
        let Some(block) = m.block(bb) else {
            continue;
        };
        let first_idx = sub_blocks.len();
        orig_first_sub.insert(bb, first_idx);
        let mut cur_insts: Vec<InstId> = Vec::new();
        let mut saw_set_delegated = false;

        for &iid in &block.insts {
            let Some(inst) = m.inst(iid) else {
                continue;
            };
            if inst.op.is_phi() {
                continue;
            }
            if matches!(inst.op, Op::SetGeneratorState { state: 1, .. }) {
                saw_set_delegated = true;
            }
            let suspend_info = match &inst.op {
                Op::SuspendGenerator { genobj, value } if is_async || *value != *genobj => {
                    let root_v = unpeel_mov(*value);
                    let delegated = if orig_fd.frame_abi == erek_ir::FrameAbi::HERMES_DEFAULT {
                        saw_set_delegated || iter_result_vals.contains(&root_v)
                    } else {
                        saw_set_delegated
                            || iter_result_vals.contains(&root_v)
                            || (ensure_obj_vals.contains(&root_v)
                                && done_tested_objs.contains(&root_v))
                    };
                    Some(delegated)
                }
                Op::Await { .. } | Op::AwaitUncaught { .. } => Some(false),
                _ => None,
            };

            cur_insts.push(iid);
            if let Some(is_delegated_yield) = suspend_info {
                saw_set_delegated = false;
                let k = suspend_sub_indices.len() + 1;
                let s_idx = sub_blocks.len();
                suspend_sub_indices.push(s_idx);
                sub_blocks.push(SubBlockInfo {
                    orig_bb: bb,
                    insts: std::mem::take(&mut cur_insts),
                    suspend_idx: Some(k),
                    is_delegated_yield,
                });
                orig_subs.entry(bb).or_default().push(s_idx);
            }
        }

        let tail_idx = sub_blocks.len();
        sub_blocks.push(SubBlockInfo {
            orig_bb: bb,
            insts: cur_insts,
            suspend_idx: None,
            is_delegated_yield: false,
        });
        orig_subs.entry(bb).or_default().push(tail_idx);
        orig_last_sub.insert(bb, tail_idx);
    }

    build_coro_functions(
        m,
        orig_fid,
        &orig_fd,
        is_async,
        uses_args_obj,
        uses_outer_env,
        has_get_resume_mode,
        checks_throw_mode,
        &sub_blocks,
        &orig_first_sub,
        &orig_last_sub,
        &orig_subs,
        &suspend_sub_indices,
        marker_cg,
        marker_sa,
        overrides,
    )
}

fn is_const_int_val(m: &Module, v: ValueId, want: i32) -> bool {
    let Some(val) = m.value(v) else {
        return false;
    };
    let cid = match val.def {
        ValueDef::Const(cid) => cid,
        ValueDef::Inst(iid) => match m.inst(iid).map(|i| &i.op) {
            Some(Op::LoadConst(cid)) => *cid,
            _ => return false,
        },
        _ => return false,
    };
    matches!(m.consts.get(cid), Some(Const::Int32(raw)) if (*raw as i32) == want)
}

#[allow(
    clippy::too_many_arguments,
    reason = "cohesive coroutine state-machine lowering context avoiding duplicate struct fields"
)]
fn build_coro_functions(
    m: &mut Module,
    orig_fid: FuncId,
    orig_fd: &FunctionData,
    is_async: bool,
    uses_args_obj: bool,
    uses_outer_env: bool,
    has_get_resume_mode: bool,
    checks_throw_mode: bool,
    sub_blocks: &[SubBlockInfo],
    orig_first_sub: &HashMap<BlockId, usize>,
    orig_last_sub: &HashMap<BlockId, usize>,
    orig_subs: &HashMap<BlockId, Vec<usize>>,
    suspend_sub_indices: &[usize],
    marker_cg: FuncId,
    marker_sa: Option<FuncId>,
    overrides: &mut HashMap<usize, (FuncKind, ProhibitInvoke)>,
) -> Result<(), LowerError> {
    // 1. Identify which SSA values of `orig_fd` require slots in `r_coro_env`.
    let mut def_sub: HashMap<ValueId, usize> = HashMap::new();
    let mut handler_exc_by_bb: HashMap<BlockId, Vec<ValueId>> = HashMap::new();
    for tr in &orig_fd.try_regions {
        for c in &tr.catches {
            let list = handler_exc_by_bb.entry(c.handler).or_default();
            if !list.contains(&c.exception) {
                list.push(c.exception);
            }
            if let Some(&s0) = orig_first_sub.get(&c.handler) {
                def_sub.insert(c.exception, s0);
            }
        }
    }
    for (s_idx, sb) in sub_blocks.iter().enumerate() {
        for &iid in &sb.insts {
            if let Some(res) = m.inst(iid).and_then(|i| i.result) {
                def_sub.insert(res, s_idx);
            }
        }
    }

    let mut val_slots: HashMap<ValueId, u16> = HashMap::new();
    let mut next_slot: u32 = u32::from(FIXED_CORO_SLOTS);
    let mut alloc_slot = |v: ValueId,
                          slots: &mut HashMap<ValueId, u16>|
     -> Result<u16, LowerError> {
        if let Some(&s) = slots.get(&v) {
            return Ok(s);
        }
        let s16 = u16::try_from(next_slot).map_err(|_| LowerError::RegisterOverflow(orig_fid))?;
        next_slot += 1;
        slots.insert(v, s16);
        Ok(s16)
    };

    for &p in &orig_fd.params {
        alloc_slot(p, &mut val_slots)?;
    }

    // `Op::Phi` results and any value referenced by a `Phi` or across distinct sub-blocks get slots.
    for &bb in &orig_fd.blocks {
        let Some(block) = m.block(bb) else {
            continue;
        };
        for &iid in &block.insts {
            let Some(inst) = m.inst(iid) else {
                break;
            };
            let Op::Phi { ref entries } = inst.op else {
                break;
            };
            if let Some(res) = inst.result {
                alloc_slot(res, &mut val_slots)?;
            }
            for &(_, src_v) in entries {
                if !matches!(m.value(src_v).map(|v| v.def), Some(ValueDef::Const(_))) {
                    alloc_slot(src_v, &mut val_slots)?;
                }
            }
        }
    }

    for (s_idx, sb) in sub_blocks.iter().enumerate() {
        if sb.suspend_idx.is_some()
            && let Some(&last_iid) = sb.insts.last()
            && let Some(res) = m.inst(last_iid).and_then(|i| i.result)
        {
            alloc_slot(res, &mut val_slots)?;
        }
        for &iid in &sb.insts {
            let Some(inst) = m.inst(iid) else {
                continue;
            };
            let mut cross_uses = Vec::new();
            inst.op.for_each_operand(|op_v| {
                if !matches!(m.value(op_v).map(|v| v.def), Some(ValueDef::Const(_)))
                    && def_sub.get(&op_v).copied() != Some(s_idx)
                {
                    cross_uses.push(op_v);
                }
            });
            for v in cross_uses {
                alloc_slot(v, &mut val_slots)?;
            }
        }
    }

    let total_coro_slots =
        u16::try_from(next_slot).map_err(|_| LowerError::RegisterOverflow(orig_fid))?;

    // Collect normal-edge and exceptional-edge `Phi` slot stores (`(src_val, dst_phi_slot)`).
    let mut normal_phi_stores: BTreeMap<(BlockId, BlockId), Vec<(ValueId, u16)>> = BTreeMap::new();
    let mut exc_self_phi_stores: HashMap<BlockId, Vec<u16>> = HashMap::new();
    let mut exc_prethrow_stores: HashMap<BlockId, Vec<(ValueId, u16)>> = HashMap::new();

    for &bb in &orig_fd.blocks {
        let Some(block) = m.block(bb) else {
            continue;
        };
        let norm_preds: HashSet<BlockId> = block
            .preds
            .iter()
            .filter(|e| e.kind == EdgeKind::Normal)
            .map(|e| e.from)
            .collect();
        for &iid in &block.insts {
            let Some(inst) = m.inst(iid) else {
                break;
            };
            let Op::Phi { ref entries } = inst.op else {
                break;
            };
            let Some(res) = inst.result else {
                continue;
            };
            let dst_slot = val_slots[&res];
            for &(edge, src_v) in entries {
                if src_v == res {
                    continue;
                }
                let is_exc = edge.kind == EdgeKind::Exceptional || !norm_preds.contains(&edge.from);
                if !is_exc {
                    normal_phi_stores
                        .entry((edge.from, bb))
                        .or_default()
                        .push((src_v, dst_slot));
                } else if matches!(
                    m.value(src_v).map(|v| v.def),
                    Some(ValueDef::ExceptionParam(h)) if h == bb
                ) {
                    exc_self_phi_stores.entry(bb).or_default().push(dst_slot);
                } else {
                    exc_prethrow_stores
                        .entry(edge.from)
                        .or_default()
                        .push((src_v, dst_slot));
                }
            }
        }
    }

    // Reserve function IDs for `step_fid` (and `gen_fid` when `is_async`).
    let owner_cls = orig_fd.class_id;
    let base_name_str = m.sym.resolve(orig_fd.name).unwrap_or("coro").to_owned();
    let strict_mod = if orig_fd.modifiers.contains(Modifiers::STRICT) {
        Modifiers::STRICT
    } else {
        Modifiers::NONE
    };

    let (gen_fid, step_fid) = if is_async {
        let g_fid = FuncId::new(m.functions.len() as u32);
        let s_fid = FuncId::new(m.functions.len() as u32 + 1);
        let g_sym = m.sym.intern(&format!("?anon_gen_{base_name_str}"));
        let s_sym = m.sym.intern(&format!("?anon_step_{base_name_str}"));
        m.functions.push(FunctionData::with_dialect_and_modifiers(
            owner_cls,
            g_sym,
            FunctionKind::Function,
            Dialect::DynamicEcma,
            strict_mod,
        ));
        m.functions.push(FunctionData::with_dialect_and_modifiers(
            owner_cls,
            s_sym,
            FunctionKind::Function,
            Dialect::DynamicEcma,
            strict_mod,
        ));
        m.classes[owner_cls.index()].methods.push(g_fid);
        m.classes[owner_cls.index()].methods.push(s_fid);
        overrides.insert(
            orig_fid.index(),
            (FuncKind::Async, ProhibitInvoke::ProhibitConstruct),
        );
        overrides.insert(
            g_fid.index(),
            (FuncKind::Generator, ProhibitInvoke::ProhibitConstruct),
        );
        (g_fid, s_fid)
    } else {
        let s_fid = FuncId::new(m.functions.len() as u32);
        let s_sym = m.sym.intern(&format!("?anon_step_{base_name_str}"));
        m.functions.push(FunctionData::with_dialect_and_modifiers(
            owner_cls,
            s_sym,
            FunctionKind::Function,
            Dialect::DynamicEcma,
            strict_mod,
        ));
        m.classes[owner_cls.index()].methods.push(s_fid);
        overrides.insert(
            orig_fid.index(),
            (FuncKind::Generator, ProhibitInvoke::ProhibitConstruct),
        );
        (orig_fid, s_fid)
    };

    // Emit outer wrapper(s).
    if is_async {
        let sa_fid = marker_sa.ok_or_else(|| LowerError::UnsupportedInstruction {
            func: orig_fid,
            message: "missing async spawn marker function".into(),
        })?;
        emit_async_outer_wrapper(m, orig_fid, orig_fd, gen_fid, sa_fid, uses_outer_env);
        emit_gen_create_wrapper(
            m,
            gen_fid,
            orig_fd,
            true,
            step_fid,
            marker_cg,
            total_coro_slots,
            uses_args_obj,
            uses_outer_env,
            &val_slots,
        );
    } else {
        emit_gen_create_wrapper(
            m,
            orig_fid,
            orig_fd,
            false,
            step_fid,
            marker_cg,
            total_coro_slots,
            uses_args_obj,
            uses_outer_env,
            &val_slots,
        );
    }

    emit_step_state_machine(
        m,
        step_fid,
        orig_fd,
        strict_mod,
        is_async,
        has_get_resume_mode,
        checks_throw_mode,
        sub_blocks,
        orig_first_sub,
        orig_last_sub,
        orig_subs,
        suspend_sub_indices,
        &handler_exc_by_bb,
        &val_slots,
        &normal_phi_stores,
        &exc_self_phi_stores,
        &exc_prethrow_stores,
    );

    Ok(())
}

fn emit_async_outer_wrapper(
    m: &mut Module,
    async_fid: FuncId,
    orig_fd: &FunctionData,
    gen_fid: FuncId,
    marker_sa: FuncId,
    uses_outer_env: bool,
) {
    let mut fd = FunctionData::with_dialect_and_modifiers(
        orig_fd.class_id,
        orig_fd.name,
        FunctionKind::Function,
        orig_fd.dialect,
        orig_fd.modifiers,
    );
    fd.frame_abi = orig_fd.frame_abi;
    fd.role = orig_fd.role;
    fd.params = orig_fd.params.clone();
    let bb = alloc_block_for(m, &mut fd);

    let env_base = if uses_outer_env {
        let outer = ir_emit_val(
            m,
            bb,
            Op::GetEnv {
                env: EnvBase::Current,
                level: 0,
            },
            None,
        );
        EnvBase::Value(outer)
    } else {
        EnvBase::Current
    };

    let formal_off = orig_fd.frame_abi.slots.formal_offset();
    let extra = usize::from(orig_fd.frame_abi.has_extra_argc);
    let explicit_cnt = orig_fd
        .params
        .len()
        .saturating_sub(formal_off)
        .saturating_sub(extra);

    let g_def = ir_emit_val(
        m,
        bb,
        Op::DefineFunc {
            body: gen_fid,
            env: env_base,
            captures: Vec::new(),
            length: u16::try_from(explicit_cnt).unwrap_or(u16::MAX),
        },
        None,
    );
    let g_cls = ir_emit_val(m, bb, Op::AllocClosure { func: g_def }, None);
    let this_v = match this_param_index(m, &fd) {
        Some(idx) => fd.params[idx],
        None => {
            let u_cid = m.consts.intern(Const::Undefined);
            ir_emit_val(m, bb, Op::LoadConst(u_cid), None)
        }
    };
    let args_arr = ir_emit_val(m, bb, Op::GetUnmappedArgs, None);

    let sa_def = ir_emit_val(
        m,
        bb,
        Op::DefineFunc {
            body: marker_sa,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 3,
        },
        None,
    );
    let sa_cls = ir_emit_val(m, bb, Op::AllocClosure { func: sa_def }, None);
    let prom = ir_emit_val(
        m,
        bb,
        Op::Call {
            callee: sa_cls,
            this: None,
            args: vec![g_cls, this_v, args_arr],
            kind: CallKind::Direct,
        },
        None,
    );
    ir_emit_void(m, bb, Op::Return { value: Some(prom) }, None);
    m.functions[async_fid.index()] = fd;
}

#[allow(
    clippy::too_many_arguments,
    reason = "direct outer generator wrapper initialization parameters"
)]
fn emit_gen_create_wrapper(
    m: &mut Module,
    gen_fid: FuncId,
    orig_fd: &FunctionData,
    fresh_params: bool,
    step_fid: FuncId,
    marker_cg: FuncId,
    total_coro_slots: u16,
    uses_args_obj: bool,
    uses_outer_env: bool,
    val_slots: &HashMap<ValueId, u16>,
) {
    let name_sym = m.functions[gen_fid.index()].name;
    let mut fd = FunctionData::with_dialect_and_modifiers(
        orig_fd.class_id,
        name_sym,
        FunctionKind::Function,
        orig_fd.dialect,
        orig_fd.modifiers,
    );
    fd.frame_abi = orig_fd.frame_abi;
    fd.role = if fresh_params {
        FuncRole::Normal
    } else {
        orig_fd.role
    };

    if fresh_params {
        for idx in 0..orig_fd.params.len() {
            let vid = alloc_val(m, ValueDef::Param(idx as u16));
            fd.params.push(vid);
        }
    } else {
        fd.params = orig_fd.params.clone();
    }

    let bb = alloc_block_for(m, &mut fd);
    let parent_base = if uses_outer_env {
        let outer = ir_emit_val(
            m,
            bb,
            Op::GetEnv {
                env: EnvBase::Current,
                level: 0,
            },
            None,
        );
        EnvBase::Value(outer)
    } else {
        EnvBase::Current
    };

    let coro_env = ir_emit_val(
        m,
        bb,
        Op::NewLexEnv {
            parent: parent_base,
            num_vars: total_coro_slots,
            kind: LexEnvKind::Plain,
        },
        None,
    );

    let zero_cid = m.consts.intern(Const::Int32(0));
    let two_cid = m.consts.intern(Const::Int32(2));
    let zero_v = ir_emit_val(m, bb, Op::LoadConst(zero_cid), None);
    let two_v = ir_emit_val(m, bb, Op::LoadConst(two_cid), None);

    ir_put_coro_slot(m, bb, coro_env, SLOT_EXEC_STATE, zero_v);
    ir_put_coro_slot(m, bb, coro_env, SLOT_PC_STATE, zero_v);
    ir_put_coro_slot(m, bb, coro_env, SLOT_RESUME_MODE, two_v);

    let this_v = match this_param_index(m, &fd) {
        Some(idx) => fd.params[idx],
        None => {
            let u_cid = m.consts.intern(Const::Undefined);
            ir_emit_val(m, bb, Op::LoadConst(u_cid), None)
        }
    };
    ir_put_coro_slot(m, bb, coro_env, SLOT_SAVED_THIS, this_v);

    if uses_args_obj {
        let args_v = ir_emit_val(m, bb, Op::GetUnmappedArgs, None);
        ir_put_coro_slot(m, bb, coro_env, SLOT_SAVED_ARGS, args_v);
    }

    for (idx, &orig_p) in orig_fd.params.iter().enumerate() {
        if let Some(&slot) = val_slots.get(&orig_p) {
            let cur_p = fd.params[idx];
            ir_put_coro_slot(m, bb, coro_env, slot, cur_p);
        }
    }

    let step_def = ir_emit_val(
        m,
        bb,
        Op::DefineFunc {
            body: step_fid,
            env: EnvBase::Value(coro_env),
            captures: Vec::new(),
            length: 2,
        },
        None,
    );
    let step_cls = ir_emit_val(m, bb, Op::AllocClosure { func: step_def }, None);
    let cg_def = ir_emit_val(
        m,
        bb,
        Op::DefineFunc {
            body: marker_cg,
            env: EnvBase::Current,
            captures: Vec::new(),
            length: 1,
        },
        None,
    );
    let cg_cls = ir_emit_val(m, bb, Op::AllocClosure { func: cg_def }, None);
    let gen_obj = ir_emit_val(
        m,
        bb,
        Op::Call {
            callee: cg_cls,
            this: None,
            args: vec![step_cls],
            kind: CallKind::Direct,
        },
        None,
    );
    ir_emit_void(
        m,
        bb,
        Op::Return {
            value: Some(gen_obj),
        },
        None,
    );
    m.functions[gen_fid.index()] = fd;
}

#[allow(
    clippy::too_many_arguments,
    reason = "cohesive state-machine body builder avoiding intermediate wrapper allocation"
)]
fn emit_step_state_machine(
    m: &mut Module,
    step_fid: FuncId,
    orig_fd: &FunctionData,
    strict_mod: Modifiers,
    is_async: bool,
    has_get_resume_mode: bool,
    checks_throw_mode: bool,
    sub_blocks: &[SubBlockInfo],
    orig_first_sub: &HashMap<BlockId, usize>,
    orig_last_sub: &HashMap<BlockId, usize>,
    orig_subs: &HashMap<BlockId, Vec<usize>>,
    suspend_sub_indices: &[usize],
    handler_exc_by_bb: &HashMap<BlockId, Vec<ValueId>>,
    val_slots: &HashMap<ValueId, u16>,
    normal_phi_stores: &BTreeMap<(BlockId, BlockId), Vec<(ValueId, u16)>>,
    exc_self_phi_stores: &HashMap<BlockId, Vec<u16>>,
    exc_prethrow_stores: &HashMap<BlockId, Vec<(ValueId, u16)>>,
) {
    let name_sym = m.functions[step_fid.index()].name;
    let mut fd = FunctionData::with_dialect_and_modifiers(
        orig_fd.class_id,
        name_sym,
        FunctionKind::Function,
        Dialect::DynamicEcma,
        strict_mod,
    );
    fd.frame_abi = FrameAbi::HERMES_DEFAULT;
    let p_this = alloc_val(m, ValueDef::Param(0));
    let p_action = alloc_val(m, ValueDef::Param(1));
    let p_value = alloc_val(m, ValueDef::Param(2));
    fd.params = vec![p_this, p_action, p_value];

    let c_undef = m.consts.intern(Const::Undefined);
    let c_zero = m.consts.intern(Const::Int32(0));
    let c_one = m.consts.intern(Const::Int32(1));
    let c_two = m.consts.intern(Const::Int32(2));
    let c_three = m.consts.intern(Const::Int32(3));

    let b_entry = alloc_block_for(m, &mut fd);
    let b_err_executing = alloc_block_for(m, &mut fd);
    let b_chk_completed = alloc_block_for(m, &mut fd);
    let b_completed = alloc_block_for(m, &mut fd);
    let b_comp_chk_ret = alloc_block_for(m, &mut fd);
    let b_comp_throw = alloc_block_for(m, &mut fd);
    let b_comp_ret_val = alloc_block_for(m, &mut fd);
    let b_comp_ret_undef = alloc_block_for(m, &mut fd);
    let b_set_exec = alloc_block_for(m, &mut fd);
    let b_pc0_chk1 = alloc_block_for(m, &mut fd);
    let b_pc0_chk2 = alloc_block_for(m, &mut fd);
    let b_pc0_throw = alloc_block_for(m, &mut fd);
    let b_pc0_ret = alloc_block_for(m, &mut fd);
    let b_pc0_go = alloc_block_for(m, &mut fd);

    let mut new_sub_bbs = Vec::with_capacity(sub_blocks.len());
    for _ in 0..sub_blocks.len() {
        new_sub_bbs.push(alloc_block_for(m, &mut fd));
    }

    // `b_entry`: load `coro_env` (dominates all blocks!) and check `exec_state === 2`.
    let coro_env = ir_emit_val(
        m,
        b_entry,
        Op::GetEnv {
            env: EnvBase::Current,
            level: 0,
        },
        None,
    );
    let exec_st = ir_get_coro_slot(m, b_entry, coro_env, SLOT_EXEC_STATE);
    let v_two_e = ir_emit_val(m, b_entry, Op::LoadConst(c_two), None);
    let is_exec = ir_emit_val(
        m,
        b_entry,
        Op::Compare {
            op: CmpOp::StrictEq,
            lhs: exec_st,
            rhs: v_two_e,
        },
        None,
    );
    ir_cond_branch(m, b_entry, is_exec, b_err_executing, b_chk_completed);

    // `b_err_executing`: set `exec_state = 3` and throw `TypeError`.
    {
        let v3 = ir_emit_val(m, b_err_executing, Op::LoadConst(c_three), None);
        ir_put_coro_slot(m, b_err_executing, coro_env, SLOT_EXEC_STATE, v3);
        let te_sym = m.sym.intern("TypeError");
        let msg_sym = m
            .sym
            .intern("Generator functions may not be called on executing generators");
        let msg_cid = m.consts.intern(Const::String(msg_sym));
        let te_ctor = ir_emit_val(
            m,
            b_err_executing,
            Op::TryGetGlobal {
                name: te_sym,
                default: None,
            },
            None,
        );
        let msg_v = ir_emit_val(m, b_err_executing, Op::LoadConst(msg_cid), None);
        let err_v = ir_emit_val(
            m,
            b_err_executing,
            Op::Call {
                callee: te_ctor,
                this: None,
                args: vec![msg_v],
                kind: CallKind::New,
            },
            None,
        );
        ir_emit_void(m, b_err_executing, Op::Throw { value: err_v }, None);
        ir_emit_void(m, b_err_executing, Op::Unreachable, None);
    }

    // `b_chk_completed`: check `exec_state === 3`.
    {
        let v3 = ir_emit_val(m, b_chk_completed, Op::LoadConst(c_three), None);
        let is_comp = ir_emit_val(
            m,
            b_chk_completed,
            Op::Compare {
                op: CmpOp::StrictEq,
                lhs: exec_st,
                rhs: v3,
            },
            None,
        );
        ir_cond_branch(m, b_chk_completed, is_comp, b_completed, b_set_exec);
    }

    // `b_completed`: `action === 1` -> throw; `action === 2` -> `{value, done: true}`; else `{undefined, done: true}`.
    {
        let v1 = ir_emit_val(m, b_completed, Op::LoadConst(c_one), None);
        let is_thr = ir_emit_val(
            m,
            b_completed,
            Op::Compare {
                op: CmpOp::StrictEq,
                lhs: p_action,
                rhs: v1,
            },
            None,
        );
        ir_cond_branch(m, b_completed, is_thr, b_comp_throw, b_comp_chk_ret);

        ir_emit_void(m, b_comp_throw, Op::Throw { value: p_value }, None);
        ir_emit_void(m, b_comp_throw, Op::Unreachable, None);

        let v2 = ir_emit_val(m, b_comp_chk_ret, Op::LoadConst(c_two), None);
        let is_ret = ir_emit_val(
            m,
            b_comp_chk_ret,
            Op::Compare {
                op: CmpOp::StrictEq,
                lhs: p_action,
                rhs: v2,
            },
            None,
        );
        ir_cond_branch(m, b_comp_chk_ret, is_ret, b_comp_ret_val, b_comp_ret_undef);

        let obj_val = ir_emit_iter_result(m, b_comp_ret_val, p_value, true);
        ir_emit_void(
            m,
            b_comp_ret_val,
            Op::Return {
                value: Some(obj_val),
            },
            None,
        );

        let u_v = ir_emit_val(m, b_comp_ret_undef, Op::LoadConst(c_undef), None);
        let obj_u = ir_emit_iter_result(m, b_comp_ret_undef, u_v, true);
        ir_emit_void(m, b_comp_ret_undef, Op::Return { value: Some(obj_u) }, None);
    }

    // `b_pc0_chk1` / `b_pc0_chk2` / `b_pc0_throw` / `b_pc0_ret` / `b_pc0_go`:
    {
        let v1 = ir_emit_val(m, b_pc0_chk1, Op::LoadConst(c_one), None);
        let is_thr = ir_emit_val(
            m,
            b_pc0_chk1,
            Op::Compare {
                op: CmpOp::StrictEq,
                lhs: p_action,
                rhs: v1,
            },
            None,
        );
        ir_cond_branch(m, b_pc0_chk1, is_thr, b_pc0_throw, b_pc0_chk2);

        let v3_t = ir_emit_val(m, b_pc0_throw, Op::LoadConst(c_three), None);
        ir_put_coro_slot(m, b_pc0_throw, coro_env, SLOT_EXEC_STATE, v3_t);
        ir_emit_void(m, b_pc0_throw, Op::Throw { value: p_value }, None);
        ir_emit_void(m, b_pc0_throw, Op::Unreachable, None);

        let v2 = ir_emit_val(m, b_pc0_chk2, Op::LoadConst(c_two), None);
        let is_ret = ir_emit_val(
            m,
            b_pc0_chk2,
            Op::Compare {
                op: CmpOp::StrictEq,
                lhs: p_action,
                rhs: v2,
            },
            None,
        );
        ir_cond_branch(m, b_pc0_chk2, is_ret, b_pc0_ret, b_pc0_go);

        let v3_r = ir_emit_val(m, b_pc0_ret, Op::LoadConst(c_three), None);
        ir_put_coro_slot(m, b_pc0_ret, coro_env, SLOT_EXEC_STATE, v3_r);
        let obj_r = ir_emit_iter_result(m, b_pc0_ret, p_value, true);
        ir_emit_void(m, b_pc0_ret, Op::Return { value: Some(obj_r) }, None);

        let v2_g = ir_emit_val(m, b_pc0_go, Op::LoadConst(c_two), None);
        ir_put_coro_slot(m, b_pc0_go, coro_env, SLOT_LAST_RESUMED, p_value);
        ir_put_coro_slot(m, b_pc0_go, coro_env, SLOT_RESUME_MODE, v2_g);
        ir_branch(m, b_pc0_go, new_sub_bbs[0]);
    }

    // Build resume entry blocks `k = 1..=K` and `b_set_exec` `Switch`.
    let mut resume_throw_blocks_by_orig_bb: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    let mut switch_cases: Vec<(ConstId, BlockId)> =
        Vec::with_capacity(suspend_sub_indices.len() + 1);
    switch_cases.push((c_zero, b_pc0_chk1));

    for (k_zero, &s_idx) in suspend_sub_indices.iter().enumerate() {
        let k = (k_zero + 1) as u32;
        let k_cid = m.consts.intern(Const::Int32(k));
        let cont_bb = new_sub_bbs[s_idx + 1];
        let susp_res_slot = sub_blocks[s_idx]
            .insts
            .last()
            .and_then(|&iid| m.inst(iid))
            .and_then(|i| i.result)
            .and_then(|r| val_slots.get(&r).copied());

        let b_res_entry = alloc_block_for(m, &mut fd);
        switch_cases.push((k_cid, b_res_entry));

        if !checks_throw_mode {
            let b_res_thr = alloc_block_for(m, &mut fd);
            let b_res_chk2 = alloc_block_for(m, &mut fd);
            let b_res_next = alloc_block_for(m, &mut fd);
            resume_throw_blocks_by_orig_bb
                .entry(sub_blocks[s_idx].orig_bb)
                .or_default()
                .push(b_res_thr);

            let v1 = ir_emit_val(m, b_res_entry, Op::LoadConst(c_one), None);
            let is_thr = ir_emit_val(
                m,
                b_res_entry,
                Op::Compare {
                    op: CmpOp::StrictEq,
                    lhs: p_action,
                    rhs: v1,
                },
                None,
            );
            ir_cond_branch(m, b_res_entry, is_thr, b_res_thr, b_res_chk2);

            ir_emit_void(m, b_res_thr, Op::Throw { value: p_value }, None);
            ir_emit_void(m, b_res_thr, Op::Unreachable, None);

            let v2 = ir_emit_val(m, b_res_chk2, Op::LoadConst(c_two), None);
            let is_ret = ir_emit_val(
                m,
                b_res_chk2,
                Op::Compare {
                    op: CmpOp::StrictEq,
                    lhs: p_action,
                    rhs: v2,
                },
                None,
            );
            if is_async || !has_get_resume_mode {
                ir_cond_branch(m, b_res_chk2, is_ret, b_pc0_ret, b_res_next);
            } else {
                let b_res_ret_mode = alloc_block_for(m, &mut fd);
                ir_cond_branch(m, b_res_chk2, is_ret, b_res_ret_mode, b_res_next);

                let v0 = ir_emit_val(m, b_res_ret_mode, Op::LoadConst(c_zero), None);
                ir_put_coro_slot(m, b_res_ret_mode, coro_env, SLOT_RESUME_MODE, v0);
                ir_put_coro_slot(m, b_res_ret_mode, coro_env, SLOT_LAST_RESUMED, p_value);
                if let Some(slot) = susp_res_slot {
                    ir_put_coro_slot(m, b_res_ret_mode, coro_env, slot, p_value);
                }
                ir_branch(m, b_res_ret_mode, cont_bb);
            }

            let v2_n = ir_emit_val(m, b_res_next, Op::LoadConst(c_two), None);
            ir_put_coro_slot(m, b_res_next, coro_env, SLOT_RESUME_MODE, v2_n);
            ir_put_coro_slot(m, b_res_next, coro_env, SLOT_LAST_RESUMED, p_value);
            if let Some(slot) = susp_res_slot {
                ir_put_coro_slot(m, b_res_next, coro_env, slot, p_value);
            }
            ir_branch(m, b_res_next, cont_bb);
        } else {
            // Map V1 `action` (`0 -> 2`, `1 -> 1`, `2 -> 0`) into `SLOT_RESUME_MODE`.
            let v2 = ir_emit_val(m, b_res_entry, Op::LoadConst(c_two), None);
            let mapped = ir_emit_val(
                m,
                b_res_entry,
                Op::BinaryOp {
                    op: erek_ir::BinOp::Sub,
                    lhs: v2,
                    rhs: p_action,
                },
                None,
            );
            ir_put_coro_slot(m, b_res_entry, coro_env, SLOT_RESUME_MODE, mapped);
            ir_put_coro_slot(m, b_res_entry, coro_env, SLOT_LAST_RESUMED, p_value);
            if let Some(slot) = susp_res_slot {
                ir_put_coro_slot(m, b_res_entry, coro_env, slot, p_value);
            }
            ir_branch(m, b_res_entry, cont_bb);
        }
    }

    // `b_set_exec`: set `exec_state = 2` and `Switch` on `pc_state`.
    {
        let v2 = ir_emit_val(m, b_set_exec, Op::LoadConst(c_two), None);
        ir_put_coro_slot(m, b_set_exec, coro_env, SLOT_EXEC_STATE, v2);
        let pc_st = ir_get_coro_slot(m, b_set_exec, coro_env, SLOT_PC_STATE);
        for &(_, dest_bb) in &switch_cases {
            wire_edge(m, b_set_exec, dest_bb, EdgeKind::Normal);
        }
        wire_edge(m, b_set_exec, b_completed, EdgeKind::Normal);
        ir_emit_void(
            m,
            b_set_exec,
            Op::Switch(Box::new(erek_ir::SwitchData {
                discriminant: pc_st,
                cases: switch_cases,
                default_dest: b_completed,
            })),
            None,
        );
    }

    translate_coro_sub_blocks(
        m,
        &mut fd,
        orig_fd,
        coro_env,
        sub_blocks,
        &new_sub_bbs,
        orig_first_sub,
        orig_last_sub,
        orig_subs,
        &resume_throw_blocks_by_orig_bb,
        handler_exc_by_bb,
        val_slots,
        normal_phi_stores,
        exc_self_phi_stores,
        exc_prethrow_stores,
    );

    m.functions[step_fid.index()] = fd;
}

#[allow(
    clippy::too_many_arguments,
    reason = "cohesive sub-block translator & TryRegion reconstructor for coroutine state machine"
)]
fn translate_coro_sub_blocks(
    m: &mut Module,
    fd: &mut FunctionData,
    orig_fd: &FunctionData,
    coro_env: ValueId,
    sub_blocks: &[SubBlockInfo],
    new_sub_bbs: &[BlockId],
    orig_first_sub: &HashMap<BlockId, usize>,
    orig_last_sub: &HashMap<BlockId, usize>,
    orig_subs: &HashMap<BlockId, Vec<usize>>,
    resume_throw_blocks_by_orig_bb: &BTreeMap<BlockId, Vec<BlockId>>,
    handler_exc_by_bb: &HashMap<BlockId, Vec<ValueId>>,
    val_slots: &HashMap<ValueId, u16>,
    normal_phi_stores: &BTreeMap<(BlockId, BlockId), Vec<(ValueId, u16)>>,
    exc_self_phi_stores: &HashMap<BlockId, Vec<u16>>,
    exc_prethrow_stores: &HashMap<BlockId, Vec<(ValueId, u16)>>,
) {
    let c_undef = m.consts.intern(Const::Undefined);
    let c_one = m.consts.intern(Const::Int32(1));
    let c_three = m.consts.intern(Const::Int32(3));

    // Allocate fresh `ExceptionParam` values in deterministic `sub_blocks` order (`N20`).
    let mut new_handler_exc: HashMap<BlockId, ValueId> = HashMap::new();
    for (s_idx, sb) in sub_blocks.iter().enumerate() {
        if orig_first_sub.get(&sb.orig_bb) == Some(&s_idx)
            && handler_exc_by_bb.contains_key(&sb.orig_bb)
        {
            let new_h_bb = new_sub_bbs[s_idx];
            let exc_v = alloc_val(m, ValueDef::ExceptionParam(new_h_bb));
            new_handler_exc.insert(sb.orig_bb, exc_v);
        }
    }

    let mut outer_protected_bbs: Vec<BlockId> = Vec::new();
    let mut async_resolve_vals: HashSet<ValueId> = HashSet::new();

    for (s_idx, sb) in sub_blocks.iter().enumerate() {
        let cur_bb = new_sub_bbs[s_idx];
        outer_protected_bbs.push(cur_bb);
        let is_first_sub = orig_first_sub.get(&sb.orig_bb) == Some(&s_idx);
        let is_last_sub = orig_last_sub.get(&sb.orig_bb) == Some(&s_idx);

        let mut local_map: HashMap<ValueId, ValueId> = HashMap::new();

        // Handler entry prologue: bind `ExceptionParam` and store to slot + self-phi slots.
        if is_first_sub && let Some(&new_exc) = new_handler_exc.get(&sb.orig_bb) {
            if let Some(orig_excs) = handler_exc_by_bb.get(&sb.orig_bb) {
                for &oe in orig_excs {
                    local_map.insert(oe, new_exc);
                    if let Some(&slot) = val_slots.get(&oe) {
                        ir_put_coro_slot(m, cur_bb, coro_env, slot, new_exc);
                    }
                }
            }
            if let Some(phi_slots) = exc_self_phi_stores.get(&sb.orig_bb) {
                for &ps in phi_slots {
                    ir_put_coro_slot(m, cur_bb, coro_env, ps, new_exc);
                }
            }
        }

        // Pre-throw exceptional phi stores for values defined prior to `sb.orig_bb`.
        if is_first_sub && let Some(pre_stores) = exc_prethrow_stores.get(&sb.orig_bb) {
            let orig_defs: HashSet<ValueId> = m
                .block(sb.orig_bb)
                .map(|b| {
                    b.insts
                        .iter()
                        .filter_map(|&iid| m.inst(iid))
                        .filter(|i| !i.op.is_phi())
                        .filter_map(|i| i.result)
                        .collect()
                })
                .unwrap_or_default();
            for &(src_v, dst_slot) in pre_stores {
                if !orig_defs.contains(&src_v) {
                    let lv =
                        resolve_sub_operand(m, cur_bb, coro_env, src_v, val_slots, &mut local_map);
                    ir_put_coro_slot(m, cur_bb, coro_env, dst_slot, lv);
                }
            }
        }

        for (inst_pos, &orig_iid) in sb.insts.iter().enumerate() {
            let is_suspend_term = sb.suspend_idx.is_some() && inst_pos + 1 == sb.insts.len();
            let Some(orig_inst) = m.inst(orig_iid).cloned() else {
                continue;
            };
            let loc = orig_inst.loc;

            if is_suspend_term
                && let Op::SuspendGenerator {
                    value: yielded_orig,
                    ..
                }
                | Op::Await {
                    value: yielded_orig,
                }
                | Op::AwaitUncaught {
                    value: yielded_orig,
                    ..
                } = orig_inst.op
            {
                let k = sb.suspend_idx.unwrap_or(1) as u32;
                let yielded_lv = resolve_sub_operand(
                    m,
                    cur_bb,
                    coro_env,
                    yielded_orig,
                    val_slots,
                    &mut local_map,
                );
                // Jump to an unprotected yield-exit block so `CreateIterResultObj` + `Return`
                // never enters `b_outer_catch`.
                let b_yield_ret = alloc_block_for(m, fd);
                let k_cid = m.consts.intern(Const::Int32(k));
                let k_v = ir_emit_val(m, b_yield_ret, Op::LoadConst(k_cid), loc);
                let v1 = ir_emit_val(m, b_yield_ret, Op::LoadConst(c_one), loc);
                ir_put_coro_slot(m, b_yield_ret, coro_env, SLOT_PC_STATE, k_v);
                ir_put_coro_slot(m, b_yield_ret, coro_env, SLOT_EXEC_STATE, v1);
                let ret_obj = if sb.is_delegated_yield {
                    yielded_lv
                } else {
                    ir_emit_iter_result(m, b_yield_ret, yielded_lv, false)
                };
                ir_emit_void(
                    m,
                    b_yield_ret,
                    Op::Return {
                        value: Some(ret_obj),
                    },
                    loc,
                );
                ir_branch(m, cur_bb, b_yield_ret);
                break;
            }

            translate_single_coro_inst(
                m,
                fd,
                cur_bb,
                sb.orig_bb,
                is_last_sub,
                coro_env,
                &orig_inst,
                c_undef,
                c_three,
                orig_first_sub,
                new_sub_bbs,
                val_slots,
                normal_phi_stores,
                exc_prethrow_stores,
                &mut local_map,
                &mut async_resolve_vals,
                &mut outer_protected_bbs,
            );
        }
    }

    // Reconstruct inner user `TryRegion`s in exact inner-first dispatch priority.
    for tr in &orig_fd.try_regions {
        let mut prot = Vec::new();
        for &orig_p in &tr.protected {
            if let Some(subs) = orig_subs.get(&orig_p) {
                for &si in subs {
                    prot.push(new_sub_bbs[si]);
                }
            }
            if let Some(thr_bbs) = resume_throw_blocks_by_orig_bb.get(&orig_p) {
                prot.extend_from_slice(thr_bbs);
            }
        }
        let mut catches = Vec::new();
        for c in &tr.catches {
            if let (Some(&s0), Some(&exc_v)) = (
                orig_first_sub.get(&c.handler),
                new_handler_exc.get(&c.handler),
            ) {
                let h_bb = new_sub_bbs[s0];
                for &pb in &prot {
                    wire_edge(m, pb, h_bb, EdgeKind::Exceptional);
                }
                catches.push(Catch {
                    handler: h_bb,
                    exception: exc_v,
                    type_class: c.type_class,
                });
            }
        }
        if !prot.is_empty() && !catches.is_empty() {
            fd.try_regions.push(TryRegion {
                protected: prot,
                catches,
            });
        }
    }

    // Append outer `exec_state = 3` catch handler covering all body + resume-throw blocks.
    for thr_bbs in resume_throw_blocks_by_orig_bb.values() {
        outer_protected_bbs.extend_from_slice(thr_bbs);
    }
    if !outer_protected_bbs.is_empty() {
        let b_outer_catch = alloc_block_for(m, fd);
        let outer_exc = alloc_val(m, ValueDef::ExceptionParam(b_outer_catch));
        let v3 = ir_emit_val(m, b_outer_catch, Op::LoadConst(c_three), None);
        ir_put_coro_slot(m, b_outer_catch, coro_env, SLOT_EXEC_STATE, v3);
        ir_emit_void(m, b_outer_catch, Op::Throw { value: outer_exc }, None);
        ir_emit_void(m, b_outer_catch, Op::Unreachable, None);
        for &pb in &outer_protected_bbs {
            wire_edge(m, pb, b_outer_catch, EdgeKind::Exceptional);
        }
        fd.try_regions.push(TryRegion {
            protected: outer_protected_bbs,
            catches: vec![Catch {
                handler: b_outer_catch,
                exception: outer_exc,
                type_class: None,
            }],
        });
    }
}

fn resolve_sub_operand(
    m: &mut Module,
    cur_bb: BlockId,
    coro_env: ValueId,
    orig_v: ValueId,
    val_slots: &HashMap<ValueId, u16>,
    local_map: &mut HashMap<ValueId, ValueId>,
) -> ValueId {
    if let Some(&lv) = local_map.get(&orig_v) {
        return lv;
    }
    if let Some(ValueDef::Const(cid)) = m.value(orig_v).map(|v| v.def) {
        let lv = ir_emit_val(m, cur_bb, Op::LoadConst(cid), None);
        local_map.insert(orig_v, lv);
        return lv;
    }
    if let Some(&slot) = val_slots.get(&orig_v) {
        let lv = ir_get_coro_slot(m, cur_bb, coro_env, slot);
        local_map.insert(orig_v, lv);
        return lv;
    }
    let u_cid = m.consts.intern(Const::Undefined);
    let lv = ir_emit_val(m, cur_bb, Op::LoadConst(u_cid), None);
    local_map.insert(orig_v, lv);
    lv
}

fn emit_phi_edge_stores(
    m: &mut Module,
    bb: BlockId,
    coro_env: ValueId,
    stores: &[(ValueId, u16)],
    val_slots: &HashMap<ValueId, u16>,
    local_map: &mut HashMap<ValueId, ValueId>,
) {
    // Stage all source reads before writing destination slots so parallel swaps never clobber.
    let mut staged: Vec<(ValueId, u16)> = Vec::with_capacity(stores.len());
    for &(src_v, dst_slot) in stores {
        let lv = resolve_sub_operand(m, bb, coro_env, src_v, val_slots, local_map);
        staged.push((lv, dst_slot));
    }
    for (lv, dst_slot) in staged {
        ir_put_coro_slot(m, bb, coro_env, dst_slot, lv);
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "cohesive coroutine CFG edge resolver emitting optional slot-copy trampolines"
)]
fn resolve_edge_target_with_phis(
    m: &mut Module,
    fd: &mut FunctionData,
    orig_from: BlockId,
    orig_to: BlockId,
    coro_env: ValueId,
    orig_first_sub: &HashMap<BlockId, usize>,
    new_sub_bbs: &[BlockId],
    val_slots: &HashMap<ValueId, u16>,
    normal_phi_stores: &BTreeMap<(BlockId, BlockId), Vec<(ValueId, u16)>>,
    outer_protected_bbs: &mut Vec<BlockId>,
) -> BlockId {
    let target_bb = new_sub_bbs[orig_first_sub[&orig_to]];
    let Some(stores) = normal_phi_stores.get(&(orig_from, orig_to)) else {
        return target_bb;
    };
    if stores.is_empty() {
        return target_bb;
    }
    let tramp_bb = alloc_block_for(m, fd);
    outer_protected_bbs.push(tramp_bb);
    let mut tramp_locals = HashMap::new();
    emit_phi_edge_stores(m, tramp_bb, coro_env, stores, val_slots, &mut tramp_locals);
    ir_branch(m, tramp_bb, target_bb);
    tramp_bb
}

#[allow(
    clippy::too_many_arguments,
    reason = "single-instruction state-machine translator sharing sub-block lowering tables"
)]
fn translate_single_coro_inst(
    m: &mut Module,
    fd: &mut FunctionData,
    cur_bb: BlockId,
    orig_bb: BlockId,
    is_last_sub: bool,
    coro_env: ValueId,
    orig_inst: &Inst,
    c_undef: ConstId,
    c_three: ConstId,
    orig_first_sub: &HashMap<BlockId, usize>,
    new_sub_bbs: &[BlockId],
    val_slots: &HashMap<ValueId, u16>,
    normal_phi_stores: &BTreeMap<(BlockId, BlockId), Vec<(ValueId, u16)>>,
    exc_prethrow_stores: &HashMap<BlockId, Vec<(ValueId, u16)>>,
    local_map: &mut HashMap<ValueId, ValueId>,
    async_resolve_vals: &mut HashSet<ValueId>,
    outer_protected_bbs: &mut Vec<BlockId>,
) {
    if m.blocks[cur_bb.index()]
        .insts
        .last()
        .and_then(|&last| m.inst(last))
        .is_some_and(|i| i.op.is_terminator())
    {
        return;
    }

    let loc = orig_inst.loc;
    let bind_result = |m: &mut Module,
                       orig_res: Option<ValueId>,
                       new_res: ValueId,
                       local_map: &mut HashMap<ValueId, ValueId>| {
        if let Some(or_v) = orig_res {
            local_map.insert(or_v, new_res);
            if let Some(&slot) = val_slots.get(&or_v) {
                ir_put_coro_slot(m, cur_bb, coro_env, slot, new_res);
            }
            if let Some(pre_stores) = exc_prethrow_stores.get(&orig_bb) {
                for &(src_v, dst_slot) in pre_stores {
                    if src_v == or_v {
                        ir_put_coro_slot(m, cur_bb, coro_env, dst_slot, new_res);
                    }
                }
            }
        }
    };

    match &orig_inst.op {
        Op::Phi { .. } | Op::PopLexEnv | Op::SetGeneratorState { .. } => {}
        Op::GetResumeMode { .. } => {
            let lv = ir_get_coro_slot(m, cur_bb, coro_env, SLOT_RESUME_MODE);
            bind_result(m, orig_inst.result, lv, local_map);
        }
        Op::ResumeGenerator { .. } | Op::SuspendGenerator { .. } => {
            let lv = ir_get_coro_slot(m, cur_bb, coro_env, SLOT_LAST_RESUMED);
            bind_result(m, orig_inst.result, lv, local_map);
        }
        Op::CreateGenerator { .. } | Op::AsyncFunctionEnter | Op::LoadFunction => {
            let lv = ir_emit_val(m, cur_bb, Op::LoadConst(c_undef), loc);
            bind_result(m, orig_inst.result, lv, local_map);
        }
        Op::GetUnmappedArgs => {
            let lv = ir_get_coro_slot(m, cur_bb, coro_env, SLOT_SAVED_ARGS);
            bind_result(m, orig_inst.result, lv, local_map);
        }
        Op::CopyRestArgs { start_index } => {
            let saved = ir_get_coro_slot(m, cur_bb, coro_env, SLOT_SAVED_ARGS);
            let arr_sym = m.sym.intern("Array");
            let proto_sym = m.sym.intern("prototype");
            let slice_sym = m.sym.intern("slice");
            let idx_cid = m.consts.intern(Const::Int32(u32::from(*start_index)));
            let arr_ctor = ir_emit_val(
                m,
                cur_bb,
                Op::TryGetGlobal {
                    name: arr_sym,
                    default: None,
                },
                loc,
            );
            let proto_v = ir_emit_val(
                m,
                cur_bb,
                Op::LoadProp {
                    object: arr_ctor,
                    name: proto_sym,
                },
                loc,
            );
            let slice_fn = ir_emit_val(
                m,
                cur_bb,
                Op::LoadProp {
                    object: proto_v,
                    name: slice_sym,
                },
                loc,
            );
            let idx_v = ir_emit_val(m, cur_bb, Op::LoadConst(idx_cid), loc);
            let rest_v = ir_emit_val(
                m,
                cur_bb,
                Op::Call {
                    callee: slice_fn,
                    this: Some(saved),
                    args: vec![idx_v],
                    kind: CallKind::Direct,
                },
                loc,
            );
            bind_result(m, orig_inst.result, rest_v, local_map);
        }
        Op::AsyncResolve { value, .. } => {
            let val_lv = resolve_sub_operand(m, cur_bb, coro_env, *value, val_slots, local_map);
            ir_put_coro_slot(m, cur_bb, coro_env, SLOT_ASYNC_RESOLVED, val_lv);
            let u_lv = ir_emit_val(m, cur_bb, Op::LoadConst(c_undef), loc);
            if let Some(or_v) = orig_inst.result {
                async_resolve_vals.insert(or_v);
            }
            bind_result(m, orig_inst.result, u_lv, local_map);
        }
        Op::AsyncReject { value, .. } => {
            let val_lv = resolve_sub_operand(m, cur_bb, coro_env, *value, val_slots, local_map);
            let b_rej = alloc_block_for(m, fd);
            let v3 = ir_emit_val(m, b_rej, Op::LoadConst(c_three), loc);
            ir_put_coro_slot(m, b_rej, coro_env, SLOT_EXEC_STATE, v3);
            ir_emit_void(m, b_rej, Op::Throw { value: val_lv }, loc);
            ir_emit_void(m, b_rej, Op::Unreachable, loc);
            ir_branch(m, cur_bb, b_rej);
        }
        Op::Return { value } => {
            let pre_lv = match value {
                Some(v) if !async_resolve_vals.contains(v) => Some(resolve_sub_operand(
                    m, cur_bb, coro_env, *v, val_slots, local_map,
                )),
                _ => None,
            };
            let is_async_res = value.is_some_and(|v| async_resolve_vals.contains(&v));
            let b_done = alloc_block_for(m, fd);
            let v3 = ir_emit_val(m, b_done, Op::LoadConst(c_three), loc);
            ir_put_coro_slot(m, b_done, coro_env, SLOT_EXEC_STATE, v3);
            let ret_lv = if is_async_res {
                ir_get_coro_slot(m, b_done, coro_env, SLOT_ASYNC_RESOLVED)
            } else if let Some(lv) = pre_lv {
                lv
            } else {
                ir_emit_val(m, b_done, Op::LoadConst(c_undef), loc)
            };
            let obj = ir_emit_iter_result(m, b_done, ret_lv, true);
            ir_emit_void(m, b_done, Op::Return { value: Some(obj) }, loc);
            ir_branch(m, cur_bb, b_done);
        }
        Op::Branch { dest } if is_last_sub => {
            if let Some(stores) = normal_phi_stores.get(&(orig_bb, *dest)) {
                emit_phi_edge_stores(m, cur_bb, coro_env, stores, val_slots, local_map);
            }
            let target_bb = new_sub_bbs[orig_first_sub[dest]];
            ir_branch(m, cur_bb, target_bb);
        }
        Op::CondBranch {
            cond,
            true_dest,
            false_dest,
        } if is_last_sub => {
            let cond_lv = resolve_sub_operand(m, cur_bb, coro_env, *cond, val_slots, local_map);
            let t_bb = resolve_edge_target_with_phis(
                m,
                fd,
                orig_bb,
                *true_dest,
                coro_env,
                orig_first_sub,
                new_sub_bbs,
                val_slots,
                normal_phi_stores,
                outer_protected_bbs,
            );
            let f_bb = resolve_edge_target_with_phis(
                m,
                fd,
                orig_bb,
                *false_dest,
                coro_env,
                orig_first_sub,
                new_sub_bbs,
                val_slots,
                normal_phi_stores,
                outer_protected_bbs,
            );
            ir_cond_branch(m, cur_bb, cond_lv, t_bb, f_bb);
        }
        Op::Switch(sw) if is_last_sub => {
            let disc_lv =
                resolve_sub_operand(m, cur_bb, coro_env, sw.discriminant, val_slots, local_map);
            let mut new_cases = Vec::with_capacity(sw.cases.len());
            for &(cid, case_dest) in &sw.cases {
                let c_bb = resolve_edge_target_with_phis(
                    m,
                    fd,
                    orig_bb,
                    case_dest,
                    coro_env,
                    orig_first_sub,
                    new_sub_bbs,
                    val_slots,
                    normal_phi_stores,
                    outer_protected_bbs,
                );
                wire_edge(m, cur_bb, c_bb, EdgeKind::Normal);
                new_cases.push((cid, c_bb));
            }
            let def_bb = resolve_edge_target_with_phis(
                m,
                fd,
                orig_bb,
                sw.default_dest,
                coro_env,
                orig_first_sub,
                new_sub_bbs,
                val_slots,
                normal_phi_stores,
                outer_protected_bbs,
            );
            wire_edge(m, cur_bb, def_bb, EdgeKind::Normal);
            ir_emit_void(
                m,
                cur_bb,
                Op::Switch(Box::new(erek_ir::SwitchData {
                    discriminant: disc_lv,
                    cases: new_cases,
                    default_dest: def_bb,
                })),
                loc,
            );
        }
        _ => {
            let mut new_op = orig_inst.op.clone();
            new_op.for_each_operand_mut(|op_v| {
                *op_v = resolve_sub_operand(m, cur_bb, coro_env, *op_v, val_slots, local_map);
            });
            match &mut new_op {
                Op::GetEnv { env, level }
                | Op::GetLexVar { env, level, .. }
                | Op::PutLexVar { env, level, .. } => {
                    if *env == EnvBase::Current {
                        *env = EnvBase::Value(coro_env);
                        *level = level.saturating_add(1);
                    }
                }
                Op::NewLexEnv { parent: env, .. }
                | Op::NewLexEnvWithName { parent: env, .. }
                | Op::DefineFunc { env, .. }
                    if *env == EnvBase::Current =>
                {
                    let outer_v = ir_emit_val(
                        m,
                        cur_bb,
                        Op::GetEnv {
                            env: EnvBase::Value(coro_env),
                            level: 1,
                        },
                        loc,
                    );
                    *env = EnvBase::Value(outer_v);
                }
                _ => {}
            }

            if orig_inst.result.is_some() {
                let lv = ir_emit_val(m, cur_bb, new_op, loc);
                bind_result(m, orig_inst.result, lv, local_map);
            } else {
                ir_emit_void(m, cur_bb, new_op, loc);
            }
        }
    }
}
