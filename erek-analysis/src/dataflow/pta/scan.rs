//! Root-sliced forward reachability (`compute_sliced_bfs`) and per-activation
//! SSA instruction transfer scanning (`Pta::scan`).

use std::collections::{BTreeSet, HashSet, VecDeque};
use std::sync::Arc;

use erek_ir::{
    BlockId, CallKind, Const, ConstId, FuncId, Module, Op, Sym, UnOp, ValueDef, ValueId,
};

use crate::callgraph::reactive::ChannelApiCall;
use crate::callgraph::{CallGraph, ReactiveModelIndex};
use crate::dataflow::heap::is_keyed_alloc;
use crate::dataflow::ifds::CallGraphOracle;
use crate::frame::frame_slots_of;
use crate::module_link::{ModuleLinkTable, ModuleSlotRef};

use super::env::EnvState;
use super::solver::Pta;
use super::{
    Handler, LexKindKey, MAX_SLICED_EXTRA_FUNCS, Obj, ObjLoc, PackedCtx, PackedFunc, Ptr, Read,
    Slot,
};

pub(super) fn is_super_call_kind(kind: CallKind) -> bool {
    matches!(
        kind,
        CallKind::Super
            | CallKind::SuperArrow
            | CallKind::SuperSpread
            | CallKind::SuperForwardAllArgs
    )
}

/// The function body a closure-creating op wraps, through the
/// `DefineFunc`/`Mov` def chain (T4) — the call graph's
/// `trace_alloc_site` discipline as an `Option` query.
pub(super) fn closure_body(module: &Module, func: ValueId) -> Option<FuncId> {
    let mut visiting = BTreeSet::new();
    let mut current = func;
    loop {
        if !visiting.insert(current) {
            return None;
        }
        let v = module.value(current)?;
        let ValueDef::Inst(iid) = v.def else {
            return None;
        };
        match module.inst(iid).map(|i| &i.op) {
            Some(Op::Mov { src }) => current = *src,
            Some(Op::DefineFunc { body, .. }) => return Some(*body),
            _ => return None,
        }
    }
}

/// Resolve any callable `FuncId` wrapped by `val` across `Mov`,
/// `AllocClosure`, `CreateGenerator`, `CreateAsyncGenerator`,
/// `DefineMethod`, `DefineFunc`, and `MethodRef` constants (cycle-guarded).
pub(super) fn callable_body(module: &Module, mut val: ValueId) -> Option<FuncId> {
    let mut visiting = BTreeSet::new();
    loop {
        if !visiting.insert(val) {
            return None;
        }
        let v = module.value(val)?;
        match v.def {
            ValueDef::Const(c) => {
                return match module.consts.get(c) {
                    Some(Const::MethodRef { func: f, .. }) => Some(*f),
                    _ => None,
                };
            }
            ValueDef::Inst(iid) => match &module.inst(iid)?.op {
                Op::Mov { src }
                | Op::AllocClosure { func: src }
                | Op::CreateGenerator { func: src }
                | Op::CreateAsyncGenerator { func: src }
                | Op::DefineMethod { func: src, .. } => {
                    val = *src;
                }
                Op::DefineFunc { body, .. } => return Some(*body),
                Op::LoadConst(c) => {
                    return match module.consts.get(*c) {
                        Some(Const::MethodRef { func: f, .. }) => Some(*f),
                        _ => None,
                    };
                }
                _ => return None,
            },
            ValueDef::Param(_) | ValueDef::ExceptionParam(_) => return None,
        }
    }
}

/// Whether `val` traces (through `Mov`) to a constant (`ValueDef::Const` or
/// `Op::LoadConst`).
pub(super) fn is_load_const(module: &Module, mut val: ValueId) -> bool {
    let mut visiting = BTreeSet::new();
    loop {
        if !visiting.insert(val) {
            return false;
        }
        let Some(v) = module.value(val) else {
            return false;
        };
        match v.def {
            ValueDef::Const(_) => return true,
            ValueDef::Inst(iid) => match module.inst(iid).map(|i| &i.op) {
                Some(Op::Mov { src }) => val = *src,
                Some(Op::LoadConst(_)) => return true,
                _ => return false,
            },
            ValueDef::Param(_) | ValueDef::ExceptionParam(_) => return false,
        }
    }
}

/// Resolve `val` (peeling `Mov`) to a constant string [`Sym`], if statically known.
pub(super) fn const_string_sym(module: &Module, val: ValueId) -> Option<Sym> {
    let root = crate::dataflow::heap::peel_movs(module, val);
    let cid = match module.value(root)?.def {
        ValueDef::Const(c) => c,
        ValueDef::Inst(iid) => match &module.inst(iid)?.op {
            Op::LoadConst(c) => *c,
            _ => return None,
        },
        ValueDef::Param(_) | ValueDef::ExceptionParam(_) => return None,
    };
    match module.consts.get(cid) {
        Some(Const::String(sym)) => Some(*sym),
        _ => None,
    }
}

/// Normalize a statically constant computed property key (`Const::String` or
/// numeric constant) to `Slot::Named` or `Slot::Index` (`#98`).
pub(super) fn const_prop_slot(module: &Module, mut key: ValueId) -> Option<Slot> {
    let mut numeric_coerced = false;
    let mut visited = BTreeSet::new();
    let cid = loop {
        if !visited.insert(key) {
            return None;
        }
        let val = module.value(key)?;
        match val.def {
            ValueDef::Const(c) => break c,
            ValueDef::Inst(iid) => match &module.inst(iid)?.op {
                Op::Mov { src }
                | Op::UnaryOp {
                    op: UnOp::ToPropertyKey,
                    operand: src,
                } => {
                    key = *src;
                }
                Op::UnaryOp {
                    op: UnOp::Minus | UnOp::ToNumber | UnOp::ToNumeric,
                    operand: src,
                } => {
                    numeric_coerced = true;
                    key = *src;
                }
                Op::LoadConst(c) => break *c,
                _ => return None,
            },
            ValueDef::Param(_) | ValueDef::ExceptionParam(_) => return None,
        }
    };
    match module.consts.get(cid)? {
        Const::String(sym) if !numeric_coerced => Some(Slot::Named(*sym)),
        Const::String(sym) if numeric_coerced && is_numeric_prop_sym(module, *sym) => {
            Some(Slot::Index)
        }
        Const::Int8(_)
        | Const::Int32(_)
        | Const::Int64(_)
        | Const::UInt64(_)
        | Const::Float32(_)
        | Const::Number(_)
        | Const::BigInt(_) => Some(Slot::Index),
        _ => None,
    }
}

/// Whether every definition reaching `key` across `Mov` and `Phi` is provably a
/// primitive scalar/string key (never an arbitrary `Ty::Any` object whose
/// `ToPropertyKey` coercion could invoke stateful `toString`/`valueOf`).
fn is_definitely_primitive_key(module: &Module, key: ValueId) -> bool {
    let mut stack = vec![key];
    let mut visited = HashSet::new();
    let mut saw_leaf = false;
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        let Some(val) = module.value(cur) else {
            return false;
        };
        if matches!(val.ty, erek_ir::Ty::DynPrim(_)) {
            saw_leaf = true;
            continue;
        }
        match val.def {
            ValueDef::Const(cid) => {
                if is_pure_primitive_op(module, &Op::LoadConst(cid)) {
                    saw_leaf = true;
                } else {
                    return false;
                }
            }
            ValueDef::Inst(iid) => {
                let Some(inst) = module.inst(iid) else {
                    return false;
                };
                match &inst.op {
                    Op::Mov { src } => stack.push(*src),
                    Op::Phi { entries } => {
                        if entries.is_empty() {
                            return false;
                        }
                        for (_, inc) in entries {
                            if *inc != cur {
                                stack.push(*inc);
                            }
                        }
                    }
                    op if is_pure_primitive_op(module, op) => {
                        saw_leaf = true;
                    }
                    _ => return false,
                }
            }
            ValueDef::Param(_) | ValueDef::ExceptionParam(_) => return false,
        }
    }
    saw_leaf
}

/// Match `dst[k_dst] = src[k_src]` where `value` peels to an `Op::LoadPropDyn`
/// in the same function (`func_blocks`) whose peeled key equals peeled `k_dst`
/// and `k_dst` is provably a primitive key (`#98`).
fn correlated_dyn_load_src(
    module: &Module,
    func_blocks: &HashSet<BlockId>,
    k_dst: ValueId,
    value: ValueId,
) -> Option<ValueId> {
    if !is_definitely_primitive_key(module, k_dst) {
        return None;
    }
    let val_root = crate::dataflow::heap::peel_movs(module, value);
    let ValueDef::Inst(load_iid) = module.value(val_root)?.def else {
        return None;
    };
    let load_inst = module.inst(load_iid)?;
    if !func_blocks.contains(&load_inst.block) {
        return None;
    }
    let Op::LoadPropDyn {
        object: src,
        key: k_src,
    } = &load_inst.op
    else {
        return None;
    };
    (crate::dataflow::heap::peel_movs(module, k_dst)
        == crate::dataflow::heap::peel_movs(module, *k_src))
    .then_some(*src)
}

/// Match `Object.assign` (`LoadProp` / `LoadPropDyn("assign")` on global
/// `Object`; `#98`).
pub(super) fn is_object_assign_callee(module: &Module, callee: ValueId) -> bool {
    let cal_root = crate::dataflow::heap::peel_movs(module, callee);
    let Some(ValueDef::Inst(load_iid)) = module.value(cal_root).map(|v| v.def) else {
        return false;
    };
    let recv = match module.inst(load_iid).map(|i| &i.op) {
        Some(Op::LoadProp { object, name }) if module.sym.resolve(*name) == Some("assign") => {
            *object
        }
        Some(Op::LoadPropDyn { object, key })
            if const_string_sym(module, *key).and_then(|s| module.sym.resolve(s))
                == Some("assign") =>
        {
            *object
        }
        _ => return false,
    };
    is_global_object_ctor(module, recv)
}

fn is_direct_global_object_ctor_inst(module: &Module, iid: erek_ir::InstId) -> bool {
    match module.inst(iid).map(|i| &i.op) {
        Some(Op::TryGetGlobal { name, .. }) => module.sym.resolve(*name) == Some("Object"),
        Some(Op::LoadProp { object, name }) if module.sym.resolve(*name) == Some("Object") => {
            let g_root = crate::dataflow::heap::peel_movs(module, *object);
            matches!(
                module.value(g_root).and_then(|v| match v.def {
                    ValueDef::Inst(giid) => module.inst(giid).map(|gi| &gi.op),
                    _ => None,
                }),
                Some(Op::LoadGlobalObject)
            )
        }
        _ => false,
    }
}

pub(super) fn is_global_object_ctor(module: &Module, val: ValueId) -> bool {
    let mut stack = vec![val];
    let mut visited = HashSet::new();
    let mut saw_leaf = false;
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        let Some(ValueDef::Inst(iid)) = module.value(cur).map(|v| v.def) else {
            return false;
        };
        match module.inst(iid).map(|i| &i.op) {
            Some(Op::Mov { src }) => stack.push(*src),
            Some(Op::Phi { entries }) => {
                if entries.is_empty() {
                    return false;
                }
                for (_, inc) in entries {
                    if *inc != cur {
                        stack.push(*inc);
                    }
                }
            }
            _ if is_direct_global_object_ctor_inst(module, iid) => {
                saw_leaf = true;
            }
            _ => return false,
        }
    }
    saw_leaf
}

pub(super) fn may_be_global_object_ctor(module: &Module, val: ValueId) -> bool {
    let mut stack = vec![val];
    let mut visited = HashSet::new();
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        let Some(ValueDef::Inst(iid)) = module.value(cur).map(|v| v.def) else {
            continue;
        };
        match module.inst(iid).map(|i| &i.op) {
            Some(Op::Mov { src }) => stack.push(*src),
            Some(Op::Phi { entries }) => {
                for (_, inc) in entries {
                    stack.push(*inc);
                }
            }
            _ if is_direct_global_object_ctor_inst(module, iid) => return true,
            _ => {}
        }
    }
    false
}

/// Whether `op` is guaranteed to produce only primitive scalar values (never a
/// heap object or callable), so leaving its `pts` set empty is exact.
pub(super) fn is_pure_primitive_op(module: &Module, op: &Op) -> bool {
    match op {
        Op::LoadConst(cid) => matches!(
            module.consts.get(*cid),
            Some(
                Const::Undefined
                    | Const::Hole
                    | Const::Null
                    | Const::LitNull(_)
                    | Const::Bool(_)
                    | Const::Int8(_)
                    | Const::Int32(_)
                    | Const::Float32(_)
                    | Const::Number(_)
                    | Const::Int64(_)
                    | Const::UInt64(_)
                    | Const::String(_)
                    | Const::BigInt(_)
                    | Const::Accessor(_)
                    | Const::MethodAffiliate(_)
                    | Const::BuiltinTypeIndex(_)
                    | Const::EtsImplements(_)
            )
        ),
        Op::BinaryOp { .. }
        | Op::UnaryOp { .. }
        | Op::Compare { .. }
        | Op::DeleteProp { .. }
        | Op::TestProp { .. }
        | Op::TestPrivate { .. }
        | Op::NextPropName { .. }
        | Op::GetResumeMode { .. } => true,
        _ => false,
    }
}

/// Whether `sym` can match a numeric/indexed property key in ECMAScript
/// (`"NaN"`, `"Infinity"`, `"-Infinity"`, or a non-empty string starting with
/// an ASCII digit `0..=9` or `'-'` followed by an ASCII digit; `#104`).
pub(super) fn is_numeric_prop_sym(module: &Module, sym: Sym) -> bool {
    let Some(s) = module.sym.resolve(sym) else {
        return false;
    };
    if matches!(s, "NaN" | "Infinity" | "-Infinity") {
        return true;
    }
    matches!(s.as_bytes(), [b'0'..=b'9', ..] | [b'-', b'0'..=b'9', ..])
}

pub(super) use super::escape::ConstMethodRefMemo;

/// Extract `(member_sym, mfid, is_static, is_accessor)` entries from a
/// `DefineClass` / `DefineSendableClass` member buffer.
pub(super) fn class_named_methods(
    module: &Module,
    cls: &erek_ir::DefineClassData,
) -> Vec<(Sym, FuncId, bool, bool)> {
    let mut out = Vec::new();
    let classify = |attr_opt: Option<&erek_ir::MemberAttrs>,
                    lit_kind: erek_ir::LitMethodKind,
                    mfid: FuncId,
                    fallback_static: bool|
     -> (bool, bool) {
        if let Some(attr) = attr_opt {
            let is_acc = matches!(
                attr.kind,
                erek_ir::FunctionKind::Getter | erek_ir::FunctionKind::Setter
            );
            (attr.is_static, is_acc)
        } else {
            let is_acc = matches!(
                lit_kind,
                erek_ir::LitMethodKind::Getter | erek_ir::LitMethodKind::Setter
            ) || module.func(mfid).is_some_and(|f| {
                matches!(
                    f.kind,
                    erek_ir::FunctionKind::Getter | erek_ir::FunctionKind::Setter
                )
            });
            (fallback_static, is_acc)
        }
    };
    match module.consts.get(cls.members) {
        Some(Const::ArrayLiteral(items)) => {
            let tail_count = items.last().and_then(|&cid| match module.consts.get(cid) {
                Some(Const::Int8(v)) if (*v as i8) >= 0 => Some(*v as usize),
                Some(Const::Int32(v)) if (*v as i32) >= 0 => Some(*v as usize),
                Some(Const::Number(bits)) => {
                    let v = f64::from_bits(*bits);
                    (v.is_finite() && v >= 0.0).then_some(v as usize)
                }
                Some(Const::Int64(v)) if *v >= 0 => Some(*v as usize),
                Some(Const::UInt64(v)) => usize::try_from(*v).ok(),
                _ => None,
            });
            let mut pending_name: Option<Sym> = None;
            let mut pair_idx = 0usize;
            for &item_cid in items {
                match module.consts.get(item_cid) {
                    Some(Const::String(s)) => pending_name = Some(*s),
                    Some(Const::MethodRef {
                        func: mfid,
                        kind: lit_kind,
                    }) => {
                        let fallback_st = cls.member_attrs.is_empty()
                            && tail_count.is_some_and(|n| pair_idx >= n);
                        let (is_static, is_acc) = classify(
                            cls.member_attrs.get(pair_idx),
                            *lit_kind,
                            *mfid,
                            fallback_st,
                        );
                        if let Some(sym) = pending_name.take() {
                            out.push((sym, *mfid, is_static, is_acc));
                        }
                        pair_idx += 1;
                    }
                    _ => {}
                }
            }
        }
        Some(Const::ObjectLiteral { keys, values }) => {
            for (idx, (&k_cid, &v_cid)) in keys.iter().zip(values.iter()).enumerate() {
                if let (
                    Some(Const::String(sym)),
                    Some(Const::MethodRef {
                        func: mfid,
                        kind: lit_kind,
                    }),
                ) = (module.consts.get(k_cid), module.consts.get(v_cid))
                {
                    let (is_static, is_acc) =
                        classify(cls.member_attrs.get(idx), *lit_kind, *mfid, false);
                    out.push((*sym, *mfid, is_static, is_acc));
                }
            }
        }
        _ => {}
    }
    out
}

/// Collect component `this` receivers inside `__erek_lifecycle_harness__` that
/// belong to an Ability / lifecycle component (`StoreProp(inst, "context", ..)`
/// or non-`New` non-`LoadConst` lifecycle arguments) or to a component with at
/// least one method/constructor in `root_keep`.
pub(super) fn collect_active_harness_receivers_in(
    module: &Module,
    base: &CallGraph,
    blocks: &[BlockId],
    root_keep: &BTreeSet<FuncId>,
) -> BTreeSet<ValueId> {
    let mut active = BTreeSet::new();
    for &b in blocks {
        let Some(bb) = module.block(b) else {
            continue;
        };
        for &iid in &bb.insts {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            match &inst.op {
                Op::StoreProp { object, .. } if !is_load_const(module, *object) => {
                    active.insert(*object);
                }
                Op::Call {
                    this, args, kind, ..
                } => {
                    let has_non_const_arg =
                        *kind != CallKind::New && args.iter().any(|&a| !is_load_const(module, a));
                    let has_rooted_callee = base
                        .callees_of_call_at(iid)
                        .iter()
                        .any(|c| root_keep.contains(c));
                    if has_non_const_arg || has_rooted_callee {
                        if let Some(t) = this
                            && !is_load_const(module, *t)
                        {
                            active.insert(*t);
                        }
                        if *kind == CallKind::New
                            && let Some(r) = inst.result
                        {
                            active.insert(r);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    active
}

#[inline]
pub(super) fn is_harness_func(
    module: &Module,
    fid: FuncId,
    explicit_harness: Option<FuncId>,
) -> bool {
    crate::module_link::is_synthetic_harness_func(module, fid, explicit_harness)
}

/// Whether `heritage` in `DefineClass` inside `in_func` traces cleanly (at most
/// one `LoadProp` hop on `globalThis` or an external module namespace/import) to
/// an unshadowed host global or pure external module import (reactive component,
/// lifecycle component, extension component, `Error`, …; `#98`).
pub(super) fn is_clean_external_heritage(
    module: &Module,
    links: &ModuleLinkTable,
    in_func: FuncId,
    heritage: ValueId,
    written_globals: &BTreeSet<Sym>,
    global_dyn_written: bool,
) -> bool {
    let root = crate::dataflow::heap::peel_movs(module, heritage);
    let Some(ValueDef::Inst(iid)) = module.value(root).map(|v| v.def) else {
        return false;
    };
    let Some(inst) = module.inst(iid) else {
        return false;
    };
    match &inst.op {
        Op::TryGetGlobal { name, .. } => !global_dyn_written && !written_globals.contains(name),
        Op::LoadModuleVar { index, kind } if !kind.is_local() => links
            .func_class(in_func)
            .and_then(|cid| links.external_load(cid, *index))
            .is_some_and(|target| {
                target.slots.is_empty()
                    && target.namespace_classes.is_empty()
                    && target.unresolved_external
            }),
        Op::GetModuleNamespace { index } => links
            .func_class(in_func)
            .is_some_and(|cid| links.namespace_target(cid, *index).is_none()),
        Op::LoadProp { object, name } => {
            let base = crate::dataflow::heap::peel_movs(module, *object);
            let Some(ValueDef::Inst(biid)) = module.value(base).map(|v| v.def) else {
                return false;
            };
            let Some(binst) = module.inst(biid) else {
                return false;
            };
            match &binst.op {
                Op::LoadGlobalObject => !global_dyn_written && !written_globals.contains(name),
                Op::LoadModuleVar { index, kind } if !kind.is_local() => links
                    .func_class(in_func)
                    .and_then(|cid| links.external_load(cid, *index))
                    .is_some_and(|target| {
                        target.slots.is_empty()
                            && target.namespace_classes.is_empty()
                            && target.unresolved_external
                    }),
                Op::GetModuleNamespace { index } => links
                    .func_class(in_func)
                    .is_some_and(|cid| links.namespace_target(cid, *index).is_none()),
                _ => false,
            }
        }
        _ => false,
    }
}

/// Precompute the deterministic bounded forward slice (`slice_allow`, `func_hop`)
/// for root-sliced PTA (`roots = Some(root_funcs)`), starting at hop `0` from
/// non-harness `root_funcs` and hop `1` from active `explicit_harness` callees,
/// expanding up to `max_base_hop` hops (capped at [`MAX_SLICED_EXTRA_FUNCS`]
/// newly discovered functions) without recursion.
#[expect(
    clippy::too_many_arguments,
    reason = "precomputed module/link/callgraph/env tables passed directly into sliced BFS"
)]
pub(super) fn compute_sliced_bfs(
    module: &Module,
    links: &ModuleLinkTable,
    base: &CallGraph,
    reactive: &ReactiveModelIndex,
    env_stack_at: &[Arc<EnvState>],
    root_funcs: &[FuncId],
    root_keep: &BTreeSet<FuncId>,
    max_base_hop: u8,
    explicit_harness: Option<FuncId>,
) -> (Vec<bool>, Vec<u8>) {
    let mut func_hop = vec![u8::MAX; module.functions.len()];
    let mut queue: VecDeque<FuncId> = VecDeque::new();

    let enqueue_seed = |f: FuncId, hop: u8, func_hop: &mut [u8], queue: &mut VecDeque<FuncId>| {
        if hop > max_base_hop {
            return;
        }
        let Some(fd) = module.func(f) else {
            return;
        };
        if fd.is_external || fd.blocks.is_empty() {
            return;
        }
        if let Some(slot) = func_hop.get_mut(f.index())
            && hop < *slot
        {
            *slot = hop;
            queue.push_back(f);
        }
    };

    let mut harness_roots = Vec::new();
    for &func in root_funcs {
        let Some(fd) = module.func(func) else {
            continue;
        };
        if fd.is_external || fd.blocks.is_empty() {
            continue;
        }
        if is_harness_func(module, func, explicit_harness) {
            if let Some(slot) = func_hop.get_mut(func.index()) {
                *slot = 0;
            }
            harness_roots.push(func);
        } else {
            enqueue_seed(func, 0, &mut func_hop, &mut queue);
        }
    }

    // Enqueue active harness callees at hop `1` after all hop-`0` roots so
    // `queue` stays monotonically ordered by hop distance.
    for hfunc in harness_roots {
        let Some(fd) = module.func(hfunc) else {
            continue;
        };
        let active_receivers =
            collect_active_harness_receivers_in(module, base, &fd.blocks, root_keep);
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else {
                continue;
            };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                if let Op::Call {
                    this, args, kind, ..
                } = &inst.op
                {
                    let has_non_const_arg =
                        *kind != CallKind::New && args.iter().any(|&a| !is_load_const(module, a));
                    let has_active_this = this.is_some_and(|t| active_receivers.contains(&t))
                        || inst.result.is_some_and(|r| active_receivers.contains(&r));
                    for &target_callee in base.callees_of_call_at(iid) {
                        if has_non_const_arg
                            || has_active_this
                            || root_keep.contains(&target_callee)
                        {
                            enqueue_seed(target_callee, 1, &mut func_hop, &mut queue);
                        }
                    }
                }
            }
        }
    }

    let mut extra_enqueued = 0usize;
    let enqueue_extra = |f: FuncId,
                         hop: u8,
                         func_hop: &mut [u8],
                         queue: &mut VecDeque<FuncId>,
                         extra_enqueued: &mut usize| {
        if hop > max_base_hop || *extra_enqueued >= MAX_SLICED_EXTRA_FUNCS {
            return;
        }
        let Some(fd) = module.func(f) else {
            return;
        };
        if fd.is_external || fd.blocks.is_empty() {
            return;
        }
        if let Some(slot) = func_hop.get_mut(f.index())
            && hop < *slot
        {
            if *slot == u8::MAX {
                *extra_enqueued += 1;
            }
            *slot = hop;
            queue.push_back(f);
        }
    };

    while let Some(cur) = queue.pop_front() {
        if extra_enqueued >= MAX_SLICED_EXTRA_FUNCS {
            break;
        }
        let cur_hop = func_hop.get(cur.index()).copied().unwrap_or(u8::MAX);
        if cur_hop >= max_base_hop {
            continue;
        }
        let next_hop = cur_hop + 1;
        let Some(fd) = module.func(cur) else {
            continue;
        };
        let func_class_id = fd.class_id;
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else {
                continue;
            };
            for &iid in &bb.insts {
                if extra_enqueued >= MAX_SLICED_EXTRA_FUNCS {
                    break;
                }
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::Call { .. } => {
                        for &callee in base.callees_of_call_at(iid) {
                            enqueue_extra(
                                callee,
                                next_hop,
                                &mut func_hop,
                                &mut queue,
                                &mut extra_enqueued,
                            );
                        }
                        let storage_read: Option<(
                            crate::callgraph::reactive::ChannelDomain,
                            Option<Sym>,
                        )> = match reactive.channel_api_call(iid) {
                            Some(ChannelApiCall::Read {
                                domain: channel,
                                key,
                            }) => Some((channel, key)),
                            _ => reactive
                                .wrapper_call(iid)
                                .and_then(|w| Some((w.channel_domain?, w.channel_key))),
                        };
                        if let Some((ch, opt_key)) = storage_read {
                            match opt_key {
                                Some(ksym) => {
                                    for &wf in reactive.channel_writer_funcs_for_key(ch, ksym) {
                                        enqueue_extra(
                                            wf,
                                            next_hop,
                                            &mut func_hop,
                                            &mut queue,
                                            &mut extra_enqueued,
                                        );
                                    }
                                    for &wf in reactive.dyn_channel_writer_funcs(ch) {
                                        enqueue_extra(
                                            wf,
                                            next_hop,
                                            &mut func_hop,
                                            &mut queue,
                                            &mut extra_enqueued,
                                        );
                                    }
                                }
                                None => {
                                    for &wf in reactive.all_channel_writer_funcs(ch) {
                                        enqueue_extra(
                                            wf,
                                            next_hop,
                                            &mut func_hop,
                                            &mut queue,
                                            &mut extra_enqueued,
                                        );
                                    }
                                }
                            }
                        }
                    }
                    Op::RequireModule { .. } => {
                        for &callee in base.callees_of_call_at(iid) {
                            enqueue_extra(
                                callee,
                                next_hop,
                                &mut func_hop,
                                &mut queue,
                                &mut extra_enqueued,
                            );
                        }
                    }
                    Op::DefineFunc { body, .. } => {
                        enqueue_extra(
                            *body,
                            next_hop,
                            &mut func_hop,
                            &mut queue,
                            &mut extra_enqueued,
                        );
                    }
                    Op::DefineMethod { func: inner, .. } => {
                        if let Some(body) = callable_body(module, *inner) {
                            enqueue_extra(
                                body,
                                next_hop,
                                &mut func_hop,
                                &mut queue,
                                &mut extra_enqueued,
                            );
                        }
                    }
                    Op::DefineGetterSetterByValue { getter, setter, .. } => {
                        for &inner in [getter, setter] {
                            if let Some(body) = callable_body(module, inner) {
                                enqueue_extra(
                                    body,
                                    next_hop,
                                    &mut func_hop,
                                    &mut queue,
                                    &mut extra_enqueued,
                                );
                            }
                        }
                    }
                    Op::LoadModuleVar { index, kind } => {
                        if kind.is_local() {
                            let slot_ref = ModuleSlotRef {
                                class_id: func_class_id,
                                slot: *index,
                            };
                            for &(def_fn, _) in links.stored_values(slot_ref) {
                                enqueue_extra(
                                    def_fn,
                                    next_hop,
                                    &mut func_hop,
                                    &mut queue,
                                    &mut extra_enqueued,
                                );
                            }
                        } else if let Some(target) = links.external_load(func_class_id, *index) {
                            for &slot_ref in &target.slots {
                                for &(def_fn, _) in links.stored_values(slot_ref) {
                                    enqueue_extra(
                                        def_fn,
                                        next_hop,
                                        &mut func_hop,
                                        &mut queue,
                                        &mut extra_enqueued,
                                    );
                                }
                            }
                            for &ns_cid in &target.namespace_classes {
                                for def_fn in collect_ns_stored_funcs(links, ns_cid) {
                                    enqueue_extra(
                                        def_fn,
                                        next_hop,
                                        &mut func_hop,
                                        &mut queue,
                                        &mut extra_enqueued,
                                    );
                                }
                            }
                        }
                    }
                    Op::GetModuleNamespace { index } => {
                        if let Some(target_cid) = links.namespace_target(func_class_id, *index) {
                            for def_fn in collect_ns_stored_funcs(links, target_cid) {
                                enqueue_extra(
                                    def_fn,
                                    next_hop,
                                    &mut func_hop,
                                    &mut queue,
                                    &mut extra_enqueued,
                                );
                            }
                        }
                    }
                    Op::GetLexVar { level, kind, .. } => {
                        if let Some(env_state) = env_stack_at.get(iid.index())
                            && let Some(chain) = env_state.chain(*kind)
                            && let Some(entry) = chain.at_level(*level)
                            && !entry.unknown
                        {
                            for &env_site in &entry.sites {
                                if let Some(owner_fn) = links.inst_func(module, env_site) {
                                    enqueue_extra(
                                        owner_fn,
                                        next_hop,
                                        &mut func_hop,
                                        &mut queue,
                                        &mut extra_enqueued,
                                    );
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    let slice_allow = func_hop.iter().map(|&h| h <= max_base_hop).collect();
    (slice_allow, func_hop)
}

fn collect_ns_stored_funcs(links: &ModuleLinkTable, root_cid: erek_ir::ClassId) -> Vec<FuncId> {
    let mut out = Vec::new();
    let mut visited = BTreeSet::new();
    let mut work = vec![root_cid];
    while let Some(cid) = work.pop() {
        if !visited.insert(cid) {
            continue;
        }
        if let Some(exports) = links.namespace_exports(cid) {
            for slots in exports.values() {
                for &sr in slots {
                    for &(def_fn, _) in links.stored_values(sr) {
                        out.push(def_fn);
                    }
                }
            }
        }
        if let Some(sub_map) = links.namespace_submodules(cid) {
            for sub_cids in sub_map.values() {
                for &sub_cid in sub_cids {
                    if !visited.contains(&sub_cid) {
                        work.push(sub_cid);
                    }
                }
            }
        }
    }
    out
}

/// Initial root-slicing state passed into `Pta::new`.
pub(super) struct SliceInit {
    pub(super) root_keep: BTreeSet<FuncId>,
    pub(super) slice_allow: Vec<bool>,
    pub(super) func_hop: Vec<u8>,
    pub(super) max_dyn_hop: u8,
}

impl<'m> Pta<'m> {
    /// Materialize the canonical `Obj::Proto(ObjLoc::ModuleNs(root_cid))` object
    /// for an internal ES module namespace (`import * as ns` or `export * as ns`),
    /// transitively populating nested sub-namespaces once per `ClassId`.
    fn materialize_module_ns(
        &mut self,
        caller_func: FuncId,
        root_cid: erek_ir::ClassId,
        sliced: bool,
        next_dyn_hop: u8,
    ) -> Obj {
        let mut work = vec![root_cid];
        let mut visited = BTreeSet::new();
        while let Some(cid) = work.pop() {
            if !visited.insert(cid) {
                continue;
            }
            let first_pop = self.populated_module_ns.insert(cid);
            let need_slice_acts = if sliced {
                let prev = self.module_ns_min_hop.get(&cid).copied().unwrap_or(u8::MAX);
                if next_dyn_hop < prev {
                    self.module_ns_min_hop.insert(cid, next_dyn_hop);
                    true
                } else {
                    false
                }
            } else {
                false
            };
            if !first_pop && !need_slice_acts {
                continue;
            }
            let ns_loc = ObjLoc::ModuleNs(cid);
            if let Some(exports) = self.links.namespace_exports(cid) {
                for (&export_sym, slots) in exports {
                    if first_pop {
                        self.note_bucket(ns_loc, Slot::Named(export_sym));
                    }
                    for &sr in slots {
                        if need_slice_acts {
                            for &(def_fn, _) in self.links.stored_values(sr) {
                                self.activate_sliced(
                                    caller_func,
                                    def_fn,
                                    PackedCtx::NONE,
                                    next_dyn_hop,
                                );
                            }
                        }
                        if first_pop {
                            self.add_edge(
                                Ptr::ModuleVar(sr.class_id, sr.slot),
                                Ptr::Field(ns_loc, Slot::Named(export_sym)),
                            );
                            if self.links.stored_values(sr).is_empty() {
                                self.add_fact(
                                    Ptr::Field(ns_loc, Slot::Named(export_sym)),
                                    Obj::Unknown,
                                );
                            }
                        }
                    }
                }
            }
            if let Some(sub_map) = self.links.namespace_submodules(cid) {
                for (&sub_sym, sub_cids) in sub_map {
                    if first_pop {
                        self.note_bucket(ns_loc, Slot::Named(sub_sym));
                    }
                    for &sub_cid in sub_cids {
                        if first_pop {
                            self.add_fact(
                                Ptr::Field(ns_loc, Slot::Named(sub_sym)),
                                Obj::Proto(ObjLoc::ModuleNs(sub_cid)),
                            );
                        }
                        if !visited.contains(&sub_cid) {
                            work.push(sub_cid);
                        }
                    }
                }
            }
            if first_pop && self.links.has_unresolved_star(cid) {
                self.add_fact(Ptr::Field(ns_loc, Slot::Dynamic), Obj::Unknown);
                self.note_bucket(ns_loc, Slot::Dynamic);
            }
        }
        Obj::Proto(ObjLoc::ModuleNs(root_cid))
    }

    /// Scan one activation: seed allocations and register statement
    /// handlers, in deterministic block/inst order.
    pub(super) fn scan(&mut self, func: FuncId, ctx: PackedCtx) {
        self.stats.activations += 1;
        self.note_scanned_func_stringify_hooks(func);
        let Some(fd) = self.module.func(func) else {
            return;
        };
        let func_class_id = fd.class_id;
        let is_harness = is_harness_func(self.module, func, self.config.harness_func);
        // Base-activation parameters are opaque (unrecorded callers —
        // the balanced discipline's floor); context activations (`Some(call)`
        // and `COLLAPSED`) are bound by their call edges (`#98`, `#104`).
        if ctx.is_none() {
            for &p in &fd.params {
                self.add_fact(Ptr::Local(p, ctx), Obj::Unknown);
            }
        }
        let func_params = fd.params.clone();
        let blocks = fd.blocks.clone();
        let func_block_set: HashSet<BlockId> = blocks.iter().copied().collect();
        let active_harness_receivers = if is_harness && let Some(rk) = &self.root_keep {
            collect_active_harness_receivers_in(self.module, self.base, &blocks, rk)
        } else {
            BTreeSet::new()
        };
        let links = self.links;
        let base = self.base;
        let sliced = self.root_keep.is_some();
        let next_dyn_hop = self
            .func_hop
            .get(func.index())
            .copied()
            .unwrap_or(u8::MAX)
            .saturating_add(1);
        for b in blocks {
            let Some(bb) = self.module.block(b) else {
                continue;
            };
            for &iid in &bb.insts {
                let Some(inst) = self.module.inst(iid) else {
                    continue;
                };
                if self.demand_base_ctx {
                    let op_cloned = inst.op.clone();
                    self.scan_demand_escape_inst(func, iid, ctx, is_harness, &op_cloned);
                }
                let local = |v: ValueId| Ptr::Local(v, ctx);
                match &inst.op {
                    op if is_keyed_alloc(op) => {
                        let callable = match op {
                            Op::AllocClosure { func } => {
                                PackedFunc::from_opt(closure_body(self.module, *func))
                            }
                            _ => PackedFunc::NONE,
                        };
                        if let Some(r) = inst.result {
                            self.add_fact(
                                local(r),
                                Obj::Site {
                                    site: iid,
                                    ctx,
                                    callable,
                                    keyed: true,
                                },
                            );
                        }
                        let obj_loc = ObjLoc::Site(iid, ctx);
                        match op {
                            Op::AllocObject { shape } => {
                                if let Some(Const::ObjectLiteral { keys, values }) =
                                    self.module.consts.get(*shape)
                                {
                                    let pairs: Vec<(ConstId, ConstId)> =
                                        keys.iter().copied().zip(values.iter().copied()).collect();
                                    for (k_cid, v_cid) in pairs {
                                        let slot = match self.module.consts.get(k_cid) {
                                            Some(Const::String(sym)) => Slot::Named(*sym),
                                            _ => Slot::Dynamic,
                                        };
                                        let also_index = matches!(
                                            slot,
                                            Slot::Named(sym) if is_numeric_prop_sym(self.module, sym)
                                        );
                                        match self.module.consts.get(v_cid).cloned() {
                                            Some(Const::MethodRef { func: mfid, .. }) => {
                                                let mobj = Obj::Site {
                                                    site: iid,
                                                    ctx: PackedCtx::NONE,
                                                    callable: PackedFunc::some(mfid),
                                                    keyed: false,
                                                };
                                                self.add_fact(Ptr::Field(obj_loc, slot), mobj);
                                                self.note_bucket(obj_loc, slot);
                                                if also_index {
                                                    self.add_fact(
                                                        Ptr::Field(obj_loc, Slot::Index),
                                                        mobj,
                                                    );
                                                    self.note_bucket(obj_loc, Slot::Index);
                                                }
                                                if sliced {
                                                    self.activate_sliced(
                                                        func,
                                                        mfid,
                                                        PackedCtx::NONE,
                                                        next_dyn_hop,
                                                    );
                                                }
                                            }
                                            Some(
                                                Const::ObjectLiteral { .. }
                                                | Const::ArrayLiteral(_)
                                                | Const::TypedArrayLiteral { .. }
                                                | Const::LiteralBufferRef(_),
                                            ) => {
                                                self.add_fact(
                                                    Ptr::Field(obj_loc, slot),
                                                    Obj::Unknown,
                                                );
                                                self.note_bucket(obj_loc, slot);
                                                if also_index {
                                                    self.add_fact(
                                                        Ptr::Field(obj_loc, Slot::Index),
                                                        Obj::Unknown,
                                                    );
                                                    self.note_bucket(obj_loc, Slot::Index);
                                                }
                                            }
                                            _ => {}
                                        }
                                    }
                                }
                            }
                            Op::AllocArray { shape: Some(shape) } => {
                                let mfids =
                                    self.const_method_refs.get(self.module, *shape).to_vec();
                                for mfid in mfids {
                                    self.add_fact(
                                        Ptr::Field(obj_loc, Slot::Index),
                                        Obj::Site {
                                            site: iid,
                                            ctx: PackedCtx::NONE,
                                            callable: PackedFunc::some(mfid),
                                            keyed: false,
                                        },
                                    );
                                    self.note_bucket(obj_loc, Slot::Index);
                                    if sliced {
                                        self.activate_sliced(
                                            func,
                                            mfid,
                                            PackedCtx::NONE,
                                            next_dyn_hop,
                                        );
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    Op::CreateGenerator { func } | Op::CreateAsyncGenerator { func } => {
                        if let Some(r) = inst.result {
                            self.add_fact(
                                local(r),
                                Obj::Site {
                                    site: iid,
                                    ctx,
                                    callable: PackedFunc::from_opt(closure_body(
                                        self.module,
                                        *func,
                                    )),
                                    keyed: false,
                                },
                            );
                        }
                    }
                    Op::DefineFunc { body, .. } => {
                        let body_fn = *body;
                        if let Some(r) = inst.result {
                            self.add_fact(
                                local(r),
                                Obj::Site {
                                    site: iid,
                                    ctx,
                                    callable: PackedFunc::some(body_fn),
                                    keyed: false,
                                },
                            );
                        }
                        if sliced {
                            self.activate_sliced(func, body_fn, PackedCtx::NONE, next_dyn_hop);
                        }
                    }
                    Op::DefineMethod {
                        object,
                        name,
                        func: inner,
                        ..
                    } => {
                        let body_opt = callable_body(self.module, *inner);
                        if sliced && let Some(body_fn) = body_opt {
                            self.activate_sliced(func, body_fn, PackedCtx::NONE, next_dyn_hop);
                        }
                        let method_obj = Obj::Site {
                            site: iid,
                            ctx,
                            callable: PackedFunc::from_opt(body_opt),
                            keyed: false,
                        };
                        if let Some(r) = inst.result {
                            self.add_fact(local(r), method_obj);
                        }
                        let method_ptr = local(*inner);
                        self.register(
                            local(*object),
                            Handler::Store {
                                value: method_ptr,
                                slot: Slot::Named(*name),
                                is_own_define: true,
                            },
                        );
                    }
                    Op::DefineGetterSetterByValue {
                        obj,
                        key,
                        getter,
                        setter,
                        ..
                    } => {
                        self.scan_define_getter_setter(
                            func,
                            iid,
                            ctx,
                            *obj,
                            *key,
                            *getter,
                            *setter,
                            inst.result,
                            sliced,
                            next_dyn_hop,
                        );
                    }
                    Op::DefineClass(cls) | Op::DefineSendableClass(cls) => {
                        self.seed_class_accessors(iid, ctx);
                        let cls_loc = ObjLoc::Site(iid, ctx);
                        let proto_loc = ObjLoc::ClassProto(iid, ctx);
                        let super_proto_loc = ObjLoc::SuperProto(iid, ctx);
                        let super_static_loc = ObjLoc::SuperStatic(iid, ctx);

                        let is_new_cls_act = self
                            .ctor_class_activations
                            .entry(cls.ctor)
                            .or_default()
                            .insert((iid, ctx));
                        if is_new_cls_act
                            && let Some(existing_news) =
                                self.wired_news_by_ctor.get(&cls.ctor).cloned()
                        {
                            for (call_iid, c_ctx) in existing_news {
                                self.link_proto_locs(ObjLoc::Site(call_iid, c_ctx), proto_loc);
                            }
                        }

                        // Wire `Cls.prototype = Obj::Proto(ClassProto(iid, ctx))`.
                        let ps_list = self.proto_syms.clone();
                        for psym in ps_list {
                            let pslot = Slot::Named(psym);
                            self.own_class_members.insert((cls_loc, pslot));
                            self.add_fact(Ptr::Field(cls_loc, pslot), Obj::Proto(proto_loc));
                            self.note_bucket(cls_loc, pslot);
                        }

                        // Seed `super.prop` receiver pointers for `ctor`, static methods,
                        // and instance methods of `cls`.
                        self.add_fact(Ptr::SuperPropBase(cls.ctor), Obj::Proto(super_proto_loc));
                        for (msym, mfid, is_static, is_accessor) in
                            class_named_methods(self.module, cls)
                        {
                            let mslot = Slot::Named(msym);
                            let also_index = is_numeric_prop_sym(self.module, msym);
                            let method_obj = Obj::Site {
                                site: iid,
                                ctx: PackedCtx::NONE,
                                callable: PackedFunc::some(mfid),
                                keyed: false,
                            };
                            let (target_loc, super_loc) = if is_static {
                                (cls_loc, super_static_loc)
                            } else {
                                (proto_loc, super_proto_loc)
                            };
                            self.own_class_members.insert((target_loc, mslot));
                            if !is_accessor {
                                self.add_fact(Ptr::Field(target_loc, mslot), method_obj);
                                self.note_bucket(target_loc, mslot);
                                if also_index {
                                    self.add_fact(Ptr::Field(target_loc, Slot::Index), method_obj);
                                    self.note_bucket(target_loc, Slot::Index);
                                }
                            }
                            self.add_fact(Ptr::SuperPropBase(mfid), Obj::Proto(super_loc));
                        }

                        // Wire `extends heritage` prototype, static, and super-ctor chains!
                        if let Some(h_val) = cls.heritage {
                            self.register(
                                local(h_val),
                                Handler::InheritClass {
                                    sub_site: iid,
                                    sub_ctx: ctx,
                                },
                            );
                        }

                        if let Some(r) = inst.result {
                            self.add_fact(
                                local(r),
                                Obj::Site {
                                    site: iid,
                                    ctx,
                                    callable: PackedFunc::some(cls.ctor),
                                    keyed: true,
                                },
                            );
                        }
                    }
                    Op::LoadConst(c) => {
                        if let Some(r) = inst.result {
                            if let Some(Const::MethodRef { func: f, .. }) =
                                self.module.consts.get(*c)
                            {
                                let body_fn = *f;
                                self.add_fact(
                                    local(r),
                                    Obj::Site {
                                        site: iid,
                                        ctx,
                                        callable: PackedFunc::some(body_fn),
                                        keyed: false,
                                    },
                                );
                                if sliced && !is_harness {
                                    self.activate_sliced(
                                        func,
                                        body_fn,
                                        PackedCtx::NONE,
                                        next_dyn_hop,
                                    );
                                }
                            } else if !is_pure_primitive_op(self.module, &inst.op) {
                                self.add_fact(local(r), Obj::Unknown);
                            }
                        }
                    }
                    Op::LoadFunction => {
                        if let Some(r) = inst.result {
                            self.add_fact(
                                local(r),
                                Obj::Site {
                                    site: iid,
                                    ctx,
                                    callable: PackedFunc::some(func),
                                    keyed: false,
                                },
                            );
                        }
                    }
                    Op::LoadGlobalObject => {
                        if let Some(r) = inst.result {
                            self.add_fact(local(r), Obj::GlobalThis);
                        }
                    }
                    Op::Mov { src } => {
                        if let Some(r) = inst.result {
                            self.add_edge(local(*src), local(r));
                        }
                    }
                    Op::Phi { entries } => {
                        if let Some(r) = inst.result {
                            if entries.is_empty() {
                                self.add_fact(local(r), Obj::Unknown);
                            } else {
                                for (_, incoming) in entries {
                                    self.add_edge(local(*incoming), local(r));
                                }
                            }
                        }
                    }
                    Op::LoadProp { object, name } => {
                        if let Some(r) = inst.result {
                            let result = local(r);
                            if let Some(domain) = self.reactive.view_channel_handle_load(iid) {
                                let ls_loc = ObjLoc::Site(iid, ctx);
                                self.channel_handle_locs.insert(ls_loc, domain);
                                self.add_fact(
                                    result,
                                    Obj::Site {
                                        site: iid,
                                        ctx,
                                        callable: PackedFunc::NONE,
                                        keyed: false,
                                    },
                                );
                            } else {
                                self.load_results.push(result);
                                self.register(
                                    local(*object),
                                    Handler::Load {
                                        result,
                                        read: Read::Named(*name),
                                    },
                                );
                            }
                        }
                    }
                    Op::LoadPropIdx { object, .. } => {
                        if let Some(r) = inst.result {
                            let result = local(r);
                            self.load_results.push(result);
                            self.register(
                                local(*object),
                                Handler::Load {
                                    result,
                                    read: Read::Index,
                                },
                            );
                        }
                    }
                    Op::LoadPropDyn { object, key } => {
                        if let Some(r) = inst.result {
                            let result = local(r);
                            self.load_results.push(result);
                            let read = match const_prop_slot(self.module, *key) {
                                Some(Slot::Named(sym)) => Read::Named(sym),
                                Some(Slot::Index) => Read::Index,
                                _ => match crate::dataflow::callable::classify_dyn_prop_key(
                                    self.module,
                                    *key,
                                ) {
                                    crate::dataflow::heap::FieldKey::Named(sym) => Read::Named(sym),
                                    crate::dataflow::heap::FieldKey::AnyIndex => Read::Index,
                                    crate::dataflow::heap::FieldKey::AnyDynamic => Read::All,
                                },
                            };
                            self.register(local(*object), Handler::Load { result, read });
                        }
                    }
                    Op::StoreProp {
                        object,
                        name,
                        value,
                    }
                    | Op::StoreOwnPropName {
                        object,
                        name,
                        value,
                        ..
                    } => {
                        let is_own_define = matches!(inst.op, Op::StoreOwnPropName { .. });
                        self.register(
                            local(*object),
                            Handler::Store {
                                value: local(*value),
                                slot: Slot::Named(*name),
                                is_own_define,
                            },
                        );
                    }
                    Op::StorePropIdx { object, value, .. }
                    | Op::StoreOwnPropIdx { object, value, .. } => {
                        let is_own_define = matches!(inst.op, Op::StoreOwnPropIdx { .. });
                        self.register(
                            local(*object),
                            Handler::Store {
                                value: local(*value),
                                slot: Slot::Index,
                                is_own_define,
                            },
                        );
                    }
                    Op::StorePropDyn {
                        object: dst,
                        key: k_dst,
                        value,
                    }
                    | Op::StoreOwnPropDyn {
                        object: dst,
                        key: k_dst,
                        value,
                        ..
                    } => {
                        let is_own_define = matches!(inst.op, Op::StoreOwnPropDyn { .. });
                        if let Some(slot) = const_prop_slot(self.module, *k_dst) {
                            self.register(
                                local(*dst),
                                Handler::Store {
                                    value: local(*value),
                                    slot,
                                    is_own_define,
                                },
                            );
                        } else {
                            match crate::dataflow::callable::classify_dyn_prop_key(
                                self.module,
                                *k_dst,
                            ) {
                                crate::dataflow::heap::FieldKey::Named(sym) => {
                                    self.register(
                                        local(*dst),
                                        Handler::Store {
                                            value: local(*value),
                                            slot: Slot::Named(sym),
                                            is_own_define,
                                        },
                                    );
                                }
                                crate::dataflow::heap::FieldKey::AnyIndex => {
                                    self.register(
                                        local(*dst),
                                        Handler::Store {
                                            value: local(*value),
                                            slot: Slot::Index,
                                            is_own_define,
                                        },
                                    );
                                }
                                crate::dataflow::heap::FieldKey::AnyDynamic => {
                                    if let Some(src) = correlated_dyn_load_src(
                                        self.module,
                                        &func_block_set,
                                        *k_dst,
                                        *value,
                                    ) {
                                        self.register(
                                            local(*dst),
                                            Handler::EscapeSrcIfOpenDst {
                                                src_ptr: local(src),
                                            },
                                        );
                                        self.register(
                                            local(src),
                                            Handler::CopyProps {
                                                dst_base: local(*dst),
                                                excl_idx: 0,
                                                invoke_accessors: !is_own_define,
                                            },
                                        );
                                    } else {
                                        self.register(
                                            local(*dst),
                                            Handler::Store {
                                                value: local(*value),
                                                slot: Slot::Dynamic,
                                                is_own_define,
                                            },
                                        );
                                    }
                                }
                            }
                        }
                    }
                    Op::StoreSuper {
                        key,
                        this_value,
                        value,
                    } => {
                        let slot = match key {
                            erek_ir::SuperKey::Name(name) => Slot::Named(*name),
                            erek_ir::SuperKey::Dynamic(_) => Slot::Dynamic,
                        };
                        self.register(
                            local(*this_value),
                            Handler::Store {
                                value: local(*value),
                                slot,
                                is_own_define: false,
                            },
                        );
                    }
                    Op::LoadSuper { key, .. } => {
                        if !self.reactive.is_sdk_super_method_load(iid)
                            && let Some(r) = inst.result
                        {
                            let result = local(r);
                            self.load_results.push(result);
                            let read = match key {
                                erek_ir::SuperKey::Name(name) => Read::Named(*name),
                                erek_ir::SuperKey::Dynamic(_) => Read::All,
                            };
                            self.register(Ptr::SuperPropBase(func), Handler::Load { result, read });
                        }
                    }
                    Op::SetObjectWithProto { proto, obj } => {
                        self.register(
                            local(*obj),
                            Handler::SetObjProto {
                                proto_ptr: local(*proto),
                            },
                        );
                    }
                    Op::StorePrivate {
                        obj,
                        level,
                        slot,
                        value,
                    }
                    | Op::DefinePrivate {
                        obj,
                        level,
                        slot,
                        value,
                    } => {
                        let is_own_define = matches!(inst.op, Op::DefinePrivate { .. });
                        let p_envs = self
                            .env_stack_at
                            .get(iid.index())
                            .and_then(|es| es.chain(erek_ir::LexEnvKind::Plain))
                            .and_then(|ch| ch.at_level(*level))
                            .filter(|e| !e.sites.is_empty())
                            .map(|e| {
                                e.sites
                                    .iter()
                                    .copied()
                                    .map(|s| PackedCtx::some(s).unwrap_or(PackedCtx::NONE))
                                    .collect::<Vec<_>>()
                            })
                            .unwrap_or_else(|| vec![PackedCtx::NONE]);
                        for env_opt in p_envs {
                            self.register(
                                local(*obj),
                                Handler::Store {
                                    value: local(*value),
                                    slot: Slot::Private((env_opt, *slot)),
                                    is_own_define,
                                },
                            );
                        }
                    }
                    Op::LoadPrivate { obj, level, slot } => {
                        if let Some(r) = inst.result {
                            let result = local(r);
                            self.load_results.push(result);
                            let p_envs = self
                                .env_stack_at
                                .get(iid.index())
                                .and_then(|es| es.chain(erek_ir::LexEnvKind::Plain))
                                .and_then(|ch| ch.at_level(*level))
                                .filter(|e| !e.sites.is_empty())
                                .map(|e| {
                                    e.sites
                                        .iter()
                                        .copied()
                                        .map(|s| PackedCtx::some(s).unwrap_or(PackedCtx::NONE))
                                        .collect::<Vec<_>>()
                                })
                                .unwrap_or_else(|| vec![PackedCtx::NONE]);
                            for env_opt in p_envs {
                                self.register(
                                    local(*obj),
                                    Handler::Load {
                                        result,
                                        read: Read::Private((env_opt, *slot)),
                                    },
                                );
                            }
                        }
                    }
                    Op::CreateIterResultObj { value, .. } => {
                        if let Some(r) = inst.result {
                            let iter_loc = ObjLoc::Site(iid, ctx);
                            self.add_fact(
                                local(r),
                                Obj::Site {
                                    site: iid,
                                    ctx,
                                    callable: PackedFunc::NONE,
                                    keyed: false,
                                },
                            );
                            let val_syms = self.value_syms.clone();
                            if val_syms.is_empty() {
                                self.add_edge(local(*value), Ptr::Field(iter_loc, Slot::Dynamic));
                                self.note_bucket(iter_loc, Slot::Dynamic);
                            } else {
                                for vsym in val_syms {
                                    self.add_edge(
                                        local(*value),
                                        Ptr::Field(iter_loc, Slot::Named(vsym)),
                                    );
                                    self.note_bucket(iter_loc, Slot::Named(vsym));
                                }
                            }
                        }
                    }
                    Op::CopyDataProps { dst, src } => {
                        self.register(
                            local(*dst),
                            Handler::EscapeSrcIfOpenDst {
                                src_ptr: local(*src),
                            },
                        );
                        self.register(
                            local(*src),
                            Handler::CopyProps {
                                dst_base: local(*dst),
                                excl_idx: 0,
                                invoke_accessors: false,
                            },
                        );
                    }
                    Op::CreateObjectWithExcludedKeys { obj, keys } => {
                        if let Some(r) = inst.result {
                            self.add_fact(
                                local(r),
                                Obj::Site {
                                    site: iid,
                                    ctx,
                                    callable: PackedFunc::NONE,
                                    keyed: true,
                                },
                            );
                            let mut excl = BTreeSet::new();
                            for &k in keys {
                                if let Some(sym) = const_string_sym(self.module, k) {
                                    excl.insert(sym);
                                }
                            }
                            let excl_idx = if excl.is_empty() {
                                0
                            } else {
                                let idx = self.copy_excluded.len() as u32;
                                self.copy_excluded.push(excl);
                                idx
                            };
                            self.register(
                                local(*obj),
                                Handler::CopyProps {
                                    dst_base: local(r),
                                    excl_idx,
                                    invoke_accessors: false,
                                },
                            );
                        }
                    }
                    Op::ArraySpread { dst, src, .. } => {
                        let bridge = Ptr::SpreadElem(iid, ctx);
                        self.register(
                            local(*src),
                            Handler::Load {
                                result: bridge,
                                read: Read::Index,
                            },
                        );
                        self.register(
                            local(*dst),
                            Handler::Store {
                                value: bridge,
                                slot: Slot::Index,
                                is_own_define: true,
                            },
                        );
                    }
                    Op::GetUnmappedArgs | Op::CopyRestArgs { .. } => {
                        if let Some(r) = inst.result {
                            let skip_extra = match &inst.op {
                                Op::CopyRestArgs { start_index } => *start_index as usize,
                                _ => 0,
                            };
                            let var_loc = ObjLoc::Site(iid, ctx);
                            self.add_fact(
                                local(r),
                                Obj::Site {
                                    site: iid,
                                    ctx,
                                    callable: PackedFunc::NONE,
                                    keyed: true,
                                },
                            );
                            self.note_bucket(var_loc, Slot::Index);
                            let elem_ptr = Ptr::Field(var_loc, Slot::Index);
                            if ctx.is_none() {
                                self.add_fact(elem_ptr, Obj::Unknown);
                            }
                            match frame_slots_of(self.module, func) {
                                Some(slots) => {
                                    let start = slots.implicit_count() + skip_extra;
                                    for &p in func_params.iter().skip(start) {
                                        self.add_edge(local(p), elem_ptr);
                                    }
                                }
                                None => {
                                    for &p in &func_params {
                                        self.add_edge(local(p), elem_ptr);
                                    }
                                }
                            }
                        }
                    }
                    Op::StoreGlobal { name, value }
                    | Op::StoreGlobalRecord { name, value, .. }
                    | Op::TryStoreGlobal { name, value } => {
                        self.add_edge(local(*value), Ptr::Global(*name));
                        if is_numeric_prop_sym(self.module, *name) {
                            self.add_edge(local(*value), Ptr::GlobalDynamic);
                        }
                    }
                    Op::TryGetGlobal { name, .. } => {
                        if let Some(r) = inst.result {
                            self.add_edge(Ptr::Global(*name), local(r));
                            self.add_edge(Ptr::GlobalDynamic, local(r));
                            self.add_fact(local(r), Obj::Unknown);
                        }
                    }
                    Op::PutLexVar {
                        level,
                        slot,
                        value,
                        kind,
                        ..
                    } => {
                        let lkey = LexKindKey::from(*kind);
                        let env_entry = self
                            .env_stack_at
                            .get(iid.index())
                            .and_then(|es| es.chain(*kind))
                            .and_then(|ch| ch.at_level(*level))
                            .cloned();
                        let unknown_put = match env_entry {
                            Some(entry) => {
                                for &env_site in &entry.sites {
                                    self.lex_writers
                                        .entry((env_site, *slot))
                                        .or_default()
                                        .insert(func);
                                    self.add_edge(
                                        local(*value),
                                        Ptr::LexVar(env_site, func, *slot, ctx.is_some()),
                                    );
                                    self.add_edge(local(*value), Ptr::LexVarAll(env_site, *slot));
                                    if links.inst_func(self.module, env_site) == Some(func) {
                                        self.add_edge(
                                            local(*value),
                                            Ptr::LexVarLocal(env_site, ctx, *slot),
                                        );
                                    }
                                }
                                entry.unknown || entry.sites.is_empty()
                            }
                            None => true,
                        };
                        if unknown_put {
                            self.add_edge(
                                local(*value),
                                Ptr::UnknownLexVar(func_class_id, lkey, *slot),
                            );
                            if *kind != erek_ir::LexEnvKind::Patch
                                && let Some(esc_sites) =
                                    self.ssa_escaped_env_sites_by_kind.get(&lkey).cloned()
                            {
                                for &esc_env_site in esc_sites.iter() {
                                    self.unknown_target_mutated_active
                                        .insert((esc_env_site, *slot));
                                    self.add_edge(
                                        local(*value),
                                        Ptr::LexVarAll(esc_env_site, *slot),
                                    );
                                    self.add_fact(
                                        Ptr::LexVarAll(esc_env_site, *slot),
                                        Obj::Unknown,
                                    );
                                }
                            }
                        }
                    }
                    Op::GetLexVar {
                        level, slot, kind, ..
                    } => {
                        if let Some(r) = inst.result {
                            let lkey = LexKindKey::from(*kind);
                            let env_entry = self
                                .env_stack_at
                                .get(iid.index())
                                .and_then(|es| es.chain(*kind))
                                .and_then(|ch| ch.at_level(*level))
                                .cloned();
                            match env_entry {
                                Some(entry) => {
                                    for &env_site in &entry.sites {
                                        let owner_fn = links.inst_func(self.module, env_site);
                                        if sliced
                                            && let Some(of) = owner_fn
                                            && of != func
                                        {
                                            self.activate_sliced(
                                                func,
                                                of,
                                                PackedCtx::NONE,
                                                next_dyn_hop,
                                            );
                                        }
                                        if owner_fn == Some(func)
                                            && !self
                                                .lex_captured_mutated
                                                .contains(&(env_site, *slot))
                                        {
                                            self.add_edge(
                                                Ptr::LexVarLocal(env_site, ctx, *slot),
                                                local(r),
                                            );
                                        } else {
                                            self.add_edge(
                                                Ptr::LexVarAll(env_site, *slot),
                                                local(r),
                                            );
                                        }
                                    }
                                    if entry.unknown || entry.sites.is_empty() {
                                        self.add_edge(
                                            Ptr::UnknownLexVar(func_class_id, lkey, *slot),
                                            local(r),
                                        );
                                        self.add_fact(local(r), Obj::Unknown);
                                    }
                                }
                                None => {
                                    self.add_edge(
                                        Ptr::UnknownLexVar(func_class_id, lkey, *slot),
                                        local(r),
                                    );
                                    self.add_fact(local(r), Obj::Unknown);
                                }
                            }
                        }
                    }
                    Op::StoreModuleVar { index, value } => {
                        self.add_edge(local(*value), Ptr::ModuleVar(func_class_id, *index));
                    }
                    Op::LoadModuleVar { index, kind } => {
                        if let Some(r) = inst.result {
                            if kind.is_local() {
                                let slot_ref = ModuleSlotRef {
                                    class_id: func_class_id,
                                    slot: *index,
                                };
                                if sliced {
                                    for &(def_fn, _) in links.stored_values(slot_ref) {
                                        self.activate_sliced(
                                            func,
                                            def_fn,
                                            PackedCtx::NONE,
                                            next_dyn_hop,
                                        );
                                    }
                                }
                                self.add_edge(Ptr::ModuleVar(func_class_id, *index), local(r));
                                if !links.has_multi_record_esm()
                                    || links.stored_values(slot_ref).is_empty()
                                {
                                    self.add_fact(local(r), Obj::Unknown);
                                }
                            } else if let Some(target) = links.external_load(func_class_id, *index)
                            {
                                for &slot_ref in &target.slots {
                                    if sliced {
                                        for &(def_fn, _) in links.stored_values(slot_ref) {
                                            self.activate_sliced(
                                                func,
                                                def_fn,
                                                PackedCtx::NONE,
                                                next_dyn_hop,
                                            );
                                        }
                                    }
                                    self.add_edge(
                                        Ptr::ModuleVar(slot_ref.class_id, slot_ref.slot),
                                        local(r),
                                    );
                                }
                                for &ns_cid in &target.namespace_classes {
                                    let ns_obj = self.materialize_module_ns(
                                        func,
                                        ns_cid,
                                        sliced,
                                        next_dyn_hop,
                                    );
                                    self.add_fact(local(r), ns_obj);
                                }
                                let any_empty = target
                                    .slots
                                    .iter()
                                    .any(|&sr| links.stored_values(sr).is_empty());
                                if target.unresolved_external
                                    || (target.slots.is_empty()
                                        && target.namespace_classes.is_empty())
                                    || any_empty
                                {
                                    self.add_fact(local(r), Obj::Unknown);
                                }
                            } else {
                                self.add_fact(local(r), Obj::Unknown);
                            }
                        }
                    }
                    Op::GetModuleNamespace { index } => {
                        if let Some(r) = inst.result {
                            if let Some(target_cid) = links.namespace_target(func_class_id, *index)
                            {
                                let ns_obj = self.materialize_module_ns(
                                    func,
                                    target_cid,
                                    sliced,
                                    next_dyn_hop,
                                );
                                self.add_fact(local(r), ns_obj);
                            } else {
                                self.add_fact(local(r), Obj::Unknown);
                            }
                        }
                    }
                    Op::RequireModule { .. } => {
                        for &target_callee in base.callees_of_call_at(iid) {
                            if !sliced {
                                self.activate(target_callee, PackedCtx::NONE);
                            } else if self.is_base_slice_allowed(target_callee) {
                                self.activate_sliced(
                                    func,
                                    target_callee,
                                    PackedCtx::NONE,
                                    next_dyn_hop,
                                );
                            } else {
                                self.hop_cut_calls.insert(iid);
                            }
                        }
                        if let Some(r) = inst.result {
                            self.add_fact(local(r), Obj::Unknown);
                        }
                    }
                    Op::Await { value }
                    | Op::AwaitUncaught { value, .. }
                    | Op::SuspendGenerator { value, .. } => {
                        if let Some(r) = inst.result {
                            self.add_edge(local(*value), local(r));
                        }
                    }
                    Op::ResumeGenerator { .. } => {
                        if let Some(r) = inst.result {
                            let vals = self.coroutines.awaited_values(iid).to_vec();
                            if vals.is_empty() || self.coroutines.is_pairing_incomplete(iid) {
                                self.add_fact(local(r), Obj::Unknown);
                            }
                            for v in vals {
                                self.add_edge(local(v), local(r));
                            }
                        }
                    }
                    Op::Call {
                        callee,
                        this,
                        args,
                        kind,
                    } => {
                        if self.try_scan_reactive_call(
                            func,
                            iid,
                            ctx,
                            args,
                            *kind,
                            inst.result,
                            sliced,
                            next_dyn_hop,
                        ) {
                            continue;
                        }
                        if !self.object_assign_shadowed
                            && matches!(kind, CallKind::Direct | CallKind::Dynamic)
                            && is_object_assign_callee(self.module, *callee)
                        {
                            if let Some(&dst) = args.first() {
                                if let Some(r) = inst.result {
                                    self.add_edge(local(dst), local(r));
                                }
                                let srcs: Vec<ValueId> = args[1..].to_vec();
                                for src in srcs {
                                    self.register(
                                        local(dst),
                                        Handler::EscapeSrcIfOpenDst {
                                            src_ptr: local(src),
                                        },
                                    );
                                    self.register(
                                        local(src),
                                        Handler::CopyProps {
                                            dst_base: local(dst),
                                            excl_idx: 0,
                                            invoke_accessors: true,
                                        },
                                    );
                                }
                            }
                            continue;
                        }
                        if self.is_unshadowed_pure_primitive_call(*callee, *kind, args.len()) {
                            continue;
                        }
                        if self.try_scan_unshadowed_json_stringify(iid, ctx, *callee, *kind, args) {
                            continue;
                        }
                        if matches!(kind, CallKind::Direct | CallKind::Dynamic) {
                            self.scan_cand_local_storage_call(func, iid, ctx, next_dyn_hop);
                        }

                        // Wire enclosing constructor `this` into `super(...)` result
                        // immediately so external/bodiless base classes (reactive component,
                        // lifecycle component, …) preserve `constructed_instance` (`#98`).
                        if is_super_call_kind(*kind) {
                            if let Some(r) = inst.result {
                                let super_this = this
                                    .or_else(|| {
                                        (*kind == CallKind::SuperForwardAllArgs)
                                            .then(|| args.first().copied())
                                            .flatten()
                                    })
                                    .or_else(|| {
                                        let slots = frame_slots_of(self.module, func)?;
                                        let this_idx = slots.this_index()?;
                                        func_params.get(this_idx).copied()
                                    });
                                if let Some(tv) = super_this {
                                    self.add_edge(local(tv), local(r));
                                }
                            }
                            if self.sdk_view_super_ctors.contains(&func)
                                && base.callees_of_call_at(iid).iter().all(|&t| t == func)
                                && let Some(&pl_val) = args.get(4)
                            {
                                self.materialize_const_callable(pl_val, iid, ctx);
                                self.register(
                                    local(pl_val),
                                    Handler::ReactiveCall(
                                        super::reactive::ReactiveCallHandler::InvokeViewParamsLambda {
                                            call_site: iid,
                                            caller_ctx: ctx,
                                        },
                                    ),
                                );
                            }
                        }

                        let callee_val = *callee;
                        if let Some(ValueDef::Const(mcid)) =
                            self.module.value(callee_val).map(|v| v.def)
                            && let Some(Const::MethodRef { func: mfid, .. }) =
                                self.module.consts.get(mcid)
                        {
                            self.add_fact(
                                local(callee_val),
                                Obj::Site {
                                    site: iid,
                                    ctx,
                                    callable: PackedFunc::some(*mfid),
                                    keyed: false,
                                },
                            );
                        }
                        let spread_kind = matches!(
                            kind,
                            CallKind::Apply | CallKind::SuperSpread | CallKind::NewSpread
                        );
                        if is_harness && sliced {
                            let has_non_const_arg = *kind != CallKind::New
                                && args.iter().any(|&a| !is_load_const(self.module, a));
                            let has_active_this = this
                                .is_some_and(|t| active_harness_receivers.contains(&t))
                                || inst
                                    .result
                                    .is_some_and(|r| active_harness_receivers.contains(&r));
                            let base_callees = base.callees_of_call_at(iid);
                            let any_kept = base_callees.is_empty()
                                || has_non_const_arg
                                || has_active_this
                                || self
                                    .root_keep
                                    .as_ref()
                                    .is_some_and(|rk| base_callees.iter().any(|c| rk.contains(c)));
                            if any_kept {
                                self.scanned_calls.push((iid, ctx));
                                self.untainted_calls.push((iid, ctx));
                                if spread_kind && let Some(&arr_val) = args.first() {
                                    let spread_ptr = Ptr::SpreadElem(iid, ctx);
                                    self.load_results.push(spread_ptr);
                                    self.register(
                                        local(arr_val),
                                        Handler::Load {
                                            result: spread_ptr,
                                            read: Read::Index,
                                        },
                                    );
                                }
                                self.register(
                                    local(callee_val),
                                    Handler::Call {
                                        call: iid,
                                        caller_ctx: ctx,
                                    },
                                );
                                for &target_callee in base_callees {
                                    let keep_target = has_non_const_arg
                                        || has_active_this
                                        || self
                                            .root_keep
                                            .as_ref()
                                            .is_some_and(|rk| rk.contains(&target_callee));
                                    if keep_target {
                                        let _ = self.try_record_dyn_hop(target_callee, 1);
                                        self.wire_call(iid, ctx, target_callee);
                                    }
                                }
                                self.drain_fires();
                            }
                        } else {
                            self.scanned_calls.push((iid, ctx));
                            self.untainted_calls.push((iid, ctx));
                            if spread_kind && let Some(&arr_val) = args.first() {
                                let spread_ptr = Ptr::SpreadElem(iid, ctx);
                                self.load_results.push(spread_ptr);
                                self.register(
                                    local(arr_val),
                                    Handler::Load {
                                        result: spread_ptr,
                                        read: Read::Index,
                                    },
                                );
                            }
                            self.register(
                                local(callee_val),
                                Handler::Call {
                                    call: iid,
                                    caller_ctx: ctx,
                                },
                            );
                            if sliced || is_harness || is_super_call_kind(*kind) {
                                for &target_callee in base.callees_of_call_at(iid) {
                                    if !sliced || self.is_base_slice_allowed(target_callee) {
                                        self.wire_call(iid, ctx, target_callee);
                                    } else {
                                        self.hop_cut_calls.insert(iid);
                                    }
                                }
                                self.drain_fires();
                            }
                        }
                    }
                    Op::Return { value: Some(rv) } => {
                        self.scan_ctor_custom_return(func, ctx, *rv, &func_params, &func_block_set);
                    }
                    _ => {
                        if let Some(r) = inst.result
                            && !is_pure_primitive_op(self.module, &inst.op)
                        {
                            self.add_fact(local(r), Obj::Unknown);
                        }
                    }
                }
            }
        }
    }
}
