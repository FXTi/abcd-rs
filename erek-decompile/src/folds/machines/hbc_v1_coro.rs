//! Hermes V1 (`v98`–`v99`) structured coroutine (`function*` / `async function`)
//! state-machine desugaring.
//!
//! Hermes V1 lowers generators via `LowerGeneratorFunction` into an outer
//! wrapper calling `__erek_hbc_create_generator(step_closure)` and an inner
//! `(action, value)` state-machine closure dispatching over `(exec_state,
//! inner_state)`. `async` functions wrap such a generator with
//! `__erek_hbc_spawn_async(gen_fn, coerced_this, arguments)`.
//!
//! This pass performs an **all-or-nothing** per-function reconstruction over
//! a prepared [`PreparedFunc`] batch:
//! - Clean sequential `step_closure` state machines fold into `function*`
//!   (`yield`) or, when exclusively paired with `__erek_hbc_spawn_async`,
//!   directly into `async function` (`await`).
//! - Complex CFGs (internal `try`/`catch`/`finally` retry loops, cross-state
//!   back-edges, `yield*` delegation loops, or unexpected state-slot accesses)
//!   bail cleanly and keep the executable structured step function untouched.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use erek_ir::op::CallKind;
use erek_ir::{FuncId, FunctionKind, Module, ValueId};

use crate::consts::sym_str;
use crate::emit::PreparedFunc;
use crate::expr::{Expr, Lit, ObjEntry};
use crate::folds::{expr_children, leaf_exprs, stmt_uses_name};
use crate::recover::Stmt;
use crate::structure::{Leaf, SNode, SwitchCase};

/// Desugar clean Hermes V1 generator and `async` state-machine wrappers across
/// `batch` in deterministic [`FuncId`] order (`N20`).
pub(crate) fn desugar_hbc_v1_coroutines(
    module: &Module,
    batch: &mut BTreeMap<FuncId, PreparedFunc>,
) {
    if batch.len() < 2 {
        return;
    }
    let mut create_gen_helpers: BTreeSet<FuncId> = BTreeSet::new();
    let mut spawn_async_helpers: BTreeSet<FuncId> = BTreeSet::new();
    for (fi, fd) in module.functions.iter().enumerate() {
        let fid = FuncId::new(fi as u32);
        let name = sym_str(module, fd.name);
        if name == "__erek_hbc_create_generator" {
            create_gen_helpers.insert(fid);
        } else if name == "__erek_hbc_spawn_async" {
            spawn_async_helpers.insert(fid);
        }
    }
    if create_gen_helpers.is_empty() {
        return;
    }

    // 1. Identify all candidate V1 generator wrappers in deterministic FuncId order.
    let mut gen_wrappers: BTreeMap<FuncId, GenWrapperMatch> = BTreeMap::new();
    for (&fid, prep) in batch.iter() {
        if let Some(gw) = match_gen_wrapper(prep, &create_gen_helpers) {
            gen_wrappers.insert(fid, gw);
        }
    }
    if gen_wrappers.is_empty() {
        return;
    }

    // 2. Pair `__erek_hbc_spawn_async` wrappers with exclusively-owned generator wrappers.
    let slot_bindings = collect_closure_slot_bindings(batch, &gen_wrappers);
    let mut async_pairs: BTreeMap<FuncId, AsyncWrapperMatch> = BTreeMap::new();
    let mut claimed_gens: BTreeSet<FuncId> = BTreeSet::new();
    if !spawn_async_helpers.is_empty() {
        for (&fid, prep) in batch.iter() {
            if gen_wrappers.contains_key(&fid) {
                continue;
            }
            if let Some(aw) = match_async_wrapper(
                fid,
                prep,
                batch,
                &spawn_async_helpers,
                &gen_wrappers,
                &slot_bindings,
            ) && !claimed_gens.contains(&aw.gen_fid)
            {
                claimed_gens.insert(aw.gen_fid);
                async_pairs.insert(fid, aw);
            }
        }
    }

    let mut kind_updates: BTreeMap<FuncId, FunctionKind> = BTreeMap::new();
    let mut dead_parent_slots: BTreeSet<(FuncId, String)> = BTreeSet::new();

    // 3a. Attempt all-or-nothing `async function` desugaring on paired wrappers.
    let mut unclaim_gens: Vec<FuncId> = Vec::new();
    for (&async_fid, aw) in &async_pairs {
        let Some(gw) = gen_wrappers.get(&aw.gen_fid) else {
            unclaim_gens.push(aw.gen_fid);
            continue;
        };
        let Some(step_prep) = batch.get(&gw.step_fid) else {
            unclaim_gens.push(aw.gen_fid);
            continue;
        };
        let Some(desugared) = desugar_step_body(gw, step_prep, true, batch) else {
            // Leave `gen_fid` unclaimed so standalone `function*` desugaring may
            // still try if applicable (though if `step_fid` bailed here it will
            // cleanly bail there too, keeping the executable fallback).
            unclaim_gens.push(aw.gen_fid);
            continue;
        };
        let Some(gen_prep) = batch.get(&aw.gen_fid).cloned() else {
            continue;
        };

        let mut combined_body: Vec<SNode> = Vec::new();
        let mut prologue = desugared.kept_prologue;
        let uses_this_capture = prologue.iter().any(|l| match l {
            Leaf::Decl {
                name,
                value: Some(Expr::Ident(id)),
                ..
            } if id == "this" => body_or_children_use_name(&desugared.body, name, batch),
            Leaf::Raw(Stmt::LexStore {
                name,
                value: Expr::Ident(id),
                ..
            }) if id == "this" => body_or_children_use_name(&desugared.body, name, batch),
            _ => false,
        });
        let Some(async_prep) = batch.get_mut(&async_fid) else {
            continue;
        };
        if uses_this_capture {
            combined_body.extend(aw.this_preamble.clone());
            for l in &mut prologue {
                match l {
                    Leaf::Decl { value: Some(v), .. }
                    | Leaf::Raw(Stmt::LexStore { value: v, .. }) => {
                        if matches!(v, Expr::Ident(id) if id == "this") {
                            *v = aw.this_arg.clone();
                        }
                    }
                    _ => {}
                }
            }
        } else {
            prologue.retain(|l| {
                !matches!(
                    l,
                    Leaf::Decl {
                        value: Some(Expr::Ident(id)),
                        ..
                    } | Leaf::Raw(Stmt::LexStore {
                        value: Expr::Ident(id),
                        ..
                    }) if id == "this"
                )
            });
        }
        prepend_leaves_to_body(&mut prologue, &desugared.body, &mut combined_body);

        let candidate_params = if async_prep.rf.params.len() <= async_prep.rf.hidden_params
            && gen_prep.rf.params.len() > gen_prep.rf.hidden_params
        {
            (&gen_prep.rf.params, gen_prep.rf.hidden_params)
        } else {
            (&async_prep.rf.params, async_prep.rf.hidden_params)
        };
        if has_top_scope_decl_collision(&combined_body, candidate_params.0, candidate_params.1) {
            unclaim_gens.push(aw.gen_fid);
            continue;
        }

        if async_prep.rf.params.len() <= async_prep.rf.hidden_params
            && gen_prep.rf.params.len() > gen_prep.rf.hidden_params
        {
            async_prep.rf.params = gen_prep.rf.params;
            async_prep.rf.hidden_params = gen_prep.rf.hidden_params;
        }
        let target_async_kind = if async_prep.rf.kind == FunctionKind::Arrow {
            FunctionKind::AsyncArrow
        } else {
            FunctionKind::Async
        };
        async_prep.rf.kind = target_async_kind;
        async_prep.body = combined_body;
        async_prep.fold_stats.async_machine_sites += 1;
        kind_updates.insert(async_fid, target_async_kind);
        if let Some((parent_fid, ref slot_name)) = aw.parent_slot {
            dead_parent_slots.insert((parent_fid, slot_name.clone()));
        }
    }
    for g in unclaim_gens {
        claimed_gens.remove(&g);
    }

    // 3b. Attempt all-or-nothing `function*` desugaring on standalone generator wrappers.
    let gen_fids: Vec<FuncId> = gen_wrappers.keys().copied().collect();
    for gen_fid in gen_fids {
        if claimed_gens.contains(&gen_fid) {
            continue;
        }
        let Some(gw) = gen_wrappers.get(&gen_fid) else {
            continue;
        };
        let Some(step_prep) = batch.get(&gw.step_fid) else {
            continue;
        };
        let Some(mut desugared) = desugar_step_body(gw, step_prep, false, batch) else {
            continue;
        };
        desugared.kept_prologue.retain(|l| match l {
            Leaf::Decl {
                name,
                value: Some(Expr::Ident(id)),
                ..
            }
            | Leaf::Raw(Stmt::LexStore {
                name,
                value: Expr::Ident(id),
                ..
            }) if id == "this" => body_or_children_use_name(&desugared.body, name, batch),
            _ => true,
        });
        let Some(gen_prep) = batch.get_mut(&gen_fid) else {
            continue;
        };
        let mut new_body = Vec::new();
        prepend_leaves_to_body(&mut desugared.kept_prologue, &desugared.body, &mut new_body);
        if has_top_scope_decl_collision(&new_body, &gen_prep.rf.params, gen_prep.rf.hidden_params) {
            continue;
        }
        gen_prep.rf.kind = FunctionKind::Generator;
        gen_prep.body = new_body;
        gen_prep.fold_stats.gen_driver_sites += 1;
        kind_updates.insert(gen_fid, FunctionKind::Generator);
    }

    if kind_updates.is_empty() && dead_parent_slots.is_empty() {
        return;
    }

    // 4. Propagate updated `FunctionKind` to inline `Expr::Closure` sites and prune
    //    dead backing-generator slot declarations consumed by `async` folding.
    for (&fid, prep) in batch.iter_mut() {
        if !dead_parent_slots.is_empty() {
            prune_dead_closure_slots(fid, &mut prep.body, &dead_parent_slots);
        }
        if !kind_updates.is_empty() {
            update_closure_kinds_in_nodes(&mut prep.body, &kind_updates);
        }
    }
}

#[derive(Clone, Debug)]
struct GenWrapperMatch {
    step_fid: FuncId,
    kept_prologue: Vec<Leaf>,
    zero_inits: Vec<(String, Leaf)>,
}

#[derive(Clone, Debug)]
struct AsyncWrapperMatch {
    gen_fid: FuncId,
    this_preamble: Vec<SNode>,
    this_arg: Expr,
    parent_slot: Option<(FuncId, String)>,
}

struct DesugaredCoro {
    kept_prologue: Vec<Leaf>,
    body: Vec<SNode>,
}

struct ParsedState {
    recv_slot: Option<String>,
    recv_tmp: Option<(String, ValueId)>,
    user_nodes: Vec<SNode>,
    transition_expr: Expr,
}

fn trim_trailing_unreachable_nodes(mut nodes: &[SNode]) -> &[SNode] {
    while let Some((SNode::Stmts(leaves), head)) = nodes.split_last() {
        if leaves
            .iter()
            .all(|l| matches!(l, Leaf::Raw(Stmt::Unreachable | Stmt::ScopePop)))
        {
            nodes = head;
        } else {
            break;
        }
    }
    nodes
}

fn match_gen_wrapper(
    prep: &PreparedFunc,
    create_gen_helpers: &BTreeSet<FuncId>,
) -> Option<GenWrapperMatch> {
    if prep.rf.kind != FunctionKind::Function {
        return None;
    }
    let [SNode::Stmts(leaves)] = trim_trailing_unreachable_nodes(&prep.body) else {
        return None;
    };
    let (call_expr, prefix_end) = match_trailing_return_call(leaves)?;
    let step_fid = match_create_gen_call(call_expr, create_gen_helpers)?;

    let mut kept_prologue = Vec::new();
    let mut zero_inits = Vec::new();
    for leaf in &leaves[..prefix_end] {
        match leaf {
            Leaf::Raw(Stmt::ScopePush { .. } | Stmt::ScopePop) => {}
            Leaf::Raw(Stmt::Elided { .. }) => kept_prologue.push(leaf.clone()),
            Leaf::Decl {
                name,
                mutable: true,
                value: Some(val),
            } => {
                if is_num_lit(val, 0.0) {
                    zero_inits.push((name.clone(), leaf.clone()));
                } else if is_wrapper_capture_expr(val) {
                    kept_prologue.push(leaf.clone());
                } else {
                    return None;
                }
            }
            Leaf::Raw(Stmt::LexStore { name, value, .. }) => {
                if is_num_lit(value, 0.0) {
                    zero_inits.push((name.clone(), leaf.clone()));
                } else if is_wrapper_capture_expr(value) {
                    kept_prologue.push(leaf.clone());
                } else {
                    return None;
                }
            }
            _ => return None,
        }
    }
    Some(GenWrapperMatch {
        step_fid,
        kept_prologue,
        zero_inits,
    })
}

fn is_wrapper_capture_expr(e: &Expr) -> bool {
    matches!(
        e,
        Expr::Ident(_) | Expr::Temp { .. } | Expr::Lit(_) | Expr::Arguments | Expr::NewTarget
    )
}

fn match_trailing_return_call(leaves: &[Leaf]) -> Option<(&Expr, usize)> {
    let mut end = leaves.len();
    while end > 0 && matches!(leaves[end - 1], Leaf::Raw(Stmt::Unreachable)) {
        end -= 1;
    }
    if end == 0 {
        return None;
    }
    match &leaves[end - 1] {
        Leaf::Raw(Stmt::Return(Some(ret_val))) => {
            if matches!(ret_val, Expr::Call { .. }) {
                return Some((ret_val, end - 1));
            }
            let ret_name = ident_or_temp_name(ret_val)?;
            if end >= 2
                && let Leaf::Raw(Stmt::Declare { name, value, .. }) = &leaves[end - 2]
                && name == ret_name
                && matches!(value, Expr::Call { .. })
            {
                return Some((value, end - 2));
            }
            None
        }
        _ => None,
    }
}

fn match_create_gen_call(
    call_expr: &Expr,
    create_gen_helpers: &BTreeSet<FuncId>,
) -> Option<FuncId> {
    let Expr::Call {
        callee,
        this: None,
        args,
        kind: CallKind::Direct | CallKind::Dynamic,
    } = call_expr
    else {
        return None;
    };
    let Expr::Closure {
        body: helper_fid, ..
    } = callee.as_ref()
    else {
        return None;
    };
    if !create_gen_helpers.contains(helper_fid) {
        return None;
    }
    let [Expr::Closure { body: step_fid, .. }] = args.as_slice() else {
        return None;
    };
    Some(*step_fid)
}

/// Map `slot_name -> (owner_func_id, gen_fid)` for slots assigned a single
/// `Expr::Closure { body: gen_fid }` and read exactly once across `batch`.
fn collect_closure_slot_bindings(
    batch: &BTreeMap<FuncId, PreparedFunc>,
    gen_wrappers: &BTreeMap<FuncId, GenWrapperMatch>,
) -> BTreeMap<String, (FuncId, FuncId)> {
    let mut candidates: BTreeMap<String, Option<(FuncId, FuncId)>> = BTreeMap::new();
    let mut read_counts: BTreeMap<String, usize> = BTreeMap::new();

    for (&owner_fid, prep) in batch {
        let mut stack: Vec<&[SNode]> = vec![&prep.body];
        while let Some(slice) = stack.pop() {
            for node in slice {
                match node {
                    SNode::Stmts(leaves) => {
                        for leaf in leaves {
                            match leaf {
                                Leaf::Decl {
                                    name,
                                    value: Some(Expr::Closure { body: cfid, .. }),
                                    ..
                                }
                                | Leaf::Assign {
                                    target: name,
                                    value: Expr::Closure { body: cfid, .. },
                                }
                                | Leaf::Raw(Stmt::LexStore {
                                    name,
                                    value: Expr::Closure { body: cfid, .. },
                                    ..
                                }) if gen_wrappers.contains_key(cfid) => {
                                    candidates
                                        .entry(name.clone())
                                        .and_modify(|e| *e = None)
                                        .or_insert(Some((owner_fid, *cfid)));
                                    continue;
                                }
                                Leaf::Decl { name, value, .. } => {
                                    candidates.insert(name.clone(), None);
                                    if let Some(v) = value {
                                        count_ident_reads_in_expr(v, &mut read_counts);
                                    }
                                }
                                Leaf::Assign {
                                    target: name,
                                    value,
                                }
                                | Leaf::Raw(Stmt::LexStore { name, value, .. }) => {
                                    candidates.insert(name.clone(), None);
                                    count_ident_reads_in_expr(value, &mut read_counts);
                                }
                                _ => {
                                    for e in leaf_exprs(leaf) {
                                        count_ident_reads_in_expr(e, &mut read_counts);
                                    }
                                }
                            }
                        }
                    }
                    SNode::If {
                        cond,
                        then,
                        otherwise,
                    } => {
                        count_ident_reads_in_expr(cond, &mut read_counts);
                        stack.push(otherwise);
                        stack.push(then);
                    }
                    SNode::While { cond, body, .. } => {
                        if let Some(c) = cond {
                            count_ident_reads_in_expr(c, &mut read_counts);
                        }
                        stack.push(body);
                    }
                    SNode::DoWhile { body, cond, .. } => {
                        count_ident_reads_in_expr(cond, &mut read_counts);
                        stack.push(body);
                    }
                    SNode::ForOf { iter, body, .. } => {
                        count_ident_reads_in_expr(iter, &mut read_counts);
                        stack.push(body);
                    }
                    SNode::ForIn { obj, body, .. } => {
                        count_ident_reads_in_expr(obj, &mut read_counts);
                        stack.push(body);
                    }
                    SNode::Block(b) | SNode::Labeled { body: b, .. } => stack.push(b),
                    SNode::Try {
                        body,
                        catches,
                        finally,
                        ..
                    } => {
                        if let Some(f) = finally {
                            stack.push(f);
                        }
                        for c in catches {
                            stack.push(&c.body);
                        }
                        stack.push(body);
                    }
                    SNode::Switch { disc, cases } => {
                        count_ident_reads_in_expr(disc, &mut read_counts);
                        for c in cases {
                            for t in &c.tests {
                                count_ident_reads_in_expr(t, &mut read_counts);
                            }
                            stack.push(&c.body);
                        }
                    }
                    SNode::Break { .. } | SNode::Continue { .. } | SNode::Honest(_) => {}
                }
            }
        }
    }

    let mut out = BTreeMap::new();
    for (slot, entry) in candidates {
        if let Some(pair) = entry
            && read_counts.get(&slot).copied() == Some(1)
        {
            out.insert(slot, pair);
        }
    }
    out
}

fn count_ident_reads_in_expr(root: &Expr, counts: &mut BTreeMap<String, usize>) {
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        if let Expr::Ident(n) | Expr::Temp { name: n, .. } = cur {
            *counts.entry(n.clone()).or_insert(0) += 1;
        }
        stack.extend(expr_children(cur));
    }
}

fn match_async_wrapper(
    _async_fid: FuncId,
    prep: &PreparedFunc,
    _batch: &BTreeMap<FuncId, PreparedFunc>,
    spawn_async_helpers: &BTreeSet<FuncId>,
    gen_wrappers: &BTreeMap<FuncId, GenWrapperMatch>,
    slot_bindings: &BTreeMap<String, (FuncId, FuncId)>,
) -> Option<AsyncWrapperMatch> {
    if !matches!(prep.rf.kind, FunctionKind::Function | FunctionKind::Arrow) {
        return None;
    }
    let trimmed_body = trim_trailing_unreachable_nodes(&prep.body);
    if trimmed_body.is_empty() {
        return None;
    }
    let SNode::Stmts(tail_leaves) = trimmed_body.last()? else {
        return None;
    };
    let (call_expr, prefix_end) = match_trailing_return_call(tail_leaves)?;
    let Expr::Call {
        callee,
        this: None,
        args,
        kind: CallKind::Direct | CallKind::Dynamic,
    } = call_expr
    else {
        return None;
    };
    let Expr::Closure {
        body: spawn_fid, ..
    } = callee.as_ref()
    else {
        return None;
    };
    if !spawn_async_helpers.contains(spawn_fid) {
        return None;
    }
    let [gen_arg, this_arg, Expr::Arguments] = args.as_slice() else {
        return None;
    };
    let (gen_fid, parent_slot) = match gen_arg {
        Expr::Closure { body, .. } if gen_wrappers.contains_key(body) => (*body, None),
        Expr::Ident(s) | Expr::Temp { name: s, .. } => {
            let &(pfid, gfid) = slot_bindings.get(s)?;
            (gfid, Some((pfid, s.clone())))
        }
        _ => return None,
    };

    // Validate that all preamble nodes/leaves in `async_fid` are strictly the
    // compiler-emitted sloppy/strict `this` coercion preamble.
    let mut this_preamble: Vec<SNode> = Vec::new();
    for n in &trimmed_body[..trimmed_body.len() - 1] {
        if !is_safe_this_preamble_node(n) {
            return None;
        }
        this_preamble.push(n.clone());
    }
    let mut kept_tail_pre = Vec::new();
    for leaf in &tail_leaves[..prefix_end] {
        if !is_safe_this_preamble_leaf(leaf) {
            return None;
        }
        if !matches!(leaf, Leaf::Raw(Stmt::ScopePush { .. } | Stmt::ScopePop)) {
            kept_tail_pre.push(leaf.clone());
        }
    }
    if !kept_tail_pre.is_empty() {
        this_preamble.push(SNode::Stmts(kept_tail_pre));
    }

    Some(AsyncWrapperMatch {
        gen_fid,
        this_preamble,
        this_arg: this_arg.clone(),
        parent_slot,
    })
}

fn is_safe_this_preamble_node(node: &SNode) -> bool {
    let mut stack: Vec<&SNode> = vec![node];
    while let Some(cur) = stack.pop() {
        match cur {
            SNode::Stmts(leaves) => {
                if !leaves.iter().all(is_safe_this_preamble_leaf) {
                    return false;
                }
            }
            SNode::If {
                cond,
                then,
                otherwise,
            } => {
                if !is_safe_this_preamble_expr(cond) {
                    return false;
                }
                stack.extend(otherwise.iter());
                stack.extend(then.iter());
            }
            _ => return false,
        }
    }
    true
}

fn is_safe_this_preamble_leaf(leaf: &Leaf) -> bool {
    match leaf {
        Leaf::Raw(Stmt::ScopePush { .. } | Stmt::ScopePop | Stmt::PhiDecl { .. }) => true,
        Leaf::Raw(Stmt::Declare { value, .. } | Stmt::PhiAssign { value, .. }) => {
            is_safe_this_preamble_expr(value)
        }
        _ => false,
    }
}

fn is_safe_this_preamble_expr(root: &Expr) -> bool {
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        match cur {
            Expr::Lit(_) | Expr::Ident(_) | Expr::Temp { .. } | Expr::GlobalThis => {}
            Expr::Compare { left, right, .. } => {
                stack.push(left);
                stack.push(right);
            }
            Expr::Unary { operand, .. } => stack.push(operand),
            Expr::Call {
                callee,
                this: None,
                args,
                kind: CallKind::Direct | CallKind::Dynamic,
            } if args.len() == 1
                && ident_or_temp_name(callee)
                    .is_some_and(|n| n == "Object" || n.starts_with("Object$")) =>
            {
                stack.push(&args[0]);
            }
            _ => return false,
        }
    }
    true
}

fn desugar_step_body(
    gw: &GenWrapperMatch,
    step_prep: &PreparedFunc,
    is_async: bool,
    batch: &BTreeMap<FuncId, PreparedFunc>,
) -> Option<DesugaredCoro> {
    let vis_params =
        &step_prep.rf.params[step_prep.rf.hidden_params.min(step_prep.rf.params.len())..];
    let trimmed_step = trim_trailing_unreachable_nodes(&step_prep.body);
    let (hdr_leaves, exec_disc, exec_cases) = match trimmed_step {
        [SNode::Stmts(hl), SNode::Switch { disc, cases }] => {
            (hl.as_slice(), disc, cases.as_slice())
        }
        [SNode::Switch { disc, cases }] => (&[][..], disc, cases.as_slice()),
        _ => return None,
    };

    // 1. Parse `(act_var, val_var)` from formal parameters (`vis_params[0..2]`)
    //    and/or `arguments[0]` / `arguments[1]` in `hdr_leaves`.
    let mut act_var: Option<String> = vis_params.first().cloned();
    let mut val_var: Option<String> = vis_params.get(1).cloned();
    let mut exec_disc_alias: Option<(String, String)> = None;
    for l in hdr_leaves {
        match l {
            Leaf::Raw(Stmt::ScopePush { .. } | Stmt::ScopePop | Stmt::Elided { .. }) => {}
            Leaf::Raw(Stmt::Declare { name, value, .. }) => {
                if let Some(idx) = match_arguments_index(value) {
                    if idx == 0 && act_var.is_none() {
                        act_var = Some(name.clone());
                    } else if idx == 1 && val_var.is_none() {
                        val_var = Some(name.clone());
                    } else {
                        return None;
                    }
                } else if let Expr::Ident(src) = value {
                    exec_disc_alias = Some((name.clone(), src.clone()));
                } else {
                    return None;
                }
            }
            _ => return None,
        }
    }
    let act_var = act_var?;
    let raw_exec_name = ident_or_temp_name(exec_disc)?;
    let exec_state = match &exec_disc_alias {
        Some((alias, src)) if alias == raw_exec_name => src.clone(),
        None => raw_exec_name.to_string(),
        _ => return None,
    };
    if !gw.zero_inits.iter().any(|(n, _)| n == &exec_state) {
        return None;
    }

    // 2. Match outer `exec_state` switch (`case 2`, `case 3`, `default` with single `Try`).
    let (try_body, catches) = match_outer_exec_switch(exec_cases, &exec_state)?;
    let [catch0] = catches else {
        return None;
    };
    let err_slot = match_plain_rethrow_catch(catch0, &exec_state)?;

    // 3. Extract `(inner_state, raw_states)` from `try_body`.
    let (inner_state, raw_states) = extract_inner_states(try_body, &exec_state, &gw.zero_inits)?;
    if raw_states.is_empty() {
        return None;
    }

    // 4. Parse every state `0 .. K - 1`.
    let k_len = raw_states.len();
    let mut parsed_states: Vec<ParsedState> = Vec::with_capacity(k_len);
    let mut private_slots: HashSet<String> = HashSet::new();
    for p in vis_params {
        private_slots.insert(p.clone());
    }
    private_slots.insert(exec_state.clone());
    private_slots.insert(act_var.clone());
    if let Some(ref vv) = val_var {
        private_slots.insert(vv.clone());
    }
    if let Some((alias, _)) = exec_disc_alias {
        private_slots.insert(alias);
    }
    if let Some(ref inner) = inner_state {
        private_slots.insert(inner.clone());
    }
    if let Some(err) = err_slot {
        private_slots.insert(err);
    }

    for (k, state_nodes) in raw_states.iter().enumerate() {
        let is_last = k + 1 == k_len;
        let ps = parse_single_state(
            state_nodes,
            k,
            is_last,
            &act_var,
            val_var.as_deref(),
            &exec_state,
            inner_state.as_deref(),
            &mut private_slots,
        )?;
        parsed_states.push(ps);
    }

    // State 0's entry `recv_tmp` must not be read (initial `.next()` carries no yield input).
    if let Some((ref r0_tmp, _)) = parsed_states[0].recv_tmp {
        private_slots.insert(r0_tmp.clone());
    }

    // 5. Stitch `parsed_states` into sequential JS statements!
    let mut out_nodes: Vec<SNode> = Vec::new();
    for k in 0..k_len {
        append_nodes_coalescing(&mut out_nodes, &parsed_states[k].user_nodes);
        let expr = parsed_states[k].transition_expr.clone();
        if k + 1 < k_len {
            let susp = if is_async {
                Expr::Await {
                    value: Box::new(expr),
                    uncaught: false,
                }
            } else {
                Expr::Yield {
                    value: Box::new(expr),
                }
            };
            let next_recv_tmp = parsed_states[k + 1].recv_tmp.clone();
            let next_recv_slot = parsed_states[k + 1].recv_slot.clone();
            let tmp_used = next_recv_tmp
                .as_ref()
                .is_some_and(|(tname, _)| states_use_name(&parsed_states[k + 1..], tname));
            let slot_used = next_recv_slot
                .as_ref()
                .is_some_and(|sname| states_use_name(&parsed_states[k + 1..], sname));
            let susp_leaf = match (tmp_used, slot_used, next_recv_tmp, next_recv_slot) {
                (true, false, Some((tname, vid)), _) => {
                    vec![Leaf::Raw(Stmt::Declare {
                        name: tname,
                        mutable: false,
                        value: susp,
                        value_id: vid,
                    })]
                }
                (false, true, _, Some(sname)) => {
                    vec![Leaf::Assign {
                        target: sname,
                        value: susp,
                    }]
                }
                (true, true, Some((tname, vid)), Some(sname)) => {
                    vec![
                        Leaf::Assign {
                            target: sname.clone(),
                            value: susp,
                        },
                        Leaf::Raw(Stmt::Declare {
                            name: tname,
                            mutable: false,
                            value: Expr::Ident(sname),
                            value_id: vid,
                        }),
                    ]
                }
                _ => vec![Leaf::Raw(Stmt::Expr(susp))],
            };
            push_leaves_to_nodes(&mut out_nodes, susp_leaf);
        } else {
            let ret_stmt = if matches!(expr, Expr::Lit(Lit::Undefined)) {
                Stmt::Return(None)
            } else {
                Stmt::Return(Some(expr))
            };
            push_leaves_to_nodes(&mut out_nodes, vec![Leaf::Raw(ret_stmt)]);
        }
    }

    // Track `recv_slot` names that were not materialized into `out_nodes` as private
    // so we verify zero stray references remain!
    for ps in &parsed_states {
        if let Some(ref rs) = ps.recv_slot
            && !nodes_define_assign_target(&out_nodes, rs)
        {
            private_slots.insert(rs.clone());
        }
    }

    // 6. Final soundness check: zero references to `private_slots` and zero
    //    `Expr::Arguments` inside `out_nodes`!
    if nodes_violate_coro_isolation(&out_nodes, &private_slots) {
        return None;
    }

    // 7. Keep only `zero_inits` that are genuinely referenced by `out_nodes` (or
    //    nested child closures), dropping unused state-machine slots (`exec_state`,
    //    `inner_state`, `try_state`).
    let mut kept_prologue = gw.kept_prologue.clone();
    for (zname, zleaf) in &gw.zero_inits {
        if !private_slots.contains(zname) && body_or_children_use_name(&out_nodes, zname, batch) {
            kept_prologue.push(zleaf.clone());
        }
    }

    Some(DesugaredCoro {
        kept_prologue,
        body: out_nodes,
    })
}

fn match_arguments_index(e: &Expr) -> Option<u32> {
    match e {
        Expr::PropIndex { object, index } | Expr::PropDyn { object, key: index }
            if matches!(object.as_ref(), Expr::Arguments) =>
        {
            if is_num_lit(index, 0.0) {
                Some(0)
            } else if is_num_lit(index, 1.0) {
                Some(1)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn match_outer_exec_switch<'a>(
    cases: &'a [SwitchCase],
    exec_state: &str,
) -> Option<(&'a [SNode], &'a [crate::structure::CatchClause])> {
    match cases {
        [c2, c3, def] => {
            if c2.tests.len() != 1
                || !is_num_lit(&c2.tests[0], 2.0)
                || c3.tests.len() != 1
                || !is_num_lit(&c3.tests[0], 3.0)
                || !def.tests.is_empty()
            {
                return None;
            }
            let def_trimmed = trim_trailing_unreachable_nodes(&def.body);
            let def_nodes = match def_trimmed.split_last() {
                Some((SNode::Break { label: None }, head)) => head,
                _ => def_trimmed,
            };
            let [
                SNode::Try {
                    body,
                    catches,
                    finally: None,
                    ..
                },
            ] = trim_trailing_unreachable_nodes(def_nodes)
            else {
                return None;
            };
            Some((body.as_slice(), catches.as_slice()))
        }
        [c2, def] => {
            if c2.tests.len() != 1 || !is_num_lit(&c2.tests[0], 2.0) || !def.tests.is_empty() {
                return None;
            }
            let def_trimmed = trim_trailing_unreachable_nodes(&def.body);
            let def_nodes = match def_trimmed.split_last() {
                Some((SNode::Break { label: None }, head)) => head,
                _ => def_trimmed,
            };
            let [
                SNode::If {
                    cond, otherwise, ..
                },
                SNode::Try {
                    body,
                    catches,
                    finally: None,
                    ..
                },
            ] = trim_trailing_unreachable_nodes(def_nodes)
            else {
                return None;
            };
            if !otherwise.is_empty() || !is_strict_eq_ident_num(cond, exec_state, 3.0) {
                return None;
            }
            Some((body.as_slice(), catches.as_slice()))
        }
        _ => None,
    }
}

fn match_plain_rethrow_catch(
    catch0: &crate::structure::CatchClause,
    exec_state: &str,
) -> Option<Option<String>> {
    let bind = catch0.binding.as_deref()?;
    let [SNode::Stmts(leaves)] = catch0.body.as_slice() else {
        return None;
    };
    let mut err_slot: Option<String> = None;
    let mut saw_exec_done = false;
    let mut saw_throw = false;
    for l in leaves {
        match l {
            Leaf::Raw(Stmt::Unreachable | Stmt::ScopePush { .. } | Stmt::ScopePop) => {}
            Leaf::Assign { target, value }
            | Leaf::Raw(Stmt::LexStore {
                name: target,
                value,
                ..
            }) => {
                if target == exec_state && is_num_lit(value, 3.0) {
                    saw_exec_done = true;
                } else if ident_or_temp_name(value) == Some(bind) && err_slot.is_none() {
                    err_slot = Some(target.clone());
                } else {
                    return None;
                }
            }
            Leaf::Decl {
                name,
                value: Some(value),
                ..
            } if ident_or_temp_name(value) == Some(bind) && err_slot.is_none() => {
                err_slot = Some(name.clone());
            }
            Leaf::Raw(Stmt::Throw(thrown)) => {
                let tname = ident_or_temp_name(thrown)?;
                if tname != bind && err_slot.as_deref() != Some(tname) {
                    return None;
                }
                saw_throw = true;
            }
            _ => return None,
        }
    }
    if saw_exec_done && saw_throw {
        Some(err_slot)
    } else {
        None
    }
}

fn extract_inner_states(
    try_body: &[SNode],
    exec_state: &str,
    zero_inits: &[(String, Leaf)],
) -> Option<(Option<String>, Vec<Vec<SNode>>)> {
    let trimmed_try = trim_trailing_unreachable_nodes(try_body);
    let (SNode::Stmts(first_leaves), rest) = trimmed_try.split_first()? else {
        return None;
    };
    let mut saw_exec_running = false;
    let mut inner_alias: Option<(String, String)> = None;
    let mut extra_first_leaves: Vec<Leaf> = Vec::new();
    for (idx, l) in first_leaves.iter().enumerate() {
        if !saw_exec_running {
            match l {
                Leaf::Raw(Stmt::ScopePush { .. } | Stmt::ScopePop | Stmt::Elided { .. }) => {}
                Leaf::Assign { target, value }
                | Leaf::Raw(Stmt::LexStore {
                    name: target,
                    value,
                    ..
                }) if target == exec_state && is_num_lit(value, 2.0) => {
                    saw_exec_running = true;
                }
                _ => return None,
            }
        } else {
            if rest.len() == 1
                && matches!(rest[0], SNode::Switch { .. })
                && idx + 1 == first_leaves.len()
                && let Leaf::Raw(Stmt::Declare {
                    name,
                    value: Expr::Ident(src),
                    ..
                }) = l
            {
                inner_alias = Some((name.clone(), src.clone()));
            } else {
                extra_first_leaves.push(l.clone());
            }
        }
    }
    if !saw_exec_running {
        return None;
    }

    if extra_first_leaves.is_empty()
        && let [SNode::Switch { disc, cases }] = rest
    {
        let raw_disc = ident_or_temp_name(disc)?;
        let inner_name = match &inner_alias {
            Some((alias, src)) if alias == raw_disc => src.clone(),
            None => raw_disc.to_string(),
            _ => return None,
        };
        if zero_inits.iter().any(|(n, _)| n == &inner_name) && cases.len() >= 2 {
            let mut states = Vec::with_capacity(cases.len());
            for (k, c) in cases.iter().enumerate() {
                if k + 1 < cases.len() {
                    if c.tests.len() != 1 || !is_num_lit(&c.tests[0], k as f64) {
                        return None;
                    }
                } else if !c.tests.is_empty() {
                    return None;
                }
                states.push(c.body.clone());
            }
            return Some((Some(inner_name), states));
        }
    }

    // Single-state (`0` yields/awaits): remaining nodes in `try_body` form state 0!
    if inner_alias.is_some() {
        return None;
    }
    let mut single = Vec::new();
    if !extra_first_leaves.is_empty() {
        single.push(SNode::Stmts(extra_first_leaves));
    }
    single.extend_from_slice(rest);
    Some((None, vec![single]))
}

#[allow(
    clippy::too_many_arguments,
    reason = "state parser validates action switch, throw/return guards, and transition invariants together"
)]
fn parse_single_state(
    raw_nodes: &[SNode],
    k: usize,
    is_last: bool,
    act_var: &str,
    val_var: Option<&str>,
    exec_state: &str,
    inner_state: Option<&str>,
    private_slots: &mut HashSet<String>,
) -> Option<ParsedState> {
    let trimmed_raw = trim_trailing_unreachable_nodes(raw_nodes);
    let after_break = match trimmed_raw.split_last() {
        Some((SNode::Break { label: None }, head)) => head,
        _ => trimmed_raw,
    };
    let nodes = trim_trailing_unreachable_nodes(after_break);
    let [SNode::Switch { disc, cases }] = nodes else {
        return None;
    };
    if ident_or_temp_name(disc) != Some(act_var) {
        return None;
    }
    let [c_throw, c_def] = cases.as_slice() else {
        return None;
    };
    if c_throw.tests.len() != 1 || !is_num_lit(&c_throw.tests[0], 1.0) || !c_def.tests.is_empty() {
        return None;
    }

    // Parse `c_def.body`: action prologue (`recv_slot = val_var; const recv_tmp = recv_slot; is_ret = act === 2`)
    // followed by `if (is_ret) { return { value, done: true }; } else { <cont> }`.
    let trimmed_def = trim_trailing_unreachable_nodes(&c_def.body);
    let def_no_break = match trimmed_def.split_last() {
        Some((SNode::Break { label: None }, head)) => head,
        _ => trimmed_def,
    };
    let (pro_leaves, cond, then, otherwise) = match trim_trailing_unreachable_nodes(def_no_break) {
        [
            SNode::Stmts(pl),
            SNode::If {
                cond,
                then,
                otherwise,
            },
        ] => (pl.as_slice(), cond, then.as_slice(), otherwise.as_slice()),
        [
            SNode::If {
                cond,
                then,
                otherwise,
            },
        ] => (&[][..], cond, then.as_slice(), otherwise.as_slice()),
        _ => return None,
    };

    let mut recv_slot: Option<String> = None;
    let mut recv_tmp: Option<(String, ValueId)> = None;
    let mut is_ret_var: Option<String> = None;
    for l in pro_leaves {
        match l {
            Leaf::Raw(Stmt::ScopePush { .. } | Stmt::ScopePop | Stmt::Elided { .. }) => {}
            Leaf::Assign { target, value }
            | Leaf::Raw(Stmt::LexStore {
                name: target,
                value,
                ..
            }) => {
                if val_var.is_some() && ident_or_temp_name(value) == val_var && recv_slot.is_none()
                {
                    recv_slot = Some(target.clone());
                } else if is_strict_eq_ident_num(value, act_var, 2.0) && is_ret_var.is_none() {
                    is_ret_var = Some(target.clone());
                    private_slots.insert(target.clone());
                } else {
                    return None;
                }
            }
            Leaf::Raw(Stmt::Declare {
                name,
                value,
                value_id,
                ..
            }) => {
                let vname = ident_or_temp_name(value);
                if ((val_var.is_some() && vname == val_var)
                    || (recv_slot.is_some() && vname == recv_slot.as_deref()))
                    && recv_tmp.is_none()
                {
                    recv_tmp = Some((name.clone(), *value_id));
                } else if is_strict_eq_ident_num(value, act_var, 2.0) && is_ret_var.is_none() {
                    is_ret_var = Some(name.clone());
                    private_slots.insert(name.clone());
                } else {
                    return None;
                }
            }
            _ => return None,
        }
    }

    let (ret_arm, cont_arm) =
        match_is_ret_branch(cond, is_ret_var.as_deref(), act_var, then, otherwise)?;
    if !arm_ends_with_done_return(ret_arm, exec_state) {
        return None;
    }
    let cont_trimmed = trim_trailing_unreachable_nodes(cont_arm);
    if cont_trimmed.is_empty() {
        return None;
    }
    let (SNode::Stmts(tail_leaves), prefix_nodes) = cont_trimmed.split_last()? else {
        return None;
    };
    if nodes_contain_return(prefix_nodes) {
        return None;
    }

    let (user_tail_leaves, transition_expr) =
        parse_state_transition_tail(tail_leaves, k, is_last, exec_state, inner_state)?;
    let mut user_nodes = prefix_nodes.to_vec();
    let cleaned_tail: Vec<Leaf> = user_tail_leaves
        .into_iter()
        .filter(|l| !matches!(l, Leaf::Raw(Stmt::ScopePush { names }) if names.iter().all(Option::is_none)))
        .collect();
    if leaves_contain_return(&cleaned_tail) {
        return None;
    }
    if !cleaned_tail.is_empty() {
        user_nodes.push(SNode::Stmts(cleaned_tail));
    }

    Some(ParsedState {
        recv_slot,
        recv_tmp,
        user_nodes,
        transition_expr,
    })
}

fn match_is_ret_branch<'a>(
    cond: &Expr,
    is_ret_var: Option<&str>,
    act_var: &str,
    then: &'a [SNode],
    otherwise: &'a [SNode],
) -> Option<(&'a [SNode], &'a [SNode])> {
    let mut cur = cond;
    let mut inverted = false;
    while let Expr::Unary { op, operand } = cur {
        match op {
            erek_ir::op::UnOp::IsTrue | erek_ir::op::UnOp::JumpNez => cur = operand,
            erek_ir::op::UnOp::IsFalse
            | erek_ir::op::UnOp::JumpEqz
            | erek_ir::op::UnOp::LogicalNot => {
                inverted = !inverted;
                cur = operand;
            }
            _ => break,
        }
    }
    let matches_pos = is_ret_var.is_some_and(|rv| ident_or_temp_name(cur) == Some(rv))
        || is_strict_eq_ident_num(cur, act_var, 2.0);
    if !matches_pos {
        return None;
    }
    if inverted {
        Some((otherwise, then))
    } else {
        Some((then, otherwise))
    }
}

fn arm_ends_with_done_return(arm: &[SNode], exec_state: &str) -> bool {
    let [SNode::Stmts(leaves)] = trim_trailing_unreachable_nodes(arm) else {
        return false;
    };
    let Some((_, done, _)) = parse_trailing_iter_return(leaves) else {
        return false;
    };
    done && leaves.iter().any(|l| match l {
        Leaf::Assign { target, value }
        | Leaf::Raw(Stmt::LexStore {
            name: target,
            value,
            ..
        }) => target == exec_state && is_num_lit(value, 3.0),
        _ => false,
    })
}

fn parse_state_transition_tail(
    tail_leaves: &[Leaf],
    k: usize,
    is_last: bool,
    exec_state: &str,
    inner_state: Option<&str>,
) -> Option<(Vec<Leaf>, Expr)> {
    let (val_expr, done, before_ret_idx) = parse_trailing_iter_return(tail_leaves)?;
    if is_last {
        if !done || before_ret_idx < 1 {
            return None;
        }
        let set_exec = &tail_leaves[before_ret_idx - 1];
        if !is_slot_num_assign(set_exec, exec_state, 3.0) {
            return None;
        }
        Some((tail_leaves[..before_ret_idx - 1].to_vec(), val_expr))
    } else {
        let inner_name = inner_state?;
        if done || before_ret_idx < 2 {
            return None;
        }
        let a = &tail_leaves[before_ret_idx - 2];
        let b = &tail_leaves[before_ret_idx - 1];
        let next_state = (k + 1) as f64;
        let ok = (is_slot_num_assign(a, inner_name, next_state)
            && is_slot_num_assign(b, exec_state, 1.0))
            || (is_slot_num_assign(b, inner_name, next_state)
                && is_slot_num_assign(a, exec_state, 1.0));
        if !ok {
            return None;
        }
        Some((tail_leaves[..before_ret_idx - 2].to_vec(), val_expr))
    }
}

fn is_slot_num_assign(leaf: &Leaf, slot_name: &str, num: f64) -> bool {
    match leaf {
        Leaf::Assign { target, value }
        | Leaf::Raw(Stmt::LexStore {
            name: target,
            value,
            ..
        }) => target == slot_name && is_num_lit(value, num),
        _ => false,
    }
}

/// Match `[..., (const tmp = { value, done }; return tmp;) | return { value, done };]`
/// at the tail of `leaves`, returning `(value_expr, done_bool, prefix_end_index)`.
fn parse_trailing_iter_return(leaves: &[Leaf]) -> Option<(Expr, bool, usize)> {
    let mut end = leaves.len();
    while end > 0 && matches!(leaves[end - 1], Leaf::Raw(Stmt::Unreachable)) {
        end -= 1;
    }
    if end == 0 {
        return None;
    }
    let Leaf::Raw(Stmt::Return(Some(ret_expr))) = &leaves[end - 1] else {
        return None;
    };
    if let Some((v, d)) = extract_iter_result_obj(ret_expr) {
        return Some((v, d, end - 1));
    }
    let ret_tmp = ident_or_temp_name(ret_expr)?;
    if end >= 2
        && let Leaf::Raw(Stmt::Declare { name, value, .. }) = &leaves[end - 2]
        && name == ret_tmp
        && let Some((v, d)) = extract_iter_result_obj(value)
    {
        return Some((v, d, end - 2));
    }
    None
}

fn extract_iter_result_obj(expr: &Expr) -> Option<(Expr, bool)> {
    match expr {
        Expr::IterResultObj { value, done } => {
            let Expr::Lit(Lit::Bool(d)) = done.as_ref() else {
                return None;
            };
            Some((value.as_ref().clone(), *d))
        }
        Expr::ObjectLit { entries } => {
            let mut last_val: Option<Expr> = None;
            let mut last_done: Option<bool> = None;
            for (k, v) in entries {
                let Lit::String(ks) = k else {
                    return None;
                };
                if ks == "value" {
                    last_val = Some(Expr::Lit(v.clone()));
                } else if ks == "done" {
                    let Lit::Bool(b) = v else {
                        return None;
                    };
                    last_done = Some(*b);
                } else {
                    return None;
                }
            }
            Some((last_val.unwrap_or(Expr::Lit(Lit::Undefined)), last_done?))
        }
        Expr::ObjectBuild { entries } => {
            let mut last_val: Option<Expr> = None;
            let mut last_done: Option<bool> = None;
            for en in entries {
                let ObjEntry::KeyValue(Lit::String(ks), v) = en else {
                    return None;
                };
                if ks == "value" {
                    last_val = Some(v.clone());
                } else if ks == "done" {
                    let Expr::Lit(Lit::Bool(b)) = v else {
                        return None;
                    };
                    last_done = Some(*b);
                } else {
                    return None;
                }
            }
            Some((last_val.unwrap_or(Expr::Lit(Lit::Undefined)), last_done?))
        }
        _ => None,
    }
}

fn ident_or_temp_name(e: &Expr) -> Option<&str> {
    match e {
        Expr::Ident(n) | Expr::Temp { name: n, .. } => Some(n.as_str()),
        _ => None,
    }
}

fn is_num_lit(e: &Expr, target: f64) -> bool {
    matches!(e, Expr::Lit(Lit::Number(bits)) if *bits == target.to_bits())
}

fn is_strict_eq_ident_num(e: &Expr, name: &str, num: f64) -> bool {
    let Expr::Compare {
        op: erek_ir::op::CmpOp::StrictEq,
        left,
        right,
    } = e
    else {
        return false;
    };
    (ident_or_temp_name(left) == Some(name) && is_num_lit(right, num))
        || (ident_or_temp_name(right) == Some(name) && is_num_lit(left, num))
}

fn states_use_name(states: &[ParsedState], name: &str) -> bool {
    for ps in states {
        if nodes_use_name(&ps.user_nodes, name) || expr_uses_ident(&ps.transition_expr, name) {
            return true;
        }
    }
    false
}

fn expr_uses_ident(root: &Expr, name: &str) -> bool {
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        if ident_or_temp_name(cur) == Some(name) {
            return true;
        }
        stack.extend(expr_children(cur));
    }
    false
}

fn nodes_use_name(nodes: &[SNode], name: &str) -> bool {
    let mut stack: Vec<&[SNode]> = vec![nodes];
    while let Some(slice) = stack.pop() {
        for n in slice {
            match n {
                SNode::Stmts(leaves) => {
                    for l in leaves {
                        match l {
                            Leaf::Raw(s) => {
                                if stmt_uses_name(s, name) {
                                    return true;
                                }
                            }
                            Leaf::Decl {
                                name: dn, value, ..
                            } => {
                                if dn == name
                                    || value.as_ref().is_some_and(|v| expr_uses_ident(v, name))
                                {
                                    return true;
                                }
                            }
                            Leaf::Assign { target, value } => {
                                if target == name || expr_uses_ident(value, name) {
                                    return true;
                                }
                            }
                            Leaf::Destructure { obj, keys, rest } => {
                                if rest == name
                                    || keys.iter().any(|(_, t)| t == name)
                                    || expr_uses_ident(obj, name)
                                {
                                    return true;
                                }
                            }
                        }
                    }
                }
                SNode::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    if expr_uses_ident(cond, name) {
                        return true;
                    }
                    stack.push(otherwise);
                    stack.push(then);
                }
                SNode::While { cond, body, .. } => {
                    if cond.as_ref().is_some_and(|c| expr_uses_ident(c, name)) {
                        return true;
                    }
                    stack.push(body);
                }
                SNode::DoWhile { body, cond, .. } => {
                    if expr_uses_ident(cond, name) {
                        return true;
                    }
                    stack.push(body);
                }
                SNode::ForOf {
                    binding,
                    iter,
                    body,
                    ..
                } => {
                    if binding.contains(name) || expr_uses_ident(iter, name) {
                        return true;
                    }
                    stack.push(body);
                }
                SNode::ForIn { binding, obj, body } => {
                    if binding.contains(name) || expr_uses_ident(obj, name) {
                        return true;
                    }
                    stack.push(body);
                }
                SNode::Block(b) | SNode::Labeled { body: b, .. } => stack.push(b),
                SNode::Try {
                    body,
                    catches,
                    finally,
                    ..
                } => {
                    if let Some(f) = finally {
                        stack.push(f);
                    }
                    for c in catches {
                        stack.push(&c.body);
                    }
                    stack.push(body);
                }
                SNode::Switch { disc, cases } => {
                    if expr_uses_ident(disc, name) {
                        return true;
                    }
                    for c in cases {
                        if c.tests.iter().any(|t| expr_uses_ident(t, name)) {
                            return true;
                        }
                        stack.push(&c.body);
                    }
                }
                SNode::Break { .. } | SNode::Continue { .. } | SNode::Honest(_) => {}
            }
        }
    }
    false
}

fn body_or_children_use_name(
    nodes: &[SNode],
    name: &str,
    batch: &BTreeMap<FuncId, PreparedFunc>,
) -> bool {
    if nodes_use_name(nodes, name) {
        return true;
    }
    let mut visited: HashSet<FuncId> = HashSet::new();
    let mut work: Vec<FuncId> = collect_inline_closures_in_nodes(nodes);
    while let Some(cfid) = work.pop() {
        if !visited.insert(cfid) {
            continue;
        }
        if let Some(cprep) = batch.get(&cfid) {
            if nodes_use_name(&cprep.body, name) {
                return true;
            }
            work.extend(collect_inline_closures_in_nodes(&cprep.body));
        }
    }
    false
}

fn collect_inline_closures_in_nodes(nodes: &[SNode]) -> Vec<FuncId> {
    let mut out = Vec::new();
    let mut stack: Vec<&[SNode]> = vec![nodes];
    while let Some(slice) = stack.pop() {
        for n in slice {
            match n {
                SNode::Stmts(leaves) => {
                    for l in leaves {
                        for e in leaf_exprs(l) {
                            collect_inline_closures_in_expr(e, &mut out);
                        }
                    }
                }
                SNode::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    collect_inline_closures_in_expr(cond, &mut out);
                    stack.push(otherwise);
                    stack.push(then);
                }
                SNode::While { cond, body, .. } => {
                    if let Some(c) = cond {
                        collect_inline_closures_in_expr(c, &mut out);
                    }
                    stack.push(body);
                }
                SNode::DoWhile { body, cond, .. } => {
                    collect_inline_closures_in_expr(cond, &mut out);
                    stack.push(body);
                }
                SNode::ForOf { iter, body, .. } => {
                    collect_inline_closures_in_expr(iter, &mut out);
                    stack.push(body);
                }
                SNode::ForIn { obj, body, .. } => {
                    collect_inline_closures_in_expr(obj, &mut out);
                    stack.push(body);
                }
                SNode::Block(b) | SNode::Labeled { body: b, .. } => stack.push(b),
                SNode::Try {
                    body,
                    catches,
                    finally,
                    ..
                } => {
                    if let Some(f) = finally {
                        stack.push(f);
                    }
                    for c in catches {
                        stack.push(&c.body);
                    }
                    stack.push(body);
                }
                SNode::Switch { disc, cases } => {
                    collect_inline_closures_in_expr(disc, &mut out);
                    for c in cases {
                        for t in &c.tests {
                            collect_inline_closures_in_expr(t, &mut out);
                        }
                        stack.push(&c.body);
                    }
                }
                SNode::Break { .. } | SNode::Continue { .. } | SNode::Honest(_) => {}
            }
        }
    }
    out
}

fn collect_inline_closures_in_expr(root: &Expr, out: &mut Vec<FuncId>) {
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        if let Expr::Closure { body, .. } = cur {
            out.push(*body);
        }
        stack.extend(expr_children(cur));
    }
}

fn nodes_contain_return(nodes: &[SNode]) -> bool {
    let mut stack: Vec<&[SNode]> = vec![nodes];
    while let Some(slice) = stack.pop() {
        for n in slice {
            match n {
                SNode::Stmts(leaves) => {
                    if leaves_contain_return(leaves) {
                        return true;
                    }
                }
                SNode::If {
                    then, otherwise, ..
                } => {
                    stack.push(otherwise);
                    stack.push(then);
                }
                SNode::While { body, .. }
                | SNode::DoWhile { body, .. }
                | SNode::ForOf { body, .. }
                | SNode::ForIn { body, .. }
                | SNode::Block(body)
                | SNode::Labeled { body, .. } => stack.push(body),
                SNode::Try {
                    body,
                    catches,
                    finally,
                    ..
                } => {
                    if let Some(f) = finally {
                        stack.push(f);
                    }
                    for c in catches {
                        stack.push(&c.body);
                    }
                    stack.push(body);
                }
                SNode::Switch { cases, .. } => {
                    for c in cases {
                        stack.push(&c.body);
                    }
                }
                SNode::Break { .. } | SNode::Continue { .. } | SNode::Honest(_) => {}
            }
        }
    }
    false
}

fn leaves_contain_return(leaves: &[Leaf]) -> bool {
    leaves
        .iter()
        .any(|l| matches!(l, Leaf::Raw(Stmt::Return(_))))
}

fn nodes_define_assign_target(nodes: &[SNode], target_name: &str) -> bool {
    let mut stack: Vec<&[SNode]> = vec![nodes];
    while let Some(slice) = stack.pop() {
        for n in slice {
            match n {
                SNode::Stmts(leaves) => {
                    for l in leaves {
                        if matches!(l, Leaf::Assign { target, .. } if target == target_name) {
                            return true;
                        }
                    }
                }
                SNode::If {
                    then, otherwise, ..
                } => {
                    stack.push(otherwise);
                    stack.push(then);
                }
                SNode::While { body, .. }
                | SNode::DoWhile { body, .. }
                | SNode::ForOf { body, .. }
                | SNode::ForIn { body, .. }
                | SNode::Block(body)
                | SNode::Labeled { body, .. } => stack.push(body),
                SNode::Try {
                    body,
                    catches,
                    finally,
                    ..
                } => {
                    if let Some(f) = finally {
                        stack.push(f);
                    }
                    for c in catches {
                        stack.push(&c.body);
                    }
                    stack.push(body);
                }
                SNode::Switch { cases, .. } => {
                    for c in cases {
                        stack.push(&c.body);
                    }
                }
                SNode::Break { .. } | SNode::Continue { .. } | SNode::Honest(_) => {}
            }
        }
    }
    false
}

fn nodes_violate_coro_isolation(nodes: &[SNode], private_slots: &HashSet<String>) -> bool {
    for slot in private_slots {
        if nodes_use_name(nodes, slot) {
            return true;
        }
    }
    let mut stack: Vec<&[SNode]> = vec![nodes];
    while let Some(slice) = stack.pop() {
        for n in slice {
            match n {
                SNode::Stmts(leaves) => {
                    for l in leaves {
                        for e in leaf_exprs(l) {
                            if expr_has_arguments(e) {
                                return true;
                            }
                        }
                    }
                }
                SNode::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    if expr_has_arguments(cond) {
                        return true;
                    }
                    stack.push(otherwise);
                    stack.push(then);
                }
                SNode::While { cond, body, .. } => {
                    if cond.as_ref().is_some_and(expr_has_arguments) {
                        return true;
                    }
                    stack.push(body);
                }
                SNode::DoWhile { body, cond, .. } => {
                    if expr_has_arguments(cond) {
                        return true;
                    }
                    stack.push(body);
                }
                SNode::ForOf { iter, body, .. } => {
                    if expr_has_arguments(iter) {
                        return true;
                    }
                    stack.push(body);
                }
                SNode::ForIn { obj, body, .. } => {
                    if expr_has_arguments(obj) {
                        return true;
                    }
                    stack.push(body);
                }
                SNode::Block(b) | SNode::Labeled { body: b, .. } => stack.push(b),
                SNode::Try {
                    body,
                    catches,
                    finally,
                    ..
                } => {
                    if let Some(f) = finally {
                        stack.push(f);
                    }
                    for c in catches {
                        stack.push(&c.body);
                    }
                    stack.push(body);
                }
                SNode::Switch { disc, cases } => {
                    if expr_has_arguments(disc) {
                        return true;
                    }
                    for c in cases {
                        if c.tests.iter().any(expr_has_arguments) {
                            return true;
                        }
                        stack.push(&c.body);
                    }
                }
                SNode::Break { .. } | SNode::Continue { .. } | SNode::Honest(_) => {}
            }
        }
    }
    false
}

fn expr_has_arguments(root: &Expr) -> bool {
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        if matches!(cur, Expr::Arguments) {
            return true;
        }
        stack.extend(expr_children(cur));
    }
    false
}

fn append_nodes_coalescing(dst: &mut Vec<SNode>, src: &[SNode]) {
    for n in src {
        if let SNode::Stmts(leaves) = n
            && let Some(SNode::Stmts(prev)) = dst.last_mut()
        {
            prev.extend_from_slice(leaves);
            continue;
        }
        dst.push(n.clone());
    }
}

fn push_leaves_to_nodes(dst: &mut Vec<SNode>, leaves: Vec<Leaf>) {
    if leaves.is_empty() {
        return;
    }
    if let Some(SNode::Stmts(prev)) = dst.last_mut() {
        prev.extend(leaves);
    } else {
        dst.push(SNode::Stmts(leaves));
    }
}

fn prepend_leaves_to_body(prologue: &mut Vec<Leaf>, body: &[SNode], out: &mut Vec<SNode>) {
    if !prologue.is_empty() {
        out.push(SNode::Stmts(std::mem::take(prologue)));
    }
    append_nodes_coalescing(out, body);
}

fn prune_dead_closure_slots(
    fid: FuncId,
    nodes: &mut [SNode],
    dead_slots: &BTreeSet<(FuncId, String)>,
) {
    let mut stack: Vec<&mut [SNode]> = vec![nodes];
    while let Some(slice) = stack.pop() {
        for n in slice {
            match n {
                SNode::Stmts(leaves) => {
                    leaves.retain(|l| match l {
                        Leaf::Decl {
                            name,
                            value: Some(Expr::Closure { .. }),
                            ..
                        }
                        | Leaf::Assign {
                            target: name,
                            value: Expr::Closure { .. },
                        }
                        | Leaf::Raw(Stmt::LexStore {
                            name,
                            value: Expr::Closure { .. },
                            ..
                        }) => !dead_slots.contains(&(fid, name.clone())),
                        _ => true,
                    });
                }
                SNode::If {
                    then, otherwise, ..
                } => {
                    stack.push(otherwise);
                    stack.push(then);
                }
                SNode::While { body, .. }
                | SNode::DoWhile { body, .. }
                | SNode::ForOf { body, .. }
                | SNode::ForIn { body, .. }
                | SNode::Block(body)
                | SNode::Labeled { body, .. } => stack.push(body),
                SNode::Try {
                    body,
                    catches,
                    finally,
                    ..
                } => {
                    if let Some(f) = finally {
                        stack.push(f);
                    }
                    for c in catches {
                        stack.push(&mut c.body);
                    }
                    stack.push(body);
                }
                SNode::Switch { cases, .. } => {
                    for c in cases {
                        stack.push(&mut c.body);
                    }
                }
                SNode::Break { .. } | SNode::Continue { .. } | SNode::Honest(_) => {}
            }
        }
    }
}

fn update_closure_kinds_in_nodes(
    nodes: &mut [SNode],
    kind_updates: &BTreeMap<FuncId, FunctionKind>,
) {
    let mut stack: Vec<&mut [SNode]> = vec![nodes];
    while let Some(slice) = stack.pop() {
        for n in slice {
            match n {
                SNode::Stmts(leaves) => {
                    for l in leaves {
                        update_closure_kinds_in_leaf(l, kind_updates);
                    }
                }
                SNode::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    update_closure_kinds_in_expr(cond, kind_updates);
                    stack.push(otherwise);
                    stack.push(then);
                }
                SNode::While { cond, body, .. } => {
                    if let Some(c) = cond {
                        update_closure_kinds_in_expr(c, kind_updates);
                    }
                    stack.push(body);
                }
                SNode::DoWhile { body, cond, .. } => {
                    update_closure_kinds_in_expr(cond, kind_updates);
                    stack.push(body);
                }
                SNode::ForOf { iter, body, .. } => {
                    update_closure_kinds_in_expr(iter, kind_updates);
                    stack.push(body);
                }
                SNode::ForIn { obj, body, .. } => {
                    update_closure_kinds_in_expr(obj, kind_updates);
                    stack.push(body);
                }
                SNode::Block(b) | SNode::Labeled { body: b, .. } => stack.push(b),
                SNode::Try {
                    body,
                    catches,
                    finally,
                    ..
                } => {
                    if let Some(f) = finally {
                        stack.push(f);
                    }
                    for c in catches {
                        stack.push(&mut c.body);
                    }
                    stack.push(body);
                }
                SNode::Switch { disc, cases } => {
                    update_closure_kinds_in_expr(disc, kind_updates);
                    for c in cases {
                        for t in &mut c.tests {
                            update_closure_kinds_in_expr(t, kind_updates);
                        }
                        stack.push(&mut c.body);
                    }
                }
                SNode::Break { .. } | SNode::Continue { .. } | SNode::Honest(_) => {}
            }
        }
    }
}

fn update_closure_kinds_in_leaf(leaf: &mut Leaf, kind_updates: &BTreeMap<FuncId, FunctionKind>) {
    match leaf {
        Leaf::Raw(stmt) => match stmt {
            Stmt::Declare { value, .. }
            | Stmt::PhiAssign { value, .. }
            | Stmt::LexStore { value, .. }
            | Stmt::GlobalStore { value, .. }
            | Stmt::ModuleStore { value, .. }
            | Stmt::Expr(value)
            | Stmt::Throw(value)
            | Stmt::ThrowIfNotObject { value, .. }
            | Stmt::Return(Some(value))
            | Stmt::CondBranch { cond: value, .. } => {
                update_closure_kinds_in_expr(value, kind_updates);
            }
            Stmt::StoreProp { object, value, .. }
            | Stmt::StorePrivate { object, value, .. }
            | Stmt::DefineMethod {
                object,
                func: value,
                ..
            } => {
                update_closure_kinds_in_expr(object, kind_updates);
                update_closure_kinds_in_expr(value, kind_updates);
            }
            Stmt::StoreIndex {
                object,
                index: key,
                value,
                ..
            }
            | Stmt::StoreDyn {
                object, key, value, ..
            } => {
                update_closure_kinds_in_expr(object, kind_updates);
                update_closure_kinds_in_expr(key, kind_updates);
                update_closure_kinds_in_expr(value, kind_updates);
            }
            Stmt::StoreSuper { key, value, .. } => {
                if let Some(k) = key {
                    update_closure_kinds_in_expr(k, kind_updates);
                }
                update_closure_kinds_in_expr(value, kind_updates);
            }
            Stmt::Switch { disc, cases, .. } => {
                update_closure_kinds_in_expr(disc, kind_updates);
                for (ce, _) in cases {
                    update_closure_kinds_in_expr(ce, kind_updates);
                }
            }
            _ => {}
        },
        Leaf::Destructure { obj, .. } => update_closure_kinds_in_expr(obj, kind_updates),
        Leaf::Decl { value: Some(v), .. } | Leaf::Assign { value: v, .. } => {
            update_closure_kinds_in_expr(v, kind_updates);
        }
        Leaf::Decl { value: None, .. } => {}
    }
}

fn update_closure_kinds_in_expr(root: &mut Expr, kind_updates: &BTreeMap<FuncId, FunctionKind>) {
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        if let Expr::Closure { body, kind, .. } = cur
            && let Some(&new_kind) = kind_updates.get(body)
        {
            *kind = new_kind;
        }
        stack.extend(crate::folds::expr_children_mut(cur));
    }
}

fn has_top_scope_decl_collision(nodes: &[SNode], params: &[String], hidden_params: usize) -> bool {
    let hoisted = crate::emit::escaped_temps(nodes);
    let mut seen_let: HashSet<String> = HashSet::new();
    for p in &params[hidden_params.min(params.len())..] {
        seen_let.insert(p.clone());
    }
    for d in crate::emit::lex_decls(nodes, params) {
        if !seen_let.insert(d) {
            return true;
        }
    }
    for h in &hoisted {
        if seen_let.contains(h) {
            return true;
        }
    }
    for n in nodes {
        let SNode::Stmts(leaves) = n else {
            continue;
        };
        for l in leaves {
            match l {
                Leaf::Decl { name, .. } => {
                    if hoisted.contains(name) || !seen_let.insert(name.clone()) {
                        return true;
                    }
                }
                Leaf::Raw(Stmt::Declare { name, .. }) if !hoisted.contains(name) => {
                    if !seen_let.insert(name.clone()) {
                        return true;
                    }
                }
                Leaf::Destructure { keys, rest, .. } => {
                    if hoisted.contains(rest) || !seen_let.insert(rest.clone()) {
                        return true;
                    }
                    for (_, t) in keys {
                        if hoisted.contains(t) || !seen_let.insert(t.clone()) {
                            return true;
                        }
                    }
                }
                _ => {}
            }
        }
    }
    false
}
