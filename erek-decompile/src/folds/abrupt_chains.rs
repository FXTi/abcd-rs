//! Flatten pathological deep guard-clause `if (...) { <abrupt> } else { ... }` chains (`>= 16` levels).
//!
//! Sequential guard assertions (such as `test262` `S11.7.{1,2,3}_A4_T*` with ~550
//! `if (a << b !== c) throw new Test262Error(...);` checks) structure into `N`-deep
//! nested `if (...) { throw ...; } else { if (...) { ... } }` chains (`2N` block/if
//! AST levels), exceeding `hermesc`'s C++ parser recursion cap while short 1–4 level
//! `if/else` trees are pinned by golden snapshots.
//!
//! [`unnest_deep_abrupt_else_chains`] walks every `Vec<SNode>` sequence top-down on an
//! explicit heap workstack (zero recursion) and iteratively peels `otherwise` arms out
//! of contiguous abrupt-`then` chains of depth `>= 16` whenever hoisting `otherwise`'s
//! top-level declarations into the enclosing block is collision-free.

use std::collections::BTreeSet;

use crate::expr::Expr;
use crate::folds::expr_children;
use crate::folds::scope::stmt_exprs_of;
use crate::recover::Stmt;
use crate::structure::{Leaf, SNode};

/// Minimum contiguous `if (...) { <abrupt> } else { ... }` chain depth required
/// before unnesting triggers (preserves all short `if/else` golden snapshots).
const DEEP_ABRUPT_ELSE_CHAIN_MIN_DEPTH: usize = 16;

/// Flatten deep (`>= 16`) guard-clause `if (...) { <abrupt> } else { ... }` chains
/// across `nodes` and all nested statement lists without call-stack recursion.
pub fn unnest_deep_abrupt_else_chains(nodes: &mut Vec<SNode>) {
    enum Task {
        EnterSeq(Vec<SNode>),
        FinishNode { shell: SNode, child_count: usize },
        FinishSeq(usize),
    }

    let mut tasks = vec![Task::EnterSeq(std::mem::take(nodes))];
    let mut done_seqs: Vec<Vec<SNode>> = Vec::new();
    let mut done_nodes: Vec<SNode> = Vec::new();

    while let Some(task) = tasks.pop() {
        match task {
            Task::EnterSeq(mut seq) => {
                flatten_seq(&mut seq);
                let has_compound = seq.iter().any(|n| {
                    !matches!(
                        n,
                        SNode::Stmts(_)
                            | SNode::Break { .. }
                            | SNode::Continue { .. }
                            | SNode::Honest(_)
                    )
                });
                if !has_compound {
                    done_seqs.push(seq);
                    continue;
                }
                tasks.push(Task::FinishSeq(seq.len()));
                for mut n in seq.into_iter().rev() {
                    match &mut n {
                        SNode::Stmts(_)
                        | SNode::Break { .. }
                        | SNode::Continue { .. }
                        | SNode::Honest(_) => {
                            tasks.push(Task::FinishNode {
                                shell: n,
                                child_count: 0,
                            });
                        }
                        SNode::If {
                            then, otherwise, ..
                        } => {
                            let t = std::mem::take(then);
                            let o = std::mem::take(otherwise);
                            tasks.push(Task::FinishNode {
                                shell: n,
                                child_count: 2,
                            });
                            tasks.push(Task::EnterSeq(o));
                            tasks.push(Task::EnterSeq(t));
                        }
                        SNode::Block(body)
                        | SNode::While { body, .. }
                        | SNode::DoWhile { body, .. }
                        | SNode::Labeled { body, .. }
                        | SNode::ForOf { body, .. }
                        | SNode::ForIn { body, .. } => {
                            let b = std::mem::take(body);
                            tasks.push(Task::FinishNode {
                                shell: n,
                                child_count: 1,
                            });
                            tasks.push(Task::EnterSeq(b));
                        }
                        SNode::Try {
                            body,
                            catches,
                            finally,
                            ..
                        } => {
                            let b = std::mem::take(body);
                            let mut c_seqs: Vec<Vec<SNode>> = catches
                                .iter_mut()
                                .map(|c| std::mem::take(&mut c.body))
                                .collect();
                            let fin = finally.as_mut().map(std::mem::take);
                            let child_count = 1 + c_seqs.len() + usize::from(fin.is_some());
                            tasks.push(Task::FinishNode {
                                shell: n,
                                child_count,
                            });
                            if let Some(fseq) = fin {
                                tasks.push(Task::EnterSeq(fseq));
                            }
                            while let Some(cseq) = c_seqs.pop() {
                                tasks.push(Task::EnterSeq(cseq));
                            }
                            tasks.push(Task::EnterSeq(b));
                        }
                        SNode::Switch { cases, .. } => {
                            let mut c_seqs: Vec<Vec<SNode>> = cases
                                .iter_mut()
                                .map(|c| std::mem::take(&mut c.body))
                                .collect();
                            let child_count = c_seqs.len();
                            tasks.push(Task::FinishNode {
                                shell: n,
                                child_count,
                            });
                            while let Some(cseq) = c_seqs.pop() {
                                tasks.push(Task::EnterSeq(cseq));
                            }
                        }
                    }
                }
            }
            Task::FinishNode {
                mut shell,
                child_count,
            } => {
                if child_count > 0 {
                    let mut children = done_seqs.split_off(done_seqs.len() - child_count);
                    let mut it = children.drain(..);
                    match &mut shell {
                        SNode::If {
                            then, otherwise, ..
                        } => {
                            *then = it.next().unwrap_or_default();
                            *otherwise = it.next().unwrap_or_default();
                        }
                        SNode::Block(body)
                        | SNode::While { body, .. }
                        | SNode::DoWhile { body, .. }
                        | SNode::Labeled { body, .. }
                        | SNode::ForOf { body, .. }
                        | SNode::ForIn { body, .. } => {
                            *body = it.next().unwrap_or_default();
                        }
                        SNode::Try {
                            body,
                            catches,
                            finally,
                            ..
                        } => {
                            *body = it.next().unwrap_or_default();
                            for c in catches.iter_mut() {
                                c.body = it.next().unwrap_or_default();
                            }
                            if let Some(fin) = finally.as_mut() {
                                *fin = it.next().unwrap_or_default();
                            }
                        }
                        SNode::Switch { cases, .. } => {
                            for c in cases.iter_mut() {
                                c.body = it.next().unwrap_or_default();
                            }
                        }
                        _ => {}
                    }
                }
                done_nodes.push(shell);
            }
            Task::FinishSeq(len) => {
                let seq = done_nodes.split_off(done_nodes.len() - len);
                done_seqs.push(seq);
            }
        }
    }
    *nodes = done_seqs.pop().unwrap_or_default();
}

/// Flatten qualifying deep abrupt-`else` chains directly inside `seq`.
fn flatten_seq(seq: &mut Vec<SNode>) {
    if !seq
        .iter()
        .any(|n| abrupt_else_chain_depth(n) >= DEEP_ABRUPT_ELSE_CHAIN_MIN_DEPTH)
    {
        return;
    }

    let mut declared_in_seq = BTreeSet::new();
    record_top_level_decls(seq, &mut declared_in_seq);

    let old_seq = std::mem::take(seq);
    let mut out = Vec::with_capacity(old_seq.len() + DEEP_ABRUPT_ELSE_CHAIN_MIN_DEPTH);
    let mut iter = old_seq.into_iter();

    while let Some(node) = iter.next() {
        if abrupt_else_chain_depth(&node) < DEEP_ABRUPT_ELSE_CHAIN_MIN_DEPTH {
            out.push(node);
            continue;
        }

        let mut used_after = BTreeSet::new();
        let remaining_slice = iter.as_slice();
        if !remaining_slice.is_empty() {
            collect_used_names_in_slice(remaining_slice, &mut used_after);
        }

        let mut cur = node;
        let mut trailing_comments: Vec<SNode> = Vec::new();
        loop {
            let mut otherwise = match &mut cur {
                SNode::If {
                    then, otherwise, ..
                } if !otherwise.is_empty()
                    && seq_ends_abruptly(then)
                    && can_hoist_otherwise_decls(otherwise, &declared_in_seq, &used_after) =>
                {
                    std::mem::take(otherwise)
                }
                _ => {
                    out.push(cur);
                    break;
                }
            };

            record_top_level_decls(&otherwise, &mut declared_in_seq);
            out.push(cur);

            let mut local_honest = Vec::new();
            while matches!(otherwise.last(), Some(SNode::Honest(_))) {
                if let Some(h) = otherwise.pop() {
                    local_honest.push(h);
                }
            }
            local_honest.reverse();

            if matches!(otherwise.last(), Some(SNode::If { .. })) {
                let Some(next_if) = otherwise.pop() else {
                    break;
                };
                out.extend(otherwise);
                for h in local_honest.into_iter().rev() {
                    trailing_comments.push(h);
                }
                cur = next_if;
            } else {
                out.extend(otherwise);
                out.extend(local_honest);
                break;
            }
        }
        while let Some(h) = trailing_comments.pop() {
            out.push(h);
        }
    }

    *seq = out;
}

/// Measure contiguous `if (...) { <abrupt> } else { ... if (...) ... }` chain depth.
fn abrupt_else_chain_depth(mut cur: &SNode) -> usize {
    let mut depth = 0usize;
    while let SNode::If {
        then, otherwise, ..
    } = cur
    {
        if otherwise.is_empty() || !seq_ends_abruptly(then) {
            break;
        }
        depth += 1;
        let Some(last_non_comment) = otherwise.iter().rfind(|n| !matches!(n, SNode::Honest(_)))
        else {
            break;
        };
        if !matches!(last_non_comment, SNode::If { .. }) {
            break;
        }
        cur = last_non_comment;
    }
    depth
}

/// True when `root` unconditionally terminates in `Return`, `Throw`, `Break`, or
/// `Continue` (ignoring trailing `Stmt::Unreachable`, `Stmt::Elided`, and `SNode::Honest`).
fn seq_ends_abruptly(root: &[SNode]) -> bool {
    let mut work: Vec<&[SNode]> = vec![root];
    while let Some(seq) = work.pop() {
        let Some(last) = seq.iter().rfind(|n| match n {
            SNode::Honest(_) => false,
            SNode::Stmts(leaves) => leaves
                .iter()
                .any(|l| !matches!(l, Leaf::Raw(Stmt::Unreachable | Stmt::Elided { .. }))),
            _ => true,
        }) else {
            return false;
        };
        match last {
            SNode::Break { .. } | SNode::Continue { .. } => {}
            SNode::Block(inner) => work.push(inner),
            SNode::If {
                then, otherwise, ..
            } if !otherwise.is_empty() => {
                work.push(otherwise);
                work.push(then);
            }
            SNode::Stmts(leaves) => {
                let abrupt_leaf = leaves
                    .iter()
                    .rfind(|l| !matches!(l, Leaf::Raw(Stmt::Unreachable | Stmt::Elided { .. })))
                    .is_some_and(|l| matches!(l, Leaf::Raw(Stmt::Return(_) | Stmt::Throw(_))));
                if !abrupt_leaf {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

/// Check whether top-level block-scoped declarations in `otherwise` can safely move
/// into the enclosing `Vec<SNode>` without colliding with `declared_in_seq` or
/// shadowing names referenced in `used_after`.
fn can_hoist_otherwise_decls(
    otherwise: &[SNode],
    declared_in_seq: &BTreeSet<String>,
    used_after: &BTreeSet<String>,
) -> bool {
    let mut local_seen: BTreeSet<&str> = BTreeSet::new();
    for n in otherwise {
        let SNode::Stmts(leaves) = n else {
            continue;
        };
        for l in leaves {
            match l {
                Leaf::Decl { name, .. }
                    if declared_in_seq.contains(name)
                        || used_after.contains(name)
                        || !local_seen.insert(name.as_str()) =>
                {
                    return false;
                }
                Leaf::Destructure { keys, rest, .. } => {
                    for (_, target) in keys {
                        if declared_in_seq.contains(target)
                            || used_after.contains(target)
                            || !local_seen.insert(target.as_str())
                        {
                            return false;
                        }
                    }
                    if declared_in_seq.contains(rest)
                        || used_after.contains(rest)
                        || !local_seen.insert(rest.as_str())
                    {
                        return false;
                    }
                }
                Leaf::Raw(Stmt::Declare { name, .. })
                    if declared_in_seq.contains(name) || !local_seen.insert(name.as_str()) =>
                {
                    return false;
                }
                _ => {}
            }
        }
    }
    true
}

/// Record top-level block-scoped declaration names of `nodes` into `out`.
fn record_top_level_decls(nodes: &[SNode], out: &mut BTreeSet<String>) {
    for n in nodes {
        let SNode::Stmts(leaves) = n else {
            continue;
        };
        for l in leaves {
            match l {
                Leaf::Decl { name, .. } | Leaf::Raw(Stmt::Declare { name, .. }) => {
                    out.insert(name.clone());
                }
                Leaf::Destructure { keys, rest, .. } => {
                    for (_, target) in keys {
                        out.insert(target.clone());
                    }
                    out.insert(rest.clone());
                }
                _ => {}
            }
        }
    }
}

fn collect_expr_names<'a>(
    root: &'a Expr,
    estack: &mut Vec<&'a Expr>,
    names: &mut BTreeSet<String>,
) {
    estack.push(root);
    while let Some(e) = estack.pop() {
        match e {
            Expr::Ident(n) | Expr::Temp { name: n, .. } => {
                names.insert(n.clone());
            }
            _ => {}
        }
        for c in expr_children(e).into_iter().rev() {
            estack.push(c);
        }
    }
}

/// Iteratively collect every identifier/binding name referenced inside `slice`.
fn collect_used_names_in_slice(slice: &[SNode], out: &mut BTreeSet<String>) {
    let mut stack: Vec<&[SNode]> = vec![slice];
    let mut expr_stack: Vec<&Expr> = Vec::new();

    while let Some(seq) = stack.pop() {
        for n in seq {
            match n {
                SNode::Stmts(leaves) => {
                    for l in leaves {
                        match l {
                            Leaf::Decl { name, value, .. } => {
                                out.insert(name.clone());
                                if let Some(v) = value {
                                    collect_expr_names(v, &mut expr_stack, out);
                                }
                            }
                            Leaf::Destructure { obj, keys, rest } => {
                                collect_expr_names(obj, &mut expr_stack, out);
                                for (_, t) in keys {
                                    out.insert(t.clone());
                                }
                                out.insert(rest.clone());
                            }
                            Leaf::Assign { target, value } => {
                                out.insert(target.clone());
                                collect_expr_names(value, &mut expr_stack, out);
                            }
                            Leaf::Raw(s) => {
                                match s {
                                    Stmt::Declare { name, .. }
                                    | Stmt::PhiDecl { name, .. }
                                    | Stmt::CatchBind { name } => {
                                        out.insert(name.clone());
                                    }
                                    Stmt::PhiAssign { target, .. } => {
                                        out.insert(target.clone());
                                    }
                                    Stmt::LexStore { name, .. }
                                    | Stmt::GlobalStore { name, .. }
                                    | Stmt::ModuleStore { name, .. } => {
                                        out.insert(crate::legalize::sanitize(name));
                                    }
                                    _ => {}
                                }
                                for e in stmt_exprs_of(s) {
                                    collect_expr_names(e, &mut expr_stack, out);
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
                    collect_expr_names(cond, &mut expr_stack, out);
                    stack.push(otherwise);
                    stack.push(then);
                }
                SNode::While { cond, body, .. } => {
                    if let Some(c) = cond {
                        collect_expr_names(c, &mut expr_stack, out);
                    }
                    stack.push(body);
                }
                SNode::DoWhile { body, cond, .. } => {
                    collect_expr_names(cond, &mut expr_stack, out);
                    stack.push(body);
                }
                SNode::ForOf {
                    binding,
                    iter,
                    body,
                    ..
                } => {
                    out.insert(binding.clone());
                    collect_expr_names(iter, &mut expr_stack, out);
                    stack.push(body);
                }
                SNode::ForIn { binding, obj, body } => {
                    out.insert(binding.clone());
                    collect_expr_names(obj, &mut expr_stack, out);
                    stack.push(body);
                }
                SNode::Block(body) | SNode::Labeled { body, .. } => {
                    stack.push(body);
                }
                SNode::Try {
                    body,
                    catches,
                    finally,
                    ..
                } => {
                    if let Some(f) = finally {
                        stack.push(f);
                    }
                    for c in catches.iter().rev() {
                        if let Some(b) = &c.binding {
                            out.insert(b.clone());
                        }
                        stack.push(&c.body);
                    }
                    stack.push(body);
                }
                SNode::Switch { disc, cases } => {
                    collect_expr_names(disc, &mut expr_stack, out);
                    for c in cases.iter().rev() {
                        for t in &c.tests {
                            collect_expr_names(t, &mut expr_stack, out);
                        }
                        stack.push(&c.body);
                    }
                }
                SNode::Break { .. } | SNode::Continue { .. } | SNode::Honest(_) => {}
            }
        }
    }
}
