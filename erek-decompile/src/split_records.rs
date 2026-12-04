//! First-class [`erek_ir::ModuleRecord`] and [`erek_ir::ClassRole::ModuleRecord`]
//! support for `--split-modules` (`#110`, `ADR-26`).
//!
//! Promotes cross-record `ModuleRecord` entry functions out of the inline
//! closure set in split mode, maps numeric `ModuleRecordKind` identifiers to
//! planned output files, and rewrites intra-bundle `require(...)`
//! ([`erek_ir::Op::RequireModule`]) specifiers into POSIX relative paths using
//! explicit heap workstacks (zero call-stack recursion).

use std::collections::{BTreeMap, BTreeSet, HashMap};

use erek_ir::id::{ClassId, FuncId, ValueId};
use erek_ir::module::{ClassRole, Module, ModuleRecordKind};
use erek_ir::op::CallKind;

use crate::consts::lit_of;
use crate::emit::PreparedFunc;
use crate::expr::{Expr, Lit};
use crate::recover::{Stmt, chase_mov, const_id_of};
use crate::split::{PlannedRecord, SplitPathPolicy, relative_module_specifier, rewrite_specifier};
use crate::structure::{Leaf, SNode};

/// Collect every non-external `entry_func` owned by a [`ClassRole::ModuleRecord`]
/// carrier class in `module.module_records` in deterministic [`FuncId`] order.
#[must_use]
pub(crate) fn collect_module_record_entries(module: &Module) -> BTreeSet<FuncId> {
    let mut entries = BTreeSet::new();
    for rec in &module.module_records {
        let (Some(cid), Some(entry_fid)) = (rec.owner_class, rec.entry_func) else {
            continue;
        };
        if module
            .class(cid)
            .is_some_and(|c| c.role == ClassRole::ModuleRecord)
            && module
                .func(entry_fid)
                .is_some_and(|fd| fd.class_id == cid && !fd.is_external)
        {
            entries.insert(entry_fid);
        }
    }
    entries
}

/// Build a deterministic `module_id -> planned_idx` lookup table for every
/// [`ModuleRecordKind::Metro`] and numbered [`ModuleRecordKind::Cjs`] record
/// whose `owner_class` maps to an entry in `planned`.
#[must_use]
pub(crate) fn build_module_id_map(
    module: &Module,
    planned: &[PlannedRecord],
) -> BTreeMap<u32, usize> {
    let mut cid_to_planned: BTreeMap<ClassId, usize> = BTreeMap::new();
    for (idx, p) in planned.iter().enumerate() {
        cid_to_planned.entry(p.cid).or_insert(idx);
    }
    let mut id_to_planned_idx = BTreeMap::new();
    for rec in &module.module_records {
        let Some(cid) = rec.owner_class else {
            continue;
        };
        let Some(&planned_idx) = cid_to_planned.get(&cid) else {
            continue;
        };
        let module_id = match &rec.kind {
            ModuleRecordKind::Metro { module_id } => Some(*module_id),
            ModuleRecordKind::Cjs {
                module_id: Some(module_id),
            } => Some(*module_id),
            ModuleRecordKind::Cjs { module_id: None } | ModuleRecordKind::Esm(_) => None,
        };
        if let Some(mid) = module_id {
            id_to_planned_idx.entry(mid).or_insert(planned_idx);
        }
    }
    id_to_planned_idx
}

/// Per-record specifier rewrite context attached to [`crate::Emitter`] during
/// `--split-modules` emission.
#[derive(Clone, Copy)]
pub(crate) struct SplitRequireContext<'a> {
    pub(crate) module: &'a Module,
    pub(crate) my_idx: usize,
    pub(crate) my_rel_path: &'a str,
    pub(crate) planned: &'a [PlannedRecord],
    pub(crate) id_to_planned_idx: &'a BTreeMap<u32, usize>,
    pub(crate) spec_to_idx: &'a HashMap<String, usize>,
    pub(crate) active_ext: &'a str,
    pub(crate) policy: &'a SplitPathPolicy,
}

fn expr_has_require_call(root: &Expr) -> bool {
    let mut stack: Vec<&Expr> = vec![root];
    while let Some(cur) = stack.pop() {
        if let Expr::Call {
            callee,
            this: None,
            args,
            kind: CallKind::Direct | CallKind::Dynamic,
        } = cur
            && matches!(callee.as_ref(), Expr::Ident(name) if name == "require")
            && args.len() == 1
        {
            return true;
        }
        stack.extend(crate::folds::expr_children(cur));
    }
    false
}

/// Fast read-only precheck returning `true` iff `nodes` contain at least one
/// single-argument `require(...)` call expression.
#[must_use]
pub(crate) fn nodes_have_require_call(nodes: &[SNode]) -> bool {
    let mut stack: Vec<&[SNode]> = vec![nodes];
    while let Some(seq) = stack.pop() {
        for n in seq {
            let hit = match n {
                SNode::Stmts(leaves) => leaves
                    .iter()
                    .flat_map(crate::folds::leaf_exprs)
                    .any(expr_has_require_call),
                SNode::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    stack.push(otherwise);
                    stack.push(then);
                    expr_has_require_call(cond)
                }
                SNode::While { cond, body, .. } => {
                    stack.push(body);
                    cond.as_ref().is_some_and(expr_has_require_call)
                }
                SNode::DoWhile { body, cond, .. } => {
                    stack.push(body);
                    expr_has_require_call(cond)
                }
                SNode::ForOf { iter: e, body, .. } | SNode::ForIn { obj: e, body, .. } => {
                    stack.push(body);
                    expr_has_require_call(e)
                }
                SNode::Switch { disc, cases } => {
                    for c in cases {
                        stack.push(&c.body);
                    }
                    expr_has_require_call(disc)
                        || cases
                            .iter()
                            .flat_map(|c| &c.tests)
                            .any(expr_has_require_call)
                }
                SNode::Try {
                    body,
                    catches,
                    finally,
                    ..
                } => {
                    if let Some(fin) = finally {
                        stack.push(fin);
                    }
                    for c in catches {
                        stack.push(&c.body);
                    }
                    stack.push(body);
                    false
                }
                SNode::Block(body) | SNode::Labeled { body, .. } => {
                    stack.push(body);
                    false
                }
                SNode::Break { .. } | SNode::Continue { .. } | SNode::Honest(_) => false,
            };
            if hit {
                return true;
            }
        }
    }
    false
}

fn extract_numeric_module_id(lit: &Lit) -> Option<u32> {
    match lit {
        Lit::Int64(n) => u32::try_from(*n).ok(),
        Lit::UInt64(n) => u32::try_from(*n).ok(),
        Lit::Number(bits) => {
            let x = f64::from_bits(*bits);
            if x.is_finite() && !x.is_sign_negative() && x.fract() == 0.0 && x <= u32::MAX as f64 {
                Some(x as u32)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn resolve_require_lit(ctx: &SplitRequireContext<'_>, lit: &Lit) -> Option<String> {
    if let Some(id) = extract_numeric_module_id(lit) {
        let &target_idx = ctx.id_to_planned_idx.get(&id)?;
        return (target_idx != ctx.my_idx).then(|| {
            relative_module_specifier(ctx.my_rel_path, &ctx.planned[target_idx].rel_path)
        });
    }
    if let Lit::String(raw) = lit {
        return rewrite_specifier(
            raw,
            ctx.my_rel_path,
            ctx.planned,
            ctx.spec_to_idx,
            ctx.my_idx,
            ctx.active_ext,
            ctx.policy,
        );
    }
    None
}

fn resolve_require_arg(
    ctx: &SplitRequireContext<'_>,
    arg: &Expr,
) -> Option<(String, Option<ValueId>)> {
    match arg {
        Expr::Lit(lit) => resolve_require_lit(ctx, lit).map(|s| (s, None)),
        Expr::Temp { value, .. } => {
            let cid = const_id_of(ctx.module, chase_mov(ctx.module, *value))?;
            resolve_require_lit(ctx, &lit_of(ctx.module, cid)?).map(|s| (s, Some(*value)))
        }
        _ => None,
    }
}

fn rewrite_require_calls_in_expr(
    ctx: &SplitRequireContext<'_>,
    root: &mut Expr,
    rewritten_temps: &mut BTreeSet<ValueId>,
) {
    let mut stack: Vec<&mut Expr> = vec![root];
    while let Some(cur) = stack.pop() {
        if let Expr::Call {
            callee,
            this: None,
            args,
            kind: CallKind::Direct | CallKind::Dynamic,
        } = cur
            && matches!(callee.as_ref(), Expr::Ident(name) if name == "require")
            && args.len() == 1
            && let Some((rel_spec, maybe_vid)) = resolve_require_arg(ctx, &args[0])
        {
            if let Some(vid) = maybe_vid {
                rewritten_temps.insert(vid);
            }
            args[0] = Expr::Lit(Lit::String(rel_spec));
        }
        stack.extend(crate::folds::expr_children_mut(cur));
    }
}

fn leaf_exprs_mut(leaf: &mut Leaf) -> Vec<&mut Expr> {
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
            | Stmt::CondBranch { cond: value, .. } => vec![value],
            Stmt::StoreProp { object, value, .. }
            | Stmt::StorePrivate { object, value, .. }
            | Stmt::DefineMethod {
                object,
                func: value,
                ..
            } => vec![object, value],
            Stmt::StoreIndex {
                object,
                index: key,
                value,
                ..
            }
            | Stmt::StoreDyn {
                object, key, value, ..
            } => vec![object, key, value],
            Stmt::StoreSuper { key, value, .. } => key.iter_mut().chain([value]).collect(),
            Stmt::Switch { disc, cases, .. } => [disc]
                .into_iter()
                .chain(cases.iter_mut().map(|(e, _)| e))
                .collect(),
            _ => Vec::new(),
        },
        Leaf::Destructure { obj, .. } => vec![obj],
        Leaf::Decl { value: Some(v), .. } | Leaf::Assign { value: v, .. } => vec![v],
        Leaf::Decl { value: None, .. } => Vec::new(),
    }
}

/// Iteratively rewrite single-argument `require(...)` specifiers across
/// `pre.body` before emitting `pre` inside a `--split-modules` record.
pub(crate) fn rewrite_split_prepared_func(ctx: &SplitRequireContext<'_>, pre: &mut PreparedFunc) {
    if (ctx.id_to_planned_idx.is_empty() && ctx.spec_to_idx.is_empty())
        || !nodes_have_require_call(&pre.body)
    {
        return;
    }
    let mut rewritten_temps = BTreeSet::new();
    let mut stack: Vec<&mut [SNode]> = vec![pre.body.as_mut_slice()];
    while let Some(slice) = stack.pop() {
        let Some((first, rest)) = slice.split_first_mut() else {
            continue;
        };
        if !rest.is_empty() {
            stack.push(rest);
        }
        match first {
            SNode::Stmts(leaves) => {
                for expr in leaves.iter_mut().flat_map(leaf_exprs_mut) {
                    rewrite_require_calls_in_expr(ctx, expr, &mut rewritten_temps);
                }
            }
            SNode::If {
                cond,
                then,
                otherwise,
            } => {
                rewrite_require_calls_in_expr(ctx, cond, &mut rewritten_temps);
                stack.push(otherwise);
                stack.push(then);
            }
            SNode::While { cond, body, .. } => {
                if let Some(c) = cond {
                    rewrite_require_calls_in_expr(ctx, c, &mut rewritten_temps);
                }
                stack.push(body);
            }
            SNode::DoWhile { body, cond, .. } => {
                rewrite_require_calls_in_expr(ctx, cond, &mut rewritten_temps);
                stack.push(body);
            }
            SNode::ForOf { iter: e, body, .. } | SNode::ForIn { obj: e, body, .. } => {
                rewrite_require_calls_in_expr(ctx, e, &mut rewritten_temps);
                stack.push(body);
            }
            SNode::Switch { disc, cases } => {
                rewrite_require_calls_in_expr(ctx, disc, &mut rewritten_temps);
                for case in cases.iter_mut().rev() {
                    for test in &mut case.tests {
                        rewrite_require_calls_in_expr(ctx, test, &mut rewritten_temps);
                    }
                    stack.push(&mut case.body);
                }
            }
            SNode::Try {
                body,
                catches,
                finally,
                ..
            } => {
                if let Some(fin) = finally {
                    stack.push(fin);
                }
                for catch in catches.iter_mut().rev() {
                    stack.push(&mut catch.body);
                }
                stack.push(body);
            }
            SNode::Block(body) | SNode::Labeled { body, .. } => stack.push(body),
            SNode::Break { .. } | SNode::Continue { .. } | SNode::Honest(_) => {}
        }
    }

    if !rewritten_temps.is_empty() {
        let mut uses = BTreeMap::new();
        crate::folds::count_temp_uses(&pre.body, &mut uses);
        rewritten_temps.retain(|vid| uses.get(vid).copied().unwrap_or(0) == 0);
        if !rewritten_temps.is_empty() {
            crate::folds::sweep_dead_decls(&mut pre.body, &rewritten_temps);
        }
    }
}
