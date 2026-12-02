//! Declarative ArkTS widget, property-bag, modifier, and expression emission (`0` recursion).

use std::collections::{BTreeMap, BTreeSet};

use erek_decompile::sugar::{Emitter, Expr, Lit, ObjEntry, is_legal_ident};

use super::fields::{ArkUiExprCtx, resolve_expr};
use super::raw_ident_of;
use super::ui_node::UiNode;

enum PropValSrc<'a> {
    Lit(&'a Lit),
    Expr(&'a Expr),
}

struct PropFrame<'a> {
    pending: std::vec::IntoIter<(String, PropValSrc<'a>)>,
    ordered_keys: Vec<String>,
    values: BTreeMap<String, String>,
    pop_ident: Option<String>,
    parent_key: Option<String>,
}

fn try_make_prop_frame<'a>(
    raw_e: &'a Expr,
    obj_stores: &'a BTreeMap<String, Vec<(String, Expr)>>,
    env: &'a BTreeMap<String, Expr>,
    active_objs: &mut BTreeSet<String>,
    parent_key: Option<String>,
) -> Option<PropFrame<'a>> {
    let raw_id = raw_ident_of(raw_e);
    if let Some(id) = &raw_id
        && active_objs.contains(id)
    {
        return None;
    }
    let e = resolve_expr(raw_e, env);
    let extra = raw_id.as_ref().and_then(|id| obj_stores.get(id));
    match e {
        Expr::ObjectBuild { entries } => {
            let pop_ident = raw_id.filter(|id| obj_stores.contains_key(id));
            if let Some(id) = &pop_ident {
                active_objs.insert(id.clone());
            }
            let mut items: Vec<(String, PropValSrc<'a>)> = Vec::new();
            for entry in entries {
                if let ObjEntry::KeyValue(Lit::String(k), value) = entry {
                    items.push((k.clone(), PropValSrc::Expr(resolve_expr(value, env))));
                }
            }
            if let Some(stores) = extra {
                for (k, value) in stores {
                    items.push((k.clone(), PropValSrc::Expr(value)));
                }
            }
            Some(PropFrame {
                pending: items.into_iter(),
                ordered_keys: Vec::new(),
                values: BTreeMap::new(),
                pop_ident,
                parent_key,
            })
        }
        Expr::ObjectLit { entries } => {
            let pop_ident = raw_id.filter(|id| obj_stores.contains_key(id));
            if let Some(id) = &pop_ident {
                active_objs.insert(id.clone());
            }
            let mut items: Vec<(String, PropValSrc<'a>)> = Vec::new();
            for (k, v) in entries {
                if let Lit::String(ks) = k {
                    items.push((ks.clone(), PropValSrc::Lit(v)));
                }
            }
            if let Some(stores) = extra {
                for (k, value) in stores {
                    items.push((k.clone(), PropValSrc::Expr(value)));
                }
            }
            Some(PropFrame {
                pending: items.into_iter(),
                ordered_keys: Vec::new(),
                values: BTreeMap::new(),
                pop_ident,
                parent_key,
            })
        }
        _ => None,
    }
}

fn render_leaf_prop_val(
    em: &mut Emitter<'_>,
    rv: &Expr,
    env: &BTreeMap<String, Expr>,
    ctx: &ArkUiExprCtx,
) -> String {
    if let Expr::PropName { object, name, .. } = rv
        && is_this_alias_expr(object, env, &ctx.this_aliases)
    {
        if let Some(prop) = name.strip_prefix("__")
            && !prop.is_empty()
        {
            return format!("${prop}");
        }
        if ctx.link_names.contains(name) {
            return format!("${name}");
        }
    }
    render_clean_expr(em, rv, env, &ctx.this_aliases, &ctx.decorated_names)
}

pub(super) fn render_props_object(
    em: &mut Emitter<'_>,
    raw_e: &Expr,
    obj_stores: &BTreeMap<String, Vec<(String, Expr)>>,
    env: &BTreeMap<String, Expr>,
    ctx: &ArkUiExprCtx,
) -> Option<String> {
    let mut active_objs = BTreeSet::new();
    let Some(root_frame) = try_make_prop_frame(raw_e, obj_stores, env, &mut active_objs, None)
    else {
        let e = resolve_expr(raw_e, env);
        return Some(render_clean_expr(
            em,
            e,
            env,
            &ctx.this_aliases,
            &ctx.decorated_names,
        ));
    };

    let mut frames = vec![root_frame];
    let mut completed: Option<(String, String)> = None;

    while let Some(top) = frames.last_mut() {
        if let Some((k, v_str)) = completed.take() {
            if !top.values.contains_key(&k) {
                top.ordered_keys.push(k.clone());
            }
            top.values.insert(k, v_str);
        }
        if let Some((k, src)) = top.pending.next() {
            match src {
                PropValSrc::Lit(lit) => {
                    let vs = em.render_lit_js(lit);
                    if !top.values.contains_key(&k) {
                        top.ordered_keys.push(k.clone());
                    }
                    top.values.insert(k, vs);
                }
                PropValSrc::Expr(raw_rv) => {
                    let rv = resolve_expr(raw_rv, env);
                    if matches!(rv, Expr::ObjectBuild { .. } | Expr::ObjectLit { .. })
                        && let Some(child_frame) = try_make_prop_frame(
                            raw_rv,
                            obj_stores,
                            env,
                            &mut active_objs,
                            Some(k.clone()),
                        )
                    {
                        frames.push(child_frame);
                    } else {
                        let vs = render_leaf_prop_val(em, rv, env, ctx);
                        if !top.values.contains_key(&k) {
                            top.ordered_keys.push(k.clone());
                        }
                        top.values.insert(k, vs);
                    }
                }
            }
            continue;
        }

        let Some(done) = frames.pop() else {
            break;
        };
        if let Some(id) = done.pop_ident {
            active_objs.remove(&id);
        }
        let formatted = format_kv_map(done.ordered_keys, done.values);
        match done.parent_key {
            None => return Some(formatted),
            Some(pk) => completed = Some((pk, formatted)),
        }
    }
    None
}

fn is_this_alias_expr(
    e: &Expr,
    env: &BTreeMap<String, Expr>,
    this_aliases: &BTreeSet<String>,
) -> bool {
    match e {
        Expr::Ident(s) | Expr::Temp { name: s, .. } if this_aliases.contains(s) => true,
        _ => match resolve_expr(e, env) {
            Expr::Ident(s) | Expr::Temp { name: s, .. } => this_aliases.contains(s),
            _ => false,
        },
    }
}

fn format_kv_map(ordered_keys: Vec<String>, mut values: BTreeMap<String, String>) -> String {
    if ordered_keys.is_empty() {
        return "{}".to_string();
    }
    let parts: Vec<String> = ordered_keys
        .into_iter()
        .filter_map(|k| {
            let v = values.remove(&k)?;
            if is_legal_ident(&k) {
                Some(format!("{k}: {v}"))
            } else {
                Some(format!("{}: {v}", erek_decompile::sugar::render_string(&k)))
            }
        })
        .collect();
    format!("{{ {} }}", parts.join(", "))
}

pub(super) fn unwrap_foreach_item_gen<'a>(
    e: &'a Expr,
    env: &'a BTreeMap<String, Expr>,
) -> Option<&'a Expr> {
    let resolved = resolve_expr(e, env);
    if let Expr::Closure { .. } = resolved {
        return Some(resolved);
    }
    if let Expr::ObjectBuild { entries } = resolved {
        for entry in entries {
            if let ObjEntry::KeyValue(_, value) = entry
                && matches!(resolve_expr(value, env), Expr::Closure { .. })
            {
                return Some(resolve_expr(value, env));
            }
        }
    }
    None
}

pub(super) fn render_call_args_clean(
    em: &mut Emitter<'_>,
    args: &[Expr],
    env: &BTreeMap<String, Expr>,
    ctx: &ArkUiExprCtx,
    strip_nav_meta: bool,
) -> String {
    let mut rendered = Vec::new();
    for (idx, a) in args.iter().enumerate() {
        let ra = resolve_expr(a, env);
        if strip_nav_meta && idx == 1 && is_navigation_meta_obj(ra) {
            continue;
        }
        if matches!(ra, Expr::ObjectBuild { .. } | Expr::ObjectLit { .. })
            && let Some(obj_s) = render_props_object(em, a, &BTreeMap::new(), env, ctx)
        {
            rendered.push(obj_s);
            continue;
        }
        rendered.push(render_clean_expr(
            em,
            ra,
            env,
            &ctx.this_aliases,
            &ctx.decorated_names,
        ));
    }
    rendered.join(", ")
}

fn is_navigation_meta_obj(e: &Expr) -> bool {
    match e {
        Expr::ObjectBuild { entries } => entries.iter().any(|entry| {
            matches!(
                entry,
                ObjEntry::KeyValue(Lit::String(k), _) if k == "isUserCreateStack" || k == "pagePath"
            )
        }),
        Expr::ObjectLit { entries } => entries.iter().any(
            |(k, _)| matches!(k, Lit::String(ks) if ks == "isUserCreateStack" || ks == "pagePath"),
        ),
        _ => false,
    }
}

/// AST-level rewrite of ArkUI `this` capture aliases and observed `__prop`
/// backing accesses BEFORE printing (`#87.6`): string literals and `new.target`
/// are never modified.
fn rewrite_arkui_expr(
    root: &Expr,
    env: &BTreeMap<String, Expr>,
    this_aliases: &BTreeSet<String>,
    decorated_names: &BTreeSet<String>,
) -> Expr {
    let mut cloned = root.clone();
    // Iterative heap workstack over mutable `Expr` nodes (`(ptr, expanded)` is
    // avoided via `#![forbid(unsafe_code)]`; instead we rewrite top-down on
    // `Ident`/`Temp`/`PropName` using a safe mutable borrow stack!).
    let mut stack: Vec<&mut Expr> = vec![&mut cloned];
    while let Some(cur) = stack.pop() {
        if is_this_alias_expr(cur, env, this_aliases) {
            *cur = Expr::Ident("this".to_string());
            continue;
        }
        if let Expr::PropName {
            object,
            name,
            dot_legal,
        } = cur
            && is_this_alias_expr(object, env, this_aliases)
        {
            **object = Expr::Ident("this".to_string());
            if let Some(stripped) = name.strip_prefix("__")
                && !stripped.is_empty()
                && (decorated_names.is_empty() || decorated_names.contains(stripped))
            {
                let clean = stripped.to_string();
                *dot_legal = is_legal_ident(&clean);
                *name = clean;
            }
            continue;
        }
        stack.extend(erek_decompile::sugar::expr_children_mut(cur));
    }
    cloned
}

pub(super) fn render_clean_expr(
    em: &mut Emitter<'_>,
    e: &Expr,
    env: &BTreeMap<String, Expr>,
    this_aliases: &BTreeSet<String>,
    decorated_names: &BTreeSet<String>,
) -> String {
    let rewritten = rewrite_arkui_expr(e, env, this_aliases, decorated_names);
    em.estr(&rewritten)
}

pub(super) fn render_ui_nodes(nodes: &[UiNode], indent: usize, out: &mut String) {
    enum RenderTask<'a> {
        Nodes { slice: &'a [UiNode], indent: usize },
        Raw(String),
    }

    let mut stack = vec![RenderTask::Nodes {
        slice: nodes,
        indent,
    }];
    while let Some(task) = stack.pop() {
        match task {
            RenderTask::Raw(s) => out.push_str(&s),
            RenderTask::Nodes { slice, indent } => {
                let Some((node, rest)) = slice.split_first() else {
                    continue;
                };
                if !rest.is_empty() {
                    stack.push(RenderTask::Nodes {
                        slice: rest,
                        indent,
                    });
                }
                let pad = "  ".repeat(indent);
                match node {
                    UiNode::Component {
                        name,
                        args,
                        attrs,
                        children,
                    } => {
                        if children.is_empty() {
                            out.push_str(&format!("{pad}{name}({args})"));
                            for (aname, aargs) in attrs {
                                out.push_str(&format!("\n{pad}  .{aname}({aargs})"));
                            }
                            out.push('\n');
                        } else {
                            out.push_str(&format!("{pad}{name}({args}) {{\n"));
                            let mut close = format!("{pad}}}");
                            for (aname, aargs) in attrs {
                                close.push_str(&format!("\n{pad}  .{aname}({aargs})"));
                            }
                            close.push('\n');
                            stack.push(RenderTask::Raw(close));
                            stack.push(RenderTask::Nodes {
                                slice: children,
                                indent: indent + 1,
                            });
                        }
                    }
                    UiNode::CustomChild { name, props } => match props {
                        Some(p) => out.push_str(&format!("{pad}{name}({p})\n")),
                        None => out.push_str(&format!("{pad}{name}()\n")),
                    },
                    UiNode::If {
                        cond,
                        then_body,
                        else_body,
                    } => {
                        out.push_str(&format!("{pad}if ({cond}) {{\n"));
                        if else_body.is_empty() {
                            stack.push(RenderTask::Raw(format!("{pad}}}\n")));
                            stack.push(RenderTask::Nodes {
                                slice: then_body,
                                indent: indent + 1,
                            });
                        } else {
                            stack.push(RenderTask::Raw(format!("{pad}}}\n")));
                            stack.push(RenderTask::Nodes {
                                slice: else_body,
                                indent: indent + 1,
                            });
                            stack.push(RenderTask::Raw(format!("{pad}}} else {{\n")));
                            stack.push(RenderTask::Nodes {
                                slice: then_body,
                                indent: indent + 1,
                            });
                        }
                    }
                    UiNode::ForEach {
                        is_lazy,
                        arr,
                        item_param,
                        idx_param,
                        body,
                        key_gen,
                    } => {
                        let kw = if *is_lazy { "LazyForEach" } else { "ForEach" };
                        let params = match idx_param {
                            Some(ix) => format!("({item_param}, {ix})"),
                            None => format!("({item_param})"),
                        };
                        out.push_str(&format!("{pad}{kw}({arr}, {params} => {{\n"));
                        let close = match key_gen {
                            Some(k) => format!("{pad}}}, {k})\n"),
                            None => format!("{pad}}})\n"),
                        };
                        stack.push(RenderTask::Raw(close));
                        stack.push(RenderTask::Nodes {
                            slice: body,
                            indent: indent + 1,
                        });
                    }
                    UiNode::RawStmt(text) => {
                        for line in text.lines() {
                            out.push_str(&format!("{pad}{line}\n"));
                        }
                    }
                }
            }
        }
    }
}
