//! ArkUI `ViewPU` / `View` constructor `@State` / `@Prop` / `@Link` / `@Provide` /
//! `@Consume` / `@StorageLink` / `@StorageProp` / `@LocalStorage*` field recovery.

use std::collections::{BTreeMap, BTreeSet};

use erek_decompile::sugar::{Emitter, Expr, Leaf, Lit, SNode, Stmt, is_legal_ident, sanitize};
use erek_ir::op::CallKind;

use super::ui_emit::render_clean_expr;

#[derive(Clone, Debug)]
pub(super) enum ArkField {
    State {
        name: String,
        init: Option<String>,
    },
    Prop {
        name: String,
    },
    Link {
        name: String,
    },
    ObjectLink {
        name: String,
    },
    Provide {
        alias: String,
        name: String,
        init: Option<String>,
    },
    Consume {
        alias: String,
        name: String,
    },
    LocalStorageLink {
        key: String,
        name: String,
        init: String,
    },
    LocalStorageProp {
        key: String,
        name: String,
        init: String,
    },
    StorageLink {
        key: String,
        name: String,
        init: String,
    },
    StorageProp {
        key: String,
        name: String,
        init: String,
    },
    Plain {
        name: String,
        init: String,
    },
}

pub(super) fn collect_const_bindings(nodes: &[SNode]) -> BTreeMap<String, Expr> {
    let mut map = BTreeMap::new();
    let mut stack: Vec<std::slice::Iter<'_, SNode>> = vec![nodes.iter()];
    while let Some(iter) = stack.last_mut() {
        let Some(n) = iter.next() else {
            stack.pop();
            continue;
        };
        match n {
            SNode::Stmts(leaves) => {
                for l in leaves {
                    match l {
                        Leaf::Raw(Stmt::Declare { name, value, .. }) => {
                            map.insert(name.clone(), value.clone());
                        }
                        Leaf::Raw(Stmt::LexStore { name, value, .. }) => {
                            map.entry(name.clone()).or_insert_with(|| value.clone());
                        }
                        _ => {}
                    }
                }
            }
            SNode::Block(body) | SNode::Labeled { body, .. } => {
                stack.push(body.iter());
            }
            SNode::If {
                then, otherwise, ..
            } => {
                stack.push(otherwise.iter());
                stack.push(then.iter());
            }
            _ => {}
        }
    }
    map
}

pub(super) fn resolve_expr<'a>(mut e: &'a Expr, env: &'a BTreeMap<String, Expr>) -> &'a Expr {
    for _ in 0..8 {
        match e {
            Expr::Temp { name, .. } | Expr::Ident(name) => match env.get(name) {
                Some(next) => e = next,
                None => break,
            },
            _ => break,
        }
    }
    e
}

pub(super) fn ident_of(e: &Expr, env: &BTreeMap<String, Expr>) -> Option<String> {
    match resolve_expr(e, env) {
        Expr::Ident(s) | Expr::Temp { name: s, .. } => Some(base_ident(s).to_string()),
        _ => None,
    }
}

pub(super) fn base_ident(s: &str) -> &str {
    match s.split_once('$') {
        Some((prefix, suffix)) if suffix.chars().all(|c: char| c.is_ascii_digit()) => prefix,
        _ => s,
    }
}

#[derive(Clone)]
pub(super) struct ArkUiExprCtx {
    pub(super) this_aliases: BTreeSet<String>,
    pub(super) decorated_names: BTreeSet<String>,
    pub(super) link_names: BTreeSet<String>,
}

pub(super) fn collect_this_aliases(nodes: &[SNode], aliases: &mut BTreeSet<String>) {
    let mut grew = true;
    while grew {
        grew = false;
        walk_ctor_stmts(nodes, &mut |stmt| {
            if let Stmt::Declare { name, value, .. } | Stmt::LexStore { name, value, .. } = stmt
                && let Expr::Ident(src) | Expr::Temp { name: src, .. } = value
                && aliases.contains(src)
            {
                if aliases.insert(name.clone()) {
                    grew = true;
                }
                let san = sanitize(name);
                if aliases.insert(san) {
                    grew = true;
                }
            }
        });
    }
}

pub(super) fn extract_arkui_fields(
    em: &mut Emitter<'_>,
    ctor_body: &[SNode],
    this_aliases: &BTreeSet<String>,
) -> Vec<ArkField> {
    let env = collect_const_bindings(ctor_body);
    let empty_dec = BTreeSet::new();
    let mut fields: Vec<ArkField> = Vec::new();
    let mut provided_aliases: BTreeMap<String, String> = BTreeMap::new();

    walk_ctor_stmts(ctor_body, &mut |stmt| {
        if let Stmt::Expr(Expr::Call { callee, args, .. }) = stmt
            && is_method_named(callee, "addProvidedVar", &env)
            && args.len() >= 2
            && let Some(alias) = string_lit(args.first(), &env)
            && let Some(prop) = backing_prop_name(&args[1], &env)
        {
            provided_aliases.insert(prop, alias);
        }
    });

    let mut seen = BTreeSet::new();
    walk_ctor_stmts(ctor_body, &mut |stmt| {
        let Stmt::StoreProp {
            name: raw_prop,
            value,
            ..
        } = stmt
        else {
            return;
        };
        if raw_prop == "paramsGenerator_" {
            return;
        }
        let val = resolve_expr(value, &env);
        if let Some(prop) = raw_prop.strip_prefix("__") {
            if prop.is_empty() || !seen.insert(prop.to_string()) {
                return;
            }
            let prop_name = prop.to_string();
            match val {
                Expr::Call {
                    callee,
                    args,
                    kind: CallKind::New,
                    ..
                } => {
                    let wrapper = ident_of(callee, &env).unwrap_or_default();
                    let init_str = args
                        .first()
                        .map(|a| {
                            render_clean_expr(
                                em,
                                resolve_expr(a, &env),
                                &env,
                                this_aliases,
                                &empty_dec,
                            )
                        })
                        .filter(|s| s != "undefined");
                    match wrapper.as_str() {
                        "ObservedPropertySimplePU"
                        | "ObservedPropertyObjectPU"
                        | "ObservedPropertySimple"
                        | "ObservedPropertyObject" => {
                            if let Some(alias) = provided_aliases.get(&prop_name) {
                                fields.push(ArkField::Provide {
                                    alias: alias.clone(),
                                    name: prop_name,
                                    init: init_str,
                                });
                            } else {
                                fields.push(ArkField::State {
                                    name: prop_name,
                                    init: init_str,
                                });
                            }
                        }
                        "SynchedPropertySimpleOneWayPU"
                        | "SynchedPropertyObjectOneWayPU"
                        | "SynchedPropertySimpleOneWay"
                        | "SynchedPropertyObjectOneWay" => {
                            fields.push(ArkField::Prop { name: prop_name });
                        }
                        "SynchedPropertySimpleTwoWayPU"
                        | "SynchedPropertyObjectTwoWayPU"
                        | "SynchedPropertySimpleTwoWay"
                        | "SynchedPropertyObjectTwoWay" => {
                            fields.push(ArkField::Link { name: prop_name });
                        }
                        "SynchedPropertyNesedObjectPU" | "SynchedPropertyNestedObjectPU" => {
                            fields.push(ArkField::ObjectLink { name: prop_name });
                        }
                        _ => {}
                    }
                }
                Expr::Call { callee, args, .. } => {
                    if is_method_named(callee, "initializeConsume", &env) {
                        let alias =
                            string_lit(args.first(), &env).unwrap_or_else(|| prop_name.clone());
                        fields.push(ArkField::Consume {
                            alias,
                            name: prop_name,
                        });
                    } else if is_method_named(callee, "createLocalStorageLink", &env) {
                        let key =
                            string_lit(args.first(), &env).unwrap_or_else(|| prop_name.clone());
                        let init = args
                            .get(1)
                            .map(|a| {
                                render_clean_expr(
                                    em,
                                    resolve_expr(a, &env),
                                    &env,
                                    this_aliases,
                                    &empty_dec,
                                )
                            })
                            .unwrap_or_else(|| "undefined".to_string());
                        fields.push(ArkField::LocalStorageLink {
                            key,
                            name: prop_name,
                            init,
                        });
                    } else if is_method_named(callee, "createLocalStorageProp", &env) {
                        let key =
                            string_lit(args.first(), &env).unwrap_or_else(|| prop_name.clone());
                        let init = args
                            .get(1)
                            .map(|a| {
                                render_clean_expr(
                                    em,
                                    resolve_expr(a, &env),
                                    &env,
                                    this_aliases,
                                    &empty_dec,
                                )
                            })
                            .unwrap_or_else(|| "undefined".to_string());
                        fields.push(ArkField::LocalStorageProp {
                            key,
                            name: prop_name,
                            init,
                        });
                    } else if is_method_named(callee, "setAndLink", &env)
                        || is_method_named(callee, "createStorageLink", &env)
                    {
                        let key =
                            string_lit(args.first(), &env).unwrap_or_else(|| prop_name.clone());
                        let init = args
                            .get(1)
                            .map(|a| {
                                render_clean_expr(
                                    em,
                                    resolve_expr(a, &env),
                                    &env,
                                    this_aliases,
                                    &empty_dec,
                                )
                            })
                            .unwrap_or_else(|| "undefined".to_string());
                        fields.push(ArkField::StorageLink {
                            key,
                            name: prop_name,
                            init,
                        });
                    } else if is_method_named(callee, "setAndProp", &env)
                        || is_method_named(callee, "createStorageProp", &env)
                    {
                        let key =
                            string_lit(args.first(), &env).unwrap_or_else(|| prop_name.clone());
                        let init = args
                            .get(1)
                            .map(|a| {
                                render_clean_expr(
                                    em,
                                    resolve_expr(a, &env),
                                    &env,
                                    this_aliases,
                                    &empty_dec,
                                )
                            })
                            .unwrap_or_else(|| "undefined".to_string());
                        fields.push(ArkField::StorageProp {
                            key,
                            name: prop_name,
                            init,
                        });
                    }
                }
                _ => {}
            }
        } else if is_legal_ident(raw_prop) && seen.insert(raw_prop.clone()) {
            let init = render_clean_expr(em, val, &env, this_aliases, &empty_dec);
            fields.push(ArkField::Plain {
                name: raw_prop.clone(),
                init,
            });
        }
    });

    fields
}

pub(super) fn walk_ctor_stmts(nodes: &[SNode], f: &mut impl FnMut(&Stmt)) {
    let mut stack: Vec<std::slice::Iter<'_, SNode>> = vec![nodes.iter()];
    while let Some(iter) = stack.last_mut() {
        let Some(n) = iter.next() else {
            stack.pop();
            continue;
        };
        match n {
            SNode::Stmts(leaves) => {
                for l in leaves {
                    if let Leaf::Raw(s) = l {
                        f(s);
                    }
                }
            }
            SNode::Block(body) | SNode::Labeled { body, .. } => {
                stack.push(body.iter());
            }
            SNode::If {
                then, otherwise, ..
            } => {
                stack.push(otherwise.iter());
                stack.push(then.iter());
            }
            _ => {}
        }
    }
}

pub(super) fn is_method_named(callee: &Expr, target: &str, env: &BTreeMap<String, Expr>) -> bool {
    match resolve_expr(callee, env) {
        Expr::PropName { name, .. } => name == target,
        Expr::Ident(s) | Expr::Temp { name: s, .. } => base_ident(s) == target,
        _ => false,
    }
}

pub(super) fn string_lit(e: Option<&Expr>, env: &BTreeMap<String, Expr>) -> Option<String> {
    match resolve_expr(e?, env) {
        Expr::Lit(Lit::String(s)) => Some(s.clone()),
        _ => None,
    }
}

pub(super) fn backing_prop_name(e: &Expr, env: &BTreeMap<String, Expr>) -> Option<String> {
    match resolve_expr(e, env) {
        Expr::PropName { name, .. } => name.strip_prefix("__").map(str::to_string),
        Expr::Ident(s) | Expr::Temp { name: s, .. } => {
            base_ident(s).strip_prefix("__").map(str::to_string)
        }
        _ => None,
    }
}
