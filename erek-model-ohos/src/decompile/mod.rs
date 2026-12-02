//! OpenHarmony ArkTS / ArkUI declarative UI sugar recovery and OHMUrl
//! `--split-modules` path policy (`feature = "decompile"`, `ADR-26` §3, `#109`).
//!
//! Reconstructs `ets_loader` / `ui2abc`-lowered imperative `ViewPU` / `View`
//! classes back into readable ArkTS declarative `@Entry` / `@Component struct`
//! definitions via [`ArkUiDecompileExtension`], and rewrites `@bundle:`,
//! `@package:`, and `@normalized:` OHMUrl specifiers into navigable POSIX
//! relative imports via [`OHOS_SPLIT_POLICY`].

use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, OnceLock};

use erek_decompile::sugar::{
    DecompileExtension, EmitOptions, Emitter, Expr, Leaf, PreparedFunc, SNode, SplitPathPolicy,
    Stmt, strip_known_ext,
};
use erek_ir::id::FuncId;

use crate::ohmurl::OhmUrl;

mod fields;
mod struct_emit;
mod ui_emit;
mod ui_node;
mod ui_tree;

use self::fields::{collect_const_bindings, resolve_expr, string_lit};
use self::struct_emit::{
    clean_component_name, emit_arkui_struct, extract_entry_registration, is_class_alias_store,
    is_finalize_construction_polyfill, is_prototype_touch, is_pure_arkui_main_setup,
    is_view_heritage, precompute_arkui_components,
};

fn ohos_extra_record_keys(record_name: &str, out: &mut Vec<String>) {
    if let Some(u) = OhmUrl::parse(record_name)
        && !u.bundle_name.is_empty()
    {
        out.push(format!("{}/{}", u.bundle_name, u.import_path));
    }
}

fn ohos_internal_bundle_lookup_keys(raw: &str) -> Option<Vec<String>> {
    let parsed_ohm = OhmUrl::parse(raw)?;
    if !parsed_ohm.is_internal_bundle_url() {
        return None;
    }

    let peeled = parsed_ohm.import_path;
    let mut lookup_candidates = vec![
        peeled.to_string(),
        peeled.replace('@', "/"),
        strip_known_ext(peeled).to_string(),
    ];
    if !parsed_ohm.bundle_name.is_empty() {
        let with_bundle = format!("{}/{}", parsed_ohm.bundle_name, peeled);
        lookup_candidates.push(strip_known_ext(&with_bundle).to_string());
        lookup_candidates.push(with_bundle);
    }
    if !parsed_ohm.module_name.is_empty() && !peeled.starts_with(parsed_ohm.module_name) {
        let with_mod = format!("{}/{}", parsed_ohm.module_name, peeled);
        lookup_candidates.push(strip_known_ext(&with_mod).to_string());
        lookup_candidates.push(with_mod);
    }
    Some(lookup_candidates)
}

/// OpenHarmony / HarmonyOS NEXT [`SplitPathPolicy`] for `erek-decompile`
/// `--split-modules` directory-tree emission.
pub const OHOS_SPLIT_POLICY: SplitPathPolicy = SplitPathPolicy {
    strip_descriptor: OhmUrl::strip_descriptor,
    is_external_sdk: OhmUrl::is_sdk_specifier,
    peel_logical_path: OhmUrl::peel_ohmurl_path,
    extra_record_keys: ohos_extra_record_keys,
    internal_bundle_lookup_keys: ohos_internal_bundle_lookup_keys,
};

/// Pluggable ArkTS / ArkUI `@Entry` / `@Component struct` & `build()` syntax-sugar
/// [`DecompileExtension`].
#[derive(Clone, Copy, Debug, Default)]
pub struct ArkUiDecompileExtension;

impl DecompileExtension for ArkUiDecompileExtension {
    fn default_split_ext(&self) -> Option<&'static str> {
        Some("ets")
    }

    fn suppress_split_preamble(&self) -> bool {
        true
    }

    fn retain_inline_prepared(&self) -> bool {
        true
    }

    fn main_suppressed_let_names(&self, pre: &PreparedFunc) -> BTreeSet<String> {
        arkui_main_struct_names(pre)
    }

    fn precompute_components(&self, em: &mut Emitter<'_>, func: FuncId) {
        precompute_arkui_components(em, func);
    }

    fn try_emit_module_init(&self, em: &mut Emitter<'_>, func: FuncId, out: &mut String) -> bool {
        try_emit_arkui_main(em, func, out)
    }
}

/// Return a shared [`Arc<dyn DecompileExtension>`] instance for [`ArkUiDecompileExtension`].
#[must_use]
pub fn arkui_extension() -> Arc<dyn DecompileExtension> {
    static EXT: OnceLock<Arc<dyn DecompileExtension>> = OnceLock::new();
    Arc::clone(EXT.get_or_init(|| Arc::new(ArkUiDecompileExtension)))
}

/// Build [`EmitOptions`] preconfigured with [`arkui_extension`] and [`OHOS_SPLIT_POLICY`].
#[must_use]
pub fn arkui_emit_options() -> EmitOptions {
    EmitOptions {
        extension: Some(arkui_extension()),
        split_policy: Some(OHOS_SPLIT_POLICY),
        ..EmitOptions::default()
    }
}

#[derive(Default)]
struct MainArkUiPlan {
    has_view_class: bool,
    view_classes: BTreeSet<String>,
    struct_names: BTreeSet<String>,
    proto_to_class: BTreeMap<String, String>,
    extra_methods: BTreeMap<String, Vec<(String, FuncId)>>,
    dead_temps: BTreeSet<String>,
    live_idents: BTreeSet<String>,
    polyfill_phis: BTreeSet<String>,
    entry_targets: BTreeSet<String>,
}

/// Return the top-level ArkUI `struct` names that [`try_emit_arkui_main`] will
/// emit for `func`, so module-level `let <StructName>;` predeclarations can be
/// suppressed in `--split-modules --arkui` output.
fn arkui_main_struct_names(pre: &PreparedFunc) -> BTreeSet<String> {
    let env = collect_const_bindings(pre.body());
    let mut plan = MainArkUiPlan::default();
    scan_main_body(pre.body(), &env, &mut plan);
    if plan.has_view_class {
        plan.struct_names
    } else {
        BTreeSet::new()
    }
}

/// Attempt to emit `func_main_0` at module top-level under `--arkui` by
/// unwrapping `ets_loader`'s `finalizeConstruction` polyfill and
/// `registerNamedRoute` / `loadDocument` registration calls around `@Component`
/// classes. Returns `true` if handled.
fn try_emit_arkui_main(em: &mut Emitter<'_>, func: FuncId, out: &mut String) -> bool {
    if em.module().func(func).is_none() {
        return false;
    }
    let (env, plan) = {
        let pre = em.peek_prepared(func, true);
        let env = collect_const_bindings(pre.body());
        let mut plan = MainArkUiPlan::default();
        scan_main_body(pre.body(), &env, &mut plan);
        if !plan.has_view_class {
            return false;
        }
        (env, plan)
    };

    let (rf, body) = em.func_nodes(func, true);
    em.stats_mut().functions += 1;
    em.set_current_fn_has_fallback(false);
    em.set_current_kind(rf.kind);

    for n in &body {
        emit_arkui_main_node(em, n, &env, &plan, out);
    }

    if em.current_fn_has_fallback() {
        em.stats_mut().functions_with_fallbacks += 1;
    }
    true
}

fn scan_main_body(nodes: &[SNode], env: &BTreeMap<String, Expr>, plan: &mut MainArkUiPlan) {
    // Pass 1: discover ViewPU/View classes, prototype aliases, and polyfill phis.
    for n in nodes {
        match n {
            SNode::If {
                cond,
                then,
                otherwise,
            } if is_finalize_construction_polyfill(cond, then, otherwise, env) => {
                collect_phi_targets(then, &mut plan.polyfill_phis);
                collect_phi_targets(otherwise, &mut plan.polyfill_phis);
            }
            SNode::Stmts(leaves) => {
                for l in leaves {
                    let Leaf::Raw(stmt) = l else { continue };
                    match stmt {
                        Stmt::Declare { name, value, .. } => {
                            if let Expr::Class { heritage, .. } = value
                                && is_view_heritage(heritage.as_deref(), env)
                            {
                                plan.has_view_class = true;
                                plan.view_classes.insert(name.clone());
                                plan.struct_names.insert(clean_component_name(name));
                            }
                            if let Expr::PropName {
                                object,
                                name: prop_name,
                                ..
                            } = value
                                && prop_name == "prototype"
                                && let Some(cls_var) = raw_ident_of(object)
                                && plan.view_classes.contains(&cls_var)
                            {
                                plan.proto_to_class.insert(name.clone(), cls_var);
                            }
                            if let Some(t) = extract_entry_registration(value, env) {
                                plan.entry_targets.insert(t);
                            }
                        }
                        Stmt::Expr(e) | Stmt::LexStore { value: e, .. } => {
                            if let Expr::Class { heritage, .. } = e
                                && is_view_heritage(heritage.as_deref(), env)
                            {
                                plan.has_view_class = true;
                            }
                            if let Some(t) = extract_entry_registration(e, env) {
                                plan.entry_targets.insert(t);
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    // Pass 2: collect prototype-overflow methods and accessor-descriptor temps
    // attached to `<ViewClass>.prototype` after `DefineClass`.
    for n in nodes {
        let SNode::Stmts(leaves) = n else { continue };
        for l in leaves {
            let Leaf::Raw(stmt) = l else { continue };
            match stmt {
                Stmt::DefineMethod {
                    object, name, func, ..
                }
                | Stmt::StoreProp {
                    object,
                    name,
                    value: func,
                    ..
                } => {
                    if let Some(pvar) = raw_ident_of(object)
                        && let Some(cls_var) = plan.proto_to_class.get(&pvar).cloned()
                        && let Expr::Closure { body: mfid, .. } = resolve_expr(func, env)
                        && !name.starts_with("#~@")
                    {
                        let list = plan.extra_methods.entry(cls_var).or_default();
                        if !list.iter().any(|(m, f)| m == name || f == mfid) {
                            list.push((name.clone(), *mfid));
                        }
                    }
                }
                Stmt::Expr(Expr::DefineGetterSetter {
                    obj,
                    key,
                    getter,
                    setter,
                }) => {
                    if let Some(pvar) = raw_ident_of(obj)
                        && plan.proto_to_class.contains_key(&pvar)
                    {
                        for operand in [key.as_ref(), getter.as_ref(), setter.as_ref()] {
                            if let Some(id) = raw_ident_of(operand) {
                                plan.dead_temps.insert(id);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // Pass 3: collect identifier/temp references across all SURVIVING statements
    // and control-flow headers of `func_main_0` so live `const t = undefined;`
    // or pure-setup declarations are never stripped while still referenced.
    collect_surviving_main_uses(nodes, env, plan);
}

fn collect_expr_raw_idents(root: &Expr, out: &mut BTreeSet<String>) {
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        match cur {
            Expr::Ident(s) | Expr::Temp { name: s, .. } => {
                out.insert(s.clone());
            }
            _ => {}
        }
        stack.extend(erek_decompile::sugar::expr_children(cur));
    }
}

fn collect_surviving_main_uses(
    nodes: &[SNode],
    env: &BTreeMap<String, Expr>,
    plan: &mut MainArkUiPlan,
) {
    let mut candidate_deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut nstack: Vec<(&[SNode], bool)> = vec![(nodes, true)];
    while let Some((slice, at_root)) = nstack.pop() {
        for n in slice {
            match n {
                SNode::If {
                    cond,
                    then,
                    otherwise,
                } => {
                    if at_root && is_finalize_construction_polyfill(cond, then, otherwise, env) {
                        continue;
                    }
                    collect_expr_raw_idents(cond, &mut plan.live_idents);
                    nstack.push((otherwise, false));
                    nstack.push((then, false));
                }
                SNode::Stmts(leaves) => {
                    for l in leaves {
                        let Leaf::Raw(s) = l else {
                            for e in erek_decompile::sugar::leaf_exprs(l) {
                                collect_expr_raw_idents(e, &mut plan.live_idents);
                            }
                            continue;
                        };
                        if at_root {
                            match s {
                                Stmt::Declare {
                                    value: Expr::Class { heritage, .. },
                                    ..
                                } if is_view_heritage(heritage.as_deref(), env) => {
                                    continue;
                                }
                                Stmt::Declare { name, value, .. }
                                    if plan.proto_to_class.contains_key(name)
                                        || plan.dead_temps.contains(name)
                                        || is_pure_arkui_main_setup(value, env) =>
                                {
                                    let mut deps = BTreeSet::new();
                                    collect_expr_raw_idents(value, &mut deps);
                                    candidate_deps.insert(name.clone(), deps);
                                    continue;
                                }
                                Stmt::PhiDecl { name, .. } if plan.polyfill_phis.contains(name) => {
                                    continue;
                                }
                                Stmt::DefineMethod { object, func, .. }
                                | Stmt::StoreProp {
                                    object,
                                    value: func,
                                    ..
                                } if raw_ident_of(object)
                                    .is_some_and(|p| plan.proto_to_class.contains_key(&p))
                                    && matches!(resolve_expr(func, env), Expr::Closure { .. }) =>
                                {
                                    continue;
                                }
                                Stmt::StoreDyn {
                                    object, key, value, ..
                                } if raw_ident_of(object)
                                    .is_some_and(|p| plan.proto_to_class.contains_key(&p))
                                    && string_lit(Some(key), env)
                                        .is_some_and(|k| k.starts_with("#~@"))
                                    && matches!(resolve_expr(value, env), Expr::Closure { .. }) =>
                                {
                                    continue;
                                }
                                Stmt::Expr(Expr::DefineGetterSetter { obj, .. })
                                    if raw_ident_of(obj)
                                        .is_some_and(|p| plan.proto_to_class.contains_key(&p)) =>
                                {
                                    continue;
                                }
                                Stmt::ModuleStore { value, .. }
                                    if raw_ident_of(value)
                                        .is_some_and(|v| plan.view_classes.contains(&v)) =>
                                {
                                    continue;
                                }
                                Stmt::LexStore { value, .. }
                                    if is_class_alias_store(value, env)
                                        || raw_ident_of(value)
                                            .is_some_and(|v| plan.view_classes.contains(&v)) =>
                                {
                                    continue;
                                }
                                Stmt::Expr(e)
                                    if is_prototype_touch(e)
                                        || extract_entry_registration(e, env).is_some() =>
                                {
                                    continue;
                                }
                                Stmt::Return(None) | Stmt::Elided { .. } => continue,
                                _ => {}
                            }
                        }
                        for e in erek_decompile::sugar::stmt_exprs(s) {
                            collect_expr_raw_idents(e, &mut plan.live_idents);
                        }
                    }
                }
                SNode::Block(body) | SNode::Labeled { body, .. } => nstack.push((body, false)),
                SNode::While { cond, body, .. } => {
                    if let Some(c) = cond {
                        collect_expr_raw_idents(c, &mut plan.live_idents);
                    }
                    nstack.push((body, false));
                }
                SNode::DoWhile { body, cond, .. } => {
                    collect_expr_raw_idents(cond, &mut plan.live_idents);
                    nstack.push((body, false));
                }
                SNode::ForOf { iter, body, .. } => {
                    collect_expr_raw_idents(iter, &mut plan.live_idents);
                    nstack.push((body, false));
                }
                SNode::ForIn { obj, body, .. } => {
                    collect_expr_raw_idents(obj, &mut plan.live_idents);
                    nstack.push((body, false));
                }
                SNode::Try {
                    body,
                    catches,
                    finally,
                    ..
                } => {
                    if let Some(fin) = finally {
                        nstack.push((fin, false));
                    }
                    for c in catches.iter().rev() {
                        nstack.push((&c.body, false));
                    }
                    nstack.push((body, false));
                }
                SNode::Switch { disc, cases } => {
                    collect_expr_raw_idents(disc, &mut plan.live_idents);
                    for c in cases.iter().rev() {
                        for t in &c.tests {
                            collect_expr_raw_idents(t, &mut plan.live_idents);
                        }
                        nstack.push((&c.body, false));
                    }
                }
                SNode::Break { .. } | SNode::Continue { .. } | SNode::Honest(_) => {}
            }
        }
    }

    // Transitively mark pure-setup candidates referenced by live candidates.
    let mut work: Vec<String> = plan.live_idents.iter().cloned().collect();
    while let Some(live) = work.pop() {
        if let Some(deps) = candidate_deps.get(&live) {
            for dep in deps {
                if plan.live_idents.insert(dep.clone()) {
                    work.push(dep.clone());
                }
            }
        }
    }
}

fn collect_phi_targets(nodes: &[SNode], out: &mut BTreeSet<String>) {
    for n in nodes {
        if let SNode::Stmts(leaves) = n {
            for l in leaves {
                if let Leaf::Raw(Stmt::PhiAssign { target, .. }) = l {
                    out.insert(target.clone());
                }
            }
        }
    }
}

pub(super) fn raw_ident_of(e: &Expr) -> Option<String> {
    match e {
        Expr::Ident(s) | Expr::Temp { name: s, .. } => Some(s.clone()),
        _ => None,
    }
}

fn emit_arkui_main_node(
    em: &mut Emitter<'_>,
    n: &SNode,
    env: &BTreeMap<String, Expr>,
    plan: &MainArkUiPlan,
    out: &mut String,
) {
    match n {
        SNode::If {
            cond,
            then,
            otherwise,
        } if is_finalize_construction_polyfill(cond, then, otherwise, env) => {}
        SNode::Stmts(leaves) => {
            for l in leaves {
                let Leaf::Raw(s) = l else {
                    em.emit_leaf(l, 0, out);
                    continue;
                };
                match s {
                    Stmt::Declare {
                        name,
                        value:
                            Expr::Class {
                                ctor,
                                heritage,
                                members,
                                member_attrs,
                                ..
                            },
                        ..
                    } if is_view_heritage(heritage.as_deref(), env) => {
                        let is_entry = plan.entry_targets.contains("*")
                            || plan.entry_targets.contains(name)
                            || plan
                                .entry_targets
                                .iter()
                                .any(|t| clean_component_name(t) == clean_component_name(name));
                        let extra = plan
                            .extra_methods
                            .get(name)
                            .map(Vec::as_slice)
                            .unwrap_or(&[]);
                        let _ = emit_arkui_struct(
                            em,
                            "",
                            0,
                            name,
                            *ctor,
                            *members,
                            member_attrs,
                            extra,
                            is_entry,
                            out,
                        );
                    }
                    Stmt::Declare { name, value, .. }
                        if !plan.live_idents.contains(name)
                            && (plan.proto_to_class.contains_key(name)
                                || plan.dead_temps.contains(name)
                                || is_pure_arkui_main_setup(value, env)) => {}
                    Stmt::PhiDecl { name, .. } if plan.polyfill_phis.contains(name) => {}
                    Stmt::DefineMethod { object, func, .. }
                    | Stmt::StoreProp {
                        object,
                        value: func,
                        ..
                    } if raw_ident_of(object)
                        .is_some_and(|p| plan.proto_to_class.contains_key(&p))
                        && matches!(resolve_expr(func, env), Expr::Closure { .. }) => {}
                    Stmt::StoreDyn {
                        object, key, value, ..
                    } if raw_ident_of(object)
                        .is_some_and(|p| plan.proto_to_class.contains_key(&p))
                        && string_lit(Some(key), env).is_some_and(|k| k.starts_with("#~@"))
                        && matches!(resolve_expr(value, env), Expr::Closure { .. }) => {}
                    Stmt::Expr(Expr::DefineGetterSetter { obj, .. })
                        if raw_ident_of(obj)
                            .is_some_and(|p| plan.proto_to_class.contains_key(&p)) => {}
                    Stmt::ModuleStore {
                        name: slot_name,
                        value,
                        ..
                    } if raw_ident_of(value).is_some_and(|v| plan.view_classes.contains(&v)) => {
                        if let Some(cls_var) = raw_ident_of(value) {
                            let sname = clean_component_name(&cls_var);
                            if slot_name != &sname {
                                out.push_str(&format!("{slot_name} = {sname};\n"));
                            }
                        }
                    }
                    Stmt::LexStore { value, .. }
                        if is_class_alias_store(value, env)
                            || raw_ident_of(value)
                                .is_some_and(|v| plan.view_classes.contains(&v)) => {}
                    Stmt::Expr(e)
                        if is_prototype_touch(e)
                            || extract_entry_registration(e, env).is_some() => {}
                    Stmt::Return(None) | Stmt::Elided { .. } => {}
                    _ => em.emit_leaf(l, 0, out),
                }
            }
        }
        SNode::Honest(note) => {
            out.push_str(&format!("/* {note} */\n"));
        }
        _ => em.emit_node(n, 0, out),
    }
}
