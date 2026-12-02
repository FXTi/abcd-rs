//! ArkUI `@Entry` / `@Component struct` precomputation and declaration emission.

use std::collections::{BTreeMap, BTreeSet};

use erek_decompile::sugar::{
    ConstMethodRefCache, Emitter, Expr, Leaf, Lit, MemberAttrs, SNode, Stmt, effective_kind,
    is_legal_ident, lex_decls, lit_of, sanitize,
};
use erek_ir::id::{ConstId, FuncId};
use erek_ir::module::FunctionKind;
use erek_ir::op::CallKind;

use super::fields::{
    ArkField, ArkUiExprCtx, base_ident, collect_this_aliases, extract_arkui_fields, ident_of,
    resolve_expr, string_lit,
};
use super::ui_emit::render_ui_nodes;
use super::ui_tree::{body_has_observe_creation, reconstruct_ui_body};

const SYNTHETIC_VIEWPU_METHODS: &[&str] = &[
    "setInitiallyProvidedValue",
    "updateStateVars",
    "purgeVariableDependenciesOnElmtId",
    "aboutToBeDeleted",
    "aboutToBeDeletedInternal",
    "rerender",
    "updateRecycleElmtId",
    "getEntryName",
    "finalizeConstruction",
    "setController",
];

/// Leaf built-in ArkUI components that do not emit a matching `.pop()` call in
/// `ets_loader` output (or close immediately at the next sibling).
pub(super) const SELF_CLOSING_COMPONENTS: &[&str] = &[
    "Blank",
    "Divider",
    "Image",
    "ImageAnimator",
    "LoadingProgress",
    "Marquee",
    "Progress",
    "QRCode",
    "Rating",
    "RichText",
    "Search",
    "Slider",
    "Span",
    "SymbolGlyph",
    "SymbolSpan",
    "TextArea",
    "TextClock",
    "TextInput",
    "TextPicker",
    "TextTimer",
    "TimePicker",
    "Toggle",
    "Video",
    "Web",
    "XComponent",
];

/// `ViewPU` / `View` classes reachable from `root_func` in post-order so
/// [`Emitter::step_start_class`] can splice them without calling back into
/// `crate::arkui` (zero mutual call-graph cycles).
pub(super) fn precompute_arkui_components(em: &mut Emitter<'_>, root_func: FuncId) {
    struct ClassCand {
        name: String,
        ctor: FuncId,
        members: ConstId,
        member_attrs: Vec<MemberAttrs>,
    }

    let mut visited_funcs: BTreeSet<FuncId> = BTreeSet::new();
    let mut fstack: Vec<(FuncId, bool)> = vec![(root_func, true)];
    let mut candidates: Vec<ClassCand> = Vec::new();
    let empty_env = BTreeMap::new();
    let owned_cache;
    let method_refs = match em.index() {
        Some(idx) => &idx.const_method_refs,
        None => {
            owned_cache = ConstMethodRefCache::build(em.module());
            &owned_cache
        }
    };

    while let Some((fid, is_top)) = fstack.pop() {
        if !visited_funcs.insert(fid) || em.module().func(fid).is_none() {
            continue;
        }
        let body = em.peek_prepared(fid, is_top).body().to_vec();
        let mut nstack: Vec<&[SNode]> = vec![body.as_slice()];
        while let Some(slice) = nstack.pop() {
            for n in slice {
                match n {
                    SNode::Stmts(leaves) => {
                        for l in leaves {
                            if let Leaf::Raw(Stmt::Declare {
                                name,
                                value:
                                    Expr::Class {
                                        ctor,
                                        heritage,
                                        members,
                                        member_attrs,
                                        sendable: false,
                                        ..
                                    },
                                ..
                            }) = l
                                && (is_view_heritage(heritage.as_deref(), &empty_env)
                                    || heritage_mentions_view(heritage.as_deref()))
                            {
                                candidates.push(ClassCand {
                                    name: name.clone(),
                                    ctor: *ctor,
                                    members: *members,
                                    member_attrs: member_attrs.clone(),
                                });
                            }
                            for e in erek_decompile::sugar::leaf_exprs(l) {
                                collect_inline_funcs_from_expr(method_refs, e, &mut fstack);
                            }
                        }
                    }
                    SNode::Block(b) | SNode::Labeled { body: b, .. } => nstack.push(b),
                    SNode::If {
                        cond,
                        then,
                        otherwise,
                    } => {
                        collect_inline_funcs_from_expr(method_refs, cond, &mut fstack);
                        nstack.push(otherwise);
                        nstack.push(then);
                    }
                    SNode::While { cond, body: b, .. } => {
                        if let Some(c) = cond {
                            collect_inline_funcs_from_expr(method_refs, c, &mut fstack);
                        }
                        nstack.push(b);
                    }
                    SNode::DoWhile { body: b, cond, .. } => {
                        collect_inline_funcs_from_expr(method_refs, cond, &mut fstack);
                        nstack.push(b);
                    }
                    SNode::ForOf { iter, body: b, .. } => {
                        collect_inline_funcs_from_expr(method_refs, iter, &mut fstack);
                        nstack.push(b);
                    }
                    SNode::ForIn { obj, body: b, .. } => {
                        collect_inline_funcs_from_expr(method_refs, obj, &mut fstack);
                        nstack.push(b);
                    }
                    SNode::Try {
                        body: b,
                        catches,
                        finally,
                        ..
                    } => {
                        if let Some(fin) = finally {
                            nstack.push(fin);
                        }
                        for c in catches.iter().rev() {
                            nstack.push(&c.body);
                        }
                        nstack.push(b);
                    }
                    SNode::Switch { disc, cases } => {
                        collect_inline_funcs_from_expr(method_refs, disc, &mut fstack);
                        for c in cases.iter().rev() {
                            for t in &c.tests {
                                collect_inline_funcs_from_expr(method_refs, t, &mut fstack);
                            }
                            nstack.push(&c.body);
                        }
                    }
                    SNode::Break { .. } | SNode::Continue { .. } | SNode::Honest(_) => {}
                }
            }
        }
    }

    // Render inner components before outer components so nested `@Component`
    // classes inside methods find their precomputed output in `em.arkui_components`.
    for cand in candidates.into_iter().rev() {
        if em.has_sugar_component(cand.ctor, &cand.name) {
            continue;
        }
        let saved_stats = std::mem::take(em.stats_mut());
        let saved_fn_fb = em.current_fn_has_fallback();
        let saved_kind = em.current_kind();
        let saved_depth = em.class_depth();
        let saved_hoisted = std::mem::take(em.hoisted_mut());

        let mut rendered = String::new();
        let ok = emit_arkui_struct(
            em,
            "",
            0,
            &cand.name,
            cand.ctor,
            cand.members,
            &cand.member_attrs,
            &[],
            false,
            &mut rendered,
        );

        let delta_stats = std::mem::replace(em.stats_mut(), saved_stats);
        let had_fb = em.current_fn_has_fallback();
        em.set_current_fn_has_fallback(saved_fn_fb);
        em.set_current_kind(saved_kind);
        em.set_class_depth(saved_depth);
        *em.hoisted_mut() = saved_hoisted;

        if ok {
            em.insert_sugar_component(cand.ctor, cand.name, rendered, delta_stats, had_fb);
        }
    }
}

fn collect_inline_funcs_from_expr(
    method_refs: &ConstMethodRefCache,
    root: &Expr,
    out: &mut Vec<(FuncId, bool)>,
) {
    let mut estack = vec![root];
    while let Some(cur) = estack.pop() {
        match cur {
            Expr::Closure { body, .. } => out.push((*body, false)),
            Expr::Class { ctor, members, .. } => {
                out.push((*ctor, false));
                for &m in method_refs.get(*members) {
                    out.push((m, false));
                }
            }
            _ => {}
        }
        estack.extend(erek_decompile::sugar::expr_children(cur));
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "struct emitter threads indentation, ctor, member buffers, overflow methods, and entry flag"
)]
pub(super) fn emit_arkui_struct(
    em: &mut Emitter<'_>,
    pad: &str,
    indent: usize,
    raw_name: &str,
    ctor: FuncId,
    members: ConstId,
    member_attrs: &[MemberAttrs],
    extra_methods: &[(String, FuncId)],
    mut is_entry: bool,
    out: &mut String,
) -> bool {
    let Some(items) = lit_of(em.module(), members).and_then(Lit::into_array) else {
        return false;
    };

    let mut method_entries: Vec<(String, FuncId, Option<&MemberAttrs>)> = Vec::new();
    let mut seen_fids = BTreeSet::new();
    let mut is_custom_dialog = false;
    let mut pending_name: Option<String> = None;
    let mut midx = 0usize;
    for item in &items {
        match item {
            Lit::String(s) => pending_name = Some(s.clone()),
            Lit::MethodRef(f) => {
                let mname = pending_name
                    .take()
                    .unwrap_or_else(|| format!("m${}", f.index()));
                let attrs = member_attrs.get(midx);
                midx += 1;
                if mname == "getEntryName" {
                    is_entry = true;
                }
                if mname == "setController" {
                    is_custom_dialog = true;
                }
                seen_fids.insert(*f);
                method_entries.push((mname, *f, attrs));
            }
            _ => {}
        }
    }
    for (mname, mfid) in extra_methods {
        if mname == "getEntryName" {
            is_entry = true;
        }
        if mname == "setController" {
            is_custom_dialog = true;
        }
        if seen_fids.insert(*mfid) {
            method_entries.push((mname.clone(), *mfid, None));
        }
    }

    em.stats_mut().classes += 1;
    let struct_name = clean_component_name(raw_name);
    if is_entry {
        out.push_str(&format!("{pad}@Entry\n"));
    }
    if is_custom_dialog {
        out.push_str(&format!("{pad}@CustomDialog\n"));
    }
    out.push_str(&format!("{pad}@Component\n"));
    out.push_str(&format!("{pad}struct {struct_name} {{\n"));

    let (ctor_rf, ctor_body) = em.func_nodes(ctor, false);
    let mut base_this_aliases = BTreeSet::from(["this".to_string()]);
    for p in &ctor_rf.params {
        if p == "this" {
            base_this_aliases.insert(p.clone());
        }
    }
    collect_this_aliases(&ctor_body, &mut base_this_aliases);
    let fields = extract_arkui_fields(em, &ctor_body, &base_this_aliases);
    let mut decorated_names = BTreeSet::new();
    let mut link_names = BTreeSet::new();
    for field in &fields {
        match field {
            ArkField::State { name, init } => {
                decorated_names.insert(name.clone());
                match init {
                    Some(v) => out.push_str(&format!("{pad}  @State {name}: any = {v};\n")),
                    None => out.push_str(&format!("{pad}  @State {name}: any;\n")),
                }
            }
            ArkField::Prop { name } => {
                decorated_names.insert(name.clone());
                out.push_str(&format!("{pad}  @Prop {name}: any;\n"));
            }
            ArkField::Link { name } => {
                decorated_names.insert(name.clone());
                link_names.insert(name.clone());
                out.push_str(&format!("{pad}  @Link {name}: any;\n"));
            }
            ArkField::ObjectLink { name } => {
                decorated_names.insert(name.clone());
                out.push_str(&format!("{pad}  @ObjectLink {name}: any;\n"));
            }
            ArkField::Provide { alias, name, init } => {
                decorated_names.insert(name.clone());
                let dec = if alias == name {
                    "@Provide".to_string()
                } else {
                    format!("@Provide({})", erek_decompile::sugar::render_string(alias))
                };
                match init {
                    Some(v) => out.push_str(&format!("{pad}  {dec} {name}: any = {v};\n")),
                    None => out.push_str(&format!("{pad}  {dec} {name}: any;\n")),
                }
            }
            ArkField::Consume { alias, name } => {
                decorated_names.insert(name.clone());
                if alias == name {
                    out.push_str(&format!("{pad}  @Consume {name}: any;\n"));
                } else {
                    out.push_str(&format!(
                        "{pad}  @Consume({}) {name}: any;\n",
                        erek_decompile::sugar::render_string(alias)
                    ));
                }
            }
            ArkField::LocalStorageLink { key, name, init } => {
                decorated_names.insert(name.clone());
                out.push_str(&format!(
                    "{pad}  @LocalStorageLink({}) {name}: any = {init};\n",
                    erek_decompile::sugar::render_string(key)
                ));
            }
            ArkField::LocalStorageProp { key, name, init } => {
                decorated_names.insert(name.clone());
                out.push_str(&format!(
                    "{pad}  @LocalStorageProp({}) {name}: any = {init};\n",
                    erek_decompile::sugar::render_string(key)
                ));
            }
            ArkField::StorageLink { key, name, init } => {
                decorated_names.insert(name.clone());
                out.push_str(&format!(
                    "{pad}  @StorageLink({}) {name}: any = {init};\n",
                    erek_decompile::sugar::render_string(key)
                ));
            }
            ArkField::StorageProp { key, name, init } => {
                decorated_names.insert(name.clone());
                out.push_str(&format!(
                    "{pad}  @StorageProp({}) {name}: any = {init};\n",
                    erek_decompile::sugar::render_string(key)
                ));
            }
            ArkField::Plain { name, init } => {
                out.push_str(&format!("{pad}  {name} = {init};\n"));
            }
        }
    }

    em.set_class_depth(em.class_depth() + 1);
    for (mname, mfid, attrs) in method_entries {
        if SYNTHETIC_VIEWPU_METHODS.contains(&mname.as_str()) {
            continue;
        }
        let kind = attrs
            .map(|a| a.kind)
            .unwrap_or_else(|| effective_kind(em.module(), mfid));
        if matches!(kind, FunctionKind::Getter | FunctionKind::Setter)
            && decorated_names.contains(&mname)
        {
            continue;
        }

        if mname == "initialRender" {
            em.stats_mut().class_methods += 1;
            let (_rf, mbody) = em.func_nodes(mfid, false);
            let mut method_this = base_this_aliases.clone();
            collect_this_aliases(&mbody, &mut method_this);
            let ui_ctx = ArkUiExprCtx {
                this_aliases: method_this,
                decorated_names: decorated_names.clone(),
                link_names: link_names.clone(),
            };
            let ui_nodes = reconstruct_ui_body(em, &mbody, &ui_ctx);
            out.push_str(&format!("{pad}  build() {{\n"));
            render_ui_nodes(&ui_nodes, indent + 2, out);
            out.push_str(&format!("{pad}  }}\n"));
            continue;
        }

        let is_builder = em.module().func(mfid).is_some()
            && body_has_observe_creation(em.peek_prepared(mfid, false).body());
        if is_builder {
            em.stats_mut().class_methods += 1;
            let (rf, mbody) = em.func_nodes(mfid, false);
            let visible = &rf.params[rf.hidden_params.min(rf.params.len())..];
            let clean_m = sanitize(&mname);
            let mut method_this = base_this_aliases.clone();
            collect_this_aliases(&mbody, &mut method_this);
            let ui_ctx = ArkUiExprCtx {
                this_aliases: method_this,
                decorated_names: decorated_names.clone(),
                link_names: link_names.clone(),
            };
            let ui_nodes = reconstruct_ui_body(em, &mbody, &ui_ctx);
            out.push_str(&format!(
                "{pad}  @Builder\n{pad}  {clean_m}({}) {{\n",
                visible.join(", ")
            ));
            for d in lex_decls(&mbody, &rf.params) {
                if !ui_ctx.this_aliases.contains(&d) {
                    out.push_str(&format!("{pad}    let {d};\n"));
                }
            }
            render_ui_nodes(&ui_nodes, indent + 2, out);
            out.push_str(&format!("{pad}  }}\n"));
            continue;
        }

        em.emit_class_method(pad, indent, &mname, mfid, attrs, out);
    }
    em.set_class_depth(em.class_depth().saturating_sub(1));

    out.push_str(&format!("{pad}}}\n"));
    true
}

pub(super) fn clean_component_name(raw: &str) -> String {
    if let Some(pos) = raw.rfind('#')
        && pos + 1 < raw.len()
    {
        let cand = sanitize(&raw[pos + 1..]);
        if is_legal_ident(&cand) {
            return cand;
        }
    }
    let mut s = raw;
    if let Some(rest) = s.strip_prefix("___") {
        let digits_trimmed = rest.trim_start_matches(|c: char| c.is_ascii_digit());
        if let Some(after) = digits_trimmed.strip_prefix("__")
            && !after.is_empty()
            && is_legal_ident(after)
        {
            s = after;
        }
    }
    sanitize(s)
}

pub(super) fn is_view_heritage(heritage: Option<&Expr>, env: &BTreeMap<String, Expr>) -> bool {
    let Some(h) = heritage else { return false };
    matches!(ident_of(h, env).as_deref(), Some("ViewPU" | "View"))
}

fn heritage_mentions_view(heritage: Option<&Expr>) -> bool {
    match heritage {
        Some(Expr::Ident(s) | Expr::Temp { name: s, .. }) => {
            matches!(base_ident(s), "ViewPU" | "View")
        }
        _ => false,
    }
}

/// Match ONLY `ets_loader`'s synthetic constructor guard
/// `if (!("finalizeConstruction" in ViewPU.prototype)) { Reflect.set(...); }`
/// (or its positive-condition empty-`then` mirror), never arbitrary user `if` blocks.
pub(super) fn is_finalize_construction_polyfill(
    cond: &Expr,
    then: &[SNode],
    otherwise: &[SNode],
    env: &BTreeMap<String, Expr>,
) -> bool {
    let mut cur = resolve_expr(cond, env);
    let mut negated = false;
    for _ in 0..8 {
        match cur {
            Expr::Unary {
                op:
                    erek_ir::op::UnOp::LogicalNot
                    | erek_ir::op::UnOp::IsFalse
                    | erek_ir::op::UnOp::JumpEqz,
                operand,
            } => {
                negated = !negated;
                cur = resolve_expr(operand, env);
            }
            Expr::Unary {
                op: erek_ir::op::UnOp::IsTrue | erek_ir::op::UnOp::JumpNez,
                operand,
            } => {
                cur = resolve_expr(operand, env);
            }
            _ => break,
        }
    }
    let Expr::Compare {
        op: erek_ir::op::CmpOp::In,
        left,
        right,
    } = cur
    else {
        return false;
    };
    let is_view_proto = |e: &Expr| -> bool {
        matches!(
            resolve_expr(e, env),
            Expr::PropName { object, name, .. }
                if name == "prototype"
                    && matches!(ident_of(object, env).as_deref(), Some("ViewPU" | "View"))
        )
    };
    let is_fc_str =
        |e: &Expr| -> bool { string_lit(Some(e), env).as_deref() == Some("finalizeConstruction") };
    let matches_in_guard =
        (is_fc_str(left) && is_view_proto(right)) || (is_view_proto(left) && is_fc_str(right));
    if !matches_in_guard {
        return false;
    }
    if negated {
        otherwise.is_empty() && !then.is_empty()
    } else {
        then.is_empty() && !otherwise.is_empty()
    }
}

pub(super) fn is_pure_arkui_main_setup(value: &Expr, env: &BTreeMap<String, Expr>) -> bool {
    match value {
        Expr::Lit(Lit::Undefined) => true,
        Expr::Lit(Lit::String(s)) if s == "finalizeConstruction" => true,
        Expr::Ident(s) | Expr::Temp { name: s, .. } => matches!(
            base_ident(s),
            "ViewPU" | "View" | "Reflect" | "registerNamedRoute" | "loadDocument"
        ),
        Expr::PropName { object, name, .. }
            if matches!(name.as_str(), "prototype" | "set")
                && matches!(
                    ident_of(object, env).as_deref(),
                    Some("ViewPU" | "View" | "Reflect")
                ) =>
        {
            true
        }
        _ => false,
    }
}

pub(super) fn is_class_alias_store(value: &Expr, env: &BTreeMap<String, Expr>) -> bool {
    matches!(resolve_expr(value, env), Expr::Class { heritage, .. } if is_view_heritage(heritage.as_deref(), env))
}

pub(super) fn is_prototype_touch(e: &Expr) -> bool {
    matches!(e, Expr::PropName { name, .. } if name == "prototype")
}

pub(super) fn extract_entry_registration(e: &Expr, env: &BTreeMap<String, Expr>) -> Option<String> {
    let Expr::Call { callee, args, .. } = e else {
        return None;
    };
    let cname = ident_of(callee, env)?;
    if cname == "registerNamedRoute" {
        return Some("*".to_string());
    }
    if cname == "loadDocument"
        && let Some(first) = args.first()
        && let Expr::Call {
            callee: new_callee,
            kind: CallKind::New,
            ..
        } = resolve_expr(first, env)
    {
        return ident_of(new_callee, env);
    }
    None
}

// ── Constructor field extraction ──────────────────────────────────────────
