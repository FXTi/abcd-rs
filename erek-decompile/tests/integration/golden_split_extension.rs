//! Integration tests for `--split-modules` multi-record directory tree output,
//! [`SplitPathPolicy`] path/specifier hooks, and [`DecompileExtension`] +
//! [`erek_decompile::sugar`] public extension contracts (`ADR-26` §3).

use std::collections::BTreeSet;
use std::sync::Arc;

use erek_decompile::emit::{
    DecompileExtension, EmitOptions, Emitter, PreparedFunc, decompile_module,
    decompile_module_to_writer,
};
use erek_decompile::split::{
    SplitFile, SplitFileKind, SplitPathPolicy, decompile_module_split, decompile_module_split_each,
    normalize_record_path, normalize_record_path_with_policy, strip_known_ext,
};
use erek_decompile::sugar::{
    ConstMethodRefCache, DecompileIndex, Expr, Leaf, Lit, MemberAttrs, ObjEntry, SNode, Stmt,
    effective_kind, expr_children, expr_children_mut, is_legal_ident, leaf_exprs, lex_decls,
    lit_of, render_string, sanitize, stmt_exprs,
};
use erek_ir::ValueDef;
use erek_ir::consts::Const;
use erek_ir::function::{Block, FunctionData, Inst, Value};
use erek_ir::id::{BlockId, ClassId, FuncId, ValueId};
use erek_ir::module::{
    ClassData, EsModule, ExportDecl, FieldData, FunctionKind, ImportDecl, Module, ModuleRequest,
};
use erek_ir::op::{CallKind, ModuleVarKind, Op};
use erek_ir::ty::Ty;

fn add_record_class(m: &mut Module, desc: &str) -> ClassId {
    let cid = ClassId::new(m.classes.len() as u32);
    let sym = m.sym.intern(desc);
    m.classes.push(ClassData::new(sym, sym));
    cid
}

fn add_fn_in_class(m: &mut Module, cid: ClassId, name: &str, kind: FunctionKind) -> FuncId {
    let sym = m.sym.intern(name);
    let fid = FuncId::new(m.functions.len() as u32);
    let mut fd = FunctionData::new(cid, sym, kind);
    fd.modifiers |= erek_ir::Modifiers::STATIC;
    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(Block::default());
    m.func_mut(fid).unwrap().blocks.push(bid);
    for _ in 0..3 {
        add_param(m, fid);
    }
    fid
}

fn add_param(m: &mut Module, fid: FuncId) -> ValueId {
    let idx = m.func(fid).unwrap().params.len() as u16;
    let vid = ValueId::new(m.values.len() as u32);
    m.values.push(Value {
        def: ValueDef::Param(idx),
        ty: Ty::Any,
    });
    m.func_mut(fid).unwrap().params.push(vid);
    vid
}

fn entry_of(m: &Module, fid: FuncId) -> BlockId {
    m.func(fid).unwrap().blocks[0]
}

fn emit_val(m: &mut Module, b: BlockId, op: Op) -> ValueId {
    assert!(op.has_result(), "{op:?} has no result");
    let iid = erek_ir::InstId::new(m.insts.len() as u32);
    let vid = ValueId::new(m.values.len() as u32);
    m.insts.push(Inst {
        op,
        result: Some(vid),
        block: b,
        loc: None,
    });
    m.values.push(Value {
        def: ValueDef::Inst(iid),
        ty: Ty::Any,
    });
    m.block_mut(b).unwrap().insts.push(iid);
    vid
}

fn emit_void(m: &mut Module, b: BlockId, op: Op) {
    assert!(!op.has_result(), "{op:?} has a result");
    let iid = erek_ir::InstId::new(m.insts.len() as u32);
    m.insts.push(Inst {
        op,
        result: None,
        block: b,
        loc: None,
    });
    m.block_mut(b).unwrap().insts.push(iid);
}

fn load_str(m: &mut Module, b: BlockId, s: &str) -> ValueId {
    let sym = m.sym.intern(s);
    let cid = m.consts.push(Const::String(sym));
    emit_val(m, b, Op::LoadConst(cid))
}

fn load_num(m: &mut Module, b: BlockId, x: f64) -> ValueId {
    let cid = m.consts.push(Const::number(x));
    emit_val(m, b, Op::LoadConst(cid))
}

fn try_global(m: &mut Module, b: BlockId, name: &str) -> ValueId {
    let sym = m.sym.intern(name);
    let undef_cid = m.consts.push(Const::Undefined);
    let default = emit_val(m, b, Op::LoadConst(undef_cid));
    emit_val(
        m,
        b,
        Op::TryGetGlobal {
            name: sym,
            default: Some(default),
        },
    )
}

// ── Custom mock `SplitPathPolicy` & `DecompileExtension` ───────────────────

fn custom_strip_descriptor(raw: &str) -> &str {
    raw.strip_prefix('L')
        .and_then(|s| s.strip_suffix(';'))
        .unwrap_or(raw)
}

fn custom_is_external_sdk(raw: &str) -> bool {
    raw.starts_with("ext-sdk:") || raw.starts_with("native-mod:")
}

fn custom_peel_logical_path(raw: &str) -> &str {
    if let Some(rest) = raw.strip_prefix("pkg-bundle:") {
        return rest;
    }
    if let Some(rest) = raw.strip_prefix("pkg-norm:") {
        // Format: `pkg-norm:<pkg>&<logical_path>&<ver>`
        let parts: Vec<&str> = rest.split('&').collect();
        if parts.len() >= 2 {
            return parts[1];
        }
    }
    custom_strip_descriptor(raw)
}

fn custom_extra_record_keys(record_name: &str, out: &mut Vec<String>) {
    if let Some(rest) = record_name.strip_prefix("com.demo/") {
        out.push(format!("alias:{rest}"));
    }
}

fn custom_internal_bundle_lookup_keys(raw_spec: &str) -> Option<Vec<String>> {
    if let Some(rest) = raw_spec.strip_prefix("pkg-bundle:") {
        return Some(vec![rest.to_string(), strip_known_ext(rest).to_string()]);
    }
    if let Some(rest) = raw_spec.strip_prefix("pkg-norm:") {
        let parts: Vec<&str> = rest.split('&').collect();
        if parts.len() >= 2 {
            let p = parts[1];
            return Some(vec![p.to_string(), strip_known_ext(p).to_string()]);
        }
    }
    None
}

const CUSTOM_POLICY: SplitPathPolicy = SplitPathPolicy {
    strip_descriptor: custom_strip_descriptor,
    is_external_sdk: custom_is_external_sdk,
    peel_logical_path: custom_peel_logical_path,
    extra_record_keys: custom_extra_record_keys,
    internal_bundle_lookup_keys: custom_internal_bundle_lookup_keys,
};

#[derive(Debug)]
struct MockComponentSugar;

fn clean_mock_component_name(raw: &str) -> String {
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

impl DecompileExtension for MockComponentSugar {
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
        let mut out = BTreeSet::new();
        for node in &pre.body {
            if let SNode::Stmts(leaves) = node {
                for l in leaves {
                    if let Leaf::Raw(Stmt::Declare {
                        name,
                        value:
                            Expr::Class {
                                heritage: Some(h),
                                sendable: false,
                                ..
                            },
                        ..
                    }) = l
                        && matches!(h.as_ref(), Expr::Ident(s) | Expr::Temp { name: s, .. } if s.starts_with("WidgetBase"))
                    {
                        out.insert(clean_mock_component_name(name));
                    }
                }
            }
        }
        out
    }

    fn precompute_components(&self, em: &mut Emitter<'_>, root_func: FuncId) {
        let owned_cache;
        let method_refs = match em.index() {
            Some(idx) => &idx.const_method_refs,
            None => {
                owned_cache = ConstMethodRefCache::build(em.module());
                &owned_cache
            }
        };

        let mut fstack = vec![(root_func, true)];
        let mut visited = BTreeSet::new();
        let mut cands: Vec<(String, FuncId, erek_ir::ConstId, Vec<MemberAttrs>)> = Vec::new();

        while let Some((fid, top)) = fstack.pop() {
            if !visited.insert(fid) || em.module().func(fid).is_none() {
                continue;
            }
            let body = em.peek_prepared(fid, top).body.clone();
            for n in &body {
                if let SNode::Stmts(leaves) = n {
                    for l in leaves {
                        if let Leaf::Raw(Stmt::Declare {
                            name,
                            value:
                                Expr::Class {
                                    ctor,
                                    heritage: Some(h),
                                    members,
                                    member_attrs,
                                    sendable: false,
                                    ..
                                },
                            ..
                        }) = l
                            && matches!(h.as_ref(), Expr::Ident(s) | Expr::Temp { name: s, .. } if s.starts_with("WidgetBase"))
                        {
                            cands.push((name.clone(), *ctor, *members, member_attrs.clone()));
                        }
                        for e in leaf_exprs(l) {
                            let mut estack = vec![e];
                            while let Some(cur) = estack.pop() {
                                match cur {
                                    Expr::Closure { body, .. } => fstack.push((*body, false)),
                                    Expr::Class { ctor, members, .. } => {
                                        fstack.push((*ctor, false));
                                        for &m in method_refs.get(*members) {
                                            fstack.push((m, false));
                                        }
                                    }
                                    _ => {}
                                }
                                estack.extend(expr_children(cur));
                            }
                        }
                    }
                }
            }
        }

        for (name, ctor, members, member_attrs) in cands.into_iter().rev() {
            if em.has_sugar_component(ctor, &name) {
                continue;
            }
            let saved_stats = std::mem::take(em.stats_mut());
            let saved_fb = em.current_fn_has_fallback();
            let saved_kind = em.current_kind();
            let saved_depth = em.class_depth();
            let saved_hoisted = std::mem::take(em.hoisted_mut());

            let rendered = render_mock_component(em, &name, ctor, members, &member_attrs);

            let delta_stats = std::mem::replace(em.stats_mut(), saved_stats);
            let had_fb = em.current_fn_has_fallback();
            em.set_current_fn_has_fallback(saved_fb);
            em.set_current_kind(saved_kind);
            em.set_class_depth(saved_depth);
            *em.hoisted_mut() = saved_hoisted;

            if let Some(text) = rendered {
                em.insert_sugar_component(ctor, name, text, delta_stats, had_fb);
            }
        }
    }

    fn try_emit_module_init(&self, em: &mut Emitter<'_>, func: FuncId, out: &mut String) -> bool {
        let suppressed = {
            let pre = em.peek_prepared(func, true);
            self.main_suppressed_let_names(&pre)
        };
        if suppressed.is_empty() {
            return false;
        }
        let (rf, body) = em.func_nodes(func, true);
        em.stats_mut().functions += 1;
        em.set_current_fn_has_fallback(false);
        em.set_current_kind(rf.kind);

        let mut comp_vars = BTreeSet::new();
        for n in &body {
            if let SNode::Stmts(leaves) = n {
                for l in leaves {
                    if let Leaf::Raw(Stmt::Declare {
                        name,
                        value:
                            Expr::Class {
                                heritage: Some(h),
                                sendable: false,
                                ..
                            },
                        ..
                    }) = l
                        && matches!(h.as_ref(), Expr::Ident(s) | Expr::Temp { name: s, .. } if s.starts_with("WidgetBase"))
                    {
                        comp_vars.insert(name.clone());
                    }
                }
            }
        }

        for n in &body {
            match n {
                SNode::Stmts(leaves) => {
                    for l in leaves {
                        if let Leaf::Raw(Stmt::Return(None)) = l {
                            continue;
                        }
                        if let Leaf::Raw(Stmt::ModuleStore {
                            name: slot_name,
                            value: Expr::Ident(v) | Expr::Temp { name: v, .. },
                            ..
                        }) = l
                            && comp_vars.contains(v)
                            && suppressed.contains(slot_name)
                        {
                            continue;
                        }
                        if let Leaf::Raw(s) = l {
                            let _ = stmt_exprs(s);
                            em.emit_stmt(s, 0, out);
                        } else {
                            em.emit_leaf(l, 0, out);
                        }
                    }
                }
                other => em.emit_node(other, 0, out),
            }
        }

        if em.current_fn_has_fallback() {
            em.stats_mut().functions_with_fallbacks += 1;
        }
        true
    }
}

fn render_mock_component(
    em: &mut Emitter<'_>,
    raw_name: &str,
    ctor: FuncId,
    members: erek_ir::ConstId,
    member_attrs: &[MemberAttrs],
) -> Option<String> {
    let items = lit_of(em.module(), members).and_then(Lit::into_array)?;
    em.stats_mut().classes += 1;
    let clean_name = clean_mock_component_name(raw_name);
    assert!(is_legal_ident(&clean_name));

    let mut out = format!("@MockComponent\nstruct {clean_name} {{\n");
    let (ctor_rf, ctor_body) = em.func_nodes(ctor, false);
    for d in lex_decls(&ctor_body, &ctor_rf.params) {
        out.push_str(&format!("  let {d};\n"));
    }
    for n in &ctor_body {
        if let SNode::Stmts(leaves) = n {
            for l in leaves {
                if let Leaf::Raw(Stmt::StoreProp { name, value, .. }) = l
                    && let Some(prop) = name.strip_prefix("__")
                {
                    let mut rewritten = value.clone();
                    let mut stack = vec![&mut rewritten];
                    while let Some(cur) = stack.pop() {
                        if let Expr::ObjectBuild { entries } = cur {
                            for entry in entries {
                                if let ObjEntry::KeyValue(Lit::String(k), _) = entry {
                                    let _ = render_string(k);
                                }
                            }
                        }
                        stack.extend(expr_children_mut(cur));
                    }
                    let val_s = em.estr(&rewritten);
                    out.push_str(&format!("  @Reactive {prop}: any = {val_s};\n"));
                }
            }
        }
    }

    let prev_depth = em.class_depth();
    em.set_class_depth(prev_depth + 1);
    let mut pending_name: Option<String> = None;
    let mut midx = 0usize;
    for item in &items {
        match item {
            Lit::String(s) => pending_name = Some(s.clone()),
            Lit::MethodRef(mfid) => {
                let mname = pending_name
                    .take()
                    .unwrap_or_else(|| format!("m${}", mfid.index()));
                let attrs = member_attrs.get(midx);
                midx += 1;
                let _kind = effective_kind(em.module(), *mfid);
                if mname == "syntheticHook" {
                    let _ = em.render_lit_js(&Lit::String(mname));
                    continue;
                }
                em.emit_class_method("", 0, &mname, *mfid, attrs, &mut out);
            }
            _ => {}
        }
    }
    em.set_class_depth(prev_depth);
    out.push_str("}\n");
    Some(out)
}

// ── Path normalization & `--split-modules` ─────────────────────────────────

#[test]
fn normalize_record_path_handles_policies_traversal_and_reserved_names() {
    assert_eq!(
        normalize_record_path_with_policy(
            "Lpkg-bundle:com.example.app/entry/pages/Index;",
            false,
            "ets",
            &CUSTOM_POLICY,
        ),
        Some("com.example.app/entry/pages/Index.ets".to_string())
    );
    assert_eq!(
        normalize_record_path_with_policy(
            "Lpkg-norm:entry&pages/Home&1.0.0;",
            false,
            "ts",
            &CUSTOM_POLICY,
        ),
        Some("pages/Home.ts".to_string())
    );
    // Traversal stripping (`..` and leading `/`)
    assert_eq!(
        normalize_record_path("L/../../etc/../secret/main.js;", false, "js"),
        Some("etc/secret/main.js".to_string())
    );
    // Windows reserved basenames (`CON`, `nul`, `com1`)
    assert_eq!(
        normalize_record_path("LCON;", false, "js"),
        Some("CON_.js".to_string())
    );
    assert_eq!(
        normalize_record_path("Ldir/nul/com1.ts;", false, "js"),
        Some("dir/nul_/com1_.js".to_string())
    );
    // JSON extension override
    assert_eq!(
        normalize_record_path("Lcom.example.app/entry/cfg;", true, "js"),
        Some("com.example.app/entry/cfg.json".to_string())
    );
    // Synthetic and policy-rejected external SDK records return `None`
    assert_eq!(
        normalize_record_path("L_ESModuleRecord;", false, "js"),
        None
    );
    assert_eq!(
        normalize_record_path("L_ESSlotNumberAnnotation;", false, "js"),
        None
    );
    assert_eq!(
        normalize_record_path_with_policy("Lext-sdk:net.http;", false, "js", &CUSTOM_POLICY),
        None
    );
    assert_eq!(
        normalize_record_path_with_policy("Lnative-mod:crypto;", false, "ets", &CUSTOM_POLICY),
        None
    );
}

#[test]
fn split_modules_isolates_per_record_slots_and_rewrites_policy_and_json() {
    let mut m = Module::new();

    // Synthetic metadata class and external SDK stub (both must be skipped)
    let _synth = add_record_class(&mut m, "L_ESModuleRecord;");
    let _sdk = add_record_class(&mut m, "Lext-sdk:net.http;");

    // Record 1: `Lcom.demo/entry/pages/Main;`
    let cid_main = add_record_class(&mut m, "Lcom.demo/entry/pages/Main;");
    let req_math = m.sym.intern("pkg-bundle:com.demo/entry/util/Math");
    let req_cfg = m.sym.intern("./config");
    let s_calc = m.sym.intern("calc");
    let s_cfg = m.sym.intern("cfg");
    let s_def = m.sym.intern("default");
    let s_ns = m.sym.intern("mathNs");
    let s_run = m.sym.intern("run");
    let _ = m.add_module_record(erek_ir::ModuleRecord {
        name: m.classes[cid_main.index()].descriptor,
        owner_class: Some(cid_main),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            module_requests: vec![
                ModuleRequest {
                    specifier: req_math,
                    lazy: false,
                },
                ModuleRequest {
                    specifier: req_cfg,
                    lazy: false,
                },
            ],
            imports: vec![
                ImportDecl::Regular {
                    local_name: s_calc,
                    import_name: s_calc,
                    module_request: req_math,
                },
                ImportDecl::Regular {
                    local_name: s_cfg,
                    import_name: s_def,
                    module_request: req_cfg,
                },
                ImportDecl::Namespace {
                    local_name: s_ns,
                    module_request: req_math,
                },
            ],
            exports: vec![ExportDecl::Local {
                local_name: s_run,
                export_name: s_run,
            }],
        }),
    });
    let f_main = add_fn_in_class(&mut m, cid_main, "func_main_0", FunctionKind::Function);
    {
        let b = entry_of(&m, f_main);
        let ext_calc = emit_val(
            &mut m,
            b,
            Op::LoadModuleVar {
                index: 0,
                kind: ModuleVarKind::External,
            },
        );
        let ext_cfg = emit_val(
            &mut m,
            b,
            Op::LoadModuleVar {
                index: 1,
                kind: ModuleVarKind::External,
            },
        );
        let ns = emit_val(&mut m, b, Op::GetModuleNamespace { index: 0 });
        let port_sym = m.sym.intern("port");
        let port = emit_val(
            &mut m,
            b,
            Op::LoadProp {
                object: ext_cfg,
                name: port_sym,
            },
        );
        let sum = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: ext_calc,
                this: Some(ns),
                args: vec![port],
                kind: CallKind::Dynamic,
            },
        );
        emit_void(
            &mut m,
            b,
            Op::StoreModuleVar {
                index: 0,
                value: sum,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    // Record 2: `Lcom.demo/entry/util/Math;`
    let cid_math = add_record_class(&mut m, "Lcom.demo/entry/util/Math;");
    let _ = m.add_module_record(erek_ir::ModuleRecord {
        name: m.classes[cid_math.index()].descriptor,
        owner_class: Some(cid_math),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            module_requests: vec![],
            imports: vec![],
            exports: vec![ExportDecl::Local {
                local_name: s_calc,
                export_name: s_calc,
            }],
        }),
    });
    let f_calc_body = add_fn_in_class(&mut m, cid_math, "calc", FunctionKind::Function);
    {
        let x = add_param(&mut m, f_calc_body);
        let b = entry_of(&m, f_calc_body);
        emit_void(&mut m, b, Op::Return { value: Some(x) });
    }
    let f_math_main = add_fn_in_class(&mut m, cid_math, "func_main_0", FunctionKind::Function);
    {
        let b = entry_of(&m, f_math_main);
        let df = emit_val(
            &mut m,
            b,
            Op::DefineFunc {
                env: erek_ir::EnvBase::Current,
                body: f_calc_body,
                captures: vec![],
                length: 1,
            },
        );
        let cl = emit_val(&mut m, b, Op::AllocClosure { func: df });
        emit_void(
            &mut m,
            b,
            Op::StoreModuleVar {
                index: 0,
                value: cl,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    // Record 3: JSON asset `Lcom.demo/entry/pages/config;`
    let cid_cfg = add_record_class(&mut m, "Lcom.demo/entry/pages/config;");
    let json_name = m.sym.intern("jsonFileContent");
    let json_val = m.sym.intern("{\"port\":8080}");
    let json_const = m.consts.push(Const::String(json_val));
    m.classes[cid_cfg.index()].fields.push(FieldData {
        name: json_name,
        ty: Ty::Any,
        modifiers: erek_ir::Modifiers::NONE,
        initial_value: Some(json_const),
        annotations: Vec::new(),
    });

    let opts = EmitOptions {
        split_policy: Some(CUSTOM_POLICY),
        ..EmitOptions::default()
    };
    let split = decompile_module_split(&m, &opts);
    assert_eq!(split.files.len(), 3);

    let f0 = &split.files[0];
    assert_eq!(f0.rel_path, "com.demo/entry/pages/Main.js");
    assert_eq!(f0.kind, SplitFileKind::Module);
    assert!(
        f0.text.contains("import { calc } from \"../util/Math\";"),
        "expected rewritten internal import in Main.js:\n{}",
        f0.text
    );
    assert!(
        f0.text.contains("import cfg from \"./config.json\";"),
        "expected rewritten .json import in Main.js:\n{}",
        f0.text
    );
    assert!(
        f0.text
            .contains("import * as mathNs from \"../util/Math\";"),
        "expected namespace import in Main.js:\n{}",
        f0.text
    );
    assert!(
        f0.text.contains("const calc$1 = calc;")
            && f0.text.contains("const mathNs$1 = mathNs;")
            && f0.text.contains("calc$1.call(mathNs$1,"),
        "expected External slot 0 -> calc & Namespace 0 -> mathNs:\n{}",
        f0.text
    );
    assert!(
        f0.text.contains("run = ") && f0.text.contains("export { run };"),
        "expected Local slot 0 -> run in Main.js:\n{}",
        f0.text
    );

    let f1 = &split.files[1];
    assert_eq!(f1.rel_path, "com.demo/entry/util/Math.js");
    assert_eq!(f1.kind, SplitFileKind::Module);
    assert!(
        f1.text.contains("calc = function calc(") && f1.text.contains("export { calc };"),
        "expected Local slot 0 -> calc in Math.js:\n{}",
        f1.text
    );

    let f2 = &split.files[2];
    assert_eq!(f2.rel_path, "com.demo/entry/pages/config.json");
    assert_eq!(f2.kind, SplitFileKind::Json);
    assert_eq!(f2.text, "{\"port\":8080}\n");
}

#[test]
fn decompile_extension_and_sugar_surface_end_to_end() {
    let mut m = Module::new();
    let cid = add_record_class(&mut m, "Lpkg-bundle:com.demo/entry/pages/CounterCard;");
    let s_card = m.sym.intern("CounterCard");
    let _ = m.add_module_record(erek_ir::ModuleRecord {
        name: m.classes[cid.index()].descriptor,
        owner_class: Some(cid),
        entry_func: None,
        kind: erek_ir::ModuleRecordKind::Esm(EsModule {
            module_requests: vec![],
            imports: vec![],
            exports: vec![ExportDecl::Local {
                local_name: s_card,
                export_name: s_card,
            }],
        }),
    });

    let f_ctor = add_fn_in_class(&mut m, cid, "#~@0=#CounterCard", FunctionKind::Constructor);
    {
        let b = entry_of(&m, f_ctor);
        let this = m.func(f_ctor).unwrap().params[2];
        let zero = load_num(&mut m, b, 0.0);
        let k_count = m.sym.intern("__count");
        emit_void(
            &mut m,
            b,
            Op::StoreProp {
                object: this,
                name: k_count,
                value: zero,
            },
        );
        emit_void(&mut m, b, Op::Return { value: Some(this) });
    }

    let f_synth = add_fn_in_class(&mut m, cid, "syntheticHook", FunctionKind::Function);
    {
        let b = entry_of(&m, f_synth);
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let f_mount = add_fn_in_class(&mut m, cid, "onMount", FunctionKind::Function);
    {
        let b = entry_of(&m, f_mount);
        let log_fn = try_global(&mut m, b, "print");
        let msg = load_str(&mut m, b, "ready");
        let _ = emit_val(
            &mut m,
            b,
            Op::Call {
                callee: log_fn,
                this: None,
                args: vec![msg],
                kind: CallKind::Direct,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
    }

    let f_main = add_fn_in_class(&mut m, cid, "func_main_0", FunctionKind::Function);
    let members_cid = {
        let b = entry_of(&m, f_main);
        let base = try_global(&mut m, b, "WidgetBase");
        let s_synth = m.sym.intern("syntheticHook");
        let s_mount = m.sym.intern("onMount");
        let member_items = [
            Const::String(s_synth),
            Const::method_ref(f_synth),
            Const::String(s_mount),
            Const::method_ref(f_mount),
        ]
        .map(|c| m.consts.intern(c));
        let members = m.consts.push_array(member_items.to_vec());
        let cls_val = emit_val(
            &mut m,
            b,
            Op::DefineClass(Box::new(erek_ir::DefineClassData {
                ctor: f_ctor,
                heritage: Some(base),
                members,
                member_attrs: vec![],
                count: 2,
            })),
        );
        emit_void(
            &mut m,
            b,
            Op::StoreModuleVar {
                index: 0,
                value: cls_val,
            },
        );
        emit_void(&mut m, b, Op::Return { value: None });
        members
    };

    // Verify `DecompileIndex::const_method_refs` is publicly accessible.
    let idx = DecompileIndex::build(&m);
    assert_eq!(idx.const_method_refs.get(members_cid), &[f_synth, f_mount]);

    // 1. Default options keep raw JS `class CounterCard extends WidgetBase`.
    let raw_js = decompile_module(&m, &EmitOptions::default());
    assert!(
        raw_js.text.contains("extends WidgetBase"),
        "default mode must keep JS class output:\n{}",
        raw_js.text
    );
    assert!(!raw_js.text.contains("@MockComponent"));

    // 2. Custom `DecompileExtension` + `SplitPathPolicy` reconstructs `@MockComponent struct`.
    let ext_opts = EmitOptions {
        extension: Some(Arc::new(MockComponentSugar)),
        split_policy: Some(CUSTOM_POLICY),
        ..EmitOptions::default()
    };
    let sugared = decompile_module(&m, &ext_opts);
    assert!(
        sugared
            .text
            .contains("@MockComponent\nstruct CounterCard {"),
        "{}",
        sugared.text
    );
    assert!(
        sugared.text.contains("@Reactive count: any = 0.0;"),
        "{}",
        sugared.text
    );
    assert!(
        !sugared.text.contains("syntheticHook("),
        "syntheticHook must be elided:\n{}",
        sugared.text
    );
    assert!(
        sugared.text.contains("onMount() {"),
        "user method must survive:\n{}",
        sugared.text
    );

    // 3. Streaming writer matches `decompile_module` byte-for-byte.
    let mut streamed = Vec::new();
    let streamed_stats =
        decompile_module_to_writer(&m, &ext_opts, &mut streamed).expect("stream extension");
    assert_eq!(String::from_utf8(streamed).expect("utf8"), sugared.text);
    assert_eq!(streamed_stats, sugared.stats);

    // 4. `--split-modules` uses `default_split_ext()` (`.ets`), `suppress_split_preamble()`,
    //    and `main_suppressed_let_names()` (suppressing redundant `let CounterCard;`).
    let split = decompile_module_split(&m, &ext_opts);
    assert_eq!(split.files.len(), 1);
    assert_eq!(
        split.files[0].rel_path,
        "com.demo/entry/pages/CounterCard.ets"
    );
    assert!(
        !split.files[0]
            .text
            .starts_with("// Decompiled by erek-decompile"),
        "preamble must be suppressed:\n{}",
        split.files[0].text
    );
    assert!(
        !split.files[0].text.contains("let CounterCard;"),
        "suppressed top-level component name must not emit duplicate let:\n{}",
        split.files[0].text
    );
    assert!(
        split.files[0].text.contains("export { CounterCard };"),
        "export must remain valid:\n{}",
        split.files[0].text
    );
}

#[test]
fn split_each_multi_batch_matches_decompile_module_split_and_propagates_errors() {
    let mut m = Module::new();
    let _synth = add_record_class(&mut m, "L_ESModuleRecord;");

    // Build 150 records (> 2 * 64-record batches), mixing Module, Script, and Json
    // records with cross-batch bundle imports and orphan lexenv slots.
    let total_records = 150usize;
    let target_math_req = m.sym.intern("pkg-bundle:com.demo/app/src/mod_145");
    let s_val = m.sym.intern("val");

    for idx in 0..total_records {
        let desc = format!("Lcom.demo/app/src/mod_{idx};");
        let cid = add_record_class(&mut m, &desc);
        if idx % 17 == 5 {
            let json_name = m.sym.intern("jsonFileContent");
            let json_payload = m.sym.intern(&format!("{{\"idx\":{idx}}}"));
            let json_cid = m.consts.push(Const::String(json_payload));
            m.classes[cid.index()].fields.push(FieldData {
                name: json_name,
                ty: Ty::Any,
                modifiers: erek_ir::Modifiers::NONE,
                initial_value: Some(json_cid),
                annotations: Vec::new(),
            });
            continue;
        }

        if idx % 2 == 0 {
            let mut imports = Vec::new();
            let mut reqs = Vec::new();
            if idx < 70 {
                reqs.push(ModuleRequest {
                    specifier: target_math_req,
                    lazy: false,
                });
                imports.push(ImportDecl::Regular {
                    local_name: s_val,
                    import_name: s_val,
                    module_request: target_math_req,
                });
            }
            let _ = m.add_module_record(erek_ir::ModuleRecord {
                name: m.classes[cid.index()].descriptor,
                owner_class: Some(cid),
                entry_func: None,
                kind: erek_ir::ModuleRecordKind::Esm(EsModule {
                    module_requests: reqs,
                    imports,
                    exports: vec![ExportDecl::Local {
                        local_name: s_val,
                        export_name: s_val,
                    }],
                }),
            });
        }

        let helper = add_fn_in_class(&mut m, cid, &format!("helper_{idx}"), FunctionKind::Arrow);
        {
            let x = add_param(&mut m, helper);
            let b = entry_of(&m, helper);
            if idx % 13 == 0 {
                let lex = emit_val(
                    &mut m,
                    b,
                    Op::GetLexVar {
                        env: erek_ir::EnvBase::Current,
                        level: 2,
                        slot: 1,
                        kind: erek_ir::LexEnvKind::Plain,
                    },
                );
                let sum = emit_val(
                    &mut m,
                    b,
                    Op::BinaryOp {
                        op: erek_ir::op::BinOp::Add,
                        lhs: x,
                        rhs: lex,
                    },
                );
                emit_void(&mut m, b, Op::Return { value: Some(sum) });
            } else {
                emit_void(&mut m, b, Op::Return { value: Some(x) });
            }
        }

        let f_main = add_fn_in_class(&mut m, cid, "func_main_0", FunctionKind::Function);
        {
            let b = entry_of(&m, f_main);
            let df = emit_val(
                &mut m,
                b,
                Op::DefineFunc {
                    env: erek_ir::EnvBase::Current,
                    body: helper,
                    captures: vec![],
                    length: 1,
                },
            );
            let cl = emit_val(&mut m, b, Op::AllocClosure { func: df });
            if idx % 2 == 0 {
                emit_void(
                    &mut m,
                    b,
                    Op::StoreModuleVar {
                        index: 0,
                        value: cl,
                    },
                );
            }
            emit_void(&mut m, b, Op::Return { value: Some(cl) });
        }
    }

    let opts = EmitOptions {
        split_policy: Some(CUSTOM_POLICY),
        ..EmitOptions::default()
    };
    let expected = decompile_module_split(&m, &opts);
    assert_eq!(expected.files.len(), total_records);

    let mut streamed_files: Vec<SplitFile> = Vec::new();
    let streamed_stats = decompile_module_split_each(&m, &opts, |sf| -> Result<(), &'static str> {
        streamed_files.push(sf);
        Ok(())
    })
    .expect("infallible callback");

    assert_eq!(streamed_files, expected.files);
    assert_eq!(streamed_stats, expected.stats);
    assert!(
        streamed_files[0]
            .text
            .contains("import { val } from \"./mod_145\";"),
        "unexpected mod_0 text:\n{}",
        streamed_files[0].text
    );

    let mut seen = 0usize;
    let err = decompile_module_split_each(&m, &opts, |_sf| {
        seen += 1;
        if seen == 70 { Err("disk full") } else { Ok(()) }
    })
    .expect_err("must propagate callback error");
    assert_eq!(err, "disk full");
    assert_eq!(seen, 70);
}
