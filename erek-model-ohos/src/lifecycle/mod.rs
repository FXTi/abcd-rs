//! OpenHarmony component discovery (`UIAbility`, `*ExtensionAbility`, `AbilityStage`,
//! ArkUI `ViewPU` / `View` / `@Entry`), JSON5 `module.json` manifest parsing, and
//! steady-state `while (*)` lifecycle harness planning (`ADR-26` §3, `D3`).

mod harness;
mod manifest;

pub use self::harness::{plan_ohos_entry_model, synthesize_ohos_harness};
pub use self::manifest::parse_manifest_src_entries;

use std::collections::{BTreeMap, BTreeSet, HashSet};

use erek_analysis::dataflow::peel_movs;
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::function::Inst;
use erek_ir::{CallKind, ClassId, Const, ConstId, FuncId, Module, Op, Sym, ValueDef, ValueId};

/// Synthetic global marker loaded to represent framework-supplied `Want`
/// objects passed into Ability / ExtensionAbility lifecycle callbacks.
pub const OHOS_WANT_GLOBAL: &str = "__ohos_want__";

/// Synthetic global marker loaded to represent `UIAbilityContext` /
/// `ExtensionContext` attached to `this.context` on Ability instances.
pub const OHOS_CONTEXT_GLOBAL: &str = "__ohos_ability_context__";

/// Synthetic global condition marker driving non-deterministic dispatch in
/// [`OHOS_HARNESS_FUNC`]'s steady-state lifecycle loop.
pub const OHOS_LIFECYCLE_COND_GLOBAL: &str = "__ohos_lifecycle_cond__";

/// Alias for [`OHOS_LIFECYCLE_COND_GLOBAL`].
pub const OHOS_COND_GLOBAL: &str = OHOS_LIFECYCLE_COND_GLOBAL;

/// Synthetic harness function name appended to augmented modules.
pub const OHOS_HARNESS_FUNC: &str = "__erek_ohos_harness__";

/// Classification of an OpenHarmony framework component class.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum OhosComponentKind {
    /// `UIAbility` / `Ability` / `AbilityStage`.
    Ability,
    /// `*ExtensionAbility` (`FormExtensionAbility`, `WorkSchedulerExtensionAbility`,
    /// `ServiceExtensionAbility`, `UIExtensionAbility`, `BackupExtensionAbility`, …).
    ExtensionAbility,
    /// Declarative ArkUI component (`ViewPU` / `View` / `ViewV2` / `BaseCustomDialog` / `CustomComponent`).
    ArkUiView,
}

/// Discovered OpenHarmony component class and its lifecycle/member methods.
#[derive(Clone, Debug)]
pub struct DiscoveredComponent {
    /// Owning record `ClassId`.
    pub class_id: ClassId,
    /// Constructor `FuncId`.
    pub ctor: FuncId,
    /// Component kind.
    pub kind: OhosComponentKind,
    /// Method name → `FuncId`s (from `DefineClass.members` and prototype stores).
    pub methods: BTreeMap<String, Vec<FuncId>>,
}

/// Discover all OpenHarmony Ability, ExtensionAbility, and ArkUI `ViewPU`/`View`
/// component classes inside `module`.
#[must_use]
pub fn discover_components(
    module: &Module,
    links: &ModuleLinkTable,
    manifest_json: Option<&str>,
) -> Vec<DiscoveredComponent> {
    let manifest_entries = manifest_json
        .map(parse_manifest_src_entries)
        .unwrap_or_default();

    let mut out = Vec::new();
    let mut seen_ctors = BTreeSet::new();

    for (fi, f) in module.functions.iter().enumerate() {
        let fid = FuncId::new(fi as u32);
        let cid = f.class_id;

        let mut class_defs: Vec<(ValueId, FuncId, Option<ValueId>, ConstId)> = Vec::new();
        let mut class_def_vals: HashSet<ValueId> = HashSet::new();
        for &b in &f.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                if let Some(Inst {
                    op: Op::DefineClass(cls) | Op::DefineSendableClass(cls),
                    result: Some(res),
                    ..
                }) = module.inst(iid)
                {
                    class_defs.push((*res, cls.ctor, cls.heritage, cls.members));
                    class_def_vals.insert(*res);
                }
            }
        }
        if class_defs.is_empty() {
            continue;
        }

        let mut proto_to_cls: BTreeMap<ValueId, ValueId> = BTreeMap::new();
        let mut extra_methods: BTreeMap<ValueId, Vec<(String, FuncId)>> = BTreeMap::new();
        let mut route_registered_classes: HashSet<ValueId> = HashSet::new();
        let mut has_register_named_route = false;

        for &b in &f.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::LoadProp { object, name } if sym_str(module, *name) == "prototype" => {
                        let root = peel_mov(module, *object);
                        if class_def_vals.contains(&root)
                            && let Some(res) = inst.result
                        {
                            proto_to_cls.insert(res, root);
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
                    } if !proto_to_cls.is_empty() => {
                        let root_obj = peel_mov(module, *object);
                        if let Some(&cls_val) = proto_to_cls.get(&root_obj)
                            && let Some(mfid) = peel_closure_func(module, *value)
                        {
                            let mname = sym_str(module, *name);
                            if !mname.is_empty() && !mname.starts_with("#~@") {
                                extra_methods
                                    .entry(cls_val)
                                    .or_default()
                                    .push((mname.to_owned(), mfid));
                            }
                        }
                    }
                    Op::DefineMethod {
                        object, name, func, ..
                    } if !proto_to_cls.is_empty() => {
                        let root_obj = peel_mov(module, *object);
                        if let Some(&cls_val) = proto_to_cls.get(&root_obj)
                            && let Some(mfid) = peel_closure_func(module, *func)
                        {
                            let mname = sym_str(module, *name);
                            if !mname.is_empty() && !mname.starts_with("#~@") {
                                extra_methods
                                    .entry(cls_val)
                                    .or_default()
                                    .push((mname.to_owned(), mfid));
                            }
                        }
                    }
                    Op::Call {
                        callee,
                        args,
                        kind: CallKind::Direct | CallKind::Dynamic,
                        ..
                    } => {
                        let croot = peel_mov(module, *callee);
                        if let Some(ValueDef::Inst(ciid)) = module.value(croot).map(|v| v.def)
                            && let Some(Op::TryGetGlobal { name, .. }) =
                                module.inst(ciid).map(|i| &i.op)
                        {
                            match sym_str(module, *name) {
                                "registerNamedRoute" => {
                                    has_register_named_route = true;
                                }
                                "loadDocument" => {
                                    if let Some(&first_arg) = args.first() {
                                        let new_v = peel_mov(module, first_arg);
                                        if let Some(ValueDef::Inst(niid)) =
                                            module.value(new_v).map(|v| v.def)
                                            && let Some(Op::Call {
                                                callee: new_callee,
                                                kind: CallKind::New,
                                                ..
                                            }) = module.inst(niid).map(|i| &i.op)
                                        {
                                            let cls_root = peel_mov(module, *new_callee);
                                            if class_def_vals.contains(&cls_root) {
                                                route_registered_classes.insert(cls_root);
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        let record_desc = module
            .class(cid)
            .map_or("", |cls_data| sym_str(module, cls_data.descriptor));
        let in_manifest = manifest_entries
            .iter()
            .any(|e| record_desc.contains(e.as_str()));

        for (cls_val, ctor, heritage, members) in class_defs {
            if module.func(ctor).is_none() || !seen_ctors.insert(ctor) {
                continue;
            }
            let mut methods = collect_member_methods(module, members);
            if let Some(extras) = extra_methods.get(&cls_val) {
                for (mname, mfid) in extras {
                    if module.func(*mfid).is_none() {
                        continue;
                    }
                    let list = methods.entry(mname.clone()).or_default();
                    if !list.contains(mfid) {
                        list.push(*mfid);
                    }
                }
            }

            let is_route_target =
                has_register_named_route || route_registered_classes.contains(&cls_val);
            let heritage_kind = heritage.and_then(|h| classify_heritage(module, links, fid, h));
            let inferred_kind = heritage_kind
                .or_else(|| infer_kind_from_methods(&methods, in_manifest, is_route_target));
            if let Some(kind) = inferred_kind {
                out.push(DiscoveredComponent {
                    class_id: cid,
                    ctor,
                    kind,
                    methods,
                });
            }
        }
    }

    out
}

fn collect_member_methods(module: &Module, members: ConstId) -> BTreeMap<String, Vec<FuncId>> {
    let mut map: BTreeMap<String, Vec<FuncId>> = BTreeMap::new();
    let Some(Const::ArrayLiteral(items)) = module.consts.get(members) else {
        return map;
    };
    let mut pending_name: Option<String> = None;
    for &item_cid in items {
        match module.consts.get(item_cid) {
            Some(Const::String(s)) => {
                pending_name = Some(sym_str(module, *s).to_owned());
            }
            Some(Const::MethodRef { func: fid, .. }) => {
                if let Some(name) = pending_name.take()
                    && !name.is_empty()
                {
                    let list = map.entry(name).or_default();
                    if !list.contains(fid) {
                        list.push(*fid);
                    }
                }
            }
            _ => {}
        }
    }
    map
}

fn classify_heritage(
    module: &Module,
    links: &ModuleLinkTable,
    in_func: FuncId,
    heritage: ValueId,
) -> Option<OhosComponentKind> {
    let base_name = resolve_heritage_name(module, links, in_func, heritage)?;
    classify_base_class_name(&base_name)
}

fn classify_base_class_name(name: &str) -> Option<OhosComponentKind> {
    let leaf = name.rsplit('.').next().unwrap_or(name);
    if matches!(
        leaf,
        "ViewPU" | "View" | "ViewV2" | "BaseCustomDialog" | "CustomComponent"
    ) {
        return Some(OhosComponentKind::ArkUiView);
    }
    if matches!(leaf, "UIAbility" | "Ability" | "AbilityStage") {
        return Some(OhosComponentKind::Ability);
    }
    if leaf.ends_with("ExtensionAbility") || leaf == "DataShareExtAbility" {
        return Some(OhosComponentKind::ExtensionAbility);
    }
    None
}

/// Iteratively resolve an `Op::DefineClass` heritage `ValueId` into a dotted
/// superclass name (`UIAbility`, `ViewPU`, …) with cycle protection (`0` recursion).
pub fn resolve_heritage_name(
    module: &Module,
    links: &ModuleLinkTable,
    in_func: FuncId,
    val: ValueId,
) -> Option<String> {
    let mut cur = val;
    let mut suffixes: Vec<&str> = Vec::new();
    let mut visited: HashSet<ValueId> = HashSet::new();
    let mut acc = loop {
        let root = peel_mov(module, cur);
        if !visited.insert(root) {
            return None;
        }
        let ValueDef::Inst(iid) = module.value(root)?.def else {
            return None;
        };
        match &module.inst(iid)?.op {
            Op::TryGetGlobal { name, .. } => break sym_str(module, *name).to_owned(),
            Op::LoadProp { object, name } => {
                let leaf = sym_str(module, *name);
                if classify_base_class_name(leaf).is_some() {
                    break leaf.to_owned();
                }
                suffixes.push(leaf);
                cur = *object;
            }
            Op::LoadModuleVar { index, kind } if !kind.is_local() => {
                let cid = links.func_class(in_func)?;
                let target = links.external_load(cid, *index)?;
                let mut resolved: Option<String> = None;
                for &(spec, imp) in &target.external_imports {
                    let imp_s = sym_str(module, imp);
                    let spec_s = sym_str(module, spec);
                    if imp_s != "default" && classify_base_class_name(imp_s).is_some() {
                        resolved = Some(imp_s.to_owned());
                        break;
                    }
                    if let Some(tail) = spec_s.rsplit(['.', ':']).next()
                        && classify_base_class_name(tail).is_some()
                    {
                        resolved = Some(tail.to_owned());
                        break;
                    }
                }
                break resolved?;
            }
            _ => return None,
        }
    };
    for suf in suffixes.into_iter().rev() {
        acc.push('.');
        acc.push_str(suf);
    }
    Some(acc)
}

fn infer_kind_from_methods(
    methods: &BTreeMap<String, Vec<FuncId>>,
    in_manifest: bool,
    is_route_target: bool,
) -> Option<OhosComponentKind> {
    if methods.contains_key("initialRender")
        && (methods.contains_key("rerender")
            || methods.contains_key("updateStateVars")
            || methods.contains_key("purgeVariableDependenciesOnElmtId"))
    {
        return Some(OhosComponentKind::ArkUiView);
    }
    if (is_route_target || methods.contains_key("getEntryName"))
        && (methods.contains_key("initialRender") || methods.contains_key("build"))
    {
        return Some(OhosComponentKind::ArkUiView);
    }
    if methods.contains_key("onWindowStageCreate") {
        return Some(OhosComponentKind::Ability);
    }
    if in_manifest {
        if methods.contains_key("onAddForm")
            || methods.contains_key("onWorkStart")
            || methods.contains_key("onConnect")
            || methods.contains_key("onRequest")
        {
            return Some(OhosComponentKind::ExtensionAbility);
        }
        if methods.contains_key("onCreate") || methods.contains_key("onForeground") {
            return Some(OhosComponentKind::Ability);
        }
    }
    None
}

pub(super) fn func_calls_observe(module: &Module, fid: FuncId) -> bool {
    let Some(fd) = module.func(fid) else {
        return false;
    };
    for &b in &fd.blocks {
        let Some(bb) = module.block(b) else { continue };
        for &iid in &bb.insts {
            if let Some(Inst {
                op: Op::LoadProp { name, .. },
                ..
            }) = module.inst(iid)
            {
                let s = sym_str(module, *name);
                if s == "observeComponentCreation2" || s == "observeComponentCreation" {
                    return true;
                }
            }
        }
    }
    false
}

fn peel_mov(module: &Module, v: ValueId) -> ValueId {
    peel_movs(module, v)
}

fn peel_closure_func(module: &Module, mut v: ValueId) -> Option<FuncId> {
    let mut visited = HashSet::new();
    while visited.insert(v) {
        let ValueDef::Inst(iid) = module.value(v)?.def else {
            return None;
        };
        match &module.inst(iid)?.op {
            Op::Mov { src }
            | Op::AllocClosure { func: src }
            | Op::CreateGenerator { func: src }
            | Op::CreateAsyncGenerator { func: src }
            | Op::DefineMethod { func: src, .. } => {
                v = *src;
            }
            Op::DefineFunc { body, .. } => return Some(*body),
            Op::LoadConst(c) => {
                return match module.consts.get(*c) {
                    Some(Const::MethodRef { func: f, .. }) => Some(*f),
                    _ => None,
                };
            }
            _ => return None,
        }
    }
    None
}

fn sym_str(module: &Module, sym: Sym) -> &str {
    module.sym.resolve(sym).unwrap_or("")
}
