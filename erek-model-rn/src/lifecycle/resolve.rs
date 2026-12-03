//! Callee, component-provider, class-definition, and object-property resolution
//! helpers for [`super::discover_rn_entries`].

use std::collections::{BTreeMap, BTreeSet};

use erek_analysis::dataflow::peel_movs;
use erek_analysis::module_link::{ModuleLinkTable, ModuleSlotRef};
use erek_ir::consts::Const;
use erek_ir::function::{Inst, ValueDef};
use erek_ir::id::{ConstId, FuncId, ModuleRecordId, ValueId};
use erek_ir::module::{Module, ModuleRecordKind};
use erek_ir::op::{CallKind, Op};

use crate::metro::{const_string_from_val, peel_closure_func, sym_str};
use crate::taint::names::{normalize_rn_specifier, rn_canonical_import_alias};

#[derive(Clone, Debug)]
pub(super) struct ClassDefSummary {
    pub(super) ctor: FuncId,
    pub(super) methods: BTreeMap<String, Vec<FuncId>>,
}

#[derive(Clone, Debug)]
pub(super) enum ComponentTarget {
    Class(ClassDefSummary),
    Func(FuncId),
}

pub(super) fn resolve_provider_targets(
    module: &Module,
    links: &ModuleLinkTable,
    prov_fid: FuncId,
    class_defs: &BTreeMap<ValueId, ClassDefSummary>,
    cjs_exports: &BTreeMap<FuncId, Vec<ValueId>>,
) -> Vec<ComponentTarget> {
    let Some(fd) = module.func(prov_fid) else {
        return Vec::new();
    };
    let mut vals = Vec::new();
    for &b in &fd.blocks {
        let Some(bb) = module.block(b) else { continue };
        for &iid in &bb.insts {
            if let Some(Inst {
                op: Op::Return { value: Some(rv) },
                ..
            }) = module.inst(iid)
            {
                vals.push((prov_fid, *rv));
            }
        }
    }
    resolve_component_values(module, links, vals, class_defs, cjs_exports)
}

pub(super) fn resolve_component_values(
    module: &Module,
    links: &ModuleLinkTable,
    seed_vals: Vec<(FuncId, ValueId)>,
    class_defs: &BTreeMap<ValueId, ClassDefSummary>,
    cjs_exports: &BTreeMap<FuncId, Vec<ValueId>>,
) -> Vec<ComponentTarget> {
    let mut out = Vec::new();
    let mut visited: BTreeSet<(FuncId, ValueId)> = BTreeSet::new();
    let mut stack = seed_vals;

    while let Some((in_fid, raw_v)) = stack.pop() {
        let v = peel_movs(module, raw_v);
        if !visited.insert((in_fid, v)) || visited.len() > 64 {
            continue;
        }
        if let Some(cls_sum) = class_defs.get(&v) {
            out.push(ComponentTarget::Class(cls_sum.clone()));
            continue;
        }
        if let Some(fid) = peel_closure_func(module, v) {
            if module
                .func(fid)
                .is_some_and(|fd| !fd.is_external && !fd.blocks.is_empty())
            {
                out.push(ComponentTarget::Func(fid));
            }
            continue;
        }
        let Some(ValueDef::Inst(iid)) = module.value(v).map(|val| val.def) else {
            continue;
        };
        let Some(inst) = module.inst(iid) else {
            continue;
        };
        match &inst.op {
            Op::Phi { entries } => {
                for (_, inc) in entries {
                    stack.push((in_fid, *inc));
                }
            }
            Op::LoadModuleVar { index, kind } => {
                if let Some(cid) = links.func_class(in_fid) {
                    if kind.is_local() {
                        let sr = ModuleSlotRef {
                            class_id: cid,
                            slot: *index,
                        };
                        for &(sfid, sv) in links.stored_values(sr) {
                            stack.push((sfid, sv));
                        }
                    } else if let Some(ext) = links.external_load(cid, *index) {
                        for &sr in &ext.slots {
                            for &(sfid, sv) in links.stored_values(sr) {
                                stack.push((sfid, sv));
                            }
                        }
                    }
                }
            }
            Op::RequireModule { specifier } => {
                for efid in links.resolve_require_module(module, Some(in_fid), *specifier) {
                    if let Some(exp_vals) = cjs_exports.get(&efid) {
                        for &ev in exp_vals {
                            stack.push((efid, ev));
                        }
                    }
                }
            }
            Op::LoadProp { object, .. } => {
                stack.push((in_fid, *object));
            }
            Op::GetLexVar { slot, .. } => {
                if let Some(cid) = module.func(in_fid).map(|f| f.class_id)
                    && let Some(cls) = module.class(cid)
                {
                    for &mfid in &cls.methods {
                        let Some(mfd) = module.func(mfid) else {
                            continue;
                        };
                        for &mb in &mfd.blocks {
                            let Some(mbb) = module.block(mb) else {
                                continue;
                            };
                            for &miid in &mbb.insts {
                                if let Some(Op::PutLexVar {
                                    slot: pslot, value, ..
                                }) = module.inst(miid).map(|i| &i.op)
                                    && pslot == slot
                                {
                                    stack.push((mfid, *value));
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    out
}

pub(super) fn index_module_class_defs(module: &Module) -> BTreeMap<ValueId, ClassDefSummary> {
    let mut out: BTreeMap<ValueId, ClassDefSummary> = BTreeMap::new();
    for fd in &module.functions {
        if fd.is_external || fd.blocks.is_empty() {
            continue;
        }
        let mut proto_to_cls: BTreeMap<ValueId, ValueId> = BTreeMap::new();
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::DefineClass(dc) | Op::DefineSendableClass(dc) => {
                        if let Some(res) = inst.result {
                            out.insert(
                                res,
                                ClassDefSummary {
                                    ctor: dc.ctor,
                                    methods: collect_const_class_members(module, dc.members),
                                },
                            );
                        }
                    }
                    Op::LoadProp { object, name } if sym_str(module, *name) == "prototype" => {
                        let root = peel_movs(module, *object);
                        if out.contains_key(&root)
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
                    }
                    | Op::DefineMethod {
                        object,
                        name,
                        func: value,
                        ..
                    } => {
                        let root = peel_movs(module, *object);
                        if let Some(&cls_v) = proto_to_cls.get(&root)
                            && let Some(mfid) = peel_closure_func(module, *value)
                            && let Some(sum) = out.get_mut(&cls_v)
                        {
                            let mname = sym_str(module, *name);
                            if !mname.is_empty() {
                                let list = sum.methods.entry(mname.to_owned()).or_default();
                                if !list.contains(&mfid) {
                                    list.push(mfid);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    out
}

fn collect_const_class_members(module: &Module, members: ConstId) -> BTreeMap<String, Vec<FuncId>> {
    let mut map: BTreeMap<String, Vec<FuncId>> = BTreeMap::new();
    let mut cids = vec![members];
    let mut seen = BTreeSet::new();
    while let Some(cid) = cids.pop() {
        if !seen.insert(cid) || seen.len() > 16 {
            continue;
        }
        match module.consts.get(cid) {
            Some(Const::LiteralBufferRef(inner)) => cids.push(*inner),
            Some(Const::ArrayLiteral(items)) => {
                let mut pending: Option<String> = None;
                for &ic in items {
                    match module.consts.get(ic) {
                        Some(Const::String(s)) => {
                            pending = Some(sym_str(module, *s).to_owned());
                        }
                        Some(Const::MethodRef { func, .. }) => {
                            if let Some(mname) = pending.take()
                                && !mname.is_empty()
                            {
                                let list = map.entry(mname).or_default();
                                if !list.contains(func) {
                                    list.push(*func);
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
    map
}

pub(super) fn index_cjs_default_exports(module: &Module) -> BTreeMap<FuncId, Vec<ValueId>> {
    let mut out: BTreeMap<FuncId, Vec<ValueId>> = BTreeMap::new();
    for rec in &module.module_records {
        let Some(efid) = rec.entry_func else { continue };
        if !matches!(
            rec.kind,
            ModuleRecordKind::Metro { .. } | ModuleRecordKind::Cjs { .. }
        ) {
            continue;
        }
        let Some(fd) = module.func(efid) else {
            continue;
        };
        let mut vals = Vec::new();
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::StoreProp { name, value, .. }
                    | Op::StoreOwnPropName { name, value, .. }
                        if matches!(sym_str(module, *name), "exports" | "default") =>
                    {
                        vals.push(*value);
                    }
                    Op::Return { value: Some(rv) } => vals.push(*rv),
                    _ => {}
                }
            }
        }
        if !vals.is_empty() {
            out.insert(efid, vals);
        }
    }
    out
}

pub(super) fn collect_object_callable_props(
    module: &Module,
    caller_fid: FuncId,
    obj_val: ValueId,
    class_defs: &BTreeMap<ValueId, ClassDefSummary>,
) -> BTreeMap<String, Vec<FuncId>> {
    let mut out: BTreeMap<String, Vec<FuncId>> = BTreeMap::new();
    let root = peel_movs(module, obj_val);
    if let Some(ValueDef::Inst(iid)) = module.value(root).map(|v| v.def) {
        match module.inst(iid).map(|i| &i.op) {
            Some(Op::Call {
                callee,
                kind: CallKind::New,
                ..
            }) => {
                let pc = peel_movs(module, *callee);
                if let Some(sum) = class_defs.get(&pc) {
                    return sum.methods.clone();
                }
            }
            Some(Op::AllocObject { shape }) => {
                if let Some(Const::ObjectLiteral { keys, values }) = module.consts.get(*shape) {
                    for (&kc, &vc) in keys.iter().zip(values.iter()) {
                        if let (Some(Const::String(ks)), Some(Const::MethodRef { func, .. })) =
                            (module.consts.get(kc), module.consts.get(vc))
                        {
                            let k = sym_str(module, *ks);
                            if !k.is_empty() {
                                out.entry(k.to_owned()).or_default().push(*func);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    for (k, v) in extract_all_object_prop_vals(module, caller_fid, root) {
        if let Some(fid) = peel_closure_func(module, v) {
            let list = out.entry(k).or_default();
            if !list.contains(&fid) {
                list.push(fid);
            }
        }
    }
    out
}

pub(super) fn extract_named_object_props(
    module: &Module,
    caller_fid: FuncId,
    obj_val: ValueId,
    want_prop: &str,
) -> Vec<(FuncId, ValueId)> {
    let mut out = Vec::new();
    let root = peel_movs(module, obj_val);
    if let Some(ValueDef::Inst(iid)) = module.value(root).map(|v| v.def)
        && let Some(Op::AllocObject { shape }) = module.inst(iid).map(|i| &i.op)
        && let Some(Const::ObjectLiteral { keys, values }) = module.consts.get(*shape)
    {
        for (&kc, &vc) in keys.iter().zip(values.iter()) {
            if let (Some(Const::String(ks)), Some(Const::MethodRef { .. })) =
                (module.consts.get(kc), module.consts.get(vc))
                && sym_str(module, *ks) == want_prop
            {
                for (vi, val_entry) in module.values.iter().enumerate() {
                    if val_entry.def == ValueDef::Const(vc) {
                        out.push((caller_fid, ValueId::new(vi as u32)));
                        break;
                    }
                }
            }
        }
    }
    for (k, v) in extract_all_object_prop_vals(module, caller_fid, root) {
        if k == want_prop {
            out.push((caller_fid, v));
        }
    }
    out
}

pub(super) fn extract_all_object_prop_vals(
    module: &Module,
    caller_fid: FuncId,
    obj_root: ValueId,
) -> Vec<(String, ValueId)> {
    let mut out = Vec::new();
    let Some(fd) = module.func(caller_fid) else {
        return out;
    };
    for &b in &fd.blocks {
        let Some(bb) = module.block(b) else { continue };
        for &iid in &bb.insts {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            match &inst.op {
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
                }
                | Op::DefineMethod {
                    object,
                    name,
                    func: value,
                    ..
                } => {
                    if peel_movs(module, *object) == obj_root {
                        out.push((sym_str(module, *name).to_owned(), *value));
                    }
                }
                Op::StorePropDyn { object, key, value }
                | Op::StoreOwnPropDyn {
                    object, key, value, ..
                } => {
                    if peel_movs(module, *object) == obj_root
                        && let Some(k) = const_string_from_val(module, *key)
                    {
                        out.push((k, *value));
                    }
                }
                _ => {}
            }
        }
    }
    out
}

/// Iteratively resolve a React Native SDK / bridge callee [`ValueId`] into its
/// canonical dotted name.
#[must_use]
pub(crate) fn resolve_rn_callee_name(
    module: &Module,
    links: &ModuleLinkTable,
    in_func: FuncId,
    val: ValueId,
) -> Option<String> {
    let mut cur = val;
    let mut suffixes: Vec<&str> = Vec::new();
    let mut visited: BTreeSet<ValueId> = BTreeSet::new();

    let mut base = loop {
        let root = peel_movs(module, cur);
        if !visited.insert(root) || visited.len() > 24 {
            return None;
        }
        let ValueDef::Inst(iid) = module.value(root)?.def else {
            return None;
        };
        match &module.inst(iid)?.op {
            Op::TryGetGlobal { name, .. } => break sym_str(module, *name).to_owned(),
            Op::LoadGlobalObject => break String::new(),
            Op::LoadProp { object, name } => {
                suffixes.push(sym_str(module, *name));
                cur = *object;
            }
            Op::LoadPropDyn { object, key } => {
                let k = const_string_from_val(module, *key)?;
                let matched_static = match k.as_str() {
                    "registerComponent" => "registerComponent",
                    "registerRunnable" => "registerRunnable",
                    "registerCallableModule" => "registerCallableModule",
                    "addListener" => "addListener",
                    "emit" => "emit",
                    "addEventListener" => "addEventListener",
                    "WebView" => "WebView",
                    "Screen" => "Screen",
                    "default" => "default",
                    _ => return None,
                };
                suffixes.push(matched_static);
                cur = *object;
            }
            Op::RequireModule { specifier } => {
                return resolve_require_spec_name(module, links, in_func, *specifier).map(
                    |mut b| {
                        append_suffixes(&mut b, suffixes);
                        b
                    },
                );
            }
            Op::LoadModuleVar { index, kind } if !kind.is_local() => {
                let cid = links.func_class(in_func)?;
                let ext = links.external_load(cid, *index)?;
                if let Some(&(spec_sym, imp_sym)) = ext.external_imports.first() {
                    let raw_spec = sym_str(module, spec_sym);
                    let norm_spec =
                        normalize_rn_specifier(raw_spec).unwrap_or_else(|| raw_spec.to_owned());
                    let imp = sym_str(module, imp_sym);
                    if imp == "default" || imp == "*" {
                        break norm_spec;
                    }
                    if let Some(canon) = rn_canonical_import_alias(&norm_spec, imp) {
                        break canon.to_owned();
                    }
                    break format!("{norm_spec}.{imp}");
                }
                if let Some(&sr) = ext.slots.first()
                    && let Some(rec) = module.class_module_record(sr.class_id)
                {
                    let rname = sym_str(module, rec.name);
                    break normalize_rn_specifier(rname).unwrap_or_else(|| rname.to_owned());
                }
                return None;
            }
            Op::GetModuleNamespace { index } => {
                let cid = links.func_class(in_func)?;
                if let Some(spec_sym) = links.namespace_external(cid, *index) {
                    let raw = sym_str(module, spec_sym);
                    break normalize_rn_specifier(raw).unwrap_or_else(|| raw.to_owned());
                }
                if let Some(tcid) = links.namespace_target(cid, *index)
                    && let Some(rec) = module.class_module_record(tcid)
                {
                    let raw = sym_str(module, rec.name);
                    break normalize_rn_specifier(raw).unwrap_or_else(|| raw.to_owned());
                }
                return None;
            }
            Op::Call {
                callee: inner_cal,
                args: inner_args,
                kind: CallKind::Direct | CallKind::Dynamic,
                ..
            } => {
                let inner_root = peel_movs(module, *inner_cal);
                if let Some(ValueDef::Inst(ciid)) = module.value(inner_root).map(|v| v.def)
                    && let Some(Op::TryGetGlobal { name, .. } | Op::LoadProp { name, .. }) =
                        module.inst(ciid).map(|i| &i.op)
                {
                    let s = sym_str(module, *name);
                    if s.contains("Navigator") {
                        break "Navigator".to_owned();
                    }
                    if matches!(
                        s,
                        "TurboModuleRegistry" | "getEnforcing" | "get" | "__turboModuleProxy"
                    ) {
                        if let Some(&spec_arg) = inner_args.first()
                            && let Some(spec_s) = const_string_from_val(module, spec_arg)
                        {
                            break format!("TurboModule.{spec_s}");
                        }
                        break "TurboModule".to_owned();
                    }
                }
                return None;
            }
            Op::Call {
                callee: new_cal,
                kind: CallKind::New,
                ..
            } => {
                cur = *new_cal;
            }
            _ => return None,
        }
    };

    append_suffixes(&mut base, suffixes);
    if base.is_empty() { None } else { Some(base) }
}

fn append_suffixes(base: &mut String, suffixes: Vec<&str>) {
    for suf in suffixes.into_iter().rev() {
        if suf == "default" {
            if let Some(canon) = rn_canonical_import_alias(base, "default") {
                *base = canon.to_owned();
            }
            continue;
        }
        if base.is_empty() || matches!(base.as_str(), "global" | "globalThis" | "window") {
            *base = suf.to_owned();
            continue;
        }
        if let Some(canon) = rn_canonical_import_alias(base, suf) {
            *base = canon.to_owned();
        } else {
            base.push('.');
            base.push_str(suf);
        }
    }
}

fn resolve_require_spec_name(
    module: &Module,
    links: &ModuleLinkTable,
    in_func: FuncId,
    specifier: ValueId,
) -> Option<String> {
    if let Some(raw_s) = const_string_from_val(module, specifier)
        && !raw_s.bytes().all(|b| b.is_ascii_digit())
    {
        return Some(normalize_rn_specifier(&raw_s).unwrap_or(raw_s));
    }
    let targets = links.resolve_require_module(module, Some(in_func), specifier);
    if let Some(&efid) = targets.first()
        && let Some(cid) = module.func(efid).map(|f| f.class_id)
        && let Some(mid) = module.class(cid).and_then(|c| c.module_record)
    {
        return record_canonical_name(module, mid);
    }
    None
}

fn record_canonical_name(module: &Module, mid: ModuleRecordId) -> Option<String> {
    let rec = module.module_record(mid)?;
    let raw = sym_str(module, rec.name);
    if raw.is_empty() {
        None
    } else {
        Some(normalize_rn_specifier(raw).unwrap_or_else(|| raw.to_owned()))
    }
}
