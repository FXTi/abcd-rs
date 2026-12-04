//! Metro bundler `__d` / `_$$_REQUIRE` / `__r` module graph recovery (`ADR-26` §3, `#110`).
//!
//! Production React Native `.hbc` bundles compiled by Metro wrap CommonJS modules
//! inside top-level `__d(factory, moduleId, dependencyMap?, verboseName?)` calls
//! in the global entry function and link modules via `_$$_REQUIRE(_dependencyMap[k])`,
//! `_$$_IMPORT_DEFAULT(_dependencyMap[k])`, `_$$_IMPORT_ALL(_dependencyMap[k])`,
//! or global `__r(moduleId)` calls.
//!
//! [`recover_metro_modules`] recovers per-module [`ModuleRecordKind::Metro`]
//! records backed by dedicated [`ClassRole::ModuleRecord`] carrier classes (preserving
//! all [`erek_ir::verify_module`] class/method ownership invariants) and rewrites
//! resolved Metro require/import calls into canonical [`Op::RequireModule`]
//! instructions so [`erek_analysis::module_link::ModuleLinkTable`] and `erek-taint`
//! link cross-module flows out of the box.

mod rewrite;

use std::collections::{BTreeMap, BTreeSet};

use erek_analysis::dataflow::peel_movs;
use erek_ir::consts::Const;
use erek_ir::function::{FunctionData, Inst, ValueDef};
use erek_ir::id::{ClassId, ConstId, FuncId, ModuleRecordId, ValueId};
use erek_ir::module::{ClassData, ClassRole, FuncRole, Module, ModuleRecord, ModuleRecordKind};
use erek_ir::op::{CallKind, Op};

use self::rewrite::{
    InteropWrapperKind, classify_interop_wrapper_name, const_u32_from_const, const_u32_from_val,
    fold_interop_require_calls, is_global_named_callee, rewrite_factory_requires,
    rewrite_global_r_calls,
};
pub(crate) use self::rewrite::{
    classify_interop_callee_in_class, const_string_from_val, const_string_sym_str,
    peel_closure_func, peel_interop_wrapper_val, sym_str,
};
use crate::specifier::strip_rn_descriptor;

/// Summary statistics returned by [`recover_metro_modules`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MetroRecoveryStats {
    /// Number of `__d(...)` module definitions recovered into [`ModuleRecordKind::Metro`].
    pub modules_recovered: usize,
    /// Number of functions (factories + nested closures/methods) re-homed onto
    /// dedicated [`ClassRole::ModuleRecord`] carrier classes.
    pub functions_rehomed: usize,
    /// Number of `_$$_REQUIRE` / `_$$_IMPORT_DEFAULT` / `_$$_IMPORT_ALL` calls
    /// rewritten into canonical [`Op::RequireModule`].
    pub factory_requires_rewritten: usize,
    /// Number of global `__r(moduleId)` calls rewritten into canonical [`Op::RequireModule`].
    pub global_requires_rewritten: usize,
    /// Ordered metadata for each recovered Metro module.
    pub modules: Vec<MetroModuleInfo>,
}

/// Metadata for a single recovered Metro `__d` module definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MetroModuleInfo {
    /// Numeric Metro `moduleId`.
    pub module_id: u32,
    /// Assigned [`ModuleRecordId`] in [`Module::module_records`].
    pub record_id: ModuleRecordId,
    /// Owning [`ClassRole::ModuleRecord`] carrier class.
    pub owner_class: ClassId,
    /// Factory [`FuncId`].
    pub factory_func: FuncId,
    /// Logical module name (`verboseName` when supplied, otherwise `"metro_module_<id>"`).
    pub name: String,
    /// Resolved static dependency map (`slot -> target_module_id`).
    pub dep_map: Vec<(u32, u32)>,
}

#[derive(Clone, Debug)]
struct DiscoveredDefine {
    init_func: FuncId,
    factory_fid: FuncId,
    module_id: u32,
    dep_map: BTreeMap<u32, u32>,
    verbose_name: Option<String>,
}

/// Recover Metro `__d(...)` module definitions and rewrite `_$$_REQUIRE` / `__r`
/// calls into canonical [`Op::RequireModule`] instructions in-place.
///
/// Idempotent: when `module.module_records` already contains [`ModuleRecordKind::Metro`]
/// entries, `__d` discovery is skipped and only any remaining global `__r(const_id)`
/// calls are normalized.
pub fn recover_metro_modules(module: &mut Module) -> MetroRecoveryStats {
    let mut stats = MetroRecoveryStats::default();
    let already_has_metro = module
        .module_records
        .iter()
        .any(|r| matches!(r.kind, ModuleRecordKind::Metro { .. }));

    if !already_has_metro {
        let discovered = discover_metro_defines(module);
        let mut all_factory_roots: BTreeSet<FuncId> = BTreeSet::new();
        let mut interop_modules: BTreeMap<u32, InteropWrapperKind> = BTreeMap::new();
        for def in &discovered {
            all_factory_roots.insert(def.factory_fid);
            let ik = def
                .verbose_name
                .as_deref()
                .and_then(classify_interop_wrapper_name)
                .or_else(|| {
                    module
                        .func(def.factory_fid)
                        .and_then(|fd| classify_interop_wrapper_name(sym_str(module, fd.name)))
                });
            if let Some(kind) = ik {
                interop_modules.insert(def.module_id, kind);
            }
        }

        for def in discovered {
            let (owner_class, subtree_fids, rehomed_count) = rehome_factory_subtree(
                module,
                def.init_func,
                def.factory_fid,
                def.module_id,
                def.verbose_name.as_deref(),
                &all_factory_roots,
            );
            let mod_name_str = def
                .verbose_name
                .as_deref()
                .map(|s| strip_rn_descriptor(s.trim()))
                .filter(|s| !s.is_empty())
                .map_or_else(|| format!("metro_module_{}", def.module_id), str::to_owned);
            let name_sym = module.sym.intern(&mod_name_str);
            let record_id = module.add_module_record(ModuleRecord {
                name: name_sym,
                owner_class: Some(owner_class),
                entry_func: Some(def.factory_fid),
                kind: ModuleRecordKind::Metro {
                    module_id: def.module_id,
                },
            });

            let rewritten = rewrite_factory_requires(
                module,
                def.factory_fid,
                &subtree_fids,
                &def.dep_map,
                &interop_modules,
            );
            stats.modules_recovered += 1;
            stats.functions_rehomed += rehomed_count;
            stats.factory_requires_rewritten += rewritten;
            stats.modules.push(MetroModuleInfo {
                module_id: def.module_id,
                record_id,
                owner_class,
                factory_func: def.factory_fid,
                name: mod_name_str,
                dep_map: def.dep_map.into_iter().collect(),
            });
        }
    }

    stats.global_requires_rewritten = rewrite_global_r_calls(module);
    fold_interop_require_calls(module);
    stats
}

fn is_candidate_init_func(module: &Module, fid: FuncId, fd: &FunctionData) -> bool {
    if fd.is_external || fd.blocks.is_empty() {
        return false;
    }
    if fd.role == FuncRole::ModuleInit || fid == FuncId::new(0) {
        return true;
    }
    fd.role == FuncRole::Normal && matches!(sym_str(module, fd.name), "func_main_0" | "global")
}

fn discover_metro_defines(module: &Module) -> Vec<DiscoveredDefine> {
    let mut out = Vec::new();
    let mut seen_ids = BTreeSet::new();
    let mut seen_factories = BTreeSet::new();

    for (fi, fd) in module.functions.iter().enumerate() {
        let fid = FuncId::new(fi as u32);
        if !is_candidate_init_func(module, fid, fd) {
            continue;
        }
        let array_writes = collect_local_array_writes(module, fd);
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(Inst {
                    op:
                        Op::Call {
                            callee,
                            args,
                            kind: CallKind::Direct | CallKind::Dynamic,
                            ..
                        },
                    ..
                }) = module.inst(iid)
                else {
                    continue;
                };
                if args.len() < 2 || !is_global_named_callee(module, fd, *callee, "__d") {
                    continue;
                }
                let Some(factory_fid) = peel_closure_func(module, args[0]) else {
                    continue;
                };
                if factory_fid == fid || module.func(factory_fid).is_none() {
                    continue;
                }
                let Some(module_id) = const_u32_from_val(module, args[1]) else {
                    continue;
                };
                if !seen_ids.insert(module_id) || !seen_factories.insert(factory_fid) {
                    continue;
                }
                let dep_map = args
                    .get(2)
                    .map(|&v| extract_dep_map(module, v, &array_writes))
                    .unwrap_or_default();
                let verbose_name = args.get(3).and_then(|&v| const_string_from_val(module, v));
                out.push(DiscoveredDefine {
                    init_func: fid,
                    factory_fid,
                    module_id,
                    dep_map,
                    verbose_name,
                });
            }
        }
    }
    out
}

fn collect_local_array_writes(
    module: &Module,
    fd: &FunctionData,
) -> BTreeMap<ValueId, BTreeMap<u32, u32>> {
    let mut out: BTreeMap<ValueId, BTreeMap<u32, u32>> = BTreeMap::new();
    for &b in &fd.blocks {
        let Some(bb) = module.block(b) else { continue };
        for &iid in &bb.insts {
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            match &inst.op {
                Op::StorePropIdx {
                    object,
                    index,
                    value,
                }
                | Op::StoreOwnPropIdx {
                    object,
                    index,
                    value,
                    ..
                }
                | Op::StorePropDyn {
                    object,
                    key: index,
                    value,
                }
                | Op::StoreOwnPropDyn {
                    object,
                    key: index,
                    value,
                    ..
                } => {
                    if let (Some(slot), Some(target_id)) = (
                        const_u32_from_val(module, *index),
                        const_u32_from_val(module, *value),
                    ) {
                        let root = peel_movs(module, *object);
                        out.entry(root).or_default().insert(slot, target_id);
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
                } => {
                    if let (Ok(slot), Some(target_id)) = (
                        sym_str(module, *name).parse::<u32>(),
                        const_u32_from_val(module, *value),
                    ) {
                        let root = peel_movs(module, *object);
                        out.entry(root).or_default().insert(slot, target_id);
                    }
                }
                _ => {}
            }
        }
    }
    out
}

fn extract_dep_map(
    module: &Module,
    val: ValueId,
    array_writes: &BTreeMap<ValueId, BTreeMap<u32, u32>>,
) -> BTreeMap<u32, u32> {
    let mut map = BTreeMap::new();
    let root = peel_movs(module, val);
    let shape_cid = match module.value(root).map(|v| v.def) {
        Some(ValueDef::Const(cid)) => Some(cid),
        Some(ValueDef::Inst(iid)) => match module.inst(iid).map(|i| &i.op) {
            Some(Op::LoadConst(cid)) => Some(*cid),
            Some(Op::AllocArray { shape }) => *shape,
            _ => None,
        },
        _ => None,
    };
    if let Some(mut cid) = shape_cid {
        let mut hops = 0usize;
        while hops < 16 {
            hops += 1;
            match module.consts.get(cid) {
                Some(Const::LiteralBufferRef(inner)) => cid = *inner,
                Some(Const::ArrayLiteral(items) | Const::TypedArrayLiteral { items, .. }) => {
                    for (idx, &elem_cid) in items.iter().enumerate() {
                        if let Some(tid) = const_u32_from_const(module, elem_cid) {
                            map.insert(idx as u32, tid);
                        }
                    }
                    break;
                }
                _ => break,
            }
        }
    }
    if let Some(writes) = array_writes.get(&root) {
        for (&slot, &tid) in writes {
            map.insert(slot, tid);
        }
    }
    map
}

fn rehome_factory_subtree(
    module: &mut Module,
    init_func: FuncId,
    factory_fid: FuncId,
    module_id: u32,
    verbose_name: Option<&str>,
    all_factory_roots: &BTreeSet<FuncId>,
) -> (ClassId, Vec<FuncId>, usize) {
    let old_cid = module.functions[factory_fid.index()].class_id;
    let subtree =
        collect_closure_subtree(module, init_func, factory_fid, old_cid, all_factory_roots);

    let can_reuse_existing = module.class(old_cid).is_some_and(|cls| {
        !cls.role.is_global()
            && sym_str(module, cls.descriptor) != "L_GLOBAL;"
            && cls.module_record.is_none()
            && !cls.methods.contains(&init_func)
            && cls
                .methods
                .iter()
                .all(|f| *f == factory_fid || !all_factory_roots.contains(f))
    });

    if can_reuse_existing {
        if let Some(cls) = module.classes.get_mut(old_cid.index()) {
            cls.role = ClassRole::ModuleRecord;
        }
        return (old_cid, subtree, 0);
    }

    let clean_name = verbose_name
        .map(|s| strip_rn_descriptor(s.trim()))
        .filter(|s| !s.is_empty())
        .map_or_else(|| format!("metro_module_{module_id}"), str::to_owned);
    let desc_str = format!("L{clean_name};");
    let desc_sym = module.sym.intern(&desc_str);
    let name_sym = module.sym.intern(&clean_name);
    let mut new_cls = ClassData::new(desc_sym, name_sym);
    new_cls.role = ClassRole::ModuleRecord;
    if verbose_name.is_some() {
        new_cls.source_file = Some(name_sym);
    }
    if let Some(old_cls) = module.class(old_cid) {
        new_cls.source_lang = old_cls.source_lang;
    }

    let subtree_set: BTreeSet<FuncId> = subtree.iter().copied().collect();
    if let Some(old_cls) = module.classes.get_mut(old_cid.index()) {
        old_cls.methods.retain(|f| !subtree_set.contains(f));
    }
    let new_cid = ClassId::new(module.classes.len() as u32);
    for &f in &subtree {
        if let Some(fd) = module.functions.get_mut(f.index()) {
            fd.class_id = new_cid;
        }
    }
    new_cls.methods.clone_from(&subtree);
    module.classes.push(new_cls);
    let rehomed_count = subtree.len();
    (new_cid, subtree, rehomed_count)
}

fn collect_closure_subtree(
    module: &Module,
    init_func: FuncId,
    factory_fid: FuncId,
    old_cid: ClassId,
    all_factory_roots: &BTreeSet<FuncId>,
) -> Vec<FuncId> {
    let mut visited: BTreeSet<FuncId> = BTreeSet::new();
    let mut ordered: Vec<FuncId> = Vec::new();
    let mut work: Vec<FuncId> = vec![factory_fid];

    while let Some(cur_fid) = work.pop() {
        if !visited.insert(cur_fid) {
            continue;
        }
        let Some(fd) = module.func(cur_fid) else {
            continue;
        };
        if fd.class_id != old_cid {
            continue;
        }
        if cur_fid != factory_fid && (cur_fid == init_func || all_factory_roots.contains(&cur_fid))
        {
            continue;
        }
        ordered.push(cur_fid);

        let mut children: Vec<FuncId> = Vec::new();
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                match &inst.op {
                    Op::DefineFunc { body, .. } => children.push(*body),
                    Op::LoadConst(cid) | Op::AllocObject { shape: cid } => {
                        collect_const_method_refs(module, *cid, &mut children);
                    }
                    Op::AllocArray { shape: Some(cid) } => {
                        collect_const_method_refs(module, *cid, &mut children);
                    }
                    Op::DefineClass(dc) | Op::DefineSendableClass(dc) => {
                        children.push(dc.ctor);
                        collect_const_method_refs(module, dc.members, &mut children);
                    }
                    _ => {}
                }
                inst.op.for_each_operand(|ov| {
                    if let Some(ValueDef::Const(cid)) = module.value(ov).map(|v| v.def) {
                        collect_const_method_refs(module, cid, &mut children);
                    }
                });
            }
        }
        for child in children.into_iter().rev() {
            if !visited.contains(&child) {
                work.push(child);
            }
        }
    }
    ordered
}

fn collect_const_method_refs(module: &Module, root_cid: ConstId, out: &mut Vec<FuncId>) {
    let mut stack = vec![root_cid];
    let mut seen = BTreeSet::new();
    while let Some(cid) = stack.pop() {
        if !seen.insert(cid) || seen.len() > 64 {
            continue;
        }
        match module.consts.get(cid) {
            Some(Const::MethodRef { func, .. }) => out.push(*func),
            Some(Const::LiteralBufferRef(inner)) => stack.push(*inner),
            Some(Const::ArrayLiteral(items) | Const::TypedArrayLiteral { items, .. }) => {
                for &ic in items.iter().rev() {
                    stack.push(ic);
                }
            }
            Some(Const::ObjectLiteral { keys, values }) => {
                for &vc in values.iter().rev() {
                    stack.push(vc);
                }
                for &kc in keys.iter().rev() {
                    stack.push(kc);
                }
            }
            _ => {}
        }
    }
}
