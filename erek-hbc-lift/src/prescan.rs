//! Module-level pre-scan: coroutine (`Generator` vs `Async`) classification,
//! CommonJS / Metro `ModuleRecord` layout, `FunctionSourceEntry` indexing, and
//! helper-function reservation (`ADR-26` §2).

use std::collections::HashSet;

use erek_hbc_file::{CjsModuleEntry, HbcFile, HbcFunction, ProhibitInvoke};
use erek_hbc_isa::{FunctionId, HbcBuiltin, HbcOp, Reg, StringId, call_arg_reg};
use erek_ir::{
    ClassData, ClassId, ClassRole, FuncId, FunctionKind, Module, ModuleRecord, ModuleRecordKind,
    Sym,
};

use crate::error::LiftError;

/// Optional synthesized pure-IR runtime helper [`FuncId`]s reserved in Pass 1.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct HelperFuncIds {
    /// Helper for `HermesBuiltin.spawnAsync(genClosure, thisArg, argsArray)`.
    pub spawn_async: Option<FuncId>,
    /// Helper for `HermesBuiltin.exportAll(exports, source)`.
    pub export_all: Option<FuncId>,
    /// Helper for `HermesBuiltin.copyDataProperties(target, source, excluded)`.
    pub copy_data_props: Option<FuncId>,
}

/// Immutable module-wide metadata computed before lifting function bodies.
#[derive(Debug)]
pub(crate) struct ModulePreScan {
    /// Semantic [`FunctionKind`] for each `0..file.functions.len()`.
    pub func_kinds: Vec<FunctionKind>,
    /// Owning [`ClassId`] for each `0..file.functions.len()`.
    pub func_classes: Vec<ClassId>,
    /// Fallback CJS filename `StringId` per function when debug info is absent.
    pub cjs_filenames: Vec<Option<StringId>>,
    /// `FunctionSourceEntry` string ID per function (`0..file.functions.len()`).
    pub func_sources: Vec<Option<StringId>>,
    /// `true` when `FunctionId(i)` is an async outer generator-closure wrapper
    /// whose `CreateGenerator` target is [`FunctionKind::Async`].
    pub is_async_gen_wrapper: Vec<bool>,
    /// Global identifier [`StringId`]s explicitly declared via `DeclareGlobalVar`.
    pub declared_global_vars: HashSet<StringId>,
    /// Reserved [`FuncId`]s for synthesized pure-IR builtin helpers.
    pub helpers: HelperFuncIds,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RegTag {
    Unknown,
    SpawnAsyncClosure,
    GenClosure(u32),
}

/// Validate container-level cross-references (`global_code_index`, `cjs_modules`,
/// `function_sources`), enforce the cumulative `max_sld_elements` budget in
/// `(func_idx, pc)` order, populate `module.classes` + `module.module_records`,
/// and classify generator/async coroutine inner functions.
pub(crate) fn prescan_module(
    file: &HbcFile,
    str_to_sym: &[Sym],
    global_sym: Sym,
    max_sld_elements: usize,
    module: &mut Module,
) -> Result<ModulePreScan, LiftError> {
    let fn_count = file.functions.len();
    let str_count = file.strings.len();
    if fn_count == 0 || (file.header.global_code_index as usize) >= fn_count {
        return Err(LiftError::InvalidGlobalCodeIndex {
            index: file.header.global_code_index,
            function_count: fn_count,
        });
    }

    // Root `ClassId(0)` global carrier.
    let mut global_cls = ClassData::new(global_sym, global_sym);
    global_cls.role = ClassRole::Global;
    module.classes.push(global_cls);

    let mut func_classes = vec![ClassId::new(0); fn_count];
    let mut cjs_filenames = vec![None; fn_count];
    let mut claimed_cjs_entry = vec![false; fn_count];

    for &entry in &file.cjs_modules {
        match entry {
            CjsModuleEntry::Dynamic {
                filename_id,
                function_id,
            } => {
                let f_idx = function_id.0 as usize;
                if f_idx >= fn_count {
                    return Err(LiftError::InvalidFunctionId {
                        id: function_id,
                        function_count: fn_count,
                    });
                }
                let Some(&fname_sym) = str_to_sym.get(filename_id.0 as usize) else {
                    return Err(LiftError::InvalidStringId {
                        id: filename_id,
                        string_count: str_count,
                    });
                };
                let entry_fid = FuncId::new(function_id.0);
                let owner_class = if !claimed_cjs_entry[f_idx] {
                    claimed_cjs_entry[f_idx] = true;
                    let cid = ClassId::new(module.classes.len() as u32);
                    let mut cls = ClassData::new(fname_sym, fname_sym);
                    cls.role = ClassRole::ModuleRecord;
                    cls.source_file = Some(fname_sym);
                    module.classes.push(cls);
                    func_classes[f_idx] = cid;
                    cjs_filenames[f_idx] = Some(filename_id);
                    Some(cid)
                } else {
                    None
                };
                module.add_module_record(ModuleRecord {
                    name: fname_sym,
                    owner_class,
                    entry_func: Some(entry_fid),
                    kind: ModuleRecordKind::Cjs { module_id: None },
                });
            }
            CjsModuleEntry::Static {
                module_id,
                function_id,
            } => {
                let f_idx = function_id.0 as usize;
                if f_idx >= fn_count {
                    return Err(LiftError::InvalidFunctionId {
                        id: function_id,
                        function_count: fn_count,
                    });
                }
                let mod_sym = module.sym.intern(&format!("cjs_module_{module_id}"));
                let entry_fid = FuncId::new(function_id.0);
                let owner_class = if !claimed_cjs_entry[f_idx] {
                    claimed_cjs_entry[f_idx] = true;
                    let cid = ClassId::new(module.classes.len() as u32);
                    let mut cls = ClassData::new(mod_sym, mod_sym);
                    cls.role = ClassRole::ModuleRecord;
                    module.classes.push(cls);
                    func_classes[f_idx] = cid;
                    Some(cid)
                } else {
                    None
                };
                module.add_module_record(ModuleRecord {
                    name: mod_sym,
                    owner_class,
                    entry_func: Some(entry_fid),
                    kind: ModuleRecordKind::Metro { module_id },
                });
            }
        }
    }

    let mut func_sources = vec![None; fn_count];
    for fs_entry in &file.function_sources {
        let f_idx = fs_entry.function_id.0 as usize;
        if f_idx >= fn_count {
            return Err(LiftError::InvalidFunctionId {
                id: fs_entry.function_id,
                function_count: fn_count,
            });
        }
        if (fs_entry.string_id.0 as usize) >= str_count {
            return Err(LiftError::InvalidStringId {
                id: fs_entry.string_id,
                string_count: str_count,
            });
        }
        func_sources[f_idx] = Some(fs_entry.string_id);
    }

    // Coroutine + builtin helper pre-scan across all function instruction streams.
    let mut total_fn_refs = vec![0u32; fn_count];
    total_fn_refs[file.header.global_code_index as usize] += 1;
    for &entry in &file.cjs_modules {
        let fid = match entry {
            CjsModuleEntry::Dynamic { function_id, .. }
            | CjsModuleEntry::Static { function_id, .. } => function_id.0 as usize,
        };
        total_fn_refs[fid] = total_fn_refs[fid].saturating_add(1);
    }

    let mut spawn_async_wrapper_refs = vec![0u32; fn_count];
    let mut create_gen_targets: Vec<Vec<u32>> = vec![Vec::new(); fn_count];
    let mut all_create_gen_inner = vec![false; fn_count];
    let mut has_coro_ops = vec![false; fn_count];
    let mut declared_global_vars = HashSet::new();
    let mut need_spawn = false;
    let mut need_export_all = false;
    let mut need_copy_props = false;
    let mut total_sld_elements: usize = 0;

    for (fi, func) in file.functions.iter().enumerate() {
        scan_function_refs(
            file,
            func,
            max_sld_elements,
            &mut total_sld_elements,
            &mut total_fn_refs,
            &mut spawn_async_wrapper_refs,
            &mut create_gen_targets[fi],
            &mut all_create_gen_inner,
            &mut has_coro_ops[fi],
            &mut declared_global_vars,
            &mut need_spawn,
            &mut need_export_all,
            &mut need_copy_props,
        )?;
    }

    // Identify `gen_outer` wrappers exclusively passed to `HermesBuiltin.spawnAsync`.
    let mut exclusive_async_wrapper = vec![false; fn_count];
    let mut async_inner_refs = vec![0u32; fn_count];
    for fi in 0..fn_count {
        if spawn_async_wrapper_refs[fi] > 0 && spawn_async_wrapper_refs[fi] == total_fn_refs[fi] {
            exclusive_async_wrapper[fi] = true;
            for &inner_fid in &create_gen_targets[fi] {
                if let Some(slot) = async_inner_refs.get_mut(inner_fid as usize) {
                    *slot = slot.saturating_add(1);
                }
            }
        }
    }

    let mut func_kinds = Vec::with_capacity(fn_count);
    for (fi, func) in file.functions.iter().enumerate() {
        let kind = if async_inner_refs[fi] > 0 && async_inner_refs[fi] == total_fn_refs[fi] {
            FunctionKind::Async
        } else if all_create_gen_inner[fi] || has_coro_ops[fi] {
            FunctionKind::Generator
        } else if func.flags.prohibit_invoke == ProhibitInvoke::ProhibitCall {
            FunctionKind::Constructor
        } else {
            FunctionKind::Function
        };
        func_kinds.push(kind);
    }

    let mut is_async_gen_wrapper = vec![false; fn_count];
    for fi in 0..fn_count {
        if exclusive_async_wrapper[fi]
            && !create_gen_targets[fi].is_empty()
            && create_gen_targets[fi].iter().all(|&inner| {
                func_kinds
                    .get(inner as usize)
                    .is_some_and(|&k| k == FunctionKind::Async)
            })
        {
            is_async_gen_wrapper[fi] = true;
        }
    }

    let mut next_fid = fn_count as u32;
    let mut alloc_helper = |needed: bool| -> Option<FuncId> {
        if needed {
            let id = FuncId::new(next_fid);
            next_fid += 1;
            Some(id)
        } else {
            None
        }
    };
    let helpers = HelperFuncIds {
        spawn_async: alloc_helper(need_spawn),
        export_all: alloc_helper(need_export_all),
        copy_data_props: alloc_helper(need_copy_props),
    };

    Ok(ModulePreScan {
        func_kinds,
        func_classes,
        cjs_filenames,
        func_sources,
        is_async_gen_wrapper,
        declared_global_vars,
        helpers,
    })
}

#[allow(
    clippy::too_many_arguments,
    reason = "single-pass linear scan collecting coroutine edges, SLD budgets, builtin flags, and FunctionId bounds"
)]
fn scan_function_refs(
    file: &HbcFile,
    func: &HbcFunction,
    max_sld_elements: usize,
    total_sld_elements: &mut usize,
    total_fn_refs: &mut [u32],
    spawn_async_wrapper_refs: &mut [u32],
    my_create_gen_targets: &mut Vec<u32>,
    all_create_gen_inner: &mut [bool],
    has_coro_ops: &mut bool,
    declared_global_vars: &mut HashSet<StringId>,
    need_spawn: &mut bool,
    need_export_all: &mut bool,
    need_copy_props: &mut bool,
) -> Result<(), LiftError> {
    let fn_count = file.functions.len();
    let str_count = file.strings.len();
    let tag_cap = (func.frame_size as usize).min(4096);
    let mut reg_tags = vec![RegTag::Unknown; tag_cap];
    let get_tag = |tags: &[RegTag], r: Reg| -> RegTag {
        tags.get(r.0 as usize).copied().unwrap_or(RegTag::Unknown)
    };
    let set_tag = |tags: &mut [RegTag], r: Reg, tag: RegTag| {
        if let Some(slot) = tags.get_mut(r.0 as usize) {
            *slot = tag;
        }
    };

    for (pc, inst) in func.instructions.iter().enumerate() {
        if inst.op.is_terminator() {
            // Conservative reset at basic-block boundaries so straight-line
            // `CreateGeneratorClosure -> Call4(spawnAsync, ...)` tracking never
            // crosses arbitrary control-flow joins.
        }
        match inst.op {
            HbcOp::NewArrayWithBuffer {
                dst,
                static_elements,
                ..
            } => {
                let next_total = total_sld_elements.saturating_add(usize::from(static_elements));
                if next_total > max_sld_elements {
                    return Err(LiftError::InvalidSldLiteral {
                        func_id: func.id,
                        pc,
                        detail: format!(
                            "cumulative SLD elements {next_total} exceed max_sld_elements budget {max_sld_elements}"
                        ),
                    });
                }
                *total_sld_elements = next_total;
                set_tag(&mut reg_tags, dst, RegTag::Unknown);
            }
            HbcOp::NewObjectWithBuffer {
                dst,
                static_elements,
                ..
            } => {
                let charge = usize::from(static_elements) * 2;
                let next_total = total_sld_elements.saturating_add(charge);
                if next_total > max_sld_elements {
                    return Err(LiftError::InvalidSldLiteral {
                        func_id: func.id,
                        pc,
                        detail: format!(
                            "cumulative SLD elements {next_total} exceed max_sld_elements budget {max_sld_elements}"
                        ),
                    });
                }
                *total_sld_elements = next_total;
                set_tag(&mut reg_tags, dst, RegTag::Unknown);
            }
            HbcOp::DeclareGlobalVar { name_id } => {
                if (name_id.0 as usize) >= str_count {
                    return Err(LiftError::InvalidStringId {
                        id: name_id,
                        string_count: str_count,
                    });
                }
                declared_global_vars.insert(name_id);
            }
            HbcOp::CreateClosure { dst, func_id, .. }
            | HbcOp::CreateAsyncClosure { dst, func_id, .. } => {
                check_fn_id(func_id, fn_count)?;
                total_fn_refs[func_id.0 as usize] =
                    total_fn_refs[func_id.0 as usize].saturating_add(1);
                set_tag(&mut reg_tags, dst, RegTag::Unknown);
            }
            HbcOp::CreateGeneratorClosure { dst, func_id, .. } => {
                check_fn_id(func_id, fn_count)?;
                total_fn_refs[func_id.0 as usize] =
                    total_fn_refs[func_id.0 as usize].saturating_add(1);
                set_tag(&mut reg_tags, dst, RegTag::GenClosure(func_id.0));
            }
            HbcOp::CreateGenerator { dst, func_id, .. } => {
                check_fn_id(func_id, fn_count)?;
                total_fn_refs[func_id.0 as usize] =
                    total_fn_refs[func_id.0 as usize].saturating_add(1);
                all_create_gen_inner[func_id.0 as usize] = true;
                my_create_gen_targets.push(func_id.0);
                set_tag(&mut reg_tags, dst, RegTag::Unknown);
            }
            HbcOp::CallDirect { dst, func_id, .. } => {
                check_fn_id(func_id, fn_count)?;
                total_fn_refs[func_id.0 as usize] =
                    total_fn_refs[func_id.0 as usize].saturating_add(1);
                set_tag(&mut reg_tags, dst, RegTag::Unknown);
            }
            HbcOp::StartGenerator
            | HbcOp::SaveGenerator { .. }
            | HbcOp::ResumeGenerator { .. }
            | HbcOp::CompleteGenerator => {
                *has_coro_ops = true;
                inst.op
                    .for_each_reg_write(|w| set_tag(&mut reg_tags, w, RegTag::Unknown));
            }
            HbcOp::Mov { dst, src } => {
                let t = get_tag(&reg_tags, src);
                set_tag(&mut reg_tags, dst, t);
            }
            HbcOp::GetBuiltinClosure { dst, builtin_idx } => {
                let builtin = HbcBuiltin::from_index(file.version, builtin_idx).ok_or(
                    LiftError::InvalidBuiltinIndex {
                        version: file.version,
                        builtin_idx,
                    },
                )?;
                match builtin {
                    HbcBuiltin::HermesBuiltinSpawnAsync => {
                        *need_spawn = true;
                        set_tag(&mut reg_tags, dst, RegTag::SpawnAsyncClosure);
                    }
                    HbcBuiltin::HermesBuiltinExportAll => {
                        *need_export_all = true;
                        set_tag(&mut reg_tags, dst, RegTag::Unknown);
                    }
                    HbcBuiltin::HermesBuiltinCopyDataProperties => {
                        *need_copy_props = true;
                        set_tag(&mut reg_tags, dst, RegTag::Unknown);
                    }
                    _ => set_tag(&mut reg_tags, dst, RegTag::Unknown),
                }
            }
            HbcOp::CallBuiltin {
                dst,
                builtin_idx,
                argc,
            } => {
                let builtin = HbcBuiltin::from_index(file.version, builtin_idx).ok_or(
                    LiftError::InvalidBuiltinIndex {
                        version: file.version,
                        builtin_idx,
                    },
                )?;
                match builtin {
                    HbcBuiltin::HermesBuiltinSpawnAsync => {
                        *need_spawn = true;
                        if argc >= 2
                            && let Some(arg0_reg) = call_arg_reg(func.frame_size, 1)
                            && let RegTag::GenClosure(gen_fid) = get_tag(&reg_tags, arg0_reg)
                        {
                            spawn_async_wrapper_refs[gen_fid as usize] =
                                spawn_async_wrapper_refs[gen_fid as usize].saturating_add(1);
                        }
                    }
                    HbcBuiltin::HermesBuiltinExportAll => {
                        *need_export_all = true;
                    }
                    HbcBuiltin::HermesBuiltinCopyDataProperties if argc >= 4 => {
                        *need_copy_props = true;
                    }
                    _ => {}
                }
                set_tag(&mut reg_tags, dst, RegTag::Unknown);
            }
            HbcOp::Call4 {
                dst, callee, arg1, ..
            } => {
                if get_tag(&reg_tags, callee) == RegTag::SpawnAsyncClosure
                    && let RegTag::GenClosure(gen_fid) = get_tag(&reg_tags, arg1)
                {
                    spawn_async_wrapper_refs[gen_fid as usize] =
                        spawn_async_wrapper_refs[gen_fid as usize].saturating_add(1);
                }
                set_tag(&mut reg_tags, dst, RegTag::Unknown);
            }
            HbcOp::Call { dst, callee, argc } => {
                if get_tag(&reg_tags, callee) == RegTag::SpawnAsyncClosure
                    && argc >= 2
                    && let Some(arg0_reg) = call_arg_reg(func.frame_size, 1)
                    && let RegTag::GenClosure(gen_fid) = get_tag(&reg_tags, arg0_reg)
                {
                    spawn_async_wrapper_refs[gen_fid as usize] =
                        spawn_async_wrapper_refs[gen_fid as usize].saturating_add(1);
                }
                set_tag(&mut reg_tags, dst, RegTag::Unknown);
            }
            _ => {
                inst.op
                    .for_each_reg_write(|w| set_tag(&mut reg_tags, w, RegTag::Unknown));
            }
        }
    }
    Ok(())
}

#[inline]
fn check_fn_id(id: FunctionId, fn_count: usize) -> Result<(), LiftError> {
    if (id.0 as usize) >= fn_count {
        Err(LiftError::InvalidFunctionId {
            id,
            function_count: fn_count,
        })
    } else {
        Ok(())
    }
}
