//! Module-level pre-scan: coroutine (`Generator` vs `Async`) classification,
//! CommonJS / Metro `ModuleRecord` layout, `FunctionSourceEntry` indexing,
//! V1 `ShapeTable` / `SLD` budget validation, and helper-function reservation
//! (`ADR-26` §2, `#110`, `#111`).

use std::collections::HashSet;

use erek_hbc::isa::{FunctionId, HbcBuiltin, HbcOp, Reg, ShapeId, StringId, call_arg_reg_for};
use erek_hbc::{CjsModuleEntry, HbcFile, HbcFunction, ProhibitInvoke};
use erek_ir::{
    ClassData, ClassId, ClassRole, FuncId, FunctionKind, Module, ModuleRecord, ModuleRecordKind,
    Sym,
};

use crate::lift::error::LiftError;

/// Optional synthesized pure-IR runtime helper [`FuncId`]s reserved in Pass 1.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct HelperFuncIds {
    /// `HermesBuiltin.spawnAsync(genClosure, thisArg, argsArray)` + 4 Promise driver closures.
    pub spawn_async: Option<SpawnAsyncHelpers>,
    /// `HermesBuiltin.exportAll(exports, source)`.
    pub export_all: Option<FuncId>,
    /// `HermesBuiltin.copyDataProperties(target, source, excluded)`.
    pub copy_data_props: Option<FuncId>,
    /// V1 `CreateGenerator` state-machine wrapper + 4 iterator methods (`next`, `throw`, `return`, `[Symbol.iterator]`).
    pub create_generator: Option<CreateGenHelpers>,
    /// V1 `CreateDerivedClass` ES6 prototype & super-constructor wiring helper.
    pub init_derived_class: Option<FuncId>,
    /// V1 `PrivateIsIn` brand check (`ThrowIfNotObject(obj); return sym.has(obj)`).
    pub private_in: Option<FuncId>,
    /// V1 `GetOwnPrivateBySym` brand-checked `WeakMap` read.
    pub get_private: Option<FuncId>,
    /// V1 `PutOwnPrivateBySym` brand-checked `WeakMap` write.
    pub put_private: Option<FuncId>,
    /// V1 strict `PutByValWithReceiver` (`Reflect.set` + `TypeError` on `false`).
    pub put_with_receiver: Option<FuncId>,
    /// V1 `HermesBuiltin.setFunctionName(fn, key, prefixFlag)`.
    pub set_function_name: Option<FuncId>,
    /// V1 `HermesBuiltin.makeAsyncIterator(obj)` + 2 `AsyncFromSyncIterator` closures.
    pub make_async_iterator: Option<MakeAsyncIterHelpers>,
    /// V1 `HermesBuiltin.awaitAsyncGenerator(val)`.
    pub await_async_generator: Option<FuncId>,
    /// V1 `ThrowIfUndefined` (`src === undefined -> throw ReferenceError`).
    pub throw_if_undef: Option<FuncId>,
    /// V1 `ThrowIfThisInitialized` (`checked_this !== undefined -> throw ReferenceError`).
    pub check_this_uninit: Option<FuncId>,
}

/// Reserved [`FuncId`] bundle for the multi-step `spawnAsync` Promise driver DAG.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SpawnAsyncHelpers {
    pub entry: FuncId,
    pub executor: FuncId,
    pub step: FuncId,
    pub on_fulfilled: FuncId,
    pub on_rejected: FuncId,
}

/// Reserved [`FuncId`] bundle for V1 `CreateGenerator(stepClosure)`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct CreateGenHelpers {
    pub entry: FuncId,
    pub next_fn: FuncId,
    pub throw_fn: FuncId,
    pub return_fn: FuncId,
    pub iter_fn: FuncId,
}

/// Reserved [`FuncId`] bundle for V1 `HermesBuiltin.makeAsyncIterator`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct MakeAsyncIterHelpers {
    pub entry: FuncId,
    pub sync_next: FuncId,
    pub sync_wrap: FuncId,
}

#[derive(Default)]
struct NeededHelpers {
    spawn_async: bool,
    export_all: bool,
    copy_data_props: bool,
    create_generator: bool,
    init_derived_class: bool,
    private_in: bool,
    get_private: bool,
    put_private: bool,
    put_with_receiver: bool,
    set_function_name: bool,
    make_async_iterator: bool,
    await_async_generator: bool,
    throw_if_undef: bool,
    check_this_uninit: bool,
}

impl NeededHelpers {
    fn note_closure_builtin(&mut self, builtin: HbcBuiltin) {
        match builtin {
            HbcBuiltin::HermesBuiltinSpawnAsync => self.spawn_async = true,
            HbcBuiltin::HermesBuiltinExportAll => self.export_all = true,
            HbcBuiltin::HermesBuiltinCopyDataProperties => self.copy_data_props = true,
            HbcBuiltin::HermesBuiltinSetFunctionName => self.set_function_name = true,
            HbcBuiltin::HermesBuiltinMakeAsyncIterator => self.make_async_iterator = true,
            HbcBuiltin::HermesBuiltinAwaitAsyncGenerator => self.await_async_generator = true,
            _ => {}
        }
    }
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
    /// Whether `FunctionId(i)` contains Legacy VM coroutine opcodes (`StartGenerator`/`SaveGenerator`).
    pub has_coro_ops: Vec<bool>,
    /// `true` when `FunctionId(i)` is a Legacy async outer generator-closure wrapper
    /// whose `CreateGenerator` target is [`FunctionKind::Async`].
    pub is_async_gen_wrapper: Vec<bool>,
    /// Global identifier [`StringId`]s explicitly declared via `DeclareGlobalVar`.
    pub declared_global_vars: HashSet<StringId>,
    /// Reserved [`FuncId`]s for synthesized pure-IR builtin & V1 runtime helpers.
    pub helpers: HelperFuncIds,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RegTag {
    Unknown,
    SpawnAsyncClosure,
    GenClosure(u32),
}

/// Validate container-level cross-references (`global_code_index`, `cjs_modules`,
/// `function_sources`, V1 `ShapeTable`), enforce the cumulative `max_sld_elements`
/// budget in `(func_idx, pc)` order, populate `module.classes` + `module.module_records`,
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
    let mut needed = NeededHelpers::default();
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
            &mut needed,
        )?;
    }

    // In V1 (`v98`–`v99`), `CreateGenerator` targets are lowered JS state-machine
    // functions without VM coroutine opcodes (`!has_coro_ops[target]`). Reserve
    // `__erek_hbc_create_generator` whenever such a target exists, and keep
    // `FunctionKind::Generator` / `FunctionKind::Async` strictly for Legacy VM
    // coroutine functions (`!file.version.is_v1() || has_coro_ops[fi]`).
    let is_v1 = file.version.is_v1();
    if is_v1
        && all_create_gen_inner
            .iter()
            .enumerate()
            .any(|(fi, &is_target)| is_target && !has_coro_ops[fi])
    {
        needed.create_generator = true;
    }

    let mut exclusive_async_wrapper = vec![false; fn_count];
    let mut async_inner_refs = vec![0u32; fn_count];
    if !is_v1 {
        for fi in 0..fn_count {
            if spawn_async_wrapper_refs[fi] > 0 && spawn_async_wrapper_refs[fi] == total_fn_refs[fi]
            {
                exclusive_async_wrapper[fi] = true;
                for &inner_fid in &create_gen_targets[fi] {
                    if let Some(slot) = async_inner_refs.get_mut(inner_fid as usize) {
                        *slot = slot.saturating_add(1);
                    }
                }
            }
        }
    }

    let mut func_kinds = Vec::with_capacity(fn_count);
    for (fi, func) in file.functions.iter().enumerate() {
        let kind =
            if !is_v1 && async_inner_refs[fi] > 0 && async_inner_refs[fi] == total_fn_refs[fi] {
                FunctionKind::Async
            } else if (!is_v1 && all_create_gen_inner[fi]) || has_coro_ops[fi] {
                FunctionKind::Generator
            } else if func.flags.prohibit_invoke == ProhibitInvoke::ProhibitCall {
                FunctionKind::Constructor
            } else {
                FunctionKind::Function
            };
        func_kinds.push(kind);
    }

    let mut is_async_gen_wrapper = vec![false; fn_count];
    if !is_v1 {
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
    }

    let mut next_fid = fn_count as u32;
    fn alloc_one(next_fid: &mut u32, flag: bool) -> Option<FuncId> {
        if flag {
            let id = FuncId::new(*next_fid);
            *next_fid += 1;
            Some(id)
        } else {
            None
        }
    }
    let spawn_async = if needed.spawn_async {
        let entry = FuncId::new(next_fid);
        let executor = FuncId::new(next_fid + 1);
        let step = FuncId::new(next_fid + 2);
        let on_fulfilled = FuncId::new(next_fid + 3);
        let on_rejected = FuncId::new(next_fid + 4);
        next_fid += 5;
        Some(SpawnAsyncHelpers {
            entry,
            executor,
            step,
            on_fulfilled,
            on_rejected,
        })
    } else {
        None
    };
    let export_all = alloc_one(&mut next_fid, needed.export_all);
    let copy_data_props = alloc_one(&mut next_fid, needed.copy_data_props);
    let create_generator = if needed.create_generator {
        let entry = FuncId::new(next_fid);
        let next_fn = FuncId::new(next_fid + 1);
        let throw_fn = FuncId::new(next_fid + 2);
        let return_fn = FuncId::new(next_fid + 3);
        let iter_fn = FuncId::new(next_fid + 4);
        next_fid += 5;
        Some(CreateGenHelpers {
            entry,
            next_fn,
            throw_fn,
            return_fn,
            iter_fn,
        })
    } else {
        None
    };
    let init_derived_class = alloc_one(&mut next_fid, needed.init_derived_class);
    let private_in = alloc_one(&mut next_fid, needed.private_in);
    let get_private = alloc_one(&mut next_fid, needed.get_private);
    let put_private = alloc_one(&mut next_fid, needed.put_private);
    let put_with_receiver = alloc_one(&mut next_fid, needed.put_with_receiver);
    let set_function_name = alloc_one(&mut next_fid, needed.set_function_name);
    let make_async_iterator = if needed.make_async_iterator {
        let entry = FuncId::new(next_fid);
        let sync_next = FuncId::new(next_fid + 1);
        let sync_wrap = FuncId::new(next_fid + 2);
        next_fid += 3;
        Some(MakeAsyncIterHelpers {
            entry,
            sync_next,
            sync_wrap,
        })
    } else {
        None
    };
    let await_async_generator = alloc_one(&mut next_fid, needed.await_async_generator);
    let throw_if_undef = alloc_one(&mut next_fid, needed.throw_if_undef);
    let check_this_uninit = alloc_one(&mut next_fid, needed.check_this_uninit);

    let helpers = HelperFuncIds {
        spawn_async,
        export_all,
        copy_data_props,
        create_generator,
        init_derived_class,
        private_in,
        get_private,
        put_private,
        put_with_receiver,
        set_function_name,
        make_async_iterator,
        await_async_generator,
        throw_if_undef,
        check_this_uninit,
    };

    Ok(ModulePreScan {
        func_kinds,
        func_classes,
        cjs_filenames,
        func_sources,
        has_coro_ops,
        is_async_gen_wrapper,
        declared_global_vars,
        helpers,
    })
}

#[allow(
    clippy::too_many_arguments,
    reason = "single-pass linear scan collecting coroutine edges, SLD/ShapeTable budgets, builtin flags, and FunctionId bounds"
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
    needed: &mut NeededHelpers,
) -> Result<(), LiftError> {
    let fn_count = file.functions.len();
    let str_count = file.strings.len();
    let shape_count = file.obj_shape_table.len();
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
        match inst.op {
            HbcOp::NewArrayWithBuffer {
                dst,
                static_elements,
                ..
            } => {
                charge_sld_budget(
                    func.id,
                    pc,
                    usize::from(static_elements),
                    max_sld_elements,
                    total_sld_elements,
                )?;
                set_tag(&mut reg_tags, dst, RegTag::Unknown);
            }
            HbcOp::NewObjectWithBuffer {
                dst,
                static_elements,
                ..
            } => {
                charge_sld_budget(
                    func.id,
                    pc,
                    usize::from(static_elements) * 2,
                    max_sld_elements,
                    total_sld_elements,
                )?;
                set_tag(&mut reg_tags, dst, RegTag::Unknown);
            }
            HbcOp::NewObjectWithBufferV98 { dst, shape_id, .. }
            | HbcOp::NewObjectWithBufferAndParent { dst, shape_id, .. }
            | HbcOp::NewTypedObjectWithBuffer { dst, shape_id, .. } => {
                let shape = file.obj_shape_table.get(shape_id.0 as usize).ok_or(
                    LiftError::InvalidShapeId {
                        id: shape_id,
                        shape_count,
                    },
                )?;
                let charge = (shape.num_props as usize).saturating_mul(2);
                charge_sld_budget(func.id, pc, charge, max_sld_elements, total_sld_elements)?;
                set_tag(&mut reg_tags, dst, RegTag::Unknown);
            }
            HbcOp::CacheNewObject {
                dst, keys_shape_id, ..
            } => {
                check_shape_id(keys_shape_id, shape_count)?;
                set_tag(&mut reg_tags, dst, RegTag::Unknown);
            }
            HbcOp::DeclareGlobalVar { name_id } => {
                check_str_id(name_id, str_count)?;
                declared_global_vars.insert(name_id);
            }
            HbcOp::CreatePrivateName { dst, desc_id } => {
                check_str_id(desc_id, str_count)?;
                set_tag(&mut reg_tags, dst, RegTag::Unknown);
            }
            HbcOp::PrivateIsIn { dst, .. } => {
                needed.private_in = true;
                set_tag(&mut reg_tags, dst, RegTag::Unknown);
            }
            HbcOp::GetOwnPrivateBySym { dst, .. } => {
                needed.get_private = true;
                set_tag(&mut reg_tags, dst, RegTag::Unknown);
            }
            HbcOp::PutOwnPrivateBySym { .. } => {
                needed.put_private = true;
            }
            HbcOp::PutByValWithReceiver { is_strict, .. } => {
                if is_strict != 0 {
                    needed.put_with_receiver = true;
                }
            }
            HbcOp::ThrowIfUndefined { dst, .. } => {
                needed.throw_if_undef = true;
                set_tag(&mut reg_tags, dst, RegTag::Unknown);
            }
            HbcOp::ThrowIfThisInitialized { .. } => {
                needed.check_this_uninit = true;
            }
            HbcOp::StringSwitchImm { ref cases, .. } => {
                for &(sid, _) in cases {
                    check_str_id(sid, str_count)?;
                }
            }
            HbcOp::CreateClosure { dst, func_id, .. }
            | HbcOp::CreateAsyncClosure { dst, func_id, .. } => {
                check_fn_id(func_id, fn_count)?;
                total_fn_refs[func_id.0 as usize] =
                    total_fn_refs[func_id.0 as usize].saturating_add(1);
                set_tag(&mut reg_tags, dst, RegTag::Unknown);
            }
            HbcOp::CreateBaseClass {
                dst_closure,
                dst_home_obj,
                func_id,
                ..
            } => {
                check_fn_id(func_id, fn_count)?;
                total_fn_refs[func_id.0 as usize] =
                    total_fn_refs[func_id.0 as usize].saturating_add(1);
                set_tag(&mut reg_tags, dst_closure, RegTag::Unknown);
                set_tag(&mut reg_tags, dst_home_obj, RegTag::Unknown);
            }
            HbcOp::CreateDerivedClass {
                dst_closure,
                dst_home_obj,
                func_id,
                ..
            } => {
                check_fn_id(func_id, fn_count)?;
                total_fn_refs[func_id.0 as usize] =
                    total_fn_refs[func_id.0 as usize].saturating_add(1);
                needed.init_derived_class = true;
                set_tag(&mut reg_tags, dst_closure, RegTag::Unknown);
                set_tag(&mut reg_tags, dst_home_obj, RegTag::Unknown);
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
                needed.note_closure_builtin(builtin);
                if builtin == HbcBuiltin::HermesBuiltinSpawnAsync {
                    set_tag(&mut reg_tags, dst, RegTag::SpawnAsyncClosure);
                } else {
                    set_tag(&mut reg_tags, dst, RegTag::Unknown);
                }
            }
            HbcOp::JmpBuiltinIs { builtin_idx, .. }
            | HbcOp::JmpBuiltinIsNot { builtin_idx, .. } => {
                let builtin = HbcBuiltin::from_index(file.version, builtin_idx).ok_or(
                    LiftError::InvalidBuiltinIndex {
                        version: file.version,
                        builtin_idx,
                    },
                )?;
                needed.note_closure_builtin(builtin);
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
                        needed.spawn_async = true;
                        if argc >= 2
                            && let Some(arg0_reg) =
                                call_arg_reg_for(file.version, func.frame_size, 1)
                            && let RegTag::GenClosure(gen_fid) = get_tag(&reg_tags, arg0_reg)
                        {
                            spawn_async_wrapper_refs[gen_fid as usize] =
                                spawn_async_wrapper_refs[gen_fid as usize].saturating_add(1);
                        }
                    }
                    HbcBuiltin::HermesBuiltinExportAll => {
                        needed.export_all = true;
                    }
                    HbcBuiltin::HermesBuiltinCopyDataProperties if argc >= 4 => {
                        needed.copy_data_props = true;
                    }
                    HbcBuiltin::HermesBuiltinSetFunctionName => {
                        needed.set_function_name = true;
                    }
                    HbcBuiltin::HermesBuiltinMakeAsyncIterator => {
                        needed.make_async_iterator = true;
                    }
                    HbcBuiltin::HermesBuiltinAwaitAsyncGenerator => {
                        needed.await_async_generator = true;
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
                    && let Some(arg0_reg) = call_arg_reg_for(file.version, func.frame_size, 1)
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

fn charge_sld_budget(
    func_id: FunctionId,
    pc: usize,
    charge: usize,
    max_sld_elements: usize,
    total_sld_elements: &mut usize,
) -> Result<(), LiftError> {
    let next_total = total_sld_elements.saturating_add(charge);
    if next_total > max_sld_elements {
        return Err(LiftError::InvalidSldLiteral {
            func_id,
            pc,
            detail: format!(
                "cumulative SLD elements {next_total} exceed max_sld_elements budget {max_sld_elements}"
            ),
        });
    }
    *total_sld_elements = next_total;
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

#[inline]
fn check_str_id(id: StringId, str_count: usize) -> Result<(), LiftError> {
    if (id.0 as usize) >= str_count {
        Err(LiftError::InvalidStringId {
            id,
            string_count: str_count,
        })
    } else {
        Ok(())
    }
}

#[inline]
fn check_shape_id(id: ShapeId, shape_count: usize) -> Result<(), LiftError> {
    if (id.0 as usize) >= shape_count {
        Err(LiftError::InvalidShapeId { id, shape_count })
    } else {
        Ok(())
    }
}
