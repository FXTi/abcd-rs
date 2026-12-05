//! Metadata conversion: classes, fields, annotations, signatures,
//! types, debug info, and module records.
//!
//! Contracts implemented here (design/ir.md §6–§7):
//!
//! - **Annotations**: the four file buckets merge into ONE list per
//!   attach site, in the documented order `compile_time`, `runtime`,
//!   `compile_time_type`, `runtime_type` (the #9 fold; lowering folds
//!   back per FormatProfile — not IR content).
//! - **Types**: file `Type` → the dynamic-first `Ty` lattice;
//!   `Type::Reference` resolves through the module's own class table
//!   (N46 impossible by construction). `Tagged` → `Ty::Any`.
//! - **Debug**: LNP dual stream → [`DebugData`]; line/column keyed by
//!   the lifted [`InstId`]s; local names keep their #5 scope extents
//!   (mapped onto lifted instructions); `_ESScopeNamesRecord` fields
//!   attach to the functions whose `source_file` matches the field
//!   name (the record is keyed by source FILE, not by function —
//!   documented).
//! - **Modules**: `_ESModuleRecord` blobs →
//!   [`ImportDecl`]/[`ExportDecl`] with `module_request_idx` resolved
//!   to specifier syms; `moduleRequestPhaseIdx` blobs → per-request
//!   lazy flags on [`ModuleRequest`].

use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

use erek_abc_file::{
    self, AccessFlags, AnnotationValue, Class, Field, Method, ModuleData,
    ModuleRecord as FileModuleRecord, ModuleRequestPhase, Type,
};
use erek_ir::{
    AnnValue, Annotation, ClassData, ClassId, ClassRole, Const, ConstId, Dialect, EsModule,
    ExportDecl, FieldData, FrameAbi, FuncRole, FunctionData, FunctionKind, ImportDecl, LineEntry,
    LocalName, LocalScope, Modifiers, ModuleRecord, ModuleRecordKind, ModuleRequest, Signature,
    SourceLang, StaticTy, Sym, Ty, ValueId,
};

use erek_ir::ssa_build::IrArenas;

use crate::resolve;
use crate::translate::FnLift;
use crate::{LiftBackend, LiftError, Lifter};

/// Pre-indexed `O(1)` lookup tables for legacy `0.0.0.2` module-var and
/// module-namespace bytecodes (`#103`, `D8`).
#[derive(Debug, Default)]
pub(crate) struct LegacyModuleSlotIndex {
    /// `ExportDecl::Local`: direct `local_name -> distinct_slot` (highest
    /// priority) plus first-occurrence `export_name -> distinct_slot` fallback.
    pub(crate) local_slots: HashMap<Sym, u32>,
    /// `ImportDecl::Regular`: direct `local_name -> ext_slot` (highest
    /// priority) plus first-occurrence `import_name -> ext_slot` fallback.
    pub(crate) external_slots: HashMap<Sym, u32>,
    /// `ModuleRequest::specifier -> req_idx` (highest priority) plus
    /// `ImportDecl::Namespace::local_name -> req_idx` fallback.
    pub(crate) namespace_slots: HashMap<Sym, u32>,
}

impl LegacyModuleSlotIndex {
    /// Build `O(1)` legacy slot maps in `O(E + I + R)` from an `EsModule` or
    /// standalone module declaration set, preserving exact priority rules:
    /// direct `local_name` / `specifier` matches always beat `export_name` /
    /// `import_name` / namespace-alias fallbacks, and earlier fallback
    /// declarations win ties.
    pub(crate) fn from_tables(
        imports: &[ImportDecl],
        exports: &[ExportDecl],
        requests: &[ModuleRequest],
    ) -> Self {
        let local_exp_count = exports
            .iter()
            .filter(|e| matches!(e, ExportDecl::Local { .. }))
            .count();
        let mut local_slots = if local_exp_count == 0 {
            HashMap::new()
        } else {
            HashMap::with_capacity(local_exp_count.saturating_mul(2))
        };
        if local_exp_count > 0 {
            let mut next_local_slot = 0u32;
            for exp in exports {
                if let ExportDecl::Local { local_name, .. } = exp {
                    local_slots.entry(*local_name).or_insert_with(|| {
                        let slot = next_local_slot;
                        next_local_slot += 1;
                        slot
                    });
                }
            }
            for exp in exports {
                if let ExportDecl::Local {
                    export_name,
                    local_name,
                } = exp
                    && let Some(&slot) = local_slots.get(local_name)
                {
                    local_slots.entry(*export_name).or_insert(slot);
                }
            }
        }

        let reg_imp_count = imports
            .iter()
            .filter(|i| matches!(i, ImportDecl::Regular { .. }))
            .count();
        let mut external_slots = if reg_imp_count == 0 {
            HashMap::new()
        } else {
            HashMap::with_capacity(reg_imp_count.saturating_mul(2))
        };
        if reg_imp_count > 0 {
            let mut ext_slot = 0u32;
            for imp in imports {
                if let ImportDecl::Regular { local_name, .. } = imp {
                    external_slots.entry(*local_name).or_insert(ext_slot);
                    ext_slot += 1;
                }
            }
            let mut ext_slot = 0u32;
            for imp in imports {
                if let ImportDecl::Regular { import_name, .. } = imp {
                    external_slots.entry(*import_name).or_insert(ext_slot);
                    ext_slot += 1;
                }
            }
        }

        let ns_imp_count = imports
            .iter()
            .filter(|i| matches!(i, ImportDecl::Namespace { .. }))
            .count();
        let mut namespace_slots = if requests.is_empty() {
            HashMap::new()
        } else {
            HashMap::with_capacity(requests.len().saturating_add(ns_imp_count))
        };
        if !requests.is_empty() {
            for (idx, req) in requests.iter().enumerate() {
                namespace_slots.entry(req.specifier).or_insert(idx as u32);
            }
            if ns_imp_count > 0 {
                let mut ns_aliases = Vec::with_capacity(ns_imp_count);
                for imp in imports {
                    if let ImportDecl::Namespace {
                        local_name,
                        module_request,
                    } = imp
                        && let Some(&req_idx) = namespace_slots.get(module_request)
                    {
                        ns_aliases.push((*local_name, req_idx));
                    }
                }
                for (local_name, req_idx) in ns_aliases {
                    namespace_slots.entry(local_name).or_insert(req_idx);
                }
            }
        }

        Self {
            local_slots,
            external_slots,
            namespace_slots,
        }
    }
}

/// Resolve or lazily initialize the active [`LegacyModuleSlotIndex`] for `class_id`
/// (enclosing `ClassData::module_record` ESM tables first, falling back to
/// non-empty standalone module tables; `OnceLock` builds each class index at
/// most once in `O(E + I + R)` across sequential and parallel lifting while
/// incurring zero allocation on modern `.abc` files with no legacy module-var
/// opcodes).
#[allow(
    clippy::too_many_arguments,
    reason = "borrows disjoint Module and SharedLiftState slices directly across sequential and parallel lifting"
)]
pub(crate) fn resolve_legacy_module_slots<'a>(
    class_id: ClassId,
    classes: &'a [ClassData],
    module_records: &'a [ModuleRecord],
    class_slots: &'a [OnceLock<Box<LegacyModuleSlotIndex>>],
    standalone_imports: &'a [ImportDecl],
    standalone_exports: &'a [ExportDecl],
    standalone_requests: &'a [ModuleRequest],
    standalone_slots: &'a OnceLock<Box<LegacyModuleSlotIndex>>,
) -> Option<&'a LegacyModuleSlotIndex> {
    if let Some(esm) = classes
        .get(class_id.index())
        .and_then(|c| c.module_record)
        .and_then(|mrid| module_records.get(mrid.index()))
        .and_then(ModuleRecord::as_esm)
        && let Some(cell) = class_slots.get(class_id.index())
    {
        return Some(
            cell.get_or_init(|| {
                Box::new(LegacyModuleSlotIndex::from_tables(
                    &esm.imports,
                    &esm.exports,
                    &esm.module_requests,
                ))
            })
            .as_ref(),
        );
    }
    if !standalone_imports.is_empty()
        || !standalone_exports.is_empty()
        || !standalone_requests.is_empty()
    {
        return Some(
            standalone_slots
                .get_or_init(|| {
                    Box::new(LegacyModuleSlotIndex::from_tables(
                        standalone_imports,
                        standalone_exports,
                        standalone_requests,
                    ))
                })
                .as_ref(),
        );
    }
    None
}

/// Map file access flags to the semantic modifier set (JVM-legacy bits
/// with no JS/TS meaning are dropped — documented).
pub fn modifiers(flags: AccessFlags) -> Modifiers {
    let mut m = Modifiers::NONE;
    if flags.contains(AccessFlags::PUBLIC) {
        m |= Modifiers::PUBLIC;
    }
    if flags.contains(AccessFlags::PRIVATE) {
        m |= Modifiers::PRIVATE;
    }
    if flags.contains(AccessFlags::PROTECTED) {
        m |= Modifiers::PROTECTED;
    }
    if flags.contains(AccessFlags::STATIC) {
        m |= Modifiers::STATIC;
    }
    if flags.contains(AccessFlags::FINAL) {
        m |= Modifiers::FINAL;
    }
    if flags.contains(AccessFlags::ABSTRACT) {
        m |= Modifiers::ABSTRACT;
    }
    if flags.contains(AccessFlags::INTERFACE) {
        m |= Modifiers::INTERFACE;
    }
    if flags.contains(AccessFlags::ENUM) {
        m |= Modifiers::ENUM;
    }
    if flags.contains(AccessFlags::ANNOTATION) {
        m |= Modifiers::ANNOTATION;
    }
    m
}

/// Classify a class record's semantic [`ClassRole`] (`#107`, `ADR-26`).
pub(crate) fn classify_class_role(
    desc: &str,
    cls_modifiers: Modifiers,
    has_module_data: bool,
) -> ClassRole {
    if desc == "L_GLOBAL;" {
        ClassRole::Global
    } else if has_module_data {
        ClassRole::ModuleRecord
    } else if cls_modifiers.contains(Modifiers::ANNOTATION)
        || matches!(
            desc,
            "L_ESModuleRecord;"
                | "L_ESScopeNamesRecord;"
                | "L_ModuleRequestPhaseRecord;"
                | "L_JsonFileContentRecord;"
        )
        || (desc.starts_with("L_ES") && desc.ends_with("Annotation;"))
    {
        ClassRole::Metadata
    } else {
        ClassRole::Normal
    }
}

/// Iterate all four retention buckets of an [`erek_abc_file::Annotations`] set
/// in canonical fold order (`compile_time`, `runtime`, `compile_time_type`,
/// `runtime_type`).
fn iter_file_annotations(
    anns: &erek_abc_file::Annotations,
) -> impl Iterator<Item = &erek_abc_file::Annotation> {
    anns.compile_time
        .iter()
        .chain(anns.runtime.iter())
        .chain(anns.compile_time_type.iter())
        .chain(anns.runtime_type.iter())
}

/// Classify a method's semantic [`FuncRole`] directly from `file.strings` (`#107`).
pub(crate) fn func_role(file: &erek_abc_file::File, method: &Method) -> FuncRole {
    match file.strings.as_str(method.name) {
        Some("func_main_0") => FuncRole::ModuleInit,
        Some("<cctor>") => FuncRole::ClassStaticInit,
        _ => FuncRole::Normal,
    }
}

/// Translate method-level [`Modifiers`], combining `access_flags` (`ACC_NATIVE`
/// -> [`Modifiers::NATIVE`]), `method.function_kind`
/// ([`erek_abc_file::FunctionKind::ConcurrentFunction`] -> [`Modifiers::CONCURRENT`],
/// [`erek_abc_file::FunctionKind::SendableFunction`] -> [`Modifiers::SENDABLE`]),
/// and `O(1)` `file.strings` annotation checks (`L_ESConcurrentModuleRequestsAnnotation;`
/// / `L_ESSendableAnnotation;`, `#107`).
pub(crate) fn translate_method_modifiers(file: &erek_abc_file::File, method: &Method) -> Modifiers {
    let mut m = modifiers(method.access_flags);
    if method.access_flags.contains(AccessFlags::NATIVE) {
        m |= Modifiers::NATIVE;
    }
    match method.function_kind {
        erek_abc_file::FunctionKind::ConcurrentFunction => m |= Modifiers::CONCURRENT,
        erek_abc_file::FunctionKind::SendableFunction => m |= Modifiers::SENDABLE,
        _ => {}
    }
    for ann in iter_file_annotations(&method.annotations) {
        match file.strings.as_str(ann.class_descriptor) {
            Some("L_ESConcurrentModuleRequestsAnnotation;") => m |= Modifiers::CONCURRENT,
            Some("L_ESSendableAnnotation;") => m |= Modifiers::SENDABLE,
            _ => {}
        }
    }
    m
}

/// Decode a method's explicit or default [`FrameAbi`] directly from `(dialect,
/// method_modifiers)` and `method.annotations` (`L_ESCallTypeAnnotation;`
/// `callType`, `#107`) with zero stateful table dependencies so sequential and
/// parallel lifting agree 100%.
pub(crate) fn method_frame_abi(
    file: &erek_abc_file::File,
    method: &Method,
    dialect: Dialect,
    method_modifiers: Modifiers,
) -> FrameAbi {
    match dialect {
        Dialect::StaticArkTS => {
            FrameAbi::for_static_arkts(method_modifiers.contains(Modifiers::STATIC))
        }
        Dialect::DynamicEcma => {
            for ann in iter_file_annotations(&method.annotations) {
                if file.strings.as_str(ann.class_descriptor) != Some("L_ESCallTypeAnnotation;") {
                    continue;
                }
                for elem in &ann.elements {
                    if file.strings.as_str(elem.name) != Some("callType") {
                        continue;
                    }
                    let bits = match &elem.value {
                        AnnotationValue::U32(v) => *v,
                        AnnotationValue::I32(v) => *v as u32,
                        AnnotationValue::U16(v) => u32::from(*v),
                        AnnotationValue::I16(v) => (*v as i32) as u32,
                        AnnotationValue::U8(v) => u32::from(*v),
                        AnnotationValue::I8(v) => (*v as i32) as u32,
                        AnnotationValue::U64(v) => *v as u32,
                        AnnotationValue::I64(v) => *v as u32,
                        AnnotationValue::F32(v) if v.is_finite() => (*v as i64) as u32,
                        AnnotationValue::F64(v) if v.is_finite() => (*v as i64) as u32,
                        _ => continue,
                    };
                    return FrameAbi::from_call_type_bits(bits);
                }
            }
            FrameAbi::DYNAMIC_DEFAULT
        }
    }
}

/// Map the file's source language (JavaScript folds into EcmaScript;
/// PandaAssembly has no semantic home and defaults to EcmaScript —
/// both documented).
pub fn source_lang(lang: erek_abc_file::SourceLang) -> SourceLang {
    match lang {
        erek_abc_file::SourceLang::EcmaScript
        | erek_abc_file::SourceLang::JavaScript
        | erek_abc_file::SourceLang::PandaAssembly => SourceLang::EcmaScript,
        erek_abc_file::SourceLang::TypeScript => SourceLang::TypeScript,
        erek_abc_file::SourceLang::ArkTs => SourceLang::ArkTS,
    }
}

/// Semantic function kind: the CONSTRUCTOR access flag selects
/// `Constructor`; the file's `FunctionKind` selects the generator/async
/// families. Getter/Setter have no signal in the file model and map to
/// `Function` (documented gap). The NC ("non-constructible") kinds are
/// arrow functions — d-P8 verified on all six corpus es2abc versions
/// that concise methods/getters are `None`, never NC (compiled probe:
/// object-literal methods → `None`, arrows → `NcFunction`/
/// `AsyncNcFunction`).
pub fn function_kind(method: &Method) -> FunctionKind {
    if method.access_flags.contains(AccessFlags::CONSTRUCTOR) {
        return FunctionKind::Constructor;
    }
    match method.function_kind {
        erek_abc_file::FunctionKind::GeneratorFunction => FunctionKind::Generator,
        erek_abc_file::FunctionKind::AsyncFunction => FunctionKind::Async,
        erek_abc_file::FunctionKind::AsyncGeneratorFunction => FunctionKind::AsyncGenerator,
        erek_abc_file::FunctionKind::NcFunction => FunctionKind::Arrow,
        erek_abc_file::FunctionKind::AsyncNcFunction => FunctionKind::AsyncArrow,
        erek_abc_file::FunctionKind::None
        | erek_abc_file::FunctionKind::Function
        | erek_abc_file::FunctionKind::ConcurrentFunction
        | erek_abc_file::FunctionKind::SendableFunction => FunctionKind::Function,
    }
}

/// File `Type` → v0.2 `Ty`. `Type::Reference` resolves through the
/// module's class table (stub-appending foreign descriptors — the same
/// policy as annotation classes); an unresolvable descriptor degrades
/// to `Ty::Any` (documented).
pub(crate) fn ty_of<'f, B: LiftBackend<'f>>(lf: &mut B, ty: &Type) -> Ty {
    match ty {
        Type::Void => Ty::Static(StaticTy::Void),
        Type::Bool => Ty::Static(StaticTy::U1),
        Type::I8 => Ty::Static(StaticTy::I8),
        Type::U8 => Ty::Static(StaticTy::U8),
        Type::I16 => Ty::Static(StaticTy::I16),
        Type::U16 => Ty::Static(StaticTy::U16),
        Type::I32 => Ty::Static(StaticTy::I32),
        Type::U32 => Ty::Static(StaticTy::U32),
        Type::I64 => Ty::Static(StaticTy::I64),
        Type::U64 => Ty::Static(StaticTy::U64),
        Type::F32 => Ty::Static(StaticTy::F32),
        Type::F64 => Ty::Static(StaticTy::F64),
        Type::Tagged => Ty::Any,
        Type::Reference(sid) => match lf.backend_class_of_descriptor(*sid) {
            Some(cid) => Ty::Static(StaticTy::Reference(cid)),
            None => Ty::Any,
        },
    }
}

/// The declared signature, when the source carried one (format fact
/// #A7: absent on 12+/24 — the IR reflects reality).
pub(crate) fn signature<'f, B: LiftBackend<'f>>(lf: &mut B, method: &Method) -> Option<Signature> {
    if method.return_type.is_none() && method.arg_types.is_empty() {
        return None;
    }
    Some(Signature {
        return_ty: method.return_type.as_ref().map(|t| ty_of(lf, t)),
        param_tys: method.arg_types.iter().map(|t| ty_of(lf, t)).collect(),
    })
}

/// Parameters of a body-less external declaration: the proto's declared
/// argument types (on 12+ files there is no shorty — zero params;
/// documented).
pub(crate) fn external_params<'f, B: LiftBackend<'f>>(lf: &mut B, method: &Method) -> Vec<ValueId> {
    let mut params = Vec::with_capacity(method.arg_types.len());
    for (i, ty) in method.arg_types.iter().enumerate() {
        let ty = ty_of(lf, ty);
        let values = lf.arenas_mut().values_mut();
        let val = ValueId::new(values.len() as u32);
        values.push(erek_ir::Value {
            def: erek_ir::ValueDef::Param(i as u16),
            ty,
        });
        params.push(val);
    }
    params
}

/// Lift a class header (`ClassData`, including `role`, `fields`, `annotations`,
/// `module_record` + `Module::module_records`, `scope_names`, and reserved
/// `methods` list) into its reserved class-table slot **before** lifting any
/// method body (`D3`, `#107`).
pub fn lift_class_header<'f>(
    lf: &mut Lifter<'f>,
    class_key: erek_abc_file::StringId,
    class: &'f Class,
    func_base: u32,
) -> Result<ClassId, LiftError> {
    if class.descriptor != class_key {
        return Err(LiftError::UnresolvedEntity(class.descriptor.index() as u32));
    }
    let Some(&class_id) = lf.class_to_id.get(&class.descriptor) else {
        return Err(LiftError::UnresolvedEntity(class.descriptor.index() as u32));
    };
    let descriptor = lf
        .sym_of_file_sid(class.descriptor)
        .ok_or(LiftError::UnresolvedEntity(class.descriptor.index() as u32))?;
    let name = lf.sym_of_file_sid(class.name).unwrap_or(descriptor);
    let source_file = class.source_file.and_then(|s| lf.sym_of_file_sid(s));
    let super_class = class.super_class.and_then(|s| lf.class_of_descriptor(s));
    let interfaces: Vec<ClassId> = class
        .interfaces
        .iter()
        .filter_map(|&s| lf.class_of_descriptor(s))
        .collect();

    let class_desc_exact = lf.file.strings.as_str(class.descriptor);
    let is_standalone_module_record = matches!(
        class_desc_exact,
        Some(erek_abc_file::ES_MODULE_RECORD_DESCRIPTOR | "L_ModuleRequestPhaseRecord;")
    );
    let is_standalone_scope_record =
        class_desc_exact == Some(erek_abc_file::ES_SCOPE_NAMES_RECORD_DESCRIPTOR);

    let mut class_module_data: Option<&'f ModuleData> = None;
    let mut class_module_phase: Option<&'f ModuleRequestPhase> = None;
    let mut class_scope_names: Option<ConstId> = None;

    let mut fields = Vec::with_capacity(class.fields.len());
    for f in &class.fields {
        fields.push(lift_field(
            lf,
            f,
            is_standalone_module_record,
            is_standalone_scope_record,
            &mut class_module_data,
            &mut class_module_phase,
            &mut class_scope_names,
        )?);
    }
    let annotations = lift_annotations(lf, &class.annotations);

    let method_ids: Vec<erek_ir::FuncId> = (0..class.methods.len())
        .map(|mi| erek_ir::FuncId::new(func_base + mi as u32))
        .collect();

    let cls_modifiers = modifiers(class.access_flags);
    let role = classify_class_role(
        class_desc_exact.unwrap_or(""),
        cls_modifiers,
        class_module_data.is_some(),
    );
    let es_module = match class_module_data {
        Some(md) => Some(build_es_module(lf, md, class_module_phase)?),
        None => None,
    };

    // Publish complete `ClassData` into the reserved slot before any method
    // body is lifted (`D3`); `add_module_record` then links `cls.module_record`
    // in place when `es_module` is present (`#107`).
    lf.module.classes[class_id.index()] = ClassData {
        descriptor,
        name,
        modifiers: cls_modifiers,
        source_lang: source_lang(class.source_lang),
        role,
        super_class,
        interfaces,
        fields,
        methods: method_ids,
        annotations,
        source_file,
        module_record: None,
        scope_names: class_scope_names,
    };
    if let Some(esm) = es_module {
        let entry_func = class
            .methods
            .iter()
            .position(|m| lf.file.strings.as_str(m.name) == Some("func_main_0"))
            .map(|mi| erek_ir::FuncId::new(func_base + mi as u32));
        lf.module.add_module_record(ModuleRecord {
            name,
            owner_class: Some(class_id),
            entry_func,
            kind: ModuleRecordKind::Esm(esm),
        });
    }
    Ok(class_id)
}

/// Lift a class field; standalone `_ESModuleRecord`/`_ModuleRequestPhaseRecord`/
/// `_ESScopeNamesRecord` blobs collect into the lifter's module-level side
/// channels, `--merge-abc` per-record `moduleRecordIdx` /
/// `moduleRequestPhaseIdx` / `scopeNames` (`Type::U32`) fields stay paired
/// with their owning [`ClassData`], `typeSummaryOffset` (`Type::U32`, `ADR-10`)
/// evaluates to `None`, and array-ranked `.record` field defaults (`[...`,
/// `#113` / `#120`) lift losslessly into [`erek_ir::ConstPool`].
fn lift_field<'f>(
    lf: &mut Lifter<'f>,
    field: &'f Field,
    is_standalone_module_record: bool,
    is_standalone_scope_record: bool,
    class_module_data: &mut Option<&'f ModuleData>,
    class_module_phase: &mut Option<&'f ModuleRequestPhase>,
    class_scope_names: &mut Option<ConstId>,
) -> Result<FieldData, LiftError> {
    let name = lf
        .sym_of_file_sid(field.name)
        .ok_or(LiftError::UnresolvedEntity(field.name.index() as u32))?;
    let ty = ty_of(lf, &field.field_type);
    let initial_value = match &field.initial_value {
        Some(erek_abc_file::FieldValue::I32(v)) => Some(lf.const_scalar(Const::number(*v as f64))),
        Some(erek_abc_file::FieldValue::I64(v)) => Some(lf.const_scalar(Const::number(*v as f64))),
        Some(erek_abc_file::FieldValue::F32(v)) => Some(lf.const_scalar(Const::number(*v as f64))),
        Some(erek_abc_file::FieldValue::F64(v)) => Some(lf.const_scalar(Const::number(*v))),
        Some(erek_abc_file::FieldValue::ModuleData(md)) => {
            if is_standalone_module_record {
                lf.module_datas.push(md);
            } else {
                *class_module_data = Some(md);
            }
            None
        }
        Some(erek_abc_file::FieldValue::ModuleRequestPhase(phase)) => {
            if is_standalone_module_record {
                lf.module_phases.push(phase);
            } else {
                *class_module_phase = Some(phase);
            }
            None
        }
        Some(erek_abc_file::FieldValue::LiteralArrayRef { index, .. }) => {
            // Standalone `_ESScopeNamesRecord` (`Type::U32`) field: the field
            // NAME is the source file; `--merge-abc` `scopeNames` (`Type::U32`)
            // field: attached to the owning record class itself (`initial_value = None`).
            // Array-ranked `.record` field defaults (`Type::Reference` whose
            // MUTF-8 descriptor starts with `[`, `#113` / `#120`) lift
            // losslessly into `ConstPool`. Other `Type::U32` `LiteralArrayRef`
            // fields (such as `typeSummaryOffset`, a compile-time TS type
            // summary with zero runtime consumer — ADR-10 / #38) must NOT
            // clobber `class_scope_names` and evaluate to `None`.
            if field.field_type == Type::U32
                && (is_standalone_scope_record
                    || lf.file.strings.resolve(field.name)
                        == Some(erek_abc_file::SCOPE_NAMES_FIELD))
            {
                let konst = resolve::const_for_literal_array(lf, index.0)?;
                if is_standalone_scope_record {
                    lf.scope_name_fields.entry(name).or_insert(konst);
                } else {
                    *class_scope_names = Some(konst);
                }
                None
            } else if matches!(
                field.field_type,
                Type::Reference(type_sid)
                    if lf.file
                        .strings
                        .to_mutf8_bytes(type_sid)
                        .is_some_and(|b| b.starts_with(b"["))
            ) {
                Some(resolve::const_for_literal_array(lf, index.0)?)
            } else {
                None
            }
        }
        Some(erek_abc_file::FieldValue::String(sid))
        | Some(erek_abc_file::FieldValue::JsonFileContent { content: sid, .. }) => {
            let sym = lf
                .sym_of_file_sid(*sid)
                .ok_or(LiftError::UnresolvedEntity(sid.index() as u32))?;
            Some(lf.const_scalar(Const::String(sym)))
        }
        None => None,
    };
    Ok(FieldData {
        name,
        ty,
        modifiers: modifiers(field.access_flags),
        initial_value,
        annotations: lift_annotations(lf, &field.annotations),
    })
}

/// Lift one bucket list of file annotations.
fn lift_annotation_list<'f, B: LiftBackend<'f>>(
    lf: &mut B,
    list: &[erek_abc_file::Annotation],
    out: &mut Vec<Annotation>,
) {
    for a in list {
        let Some(class_id) = lf.backend_class_of_descriptor(a.class_descriptor) else {
            continue; // dangling descriptor (hand-built) — documented skip
        };
        let mut elements = Vec::with_capacity(a.elements.len());
        for e in &a.elements {
            let Some(name) = lf.backend_sym_of_file_sid(e.name) else {
                continue;
            };
            elements.push((name, annotation_value(lf, &e.value)));
        }
        out.push(Annotation {
            class: class_id,
            elements,
        });
    }
}

/// Merge the four file buckets into ONE annotation list, in the
/// documented order: `compile_time`, `runtime`, `compile_time_type`,
/// `runtime_type`.
pub(crate) fn lift_annotations<'f, B: LiftBackend<'f>>(
    lf: &mut B,
    anns: &erek_abc_file::Annotations,
) -> Vec<Annotation> {
    let mut out = Vec::new();
    lift_annotation_list(lf, &anns.compile_time, &mut out);
    lift_annotation_list(lf, &anns.runtime, &mut out);
    lift_annotation_list(lf, &anns.compile_time_type, &mut out);
    lift_annotation_list(lf, &anns.runtime_type, &mut out);
    out
}

/// Convert an annotation element value to an [`AnnValue`] (elements
/// reference only IR-owned identities: Const / ClassId / FieldId /
/// Sym).
fn annotation_value<'f, B: LiftBackend<'f>>(lf: &mut B, v: &AnnotationValue) -> AnnValue {
    let number = |lf: &mut B, x: f64| AnnValue::Const(lf.backend_const_scalar(Const::number(x)));
    match v {
        AnnotationValue::Bool(b) => AnnValue::Const(lf.backend_const_scalar(Const::Bool(*b))),
        AnnotationValue::I8(x) => number(lf, *x as f64),
        AnnotationValue::U8(x) => number(lf, *x as f64),
        AnnotationValue::I16(x) => number(lf, *x as f64),
        AnnotationValue::U16(x) => number(lf, *x as f64),
        AnnotationValue::I32(x) => number(lf, *x as f64),
        AnnotationValue::U32(x) => number(lf, *x as f64),
        AnnotationValue::I64(x) => number(lf, *x as f64),
        AnnotationValue::U64(x) => number(lf, *x as f64),
        AnnotationValue::F32(x) => number(lf, *x as f64),
        AnnotationValue::F64(x) => number(lf, *x),
        AnnotationValue::String(sid) => {
            let sym = lf.backend_sym_of_file_sid(*sid);
            match sym {
                Some(s) => AnnValue::Const(lf.backend_const_scalar(Const::String(s))),
                None => AnnValue::Const(lf.backend_const_scalar(Const::Null)),
            }
        }
        AnnotationValue::Record(sid) => match lf.backend_class_of_descriptor(*sid) {
            Some(cid) => AnnValue::Class(cid),
            None => AnnValue::Const(lf.backend_const_scalar(Const::Null)),
        },
        // Method references are constants in the module pool
        // (Const::MethodRef — the same identity path as bytecode method
        // references; unresolvable offsets degrade to the display name,
        // documented for hand-built models).
        AnnotationValue::Method { name, method, .. } => {
            match method.and_then(|midx| resolve::func_of_idx(lf, midx).ok()) {
                Some(fid) => AnnValue::Const(lf.backend_const_shape(Const::method_ref(fid))),
                None => {
                    let sym = lf
                        .backend_sym_of_file_sid(*name)
                        .unwrap_or_else(|| lf.backend_sym("<unresolved>"));
                    AnnValue::Name(sym)
                }
            }
        }
        AnnotationValue::Enum { name, field, .. } => {
            match field.and_then(|fidx| lf.backend_field_id(fidx)) {
                Some((cid, fid)) => AnnValue::Field(cid, fid),
                None => {
                    let sym = lf
                        .backend_sym_of_file_sid(*name)
                        .unwrap_or_else(|| lf.backend_sym("<unresolved>"));
                    AnnValue::Name(sym)
                }
            }
        }
        // Nested annotations have no AnnValue home in v0.2: represent
        // by the nested annotation's CLASS (its element list is
        // unrepresentable — registered taxonomy gap).
        AnnotationValue::Annotation(nested) => {
            match lf.backend_class_of_descriptor(nested.class_descriptor) {
                Some(cid) => AnnValue::Class(cid),
                None => AnnValue::Const(lf.backend_const_scalar(Const::Null)),
            }
        }
        // Method handles have no AnnValue home (registered gap): resolve
        // the display name from `entity`, falling back to `target_method` /
        // `target_field` in the dense pass-1 tables (`#50`).
        AnnotationValue::MethodHandle(rmh) => {
            let sym = method_handle_sym(lf, rmh).unwrap_or_else(|| lf.backend_sym("<unresolved>"));
            AnnValue::Name(sym)
        }
        AnnotationValue::LiteralArray(values) => {
            let mut consts = Vec::with_capacity(values.len());
            for v in values {
                consts.push(resolve::const_for_literal_value_or_null(lf, v));
            }
            AnnValue::Const(lf.backend_const_shape(Const::ArrayLiteral(consts)))
        }
        AnnotationValue::Void => AnnValue::Const(lf.backend_const_scalar(Const::Undefined)),
        AnnotationValue::StringNullptr => AnnValue::Const(lf.backend_const_scalar(Const::Null)),
        AnnotationValue::Array { .. } => {
            // Typed element tag is not part of v0.2's Const
            // (documented); elements convert to pooled ConstIds iteratively,
            // with name-carrying payloads preserved as string constants
            // (documented policy).
            AnnValue::Const(annotation_value_as_const_id(lf, v))
        }
    }
}

/// Active frame on the iterative annotation-array conversion stack.
struct AnnArrayFrame<'a> {
    values: &'a [AnnotationValue],
    next_idx: usize,
    consts: Vec<ConstId>,
}

/// Convert an annotation value inside an annotation ARRAY to a pooled
/// [`ConstId`] iteratively (scalars/strings/methods exact; name-carrying
/// payloads as string constants — documented).
fn annotation_value_as_const_id<'f, B: LiftBackend<'f>>(
    lf: &mut B,
    root: &AnnotationValue,
) -> ConstId {
    let AnnotationValue::Array { values, .. } = root else {
        return scalar_annotation_value_as_const_id(lf, root);
    };
    let mut stack = vec![AnnArrayFrame {
        values,
        next_idx: 0,
        consts: Vec::with_capacity(values.len()),
    }];
    while let Some(next_idx) = stack.last().map(|f| f.next_idx) {
        let top_idx = stack.len() - 1;
        let slice = stack[top_idx].values;
        if next_idx < slice.len() {
            let elem = &slice[next_idx];
            stack[top_idx].next_idx += 1;
            if let AnnotationValue::Array {
                values: child_vals, ..
            } = elem
            {
                stack.push(AnnArrayFrame {
                    values: child_vals,
                    next_idx: 0,
                    consts: Vec::with_capacity(child_vals.len()),
                });
            } else {
                let cid = scalar_annotation_value_as_const_id(lf, elem);
                if let Some(parent) = stack.last_mut() {
                    parent.consts.push(cid);
                }
            }
        } else {
            let Some(finished) = stack.pop() else {
                break;
            };
            let arr_cid = lf.backend_const_shape(Const::ArrayLiteral(finished.consts));
            if let Some(parent) = stack.last_mut() {
                parent.consts.push(arr_cid);
            } else {
                return arr_cid;
            }
        }
    }
    unreachable!("annotation-array stack always returns when popping the root frame")
}

/// Convert a single non-`Array` [`AnnotationValue`] element to a pooled [`ConstId`].
fn scalar_annotation_value_as_const_id<'f, B: LiftBackend<'f>>(
    lf: &mut B,
    v: &AnnotationValue,
) -> ConstId {
    let c = match v {
        AnnotationValue::Bool(b) => Const::Bool(*b),
        AnnotationValue::I8(x) => Const::number(*x as f64),
        AnnotationValue::U8(x) => Const::number(*x as f64),
        AnnotationValue::I16(x) => Const::number(*x as f64),
        AnnotationValue::U16(x) => Const::number(*x as f64),
        AnnotationValue::I32(x) => Const::number(*x as f64),
        AnnotationValue::U32(x) => Const::number(*x as f64),
        AnnotationValue::I64(x) => Const::number(*x as f64),
        AnnotationValue::U64(x) => Const::number(*x as f64),
        AnnotationValue::F32(x) => Const::number(*x as f64),
        AnnotationValue::F64(x) => Const::number(*x),
        AnnotationValue::String(sid)
        | AnnotationValue::Record(sid)
        | AnnotationValue::Enum { name: sid, .. } => match lf.backend_sym_of_file_sid(*sid) {
            Some(s) => Const::String(s),
            None => Const::Null,
        },
        AnnotationValue::Method { name, method, .. } => {
            match method.and_then(|midx| resolve::func_of_idx(lf, midx).ok()) {
                Some(fid) => Const::method_ref(fid),
                None => match lf.backend_sym_of_file_sid(*name) {
                    Some(s) => Const::String(s),
                    None => Const::Null,
                },
            }
        }
        AnnotationValue::MethodHandle(rmh) => match method_handle_sym(lf, rmh) {
            Some(s) => Const::String(s),
            None => Const::Null,
        },
        AnnotationValue::Annotation(nested) => {
            match lf.backend_sym_of_file_sid(nested.class_descriptor) {
                Some(s) => Const::String(s),
                None => Const::Null,
            }
        }
        AnnotationValue::LiteralArray(values) => {
            let mut consts = Vec::with_capacity(values.len());
            for v in values {
                consts.push(resolve::const_for_literal_value_or_null(lf, v));
            }
            return lf.backend_const_shape(Const::ArrayLiteral(consts));
        }
        AnnotationValue::Void => Const::Undefined,
        AnnotationValue::StringNullptr => Const::Null,
        AnnotationValue::Array { .. } => {
            unreachable!("handled iteratively by annotation_value_as_const_id")
        }
    };
    lf.backend_const_shape(c)
}

/// Resolve the display symbol of a [`erek_abc_file::ResolvedMethodHandle`] via its
/// interned `entity` string or dense `target_method` / `target_field` index (`#50`).
fn method_handle_sym<'f, B: LiftBackend<'f>>(
    lf: &mut B,
    rmh: &erek_abc_file::ResolvedMethodHandle,
) -> Option<Sym> {
    if let Some(s) = lf.backend_sym_of_file_sid(rmh.entity) {
        return Some(s);
    }
    if let Some(midx) = rmh.target_method
        && let Some(name) = lf.backend_method_name(midx)
    {
        return Some(name);
    }
    if let Some(fidx) = rmh.target_field
        && let Some((cid, fid)) = lf.backend_field_id(fidx)
        && let Some(name) = lf.backend_field_name(cid, fid)
    {
        return Some(name);
    }
    None
}

/// Whether a decoded debug record carries no content. Since the N55
/// decode fix, decode attaches `debug: Some(..)` ONLY to methods that
/// structurally have a debug info item (the old `source_file:
/// Some("")` invention for debug-less methods is gone — the vendored
/// extractor's ""-for-missing, debug_info_extractor.cpp:318-333, now
/// decodes to `None`). This guard remains for a REAL debug item whose
/// content is entirely empty (a degenerate line program) — treated as
/// "no debug info" at this boundary (empty strings are not content,
/// 980ec16).
fn debug_is_empty_invention<'f, B: LiftBackend<'f>>(
    lf: &B,
    debug: &erek_abc_file::MethodDebugInfo,
) -> bool {
    let empty_source = match debug.source_file {
        None => true,
        Some(sid) => lf.file().strings.resolve(sid).is_some_and(|s| s.is_empty()),
    };
    empty_source
        && debug.source_code.is_none()
        && debug.line_table.is_empty()
        && debug.column_table.is_empty()
        && debug.local_vars.is_empty()
        && debug.params.is_empty()
}

/// Assemble the function's [`erek_ir::DebugData`] after translation:
/// line/column tables keyed by the lifted InstIds, local names with
/// scope extents, param names, source file/code, and the home-record
/// scope names.
pub(crate) fn finish_debug<'f, B: LiftBackend<'f>>(
    fx: &mut FnLift<'_, 'f, B>,
    fd: &mut FunctionData,
) {
    let Some(debug) = fx.method.debug.as_ref() else {
        return;
    };
    if debug_is_empty_invention(fx.lf, debug) {
        return;
    }

    let source_file = debug
        .source_file
        .and_then(|s| fx.lf.backend_sym_of_file_sid(s));
    let source_code = debug
        .source_code
        .and_then(|sid| fx.lf.backend_resolve_source_code(sid));

    // Line/column tables, keyed by the LIFTED InstIds (block order).
    let mut line_table = Vec::new();
    let mut column_table = Vec::new();
    // Ordered (inst, pc) list for the scope-extent mapping (phis carry
    // no source position and are skipped; blocks are ordered monotonically
    // by raw leader pc, so `inst_pcs` is sorted ascending by `pc`).
    let mut inst_pcs: Vec<(erek_ir::InstId, u32)> = Vec::new();
    for &bb in &fd.blocks {
        let insts = &fx.lf.arenas().blocks()[bb.index()].insts;
        for &iid in insts {
            let Some(&pc) = fx.inst_pc.get(&iid) else {
                continue;
            };
            inst_pcs.push((iid, pc));
            if let Some(line) = fx.line_of(pc) {
                line_table.push(LineEntry { inst: iid, line });
            }
            if let Some(column) = fx.column_of(pc) {
                column_table.push(erek_ir::ColumnEntry { inst: iid, column });
            }
        }
    }

    // Local names with their #5 scope extents mapped onto lifted
    // instructions via binary search (`R3-A4`: `start` = first lifted inst
    // at-or-after `lv.start`; `end` = last lifted inst at-or-before `lv.end`),
    // deduplicated in `O(L)` while preserving encounter order (`#103`, `N20`).
    type LocalNameKey = (Sym, Option<Ty>, Option<(erek_ir::InstId, erek_ir::InstId)>);
    let mut local_names: Vec<LocalName> = Vec::with_capacity(debug.local_vars.len());
    let mut seen_locals: HashSet<LocalNameKey> = HashSet::with_capacity(debug.local_vars.len());
    for lv in &debug.local_vars {
        let Some(name) = fx.lf.backend_sym_of_file_sid(lv.name) else {
            continue;
        };
        let ty = local_var_ty(fx.lf, lv.type_signature);
        let start_pos = inst_pcs.partition_point(|&(_, pc)| pc < lv.start);
        let end_pos = inst_pcs.partition_point(|&(_, pc)| pc <= lv.end);
        let scope = if start_pos < end_pos {
            let start = inst_pcs[start_pos].0;
            let end = inst_pcs[end_pos - 1].0;
            (start.index() <= end.index()).then_some(LocalScope { start, end })
        } else {
            None
        };
        if seen_locals.insert((name, ty.clone(), scope.map(|s| (s.start, s.end)))) {
            local_names.push(LocalName { name, ty, scope });
        }
    }

    // Parameter names, in parameter order.
    let param_names: Vec<Sym> = debug
        .params
        .iter()
        .filter_map(|p| fx.lf.backend_sym_of_file_sid(p.name))
        .collect();

    // The home record's scope names come from the owning class (`--merge-abc`
    // `scopeNames` field on the record class) or fall back to matching
    // `source_file` against standalone `_ESScopeNamesRecord` fields.
    let scope_names = fx.lf.backend_lookup_scope_names(fd.class_id, source_file);

    fd.debug = Some(erek_ir::DebugData {
        source_file,
        source_code,
        line_table,
        column_table,
        local_names,
        param_names,
        scope_names,
    });
}

/// Parse a local variable's type signature: primitive descriptors map
/// to static types; anything else is a class-table reference (or `None`
/// when the signature is empty/unresolvable — documented).
fn local_var_ty<'f, B: LiftBackend<'f>>(lf: &mut B, sig: erek_abc_file::StringId) -> Option<Ty> {
    let descriptor = lf.file().strings.resolve(sig)?;
    if descriptor.is_empty() {
        return None;
    }
    let ty = Type::from_descriptor(descriptor, sig);
    Some(ty_of(lf, &ty))
}

/// Convert one `ModuleData` (+ optional `ModuleRequestPhase` blob) into a
/// semantic [`EsModule`].
fn build_es_module(
    lf: &mut Lifter,
    md: &ModuleData,
    phase: Option<&ModuleRequestPhase>,
) -> Result<EsModule, LiftError> {
    let mut es = EsModule::default();
    for (qi, &req_sid) in md.requests.iter().enumerate() {
        let specifier = lf
            .sym_of_file_sid(req_sid)
            .ok_or(LiftError::UnresolvedEntity(req_sid.index() as u32))?;
        let lazy = phase.and_then(|p| p.flags.get(qi)).is_some_and(|&f| f > 0);
        es.module_requests.push(ModuleRequest { specifier, lazy });
    }
    for record in &md.records {
        emit_module_record(lf, md, record, &mut es.imports, &mut es.exports)?;
    }
    Ok(es)
}

/// Convert the collected standalone `_ESModuleRecord` blobs into the module's
/// top-level imports/exports and per-request lazy flags.
pub fn emit_module_records(lf: &mut Lifter) -> Result<(), LiftError> {
    let module_datas: Vec<&ModuleData> = lf.module_datas.clone();
    for (ri, md) in module_datas.iter().enumerate() {
        let phase = lf.module_phases.get(ri).copied();
        let es = build_es_module(lf, md, phase)?;
        lf.module.module_requests.extend(es.module_requests);
        lf.module.imports.extend(es.imports);
        lf.module.exports.extend(es.exports);
    }
    Ok(())
}

/// Convert one module record into an import/export declaration.
fn emit_module_record(
    lf: &mut Lifter,
    md: &ModuleData,
    record: &FileModuleRecord,
    imports: &mut Vec<ImportDecl>,
    exports: &mut Vec<ExportDecl>,
) -> Result<(), LiftError> {
    let sid_err = |sid: erek_abc_file::StringId| LiftError::UnresolvedEntity(sid.index() as u32);
    let request_sym = |lf: &mut Lifter, idx: u32| -> Result<Sym, LiftError> {
        let Some(&sid) = md.requests.get(idx as usize) else {
            return Err(LiftError::MalformedModuleData {
                idx,
                count: md.requests.len(),
            });
        };
        lf.sym_of_file_sid(sid).ok_or_else(|| sid_err(sid))
    };
    match record {
        FileModuleRecord::RegularImport {
            local_name,
            import_name,
            module_request_idx,
        } => {
            let module_request = request_sym(lf, *module_request_idx)?;
            let local_name = lf
                .sym_of_file_sid(*local_name)
                .ok_or_else(|| sid_err(*local_name))?;
            let import_name = lf
                .sym_of_file_sid(*import_name)
                .ok_or_else(|| sid_err(*import_name))?;
            imports.push(ImportDecl::Regular {
                local_name,
                import_name,
                module_request,
            });
        }
        FileModuleRecord::NamespaceImport {
            local_name,
            module_request_idx,
        } => {
            let module_request = request_sym(lf, *module_request_idx)?;
            let local_name = lf
                .sym_of_file_sid(*local_name)
                .ok_or_else(|| sid_err(*local_name))?;
            imports.push(ImportDecl::Namespace {
                local_name,
                module_request,
            });
        }
        FileModuleRecord::LocalExport {
            local_name,
            export_name,
        } => {
            let local_name = lf
                .sym_of_file_sid(*local_name)
                .ok_or_else(|| sid_err(*local_name))?;
            let export_name = lf
                .sym_of_file_sid(*export_name)
                .ok_or_else(|| sid_err(*export_name))?;
            exports.push(ExportDecl::Local {
                local_name,
                export_name,
            });
        }
        FileModuleRecord::IndirectExport {
            export_name,
            import_name,
            module_request_idx,
        } => {
            let module_request = request_sym(lf, *module_request_idx)?;
            let export_name = lf
                .sym_of_file_sid(*export_name)
                .ok_or_else(|| sid_err(*export_name))?;
            let import_name = lf
                .sym_of_file_sid(*import_name)
                .ok_or_else(|| sid_err(*import_name))?;
            exports.push(ExportDecl::Indirect {
                export_name,
                import_name,
                module_request,
            });
        }
        FileModuleRecord::StarExport { module_request_idx } => {
            let module_request = request_sym(lf, *module_request_idx)?;
            exports.push(ExportDecl::Star { module_request });
        }
    }
    Ok(())
}
