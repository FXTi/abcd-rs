//! Module graph: the top-level program container (`design/ir.md`).
//!
//! A [`Module`] describes a *program*: classes, functions, value flow,
//! types, annotations, module records, debug info. It owns the shared
//! identity tables ([`SymbolTable`], [`ConstPool`]) and the global arenas
//! ([`Inst`], [`Block`], [`Value`]) that give ids module-wide uniqueness
//! (T1). It never describes a *file*: no `version`, no `file_type`, no
//! offsets, no register/acc numbering, no literal-array indices, no
//! multi-bucket retention streams, no `num_vregs`/`num_args`.

use crate::consts::ConstPool;
use crate::function::{Block, FunctionData, Inst, Value};
use crate::id::{BlockId, ClassId, ConstId, FieldId, FuncId, InstId, ModuleRecordId, Sym, ValueId};
use crate::symbol::SymbolTable;
use crate::ty::Ty;

/// Semantic modifier set (replaces format-layer access-flag bit layouts).
///
/// One shared set for classes, methods, and fields; meaningless bits for a
/// given attach site are simply absent.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Modifiers(u32);

impl Modifiers {
    /// No modifiers.
    pub const NONE: Self = Self(0);
    /// `public`.
    pub const PUBLIC: Self = Self(1 << 0);
    /// `private`.
    pub const PRIVATE: Self = Self(1 << 1);
    /// `protected`.
    pub const PROTECTED: Self = Self(1 << 2);
    /// `static`.
    pub const STATIC: Self = Self(1 << 3);
    /// `final`.
    pub const FINAL: Self = Self(1 << 4);
    /// `abstract`.
    pub const ABSTRACT: Self = Self(1 << 5);
    /// The class is an interface.
    pub const INTERFACE: Self = Self(1 << 6);
    /// The class is an enum.
    pub const ENUM: Self = Self(1 << 7);
    /// The class is an annotation type.
    pub const ANNOTATION: Self = Self(1 << 8);
    /// `readonly` (ArkTS).
    pub const READONLY: Self = Self(1 << 9);
    /// `native` / host-implemented callable.
    pub const NATIVE: Self = Self(1 << 10);
    /// `@Concurrent` function modifier.
    pub const CONCURRENT: Self = Self(1 << 11);
    /// `@Sendable` class or function modifier.
    pub const SENDABLE: Self = Self(1 << 12);
    /// ECMAScript "use strict" function execution mode.
    pub const STRICT: Self = Self(1 << 13);

    /// Whether `other` is fully contained in this set.
    #[must_use]
    pub const fn contains(self, other: Self) -> bool {
        self.0 & other.0 == other.0
    }

    /// Whether this set shares at least one modifier bit with `other`.
    #[must_use]
    pub const fn intersects(self, other: Self) -> bool {
        (self.0 & other.0) != 0
    }

    /// Union of two sets.
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }
}

impl std::ops::BitOr for Modifiers {
    type Output = Self;

    fn bitor(self, rhs: Self) -> Self::Output {
        self.union(rhs)
    }
}

impl std::ops::BitOrAssign for Modifiers {
    fn bitor_assign(&mut self, rhs: Self) {
        *self = self.union(rhs);
    }
}

/// Semantic role of a [`ClassData`] record in the module (`#107`, `ADR-26`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum ClassRole {
    /// Ordinary user or library class, interface, enum, or namespace record.
    #[default]
    Normal,
    /// Synthetic top-level / global container record of a compilation unit.
    Global,
    /// Synthetic module-record carrier class.
    ModuleRecord,
    /// Synthetic metadata-only carrier record.
    Metadata,
}

impl ClassRole {
    /// Whether this class is a synthetic top-level [`Self::Global`] carrier.
    #[must_use]
    pub const fn is_global(self) -> bool {
        matches!(self, Self::Global)
    }

    /// Whether this class is a [`Self::ModuleRecord`] carrier.
    #[must_use]
    pub const fn is_module_record(self) -> bool {
        matches!(self, Self::ModuleRecord)
    }

    /// Whether this class is a [`Self::Metadata`] carrier.
    #[must_use]
    pub const fn is_metadata(self) -> bool {
        matches!(self, Self::Metadata)
    }
}

/// Semantic execution role of a [`FunctionData`] entry in the module (`#107`,
/// `ADR-26`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum FuncRole {
    /// Ordinary user/compiler callable, method, constructor, getter/setter, or closure.
    #[default]
    Normal,
    /// Top-level module or script initializer executed at most once per module evaluation.
    ModuleInit,
    /// Class static initializer executed at most once when the class is initialized.
    ClassStaticInit,
    /// Analysis-synthesized harness entry point.
    SyntheticHarness,
}

impl FuncRole {
    /// Whether this function is a single-execution initializer ([`Self::ModuleInit`]
    /// or [`Self::ClassStaticInit`]).
    #[must_use]
    pub const fn is_singleton_init(self) -> bool {
        matches!(self, Self::ModuleInit | Self::ClassStaticInit)
    }

    /// Whether this function is a top-level [`Self::ModuleInit`].
    #[must_use]
    pub const fn is_module_init(self) -> bool {
        matches!(self, Self::ModuleInit)
    }
}

/// Calling-convention and execution dialect of a function or module (`D6`,
/// `ADR-26`, `design/ir.md`, `design/decisions.md`).
///
/// `erek-ir` unifies dynamic JS/TS (`.abc` and `.hbc`) and static ArkTS under
/// one SSA IR while keeping per-function calling conventions explicit on
/// [`FunctionData::dialect`] and [`FunctionData::frame_abi`]:
///
/// - [`Dialect::DynamicEcma`]: dynamic ECMAScript / TypeScript execution model
///   (with leading implicit parameter slots governed by [`crate::FrameAbi`],
///   e.g. `[func][new.target][this]` under [`crate::FrameAbi::DYNAMIC_DEFAULT`]
///   or `[this]` under [`crate::FrameAbi::HERMES_DEFAULT`]).
/// - [`Dialect::StaticArkTS`]: `static_core` / `ets2panda` typed frames with
///   **zero** hidden closure or `new.target` slots (`H = 0` via
///   [`crate::FrameSlots::NONE`] on `static` methods; explicit receiver `this`
///   at `params[0]` via [`crate::FrameSlots::STATIC_INSTANCE`] on instance
///   methods and constructors).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Dialect {
    /// Dynamic ECMAScript / TypeScript execution convention.
    #[default]
    DynamicEcma,
    /// Static ArkTS (`static_core` / `ets2panda` typed convention, `#36`).
    StaticArkTS,
}

/// The source language a class was authored in (semantic authoring provenance,
/// decoupled from container execution [`Dialect`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SourceLang {
    /// ECMAScript (JavaScript).
    EcmaScript,
    /// TypeScript.
    TypeScript,
    /// ArkTS (`static_core` / `ets2panda` or dynamic ArkTS).
    ArkTS,
}

/// Semantic function kind (replaces format-layer `FunctionKind`
/// encodings).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FunctionKind {
    /// A plain function or method.
    Function,
    /// A class constructor.
    Constructor,
    /// A getter.
    Getter,
    /// A setter.
    Setter,
    /// A generator function.
    Generator,
    /// An async function.
    Async,
    /// An async generator function.
    AsyncGenerator,
    /// An arrow function (the file's `NC_FUNCTION` — non-constructible,
    /// lexical `this`/`arguments`; concise methods are `None` at the
    /// file level, never NC).
    Arrow,
    /// An async arrow function (the file's `ASYNC_NC_FUNCTION`).
    AsyncArrow,
}

/// A declared signature (format fact #A7: absent on 12+/24 files, hence
/// `Option` on [`FunctionData::sig`]). A declaration, kept separate from
/// the analysis-level [`Ty`] on values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    /// Declared return type (`None` = no annotation).
    pub return_ty: Option<Ty>,
    /// Declared parameter types; may be shorter than the parameter list.
    pub param_tys: Vec<Ty>,
}

/// An annotation element value. Elements reference only IR-owned
/// identities (`design/ir.md`): constants, classes, fields, names.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum AnnValue {
    /// A constant from the module's [`ConstPool`].
    Const(ConstId),
    /// A class in the module's class table.
    Class(ClassId),
    /// A field of a class in the module's class table.
    Field(ClassId, FieldId),
    /// A bare name (enum-ish/string-ish annotation payloads).
    Name(Sym),
}

/// A single annotation. Retention-bucket classification in legacy containers
/// folds into one ordered list per attach site at lift; container-specific
/// emission is a lowering concern (`FormatProfile`), not IR content.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Annotation {
    /// The annotation type.
    pub class: ClassId,
    /// `(element name, value)` pairs.
    pub elements: Vec<(Sym, AnnValue)>,
}

/// A class field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldData {
    /// Field name.
    pub name: Sym,
    /// Field type annotation.
    pub ty: Ty,
    /// Modifiers.
    pub modifiers: Modifiers,
    /// Initial value, if any (a constant from the module pool).
    pub initial_value: Option<ConstId>,
    /// Annotations (single folded list).
    pub annotations: Vec<Annotation>,
}

/// Class structure metadata.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassData {
    /// Class descriptor (e.g. `Lfoo/Bar;`) — a name, not a file offset.
    pub descriptor: Sym,
    /// Simple display name.
    pub name: Sym,
    /// Modifiers.
    pub modifiers: Modifiers,
    /// Source language.
    pub source_lang: SourceLang,
    /// Semantic role of this class record (`Normal`, `Global`, `ModuleRecord`,
    /// or `Metadata`).
    pub role: ClassRole,
    /// Superclass, as an index into the module's own class table.
    pub super_class: Option<ClassId>,
    /// Implemented interfaces, as module class-table indices.
    pub interfaces: Vec<ClassId>,
    /// Fields.
    pub fields: Vec<FieldData>,
    /// Methods, as indices into [`Module::functions`].
    pub methods: Vec<FuncId>,
    /// Annotations (single folded list).
    pub annotations: Vec<Annotation>,
    /// Source file name, when known.
    pub source_file: Option<Sym>,
    /// Associated [`ModuleRecord`] in [`Module::module_records`] for multi-module
    /// bundles when this class owns a module record (`None` otherwise).
    pub module_record: Option<ModuleRecordId>,
    /// Per-record scope-names literal array resolved into [`Module::consts`],
    /// when present.
    pub scope_names: Option<ConstId>,
}

impl ClassData {
    /// Construct an empty `EcmaScript` class shell for `descriptor` / `name`
    /// with [`ClassRole::Normal`].
    #[must_use]
    pub fn new(descriptor: Sym, name: Sym) -> Self {
        Self {
            descriptor,
            name,
            modifiers: Modifiers::NONE,
            source_lang: SourceLang::EcmaScript,
            role: ClassRole::Normal,
            super_class: None,
            interfaces: Vec::new(),
            fields: Vec::new(),
            methods: Vec::new(),
            annotations: Vec::new(),
            source_file: None,
            module_record: None,
            scope_names: None,
        }
    }
}

/// ES module declaration set (`import`s, `export`s, and `module_requests`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct EsModule {
    /// Import declarations of this module record.
    pub imports: Vec<ImportDecl>,
    /// Export declarations of this module record.
    pub exports: Vec<ExportDecl>,
    /// Module requests with their lazy-import flags, in request order.
    pub module_requests: Vec<ModuleRequest>,
}

/// Module-system flavor and metadata payload of a [`ModuleRecord`] (`#107`,
/// `ADR-26`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ModuleRecordKind {
    /// ECMAScript module (`import` / `export` declarations and module requests).
    Esm(EsModule),
    /// CommonJS module (`exports` / `module.exports` / `require`), with an
    /// optional numeric table ID when the container assigns one.
    Cjs {
        /// Optional container CJS module index.
        module_id: Option<u32>,
    },
    /// Bundler-numbered Metro module (`__d` factory registered by numeric `module_id`).
    Metro {
        /// Numeric Metro module ID.
        module_id: u32,
    },
}

/// Frontend-neutral module unit descriptor stored in [`Module::module_records`]
/// (`#107`, `ADR-26`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleRecord {
    /// Logical module name or record identifier.
    pub name: Sym,
    /// Owning carrier class in [`Module::classes`], when backed by a class record.
    pub owner_class: Option<ClassId>,
    /// Module initializer or factory function in [`Module::functions`], when present.
    pub entry_func: Option<FuncId>,
    /// Module-system kind and declaration payload.
    pub kind: ModuleRecordKind,
}

impl ModuleRecord {
    /// Borrow the [`EsModule`] payload when `self.kind` is [`ModuleRecordKind::Esm`].
    #[must_use]
    pub const fn as_esm(&self) -> Option<&EsModule> {
        match &self.kind {
            ModuleRecordKind::Esm(esm) => Some(esm),
            ModuleRecordKind::Cjs { .. } | ModuleRecordKind::Metro { .. } => None,
        }
    }

    /// Mutably borrow the [`EsModule`] payload when `self.kind` is
    /// [`ModuleRecordKind::Esm`].
    #[must_use]
    pub fn as_esm_mut(&mut self) -> Option<&mut EsModule> {
        match &mut self.kind {
            ModuleRecordKind::Esm(esm) => Some(esm),
            ModuleRecordKind::Cjs { .. } | ModuleRecordKind::Metro { .. } => None,
        }
    }
}

/// One entry of a module's module-request list (`design/decisions.md` N7):
/// the specifier plus its lazy-import flag. The list is in module-record
/// request order; declarations reference specifiers by content
/// ([`ImportDecl`]/[`ExportDecl`] carry the `Sym`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleRequest {
    /// The module specifier (`"./foo"`, `"pkg/bar"`, …).
    pub specifier: Sym,
    /// Whether the request is lazily imported.
    pub lazy: bool,
}

/// An import declaration — a semantic ES module record (with container request
/// pool indices resolved to the specifier symbols they denote;
/// `design/decisions.md` N7).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ImportDecl {
    /// `import { import_name as local_name } from module_request`.
    Regular {
        /// Binding name in this module.
        local_name: Sym,
        /// Name exported by the source module.
        import_name: Sym,
        /// Module specifier.
        module_request: Sym,
    },
    /// `import * as local_name from module_request`.
    Namespace {
        /// Binding name in this module.
        local_name: Sym,
        /// Module specifier.
        module_request: Sym,
    },
}

/// An export declaration — a semantic ES module record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExportDecl {
    /// `export { local_name as export_name }` (no module request).
    Local {
        /// Binding name in this module.
        local_name: Sym,
        /// Name seen by importers.
        export_name: Sym,
    },
    /// `export { import_name as export_name } from module_request`.
    Indirect {
        /// Name seen by importers.
        export_name: Sym,
        /// Name exported by the source module.
        import_name: Sym,
        /// Module specifier.
        module_request: Sym,
    },
    /// `export * from module_request`.
    Star {
        /// Module specifier.
        module_request: Sym,
    },
}

/// Top-level IR module: owns all identity tables, arenas, and metadata.
///
/// The arenas (`insts`/`blocks`/`values`) are module-global so that every
/// id is unique module-wide — the stable-identity contract (T1) that makes
/// a [`ValueId`] usable as a taint-analysis key across pass pipelines.
#[derive(Clone, Debug, Default)]
pub struct Module {
    /// Default module-level execution [`Dialect`] (`D6`, defaults to
    /// [`Dialect::DynamicEcma`]; individual functions carry [`FunctionData::dialect`]).
    pub dialect: Dialect,
    /// Names as identity (T9).
    pub sym: SymbolTable,
    /// Typed constants, incl. array/object literal shapes.
    pub consts: ConstPool,
    /// Class table. [`StaticTy::Reference`](crate::ty::StaticTy::Reference)
    /// and [`crate::function::FunctionData::class_id`] index this.
    pub classes: Vec<ClassData>,
    /// Function table (metadata + body graphs).
    pub functions: Vec<FunctionData>,
    /// Per-unit module records (`Esm`, `Cjs`, `Metro`) for multi-module bundles
    /// (`#107`).
    pub module_records: Vec<ModuleRecord>,
    /// Top-level standalone ES import declarations.
    pub imports: Vec<ImportDecl>,
    /// Top-level standalone ES export declarations.
    pub exports: Vec<ExportDecl>,
    /// Top-level standalone ES module requests with lazy-import flags
    /// (`design/decisions.md` N7), in module-record request order.
    pub module_requests: Vec<ModuleRequest>,

    /// Instruction arena.
    pub insts: Vec<Inst>,
    /// Basic block arena.
    pub blocks: Vec<Block>,
    /// SSA value arena.
    pub values: Vec<Value>,
}

impl Module {
    /// An empty [`Dialect::DynamicEcma`] module.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// An empty module configured with an explicit container [`Dialect`].
    #[must_use]
    pub fn with_dialect(dialect: Dialect) -> Self {
        Self {
            dialect,
            ..Self::default()
        }
    }

    /// Look up a function; `None` for out-of-range ids.
    #[must_use]
    pub fn func(&self, id: FuncId) -> Option<&FunctionData> {
        self.functions.get(id.index())
    }

    /// Mutable function lookup; `None` for out-of-range ids.
    #[must_use]
    pub fn func_mut(&mut self, id: FuncId) -> Option<&mut FunctionData> {
        self.functions.get_mut(id.index())
    }

    /// Look up a block; `None` for out-of-range ids.
    #[must_use]
    pub fn block(&self, id: BlockId) -> Option<&Block> {
        self.blocks.get(id.index())
    }

    /// Mutable block lookup; `None` for out-of-range ids.
    #[must_use]
    pub fn block_mut(&mut self, id: BlockId) -> Option<&mut Block> {
        self.blocks.get_mut(id.index())
    }

    /// Look up an instruction; `None` for out-of-range ids.
    #[must_use]
    pub fn inst(&self, id: InstId) -> Option<&Inst> {
        self.insts.get(id.index())
    }

    /// Mutable instruction lookup; `None` for out-of-range ids.
    #[must_use]
    pub fn inst_mut(&mut self, id: InstId) -> Option<&mut Inst> {
        self.insts.get_mut(id.index())
    }

    /// Look up a value; `None` for out-of-range ids.
    #[must_use]
    pub fn value(&self, id: ValueId) -> Option<&Value> {
        self.values.get(id.index())
    }

    /// Look up a class; `None` for out-of-range ids.
    #[must_use]
    pub fn class(&self, id: ClassId) -> Option<&ClassData> {
        self.classes.get(id.index())
    }

    /// Look up a [`ModuleRecord`] by id; `None` for out-of-range ids.
    #[must_use]
    pub fn module_record(&self, id: ModuleRecordId) -> Option<&ModuleRecord> {
        self.module_records.get(id.index())
    }

    /// Mutably look up a [`ModuleRecord`] by id; `None` for out-of-range ids.
    #[must_use]
    pub fn module_record_mut(&mut self, id: ModuleRecordId) -> Option<&mut ModuleRecord> {
        self.module_records.get_mut(id.index())
    }

    /// Look up the [`ModuleRecord`] associated with `cid`, if any.
    #[must_use]
    pub fn class_module_record(&self, cid: ClassId) -> Option<&ModuleRecord> {
        let mid = self.class(cid)?.module_record?;
        self.module_record(mid)
    }

    /// Look up the [`EsModule`] payload associated with `cid`, if `cid` owns an
    /// [`ModuleRecordKind::Esm`] record.
    #[must_use]
    pub fn class_es_module(&self, cid: ClassId) -> Option<&EsModule> {
        self.class_module_record(cid)?.as_esm()
    }

    /// Mutably look up the [`EsModule`] payload associated with `cid`, if `cid`
    /// owns an [`ModuleRecordKind::Esm`] record.
    #[must_use]
    pub fn class_es_module_mut(&mut self, cid: ClassId) -> Option<&mut EsModule> {
        let mid = self.class(cid)?.module_record?;
        self.module_record_mut(mid)?.as_esm_mut()
    }

    /// Append a [`ModuleRecord`] to [`Self::module_records`], automatically
    /// linking `self.classes[cid.index()].module_record = Some(id)` when
    /// `rec.owner_class` names an existing class in [`Self::classes`].
    pub fn add_module_record(&mut self, rec: ModuleRecord) -> ModuleRecordId {
        let id = ModuleRecordId::new(self.module_records.len() as u32);
        let owner = rec.owner_class;
        self.module_records.push(rec);
        if let Some(cid) = owner
            && let Some(cls) = self.classes.get_mut(cid.index())
        {
            cls.module_record = Some(id);
        }
        id
    }

    /// Execution and calling-convention [`Dialect`] of `func`, carried directly
    /// on [`FunctionData::dialect`] (`#107`, `ADR-26`).
    #[must_use]
    pub const fn func_dialect(&self, func: &FunctionData) -> Dialect {
        func.dialect
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use super::*;

    #[test]
    fn func_dialect_is_per_function_and_annotations_hash() {
        assert_eq!(Dialect::default(), Dialect::DynamicEcma);
        let mut dyn_mod = Module::new();
        assert_eq!(dyn_mod.dialect, Dialect::DynamicEcma);
        let desc = dyn_mod.sym.intern("LDynArkTS;");
        let mut cls = ClassData::new(desc, desc);
        cls.source_lang = SourceLang::ArkTS;
        dyn_mod.classes.push(cls);

        let fd_dyn = FunctionData::new(ClassId::new(0), desc, FunctionKind::Function);
        assert_eq!(
            dyn_mod.func_dialect(&fd_dyn),
            Dialect::DynamicEcma,
            "dynamic function with SourceLang::ArkTS must keep DynamicEcma ABI"
        );

        let fd_static = FunctionData::with_dialect(
            ClassId::new(0),
            desc,
            FunctionKind::Function,
            Dialect::StaticArkTS,
        );
        assert_eq!(dyn_mod.func_dialect(&fd_static), Dialect::StaticArkTS);

        let static_mod = Module::with_dialect(Dialect::StaticArkTS);
        assert_eq!(static_mod.dialect, Dialect::StaticArkTS);
        assert_eq!(static_mod.func_dialect(&fd_static), Dialect::StaticArkTS);
        assert_eq!(static_mod.func_dialect(&fd_dyn), Dialect::DynamicEcma);

        let ann = Annotation {
            class: ClassId::new(0),
            elements: vec![(desc, AnnValue::Field(ClassId::new(0), FieldId::new(1)))],
        };
        let mut set = HashSet::new();
        assert!(set.insert(ann.clone()));
        assert!(!set.insert(ann));
    }

    #[test]
    fn modifiers_roles_and_module_records_cover_esm_cjs_and_metro() {
        let m_flags = Modifiers::PUBLIC | Modifiers::CONCURRENT | Modifiers::SENDABLE;
        assert!(m_flags.contains(Modifiers::PUBLIC));
        assert!(m_flags.intersects(Modifiers::CONCURRENT | Modifiers::NATIVE));
        assert!(!m_flags.intersects(Modifiers::NATIVE));
        assert!(!Modifiers::NONE.intersects(Modifiers::STATIC));

        assert_eq!(ClassRole::default(), ClassRole::Normal);
        assert!(!ClassRole::Normal.is_global());
        assert!(ClassRole::Global.is_global());
        assert!(ClassRole::ModuleRecord.is_module_record());
        assert!(ClassRole::Metadata.is_metadata());

        assert_eq!(FuncRole::default(), FuncRole::Normal);
        assert!(!FuncRole::Normal.is_singleton_init());
        assert!(!FuncRole::Normal.is_module_init());
        assert!(FuncRole::ModuleInit.is_singleton_init());
        assert!(FuncRole::ModuleInit.is_module_init());
        assert!(FuncRole::ClassStaticInit.is_singleton_init());
        assert!(!FuncRole::ClassStaticInit.is_module_init());
        assert!(!FuncRole::SyntheticHarness.is_singleton_init());

        let mut module = Module::new();
        let c_desc = module.sym.intern("LModA;");
        let mut cls = ClassData::new(c_desc, c_desc);
        assert_eq!(cls.role, ClassRole::Normal);
        assert_eq!(cls.module_record, None);
        cls.role = ClassRole::Global;
        module.classes.push(cls);

        let spec = module.sym.intern("./dep");
        let esm_id = module.add_module_record(ModuleRecord {
            name: c_desc,
            owner_class: Some(ClassId::new(0)),
            entry_func: None,
            kind: ModuleRecordKind::Esm(EsModule {
                imports: Vec::new(),
                exports: Vec::new(),
                module_requests: vec![ModuleRequest {
                    specifier: spec,
                    lazy: true,
                }],
            }),
        });
        assert_eq!(module.classes[0].module_record, Some(esm_id));
        assert_eq!(
            module
                .class_es_module(ClassId::new(0))
                .unwrap()
                .module_requests
                .len(),
            1
        );
        module
            .class_es_module_mut(ClassId::new(0))
            .unwrap()
            .module_requests[0]
            .lazy = false;
        assert!(
            !module
                .class_es_module(ClassId::new(0))
                .unwrap()
                .module_requests[0]
                .lazy
        );

        let cjs_name = module.sym.intern("cjs_mod");
        let cjs_id = module.add_module_record(ModuleRecord {
            name: cjs_name,
            owner_class: None,
            entry_func: None,
            kind: ModuleRecordKind::Cjs { module_id: Some(7) },
        });
        assert_eq!(module.module_record(cjs_id).unwrap().as_esm(), None);
        assert_eq!(module.module_record_mut(cjs_id).unwrap().as_esm_mut(), None);

        let metro_name = module.sym.intern("metro_42");
        let metro_id = module.add_module_record(ModuleRecord {
            name: metro_name,
            owner_class: Some(ClassId::new(99)), // out-of-range class is safely ignored by add_module_record
            entry_func: None,
            kind: ModuleRecordKind::Metro { module_id: 42 },
        });
        assert_eq!(
            module.module_record(metro_id).unwrap().kind,
            ModuleRecordKind::Metro { module_id: 42 }
        );
        assert_eq!(module.class_es_module(ClassId::new(99)), None);
        assert_eq!(module.module_record(ModuleRecordId::new(99)), None);
    }

    #[test]
    fn modifiers_strict_is_bit_orthogonal_to_all_existing_modifiers() {
        let existing = [
            Modifiers::PUBLIC,
            Modifiers::PRIVATE,
            Modifiers::PROTECTED,
            Modifiers::STATIC,
            Modifiers::FINAL,
            Modifiers::ABSTRACT,
            Modifiers::INTERFACE,
            Modifiers::ENUM,
            Modifiers::ANNOTATION,
            Modifiers::READONLY,
            Modifiers::NATIVE,
            Modifiers::CONCURRENT,
            Modifiers::SENDABLE,
        ];

        assert_eq!(Modifiers::STRICT, Modifiers(1 << 13));
        assert!(!Modifiers::NONE.intersects(Modifiers::STRICT));

        let mut prior_union = Modifiers::NONE;
        for (i, &flag) in existing.iter().enumerate() {
            assert_eq!(flag.0.count_ones(), 1);
            assert!(!Modifiers::STRICT.intersects(flag));
            assert!(!flag.contains(Modifiers::STRICT));
            assert!(!Modifiers::STRICT.contains(flag));
            for &other in &existing[i + 1..] {
                assert!(!flag.intersects(other));
            }
            prior_union |= flag;
        }

        assert!(!prior_union.intersects(Modifiers::STRICT));
        let all = prior_union | Modifiers::STRICT;
        assert!(all.contains(Modifiers::STRICT));
        assert!(all.contains(prior_union));
        assert_eq!(all.0.count_ones() as usize, existing.len() + 1);
    }
}
