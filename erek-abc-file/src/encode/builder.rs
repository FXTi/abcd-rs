//! Handle-based programmatic `.abc` builder backed by the pure Safe Rust
//! [`ItemContainer`].

use std::borrow::Cow;

use erek_abc_isa::Version;

use crate::error::Error;
use crate::literal::LiteralTag;
use crate::string_pool::{mutf8_decode_utf8, mutf8_encode_cow};
use crate::types::{AccessFlags, FunctionKind, SourceLang, Type};
use crate::vendor_enums as sys;

use super::container::{
    AnnotationElemEntry, AnnotationItemId, BaseClassId, CatchBlockData, ClassItemId, CodeItemId,
    DebugInfoItemId, EntityItemRef, FieldItemId, ForeignClassItemId, ForeignFieldItemId,
    ForeignMethodItemId, IndexedRef, ItemContainer, LiteralArrayItemId, LiteralItemData, LnpItemId,
    MethodHandleItemId, MethodItemId, ProtoItemId, ScalarValueKind, StringItemId, TryBlockData,
    TypeItemId, ValueRef,
};

const FOREIGN_HANDLE_BIT: u32 = 0x8000_0000;
const FOREIGN_HANDLE_MASK: u32 = 0x7fff_ffff;

macro_rules! handle_type {
    ($name:ident) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub struct $name(pub(super) u32);

        impl $name {
            /// Raw handle value (index into the builder's tables).
            pub fn as_raw(self) -> u32 {
                self.0
            }
        }
    };
}

handle_type!(StringHandle);
handle_type!(ClassHandle);
handle_type!(MethodHandle);
handle_type!(FieldHandle);
handle_type!(ProtoHandle);
handle_type!(CodeHandle);
handle_type!(LiteralArrayHandle);
handle_type!(LnpHandle);
handle_type!(DebugInfoHandle);
handle_type!(AnnotationHandle);
handle_type!(ParamHandle);
handle_type!(MethodHandleItemHandle);

/// A symbolic builder target for a bytecode entity operand.
pub enum CodeEntity {
    String(StringHandle),
    Method(MethodHandle),
    LiteralArray(LiteralArrayHandle),
    Class(ClassHandle),
    Field(FieldHandle),
}

/// Safe catch block definition for the builder.
pub struct CatchBlockDef {
    /// Class handle for the exception type, or `None` for catch-all.
    pub type_class: Option<ClassHandle>,
    pub handler_pc: u32,
    pub code_size: u32,
}

/// Simple annotation element definition.
pub struct AnnotationElemDef {
    pub name: StringHandle,
    pub tag: u8,
    pub value: u32,
}

/// Extended annotation element definition (supports arrays).
pub struct AnnotationElemDefEx {
    pub name: StringHandle,
    pub tag: u8,
    pub value: AnnotationElemValue,
}

/// Value of an extended annotation element.
pub enum AnnotationElemValue {
    Scalar(u32),
    Scalar64(u64),
    Array(Vec<u32>),
    /// Array of 64-bit scalar values — I64/U64 raw bits or F64::to_bits().
    Array64(Vec<u64>),
    /// Entity reference: handle index resolved by tag.
    EntityRef(u32),
    /// Array of entity references: handle indices resolved by tag.
    EntityArray(Vec<u32>),
}

/// Handle-based module record for [`Builder::literal_array_add_module_data`].
///
/// Variants correspond to the vendored `panda_file::ModuleTag` kinds.
#[derive(Clone, Copy, Debug)]
pub enum ModuleRecordDef {
    RegularImport {
        local_name: StringHandle,
        import_name: StringHandle,
        module_request_idx: u16,
    },
    NamespaceImport {
        local_name: StringHandle,
        module_request_idx: u16,
    },
    LocalExport {
        local_name: StringHandle,
        export_name: StringHandle,
    },
    IndirectExport {
        export_name: StringHandle,
        import_name: StringHandle,
        module_request_idx: u16,
    },
    StarExport {
        module_request_idx: u16,
    },
}

#[derive(Clone, Copy)]
struct PendingCatch {
    type_class: Option<ClassHandle>,
    handler_pc: u32,
    code_size: u32,
}

struct PendingTryBlock {
    start_pc: u32,
    length: u32,
    catches: Vec<PendingCatch>,
}

#[derive(Clone, Copy)]
struct CodeIdRelocation {
    owner: MethodItemId,
    byte_offset: u32,
    operand: u32,
    target: IndexedRef,
}

#[derive(Clone, Copy)]
enum StagedLnpOp {
    End {
        lnp: LnpItemId,
    },
    AdvancePc {
        lnp: LnpItemId,
        debug: DebugInfoItemId,
        value: u32,
    },
    AdvanceLine {
        lnp: LnpItemId,
        debug: DebugInfoItemId,
        value: i32,
    },
    Special {
        lnp: LnpItemId,
        debug: DebugInfoItemId,
        pc_inc: u32,
        line_inc: i32,
    },
    Column {
        lnp: LnpItemId,
        debug: DebugInfoItemId,
        pc_inc: u32,
        column: u32,
    },
    StartLocal {
        lnp: LnpItemId,
        debug: DebugInfoItemId,
        reg: i32,
        name: StringItemId,
        ty: StringItemId,
        sig: Option<StringItemId>,
    },
    EndLocal {
        lnp: LnpItemId,
        reg: i32,
    },
    SetFile {
        lnp: LnpItemId,
        debug: DebugInfoItemId,
        file: StringItemId,
    },
    SetSourceCode {
        lnp: LnpItemId,
        debug: DebugInfoItemId,
        code: StringItemId,
    },
}

#[inline]
fn component_type_from_tag(tag: u8) -> u8 {
    match tag {
        b'K' => sys::Type_TypeId_U1,
        b'L' => sys::Type_TypeId_I8,
        b'M' => sys::Type_TypeId_U8,
        b'N' => sys::Type_TypeId_I16,
        b'O' => sys::Type_TypeId_U16,
        b'P' => sys::Type_TypeId_I32,
        b'Q' => sys::Type_TypeId_U32,
        b'R' => sys::Type_TypeId_I64,
        b'S' => sys::Type_TypeId_U64,
        b'T' => sys::Type_TypeId_F32,
        b'U' => sys::Type_TypeId_F64,
        _ => sys::Type_TypeId_U32,
    }
}

#[inline]
fn scalar_kind_from_array_elem(tag: u8, raw: u64) -> ScalarValueKind {
    match tag {
        b'R' | b'S' => ScalarValueKind::Long(raw),
        b'U' => ScalarValueKind::Double(raw),
        b'T' => ScalarValueKind::Float(raw as u32),
        _ => ScalarValueKind::Integer(raw as u32),
    }
}

/// Pure Safe Rust `.abc` file builder.
pub struct Builder {
    api: u8,
    sub_api: String,
    container: ItemContainer,
    classes: Vec<ClassItemId>,
    foreign_classes: Vec<ForeignClassItemId>,
    strings: Vec<StringItemId>,
    literal_arrays: Vec<LiteralArrayItemId>,
    methods: Vec<MethodItemId>,
    method_compile_param_anns: Vec<Vec<Vec<AnnotationItemId>>>,
    method_runtime_param_anns: Vec<Vec<Vec<AnnotationItemId>>>,
    code_id_relocations: Vec<CodeIdRelocation>,
    fields: Vec<FieldItemId>,
    code_items: Vec<CodeItemId>,
    code_owners: Vec<Option<MethodItemId>>,
    pending_try_blocks_by_code: Vec<Vec<PendingTryBlock>>,
    debug_infos: Vec<DebugInfoItemId>,
    lnps: Vec<LnpItemId>,
    annotations: Vec<AnnotationItemId>,
    protos: Vec<ProtoItemId>,
    foreign_fields: Vec<ForeignFieldItemId>,
    foreign_methods: Vec<ForeignMethodItemId>,
    method_handle_items: Vec<MethodHandleItemId>,
    literal_items_staging: Vec<Vec<LiteralItemData>>,
    lnp_staging: Vec<StagedLnpOp>,
    deferred_error: Option<Error>,
}

impl Builder {
    /// Create a new builder with upstream default API policy (`api = 0`, `sub_api = "beta1"`).
    pub fn new() -> Self {
        Self {
            api: 0,
            sub_api: Version::default_sub_api().to_owned(),
            container: ItemContainer::new(),
            classes: Vec::new(),
            foreign_classes: Vec::new(),
            strings: Vec::new(),
            literal_arrays: Vec::new(),
            methods: Vec::new(),
            method_compile_param_anns: Vec::new(),
            method_runtime_param_anns: Vec::new(),
            code_id_relocations: Vec::new(),
            fields: Vec::new(),
            code_items: Vec::new(),
            code_owners: Vec::new(),
            pending_try_blocks_by_code: Vec::new(),
            debug_infos: Vec::new(),
            lnps: Vec::new(),
            annotations: Vec::new(),
            protos: Vec::new(),
            foreign_fields: Vec::new(),
            foreign_methods: Vec::new(),
            method_handle_items: Vec::new(),
            literal_items_staging: Vec::new(),
            lnp_staging: Vec::new(),
            deferred_error: None,
        }
    }

    #[inline]
    fn bc_version(&self) -> Version {
        Version::for_api_sub(self.api, &self.sub_api)
            .unwrap_or_else(|| Version::for_api(self.api).unwrap_or_else(Version::current))
    }

    pub(super) fn normalize_mutf8_raw(raw: &[u8]) -> Result<Cow<'_, [u8]>, Error> {
        if raw.iter().any(|&b| b >= 0xf0)
            && let Some(decoded) = mutf8_decode_utf8(raw)
        {
            return Ok(Cow::Owned(mutf8_encode_cow(&decoded).into_owned()));
        }
        if raw.contains(&0) {
            return Err(Error::Malformed {
                field: "string",
                context: "raw MUTF-8 bytes contain an embedded NUL".to_owned(),
            });
        }
        Ok(Cow::Borrowed(raw))
    }

    #[inline]
    fn resolve_class_handle(&self, handle: u32) -> Option<BaseClassId> {
        if (handle & FOREIGN_HANDLE_BIT) != 0 {
            let idx = (handle & FOREIGN_HANDLE_MASK) as usize;
            self.foreign_classes
                .get(idx)
                .copied()
                .map(BaseClassId::Foreign)
        } else {
            self.classes
                .get(handle as usize)
                .copied()
                .map(BaseClassId::Regular)
        }
    }

    #[inline]
    fn resolve_type(
        &mut self,
        type_id: u8,
        class_handle: Option<ClassHandle>,
    ) -> Option<TypeItemId> {
        if type_id == sys::Type_TypeId_REFERENCE {
            let cls_h = class_handle.map_or(0, |h| h.0);
            self.resolve_class_handle(cls_h).map(TypeItemId::Class)
        } else {
            Some(TypeItemId::Primitive(
                self.container.get_or_create_primitive_type(type_id),
            ))
        }
    }

    /// Set the API policy before adding items.
    pub fn set_api(&mut self, version: u8, sub_api: &str) {
        self.api = version;
        self.sub_api = sub_api.to_owned();
        self.container.invalidate_layout();
    }

    /// Select an exact output version using the vendored writer's version
    /// policy. Call before adding items. An unsupported version leaves the
    /// existing selection unchanged.
    pub fn set_file_version(&mut self, version: Version) -> Result<(), Error> {
        let (api, sub_api) = version
            .api_for_version()
            .ok_or(Error::UnsupportedOutputVersion(version))?;
        self.set_api(api, sub_api);
        Ok(())
    }

    // --- Strings ---

    /// Add a string, returning its handle.
    pub fn add_string(&mut self, s: &str) -> StringHandle {
        let bytes = mutf8_encode_cow(s);
        self.add_string_bytes(&bytes)
    }

    /// Add a raw MUTF-8 string (e.g. lone-surrogate wire bytes, #30).
    pub fn add_string_mutf8(&mut self, raw: &[u8]) -> Result<StringHandle, Error> {
        let norm = Self::normalize_mutf8_raw(raw)?;
        Ok(self.add_string_bytes(&norm))
    }

    pub(super) fn add_string_bytes(&mut self, mutf8_bytes: &[u8]) -> StringHandle {
        let item = self.container.get_or_create_string(mutf8_bytes);
        let idx = self.strings.len() as u32;
        self.strings.push(item);
        StringHandle(idx)
    }

    // --- Classes ---

    /// Add a class with the given descriptor (e.g. `"LMyClass;"`).
    pub fn add_class(&mut self, descriptor: &str) -> ClassHandle {
        let bytes = mutf8_encode_cow(descriptor);
        self.add_class_bytes(&bytes)
    }

    pub(super) fn add_class_bytes(&mut self, mutf8_desc: &[u8]) -> ClassHandle {
        let item = self.container.get_or_create_class(mutf8_desc, mutf8_desc);
        let idx = self.classes.len() as u32;
        self.classes.push(item);
        ClassHandle(idx)
    }

    /// Add a foreign (external) class.
    pub fn add_foreign_class(&mut self, descriptor: &str) -> ClassHandle {
        let bytes = mutf8_encode_cow(descriptor);
        self.add_foreign_class_bytes(&bytes)
    }

    /// Add a foreign class from raw MUTF-8 descriptor bytes (#30).
    pub fn add_foreign_class_mutf8(&mut self, raw: &[u8]) -> Result<ClassHandle, Error> {
        let norm = Self::normalize_mutf8_raw(raw)?;
        Ok(self.add_foreign_class_bytes(&norm))
    }

    pub(super) fn add_foreign_class_bytes(&mut self, mutf8_desc: &[u8]) -> ClassHandle {
        let item = self.container.get_or_create_foreign_class(mutf8_desc);
        let idx = self.foreign_classes.len() as u32;
        self.foreign_classes.push(item);
        ClassHandle(idx | FOREIGN_HANDLE_BIT)
    }

    /// Add the global class (`L_GLOBAL;`).
    pub fn add_global_class(&mut self) -> ClassHandle {
        let item = self.container.get_or_create_global_class();
        let idx = self.classes.len() as u32;
        self.classes.push(item);
        ClassHandle(idx)
    }

    pub fn class_set_access_flags(&mut self, cls: ClassHandle, flags: AccessFlags) {
        if let Some(&cid) = self.classes.get(cls.0 as usize) {
            self.container.class_set_access_flags(cid, flags.bits());
        }
    }

    pub fn class_set_source_lang(&mut self, cls: ClassHandle, lang: SourceLang) {
        if let Some(&cid) = self.classes.get(cls.0 as usize) {
            self.container.class_set_source_lang(cid, lang as u8);
        }
    }

    pub fn class_set_super_class(&mut self, cls: ClassHandle, super_cls: ClassHandle) {
        let Some(&cid) = self.classes.get(cls.0 as usize) else {
            return;
        };
        let Some(sup) = self.resolve_class_handle(super_cls.0) else {
            return;
        };
        self.container.class_set_super_class(cid, sup);
    }

    pub fn class_add_interface(&mut self, cls: ClassHandle, iface: ClassHandle) {
        let Some(&cid) = self.classes.get(cls.0 as usize) else {
            return;
        };
        let Some(iface_id) = self.resolve_class_handle(iface.0) else {
            return;
        };
        self.container.class_add_interface(cid, iface_id);
    }

    pub fn class_set_source_file(&mut self, cls: ClassHandle, file: StringHandle) {
        let Some(&cid) = self.classes.get(cls.0 as usize) else {
            return;
        };
        let Some(&sid) = self.strings.get(file.0 as usize) else {
            return;
        };
        self.container.class_set_source_file(cid, sid);
    }

    // --- Proto ---

    /// Create a proto (method signature) with type descriptors.
    pub fn create_proto(&mut self, ret_type: Type, args: &[Type]) -> ProtoHandle {
        let bc_ver = self.bc_version();
        let ret_item = TypeItemId::Primitive(
            self.container
                .get_or_create_primitive_type(ret_type.as_raw_u8()),
        );
        let mut params = Vec::with_capacity(args.len());
        for arg in args {
            let pt = self.container.get_or_create_primitive_type(arg.as_raw_u8());
            params.push(TypeItemId::Primitive(pt));
        }
        let proto = self
            .container
            .get_or_create_proto(ret_item, &params, bc_ver);
        let idx = self.protos.len() as u32;
        self.protos.push(proto);
        ProtoHandle(idx)
    }

    /// Create a proto with reference type support.
    pub fn create_proto_ex(
        &mut self,
        ret_type: &Type,
        ret_class: Option<ClassHandle>,
        args: &[Type],
        arg_classes: &[Option<ClassHandle>],
    ) -> ProtoHandle {
        let bc_ver = self.bc_version();
        let Some(ret_item) = self.resolve_type(ret_type.as_raw_u8(), ret_class) else {
            return ProtoHandle(u32::MAX);
        };
        let mut params = Vec::with_capacity(args.len());
        for (ty, cls) in args.iter().zip(arg_classes.iter()) {
            let Some(pt) = self.resolve_type(ty.as_raw_u8(), *cls) else {
                return ProtoHandle(u32::MAX);
            };
            params.push(pt);
        }
        let proto = self
            .container
            .get_or_create_proto(ret_item, &params, bc_ver);
        let idx = self.protos.len() as u32;
        self.protos.push(proto);
        ProtoHandle(idx)
    }

    // --- Methods ---

    /// Add a method to a class with inline code.
    #[expect(
        clippy::too_many_arguments,
        reason = "builder method creation preserves the canonical multi-argument signature"
    )]
    pub fn class_add_method(
        &mut self,
        cls: ClassHandle,
        name: &str,
        proto: ProtoHandle,
        flags: AccessFlags,
        code: &[u8],
        num_vregs: u32,
        num_args: u32,
    ) -> MethodHandle {
        let name_bytes = mutf8_encode_cow(name);
        self.class_add_method_bytes(cls, &name_bytes, proto, flags, code, num_vregs, num_args)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "builder method creation preserves the canonical multi-argument signature"
    )]
    pub(super) fn class_add_method_bytes(
        &mut self,
        cls: ClassHandle,
        mutf8_name: &[u8],
        proto: ProtoHandle,
        flags: AccessFlags,
        code: &[u8],
        num_vregs: u32,
        num_args: u32,
    ) -> MethodHandle {
        let Some(&cid) = self.classes.get(cls.0 as usize) else {
            return MethodHandle(u32::MAX);
        };
        let Some(&pid) = self.protos.get(proto.0 as usize) else {
            return MethodHandle(u32::MAX);
        };
        let name_item = self.container.get_or_create_string(mutf8_name);
        let method_id = self
            .container
            .class_add_method(cid, name_item, pid, flags.bits());

        if !code.is_empty() {
            let code_id = self
                .container
                .create_code(num_vregs, num_args, code.to_vec());
            self.container.methods[method_id.idx()].code = Some(code_id);
        }

        let idx = self.methods.len() as u32;
        self.methods.push(method_id);
        self.method_compile_param_anns.push(Vec::new());
        self.method_runtime_param_anns.push(Vec::new());
        MethodHandle(idx)
    }

    /// Add a foreign method.
    pub fn add_foreign_method(
        &mut self,
        cls: ClassHandle,
        name: &str,
        proto: ProtoHandle,
        flags: AccessFlags,
    ) -> MethodHandle {
        let name_bytes = mutf8_encode_cow(name);
        self.add_foreign_method_bytes(cls, &name_bytes, proto, flags)
    }

    pub(super) fn add_foreign_method_bytes(
        &mut self,
        cls: ClassHandle,
        mutf8_name: &[u8],
        proto: ProtoHandle,
        flags: AccessFlags,
    ) -> MethodHandle {
        let Some(cls_id) = self.resolve_class_handle(cls.0) else {
            return MethodHandle(u32::MAX);
        };
        let Some(&pid) = self.protos.get(proto.0 as usize) else {
            return MethodHandle(u32::MAX);
        };
        let name_item = self.container.get_or_create_string(mutf8_name);
        let fm_id = self
            .container
            .create_foreign_method(cls_id, name_item, pid, flags.bits());
        let idx = self.foreign_methods.len() as u32;
        self.foreign_methods.push(fm_id);
        MethodHandle(idx | FOREIGN_HANDLE_BIT)
    }

    pub fn method_set_source_lang(&mut self, m: MethodHandle, lang: SourceLang) {
        if let Some(&mid) = self.methods.get(m.0 as usize) {
            self.container.method_set_source_lang(mid, lang as u8);
        }
    }

    pub fn method_set_function_kind(&mut self, m: MethodHandle, kind: FunctionKind) {
        self.method_set_function_kind_raw(m, kind as u8);
    }

    pub(crate) fn method_set_function_kind_raw(&mut self, m: MethodHandle, raw_kind: u8) {
        if let Some(&mid) = self.methods.get(m.0 as usize) {
            self.container.method_set_function_kind(mid, raw_kind);
        }
    }

    pub fn method_set_debug_info(&mut self, m: MethodHandle, debug: DebugInfoHandle) {
        let Some(&mid) = self.methods.get(m.0 as usize) else {
            return;
        };
        let Some(&did) = self.debug_infos.get(debug.0 as usize) else {
            return;
        };
        self.container.methods[mid.idx()].debug_info = Some(did);
    }

    pub fn method_set_code(&mut self, m: MethodHandle, code: CodeHandle) {
        let Some(&mid) = self.methods.get(m.0 as usize) else {
            return;
        };
        let code_idx = code.0 as usize;
        let Some(&cid) = self.code_items.get(code_idx) else {
            return;
        };
        self.container.methods[mid.idx()].code = Some(cid);
        self.code_owners[code_idx] = Some(mid);

        let pending = std::mem::take(&mut self.pending_try_blocks_by_code[code_idx]);
        for tb in pending {
            let mut catches = Vec::with_capacity(tb.catches.len());
            for cb in tb.catches {
                let resolved_cls = cb.type_class.and_then(|h| self.resolve_class_handle(h.0));
                if let Some(c) = resolved_cls {
                    self.container.method_add_index_dep(mid, c.as_indexed());
                }
                catches.push(CatchBlockData {
                    owner_method: mid,
                    type_class: resolved_cls,
                    handler_pc: cb.handler_pc,
                    code_size: cb.code_size,
                });
            }
            self.container.codes[cid.idx()]
                .try_blocks
                .push(TryBlockData {
                    start_pc: tb.start_pc,
                    length: tb.length,
                    catches,
                });
        }
    }

    pub fn method_add_param(&mut self, m: MethodHandle, ty: Type) -> ParamHandle {
        let m_idx = m.0 as usize;
        let Some(&mid) = self.methods.get(m_idx) else {
            return ParamHandle(u32::MAX);
        };
        let _ = self.container.get_or_create_primitive_type(ty.as_raw_u8());
        let param_idx = self.container.methods[mid.idx()].num_params;
        self.container.methods[mid.idx()].num_params = param_idx + 1;
        self.method_compile_param_anns[m_idx].push(Vec::new());
        self.method_runtime_param_anns[m_idx].push(Vec::new());
        ParamHandle(param_idx)
    }

    /// Add a typed parameter with reference-type support.
    pub fn method_add_param_ex(
        &mut self,
        m: MethodHandle,
        ty: Type,
        class: Option<ClassHandle>,
    ) -> ParamHandle {
        let m_idx = m.0 as usize;
        let Some(&mid) = self.methods.get(m_idx) else {
            return ParamHandle(u32::MAX);
        };
        if self.resolve_type(ty.as_raw_u8(), class).is_none() {
            return ParamHandle(u32::MAX);
        }
        let param_idx = self.container.methods[mid.idx()].num_params;
        self.container.methods[mid.idx()].num_params = param_idx + 1;
        self.method_compile_param_anns[m_idx].push(Vec::new());
        self.method_runtime_param_anns[m_idx].push(Vec::new());
        ParamHandle(param_idx)
    }

    /// Seal staged param annotations into a `ParamAnnotationsItem`
    /// (`is_runtime`: `false` = compile-time `PARAM_ANNOTATION`, `true` =
    /// runtime `RUNTIME_PARAM_ANNOTATION`).
    pub fn method_seal_param_annotations(
        &mut self,
        m: MethodHandle,
        is_runtime: bool,
    ) -> Result<(), Error> {
        let m_idx = m.0 as usize;
        let Some(&mid) = self.methods.get(m_idx) else {
            return Err(Error::Malformed {
                field: "param_annotations",
                context: format!(
                    "invalid method handle {} when sealing param annotations",
                    m.0
                ),
            });
        };
        let num_params = self.container.methods[mid.idx()].num_params as usize;
        let staged = if is_runtime {
            &self.method_runtime_param_anns[m_idx]
        } else {
            &self.method_compile_param_anns[m_idx]
        };
        let mut snap = Vec::with_capacity(num_params);
        for i in 0..num_params {
            snap.push(staged.get(i).cloned().unwrap_or_default());
        }
        self.container
            .create_param_annotations(mid, snap, is_runtime);
        Ok(())
    }

    // --- Fields ---

    /// Add a field to a class.
    pub fn class_add_field(
        &mut self,
        cls: ClassHandle,
        name: &str,
        ty: Type,
        flags: AccessFlags,
    ) -> FieldHandle {
        let name_bytes = mutf8_encode_cow(name);
        self.class_add_field_bytes(cls, &name_bytes, ty, flags)
    }

    pub(super) fn class_add_field_bytes(
        &mut self,
        cls: ClassHandle,
        mutf8_name: &[u8],
        ty: Type,
        flags: AccessFlags,
    ) -> FieldHandle {
        let Some(&cid) = self.classes.get(cls.0 as usize) else {
            return FieldHandle(u32::MAX);
        };
        let name_item = self.container.get_or_create_string(mutf8_name);
        let type_item =
            TypeItemId::Primitive(self.container.get_or_create_primitive_type(ty.as_raw_u8()));
        let fid = self
            .container
            .class_add_field(cid, name_item, type_item, flags.bits());
        let idx = self.fields.len() as u32;
        self.fields.push(fid);
        FieldHandle(idx)
    }

    /// Add a field with a reference type.
    pub fn class_add_field_ex(
        &mut self,
        cls: ClassHandle,
        name: &str,
        ty: Type,
        ref_class: ClassHandle,
        flags: AccessFlags,
    ) -> FieldHandle {
        let name_bytes = mutf8_encode_cow(name);
        self.class_add_field_ex_bytes(cls, &name_bytes, ty, ref_class, flags)
    }

    pub(super) fn class_add_field_ex_bytes(
        &mut self,
        cls: ClassHandle,
        mutf8_name: &[u8],
        ty: Type,
        ref_class: ClassHandle,
        flags: AccessFlags,
    ) -> FieldHandle {
        let Some(&cid) = self.classes.get(cls.0 as usize) else {
            return FieldHandle(u32::MAX);
        };
        let name_item = self.container.get_or_create_string(mutf8_name);
        let Some(type_item) = self.resolve_type(ty.as_raw_u8(), Some(ref_class)) else {
            return FieldHandle(u32::MAX);
        };
        let fid = self
            .container
            .class_add_field(cid, name_item, type_item, flags.bits());
        let idx = self.fields.len() as u32;
        self.fields.push(fid);
        FieldHandle(idx)
    }

    /// Add a foreign field.
    pub fn add_foreign_field(&mut self, cls: ClassHandle, name: &str, ty: Type) -> FieldHandle {
        let name_bytes = mutf8_encode_cow(name);
        self.add_foreign_field_bytes(cls, &name_bytes, ty)
    }

    pub(super) fn add_foreign_field_bytes(
        &mut self,
        cls: ClassHandle,
        mutf8_name: &[u8],
        ty: Type,
    ) -> FieldHandle {
        let Some(cls_id) = self.resolve_class_handle(cls.0) else {
            return FieldHandle(u32::MAX);
        };
        let name_item = self.container.get_or_create_string(mutf8_name);
        let type_item =
            TypeItemId::Primitive(self.container.get_or_create_primitive_type(ty.as_raw_u8()));
        let ff_id = self
            .container
            .create_foreign_field(cls_id, name_item, type_item);
        let idx = self.foreign_fields.len() as u32;
        self.foreign_fields.push(ff_id);
        FieldHandle(idx | FOREIGN_HANDLE_BIT)
    }

    pub fn field_set_value_i32(&mut self, f: FieldHandle, value: i32) {
        if let Some(&fid) = self.fields.get(f.0 as usize) {
            let sid = self
                .container
                .create_scalar_value(ScalarValueKind::Integer(value as u32));
            self.container.field_set_value(fid, ValueRef::Scalar(sid));
        }
    }

    pub fn field_set_value_i64(&mut self, f: FieldHandle, value: i64) {
        if let Some(&fid) = self.fields.get(f.0 as usize) {
            let sid = self
                .container
                .create_scalar_value(ScalarValueKind::Long(value as u64));
            self.container.field_set_value(fid, ValueRef::Scalar(sid));
        }
    }

    pub fn field_set_value_f32(&mut self, f: FieldHandle, value: f32) {
        if let Some(&fid) = self.fields.get(f.0 as usize) {
            let sid = self
                .container
                .create_scalar_value(ScalarValueKind::Float(value.to_bits()));
            self.container.field_set_value(fid, ValueRef::Scalar(sid));
        }
    }

    pub fn field_set_value_f64(&mut self, f: FieldHandle, value: f64) {
        if let Some(&fid) = self.fields.get(f.0 as usize) {
            let sid = self
                .container
                .create_scalar_value(ScalarValueKind::Double(value.to_bits()));
            self.container.field_set_value(fid, ValueRef::Scalar(sid));
        }
    }

    /// Set a field's initial value to a literal-array item reference.
    pub fn field_set_value_literalarray(
        &mut self,
        f: FieldHandle,
        la: LiteralArrayHandle,
    ) -> Result<(), Error> {
        let Some(&fid) = self.fields.get(f.0 as usize) else {
            return Err(Error::ModuleData(
                "field_set_value_literalarray: invalid field or literal-array handle".into(),
            ));
        };
        let Some(&lid) = self.literal_arrays.get(la.0 as usize) else {
            return Err(Error::ModuleData(
                "field_set_value_literalarray: invalid field or literal-array handle".into(),
            ));
        };
        let sid = self
            .container
            .get_or_create_id_value(EntityItemRef::LiteralArray(lid));
        self.container.field_set_value(fid, ValueRef::Scalar(sid));
        Ok(())
    }

    /// Set a field's initial value to a string item reference.
    pub fn field_set_value_string(&mut self, f: FieldHandle, s: StringHandle) -> Result<(), Error> {
        let Some(&fid) = self.fields.get(f.0 as usize) else {
            return Err(Error::ModuleData(
                "field_set_value_string: invalid field or string handle".into(),
            ));
        };
        let Some(&str_id) = self.strings.get(s.0 as usize) else {
            return Err(Error::ModuleData(
                "field_set_value_string: invalid field or string handle".into(),
            ));
        };
        let sid = self
            .container
            .get_or_create_id_value(EntityItemRef::String(str_id));
        self.container.field_set_value(fid, ValueRef::Scalar(sid));
        Ok(())
    }

    // --- Code ---

    /// Create a standalone code item.
    pub fn create_code(&mut self, insns: &[u8], num_vregs: u32, num_args: u32) -> CodeHandle {
        let cid = self
            .container
            .create_code(num_vregs, num_args, insns.to_vec());
        let idx = self.code_items.len() as u32;
        self.code_items.push(cid);
        self.code_owners.push(None);
        self.pending_try_blocks_by_code.push(Vec::new());
        CodeHandle(idx)
    }

    /// Add a try-catch block to a code item.
    pub fn code_add_try_block(
        &mut self,
        code: CodeHandle,
        start_pc: u32,
        length: u32,
        catches: &[CatchBlockDef],
    ) {
        let code_idx = code.0 as usize;
        let Some(&cid) = self.code_items.get(code_idx) else {
            return;
        };
        let Some(owner_mid) = self.code_owners[code_idx] else {
            let pending_catches = catches
                .iter()
                .map(|c| PendingCatch {
                    type_class: c.type_class,
                    handler_pc: c.handler_pc,
                    code_size: c.code_size,
                })
                .collect();
            self.pending_try_blocks_by_code[code_idx].push(PendingTryBlock {
                start_pc,
                length,
                catches: pending_catches,
            });
            return;
        };

        let mut catch_blocks = Vec::with_capacity(catches.len());
        for c in catches {
            let resolved_cls = c.type_class.and_then(|h| self.resolve_class_handle(h.0));
            if let Some(cls) = resolved_cls {
                self.container
                    .method_add_index_dep(owner_mid, cls.as_indexed());
            }
            catch_blocks.push(CatchBlockData {
                owner_method: owner_mid,
                type_class: resolved_cls,
                handler_pc: c.handler_pc,
                code_size: c.code_size,
            });
        }
        self.container.codes[cid.idx()]
            .try_blocks
            .push(TryBlockData {
                start_pc,
                length,
                catches: catch_blocks,
            });
    }

    // --- Literal arrays ---

    /// Create a literal array with the given ID string.
    pub fn add_literal_array(&mut self, id: &str) -> LiteralArrayHandle {
        let id_bytes = mutf8_encode_cow(id);
        let lid = self.container.get_or_create_literal_array(&id_bytes);
        let idx = self.literal_arrays.len() as u32;
        self.literal_arrays.push(lid);
        self.literal_items_staging.push(Vec::new());
        LiteralArrayHandle(idx)
    }

    /// Append a raw one-byte item.
    pub fn literal_array_add_u8(&mut self, la: LiteralArrayHandle, val: u8) {
        if let Some(st) = self.literal_items_staging.get_mut(la.0 as usize) {
            st.push(LiteralItemData::B1(val));
        }
    }

    /// Append a raw two-byte item.
    pub fn literal_array_add_u16(&mut self, la: LiteralArrayHandle, val: u16) {
        if let Some(st) = self.literal_items_staging.get_mut(la.0 as usize) {
            st.push(LiteralItemData::B2(val));
        }
    }

    /// Append a raw four-byte item.
    pub fn literal_array_add_u32(&mut self, la: LiteralArrayHandle, val: u32) {
        if let Some(st) = self.literal_items_staging.get_mut(la.0 as usize) {
            st.push(LiteralItemData::B4(val));
        }
    }

    /// Append a raw eight-byte item.
    pub fn literal_array_add_u64(&mut self, la: LiteralArrayHandle, val: u64) {
        if let Some(st) = self.literal_items_staging.get_mut(la.0 as usize) {
            st.push(LiteralItemData::B8(val));
        }
    }

    /// Append a complete `BOOL` literal (`[tag][value]` pair).
    pub fn literal_array_add_bool(&mut self, la: LiteralArrayHandle, val: bool) {
        self.literal_array_add_u8(la, LiteralTag::Bool as u8);
        self.literal_array_add_raw_bool(la, val);
    }

    /// Append a complete `INTEGER` literal (`[tag][value]` pair).
    pub fn literal_array_add_integer(&mut self, la: LiteralArrayHandle, val: u32) {
        self.literal_array_add_u8(la, LiteralTag::Integer as u8);
        self.literal_array_add_u32(la, val);
    }

    /// Append a complete `METHODAFFILIATE` literal (`[tag][value]` pair).
    pub fn literal_array_add_method_affiliate(&mut self, la: LiteralArrayHandle, val: u16) {
        self.literal_array_add_u8(la, LiteralTag::MethodAffiliate as u8);
        self.literal_array_add_u16(la, val);
    }

    /// Append a complete `STRING` literal (`[tag][value]` pair).
    pub fn literal_array_add_string(&mut self, la: LiteralArrayHandle, s: StringHandle) {
        self.literal_array_add_u8(la, LiteralTag::String as u8);
        self.literal_array_add_raw_string(la, s);
    }

    /// Append a complete `METHOD` literal (`[tag][value]` pair).
    pub fn literal_array_add_method(&mut self, la: LiteralArrayHandle, m: MethodHandle) {
        self.literal_array_add_u8(la, LiteralTag::Method as u8);
        self.literal_array_add_raw_method(la, m);
    }

    /// Append a complete `LITERALARRAY` literal (`[tag][value]` pair).
    pub fn literal_array_add_literalarray(
        &mut self,
        la: LiteralArrayHandle,
        ref_la: LiteralArrayHandle,
    ) {
        self.literal_array_add_u8(la, LiteralTag::LiteralArray as u8);
        self.literal_array_add_raw_literalarray(la, ref_la);
    }

    pub(crate) fn literal_array_add_raw_bool(&mut self, la: LiteralArrayHandle, val: bool) {
        if let Some(st) = self.literal_items_staging.get_mut(la.0 as usize) {
            st.push(LiteralItemData::B1(u8::from(val)));
        }
    }

    pub(crate) fn literal_array_add_raw_string(&mut self, la: LiteralArrayHandle, s: StringHandle) {
        let Some(&sid) = self.strings.get(s.0 as usize) else {
            return;
        };
        if let Some(st) = self.literal_items_staging.get_mut(la.0 as usize) {
            st.push(LiteralItemData::String(sid));
        }
    }

    pub(crate) fn literal_array_add_raw_method(&mut self, la: LiteralArrayHandle, m: MethodHandle) {
        let Some(&mid) = self.methods.get(m.0 as usize) else {
            return;
        };
        if let Some(st) = self.literal_items_staging.get_mut(la.0 as usize) {
            st.push(LiteralItemData::Method(mid));
        }
    }

    pub(crate) fn literal_array_add_raw_literalarray(
        &mut self,
        la: LiteralArrayHandle,
        ref_la: LiteralArrayHandle,
    ) {
        let Some(&ref_lid) = self.literal_arrays.get(ref_la.0 as usize) else {
            return;
        };
        if let Some(st) = self.literal_items_staging.get_mut(la.0 as usize) {
            st.push(LiteralItemData::LiteralArray(ref_lid));
        }
    }

    /// Stage a complete module-record blob (untagged `ModuleDataAccessor` layout)
    /// into a literal array created by [`Self::add_literal_array`].
    pub fn literal_array_add_module_data(
        &mut self,
        la: LiteralArrayHandle,
        requests: &[StringHandle],
        records: &[ModuleRecordDef],
    ) -> Result<(), Error> {
        let reject = || {
            Error::ModuleData(format!(
                "module-record blob staging rejected ({} records)",
                records.len()
            ))
        };
        if (la.0 as usize) >= self.literal_items_staging.len() {
            return Err(reject());
        }

        let mut req_ids = Vec::with_capacity(requests.len());
        for &req in requests {
            let sid = *self.strings.get(req.0 as usize).ok_or_else(reject)?;
            req_ids.push(sid);
        }

        let str_of = |h: StringHandle| -> Result<StringItemId, Error> {
            self.strings.get(h.0 as usize).copied().ok_or_else(reject)
        };

        let mut regular_imports = Vec::new();
        let mut namespace_imports = Vec::new();
        let mut local_exports = Vec::new();
        let mut indirect_exports = Vec::new();
        let mut star_exports = Vec::new();

        for &rec in records {
            match rec {
                ModuleRecordDef::RegularImport {
                    local_name,
                    import_name,
                    module_request_idx,
                } => {
                    regular_imports.push((
                        str_of(local_name)?,
                        str_of(import_name)?,
                        module_request_idx,
                    ));
                }
                ModuleRecordDef::NamespaceImport {
                    local_name,
                    module_request_idx,
                } => {
                    namespace_imports.push((str_of(local_name)?, module_request_idx));
                }
                ModuleRecordDef::LocalExport {
                    local_name,
                    export_name,
                } => {
                    local_exports.push((str_of(local_name)?, str_of(export_name)?));
                }
                ModuleRecordDef::IndirectExport {
                    export_name,
                    import_name,
                    module_request_idx,
                } => {
                    indirect_exports.push((
                        str_of(export_name)?,
                        str_of(import_name)?,
                        module_request_idx,
                    ));
                }
                ModuleRecordDef::StarExport { module_request_idx } => {
                    star_exports.push(module_request_idx);
                }
            }
        }

        let staging = &mut self.literal_items_staging[la.0 as usize];
        staging.push(LiteralItemData::B4(req_ids.len() as u32));
        for sid in req_ids {
            staging.push(LiteralItemData::String(sid));
        }

        staging.push(LiteralItemData::B4(regular_imports.len() as u32));
        for (local, import, idx) in regular_imports {
            staging.push(LiteralItemData::String(local));
            staging.push(LiteralItemData::String(import));
            staging.push(LiteralItemData::B2(idx));
        }

        staging.push(LiteralItemData::B4(namespace_imports.len() as u32));
        for (local, idx) in namespace_imports {
            staging.push(LiteralItemData::String(local));
            staging.push(LiteralItemData::B2(idx));
        }

        staging.push(LiteralItemData::B4(local_exports.len() as u32));
        for (local, export) in local_exports {
            staging.push(LiteralItemData::String(local));
            staging.push(LiteralItemData::String(export));
        }

        staging.push(LiteralItemData::B4(indirect_exports.len() as u32));
        for (export, import, idx) in indirect_exports {
            staging.push(LiteralItemData::String(export));
            staging.push(LiteralItemData::String(import));
            staging.push(LiteralItemData::B2(idx));
        }

        staging.push(LiteralItemData::B4(star_exports.len() as u32));
        for idx in star_exports {
            staging.push(LiteralItemData::B2(idx));
        }

        Ok(())
    }

    /// Stage an untagged module-request-phase blob (`ModuleLazyImportFlagAccessor`).
    pub fn literal_array_add_module_request_phase(
        &mut self,
        la: LiteralArrayHandle,
        flags: &[u8],
    ) -> Result<(), Error> {
        let Some(staging) = self.literal_items_staging.get_mut(la.0 as usize) else {
            return Err(Error::ModuleData(format!(
                "module-request-phase blob staging rejected ({} flags)",
                flags.len()
            )));
        };
        for &flag in flags {
            staging.push(LiteralItemData::B1(flag));
        }
        Ok(())
    }

    // --- MethodHandle items ---

    /// Create a method handle item (`0..=3` = field ops, `4..=8` = method ops).
    pub fn create_method_handle(
        &mut self,
        handle_type: u8,
        entity_handle: u32,
    ) -> MethodHandleItemHandle {
        let entity = if handle_type <= sys::MethodHandleType_GET_INSTANCE {
            if (entity_handle & FOREIGN_HANDLE_BIT) != 0 {
                let idx = (entity_handle & FOREIGN_HANDLE_MASK) as usize;
                self.foreign_fields
                    .get(idx)
                    .copied()
                    .map(EntityItemRef::ForeignField)
            } else {
                self.fields
                    .get(entity_handle as usize)
                    .copied()
                    .map(EntityItemRef::Field)
            }
        } else if (entity_handle & FOREIGN_HANDLE_BIT) != 0 {
            let idx = (entity_handle & FOREIGN_HANDLE_MASK) as usize;
            self.foreign_methods
                .get(idx)
                .copied()
                .map(EntityItemRef::ForeignMethod)
        } else {
            self.methods
                .get(entity_handle as usize)
                .copied()
                .map(EntityItemRef::Method)
        };
        let Some(entity_ref) = entity else {
            return MethodHandleItemHandle(u32::MAX);
        };
        let id = self.container.create_method_handle(handle_type, entity_ref);
        let idx = self.method_handle_items.len() as u32;
        self.method_handle_items.push(id);
        MethodHandleItemHandle(idx)
    }

    // --- Debug info ---

    /// Create a line number program.
    pub fn create_lnp(&mut self) -> LnpHandle {
        let id = self.container.create_lnp();
        let idx = self.lnps.len() as u32;
        self.lnps.push(id);
        LnpHandle(idx)
    }

    pub fn lnp_emit_end(&mut self, lnp: LnpHandle) {
        if let Some(&lid) = self.lnps.get(lnp.0 as usize) {
            self.lnp_staging.push(StagedLnpOp::End { lnp: lid });
        }
    }

    pub fn lnp_emit_advance_pc(&mut self, lnp: LnpHandle, debug: DebugInfoHandle, value: u32) {
        let (Some(&lid), Some(&did)) = (
            self.lnps.get(lnp.0 as usize),
            self.debug_infos.get(debug.0 as usize),
        ) else {
            return;
        };
        self.lnp_staging.push(StagedLnpOp::AdvancePc {
            lnp: lid,
            debug: did,
            value,
        });
    }

    pub fn lnp_emit_advance_line(&mut self, lnp: LnpHandle, debug: DebugInfoHandle, value: i32) {
        let (Some(&lid), Some(&did)) = (
            self.lnps.get(lnp.0 as usize),
            self.debug_infos.get(debug.0 as usize),
        ) else {
            return;
        };
        self.lnp_staging.push(StagedLnpOp::AdvanceLine {
            lnp: lid,
            debug: did,
            value,
        });
    }

    /// Emit a DWARF special opcode (with `ADVANCE_PC` + `ADVANCE_LINE` +
    /// `EmitSpecialOpcode(0, 0)` fallback when out of compact range).
    pub fn lnp_emit_special_opcode(
        &mut self,
        lnp: LnpHandle,
        debug: DebugInfoHandle,
        pc_inc: u32,
        line_inc: i32,
    ) {
        let (Some(&lid), Some(&did)) = (
            self.lnps.get(lnp.0 as usize),
            self.debug_infos.get(debug.0 as usize),
        ) else {
            return;
        };
        self.lnp_staging.push(StagedLnpOp::Special {
            lnp: lid,
            debug: did,
            pc_inc,
            line_inc,
        });
    }

    pub fn lnp_emit_column(
        &mut self,
        lnp: LnpHandle,
        debug: DebugInfoHandle,
        pc_inc: u32,
        column: u32,
    ) {
        let (Some(&lid), Some(&did)) = (
            self.lnps.get(lnp.0 as usize),
            self.debug_infos.get(debug.0 as usize),
        ) else {
            return;
        };
        self.lnp_staging.push(StagedLnpOp::Column {
            lnp: lid,
            debug: did,
            pc_inc,
            column,
        });
    }

    pub fn lnp_emit_start_local(
        &mut self,
        lnp: LnpHandle,
        debug: DebugInfoHandle,
        reg: i32,
        name: StringHandle,
        type_handle: StringHandle,
    ) {
        let (Some(&lid), Some(&did), Some(&nid), Some(&tid)) = (
            self.lnps.get(lnp.0 as usize),
            self.debug_infos.get(debug.0 as usize),
            self.strings.get(name.0 as usize),
            self.strings.get(type_handle.0 as usize),
        ) else {
            return;
        };
        self.lnp_staging.push(StagedLnpOp::StartLocal {
            lnp: lid,
            debug: did,
            reg,
            name: nid,
            ty: tid,
            sig: None,
        });
    }

    pub fn lnp_emit_start_local_extended(
        &mut self,
        lnp: LnpHandle,
        debug: DebugInfoHandle,
        reg: i32,
        name: StringHandle,
        type_handle: StringHandle,
        type_sig: StringHandle,
    ) {
        let (Some(&lid), Some(&did), Some(&nid), Some(&tid)) = (
            self.lnps.get(lnp.0 as usize),
            self.debug_infos.get(debug.0 as usize),
            self.strings.get(name.0 as usize),
            self.strings.get(type_handle.0 as usize),
        ) else {
            return;
        };
        let sig = self.strings.get(type_sig.0 as usize).copied();
        self.lnp_staging.push(StagedLnpOp::StartLocal {
            lnp: lid,
            debug: did,
            reg,
            name: nid,
            ty: tid,
            sig,
        });
    }

    pub fn lnp_emit_end_local(&mut self, lnp: LnpHandle, reg: i32) {
        if let Some(&lid) = self.lnps.get(lnp.0 as usize) {
            self.lnp_staging
                .push(StagedLnpOp::EndLocal { lnp: lid, reg });
        }
    }

    pub fn lnp_emit_set_file(
        &mut self,
        lnp: LnpHandle,
        debug: DebugInfoHandle,
        source_file: StringHandle,
    ) {
        let (Some(&lid), Some(&did), Some(&sf)) = (
            self.lnps.get(lnp.0 as usize),
            self.debug_infos.get(debug.0 as usize),
            self.strings.get(source_file.0 as usize),
        ) else {
            return;
        };
        self.lnp_staging.push(StagedLnpOp::SetFile {
            lnp: lid,
            debug: did,
            file: sf,
        });
    }

    pub fn lnp_emit_set_source_code(
        &mut self,
        lnp: LnpHandle,
        debug: DebugInfoHandle,
        source_code: StringHandle,
    ) {
        let (Some(&lid), Some(&did), Some(&sc)) = (
            self.lnps.get(lnp.0 as usize),
            self.debug_infos.get(debug.0 as usize),
            self.strings.get(source_code.0 as usize),
        ) else {
            return;
        };
        self.lnp_staging.push(StagedLnpOp::SetSourceCode {
            lnp: lid,
            debug: did,
            code: sc,
        });
    }

    /// Create a debug info item.
    pub fn create_debug_info(&mut self, lnp: LnpHandle, line_number: u32) -> DebugInfoHandle {
        let Some(&lid) = self.lnps.get(lnp.0 as usize) else {
            return DebugInfoHandle(u32::MAX);
        };
        let did = self.container.create_debug_info(lid, line_number);
        let idx = self.debug_infos.len() as u32;
        self.debug_infos.push(did);
        DebugInfoHandle(idx)
    }

    /// Add a parameter name to a debug info item.
    pub fn debug_add_param(&mut self, debug: DebugInfoHandle, name: StringHandle) {
        let (Some(&did), Some(&sid)) = (
            self.debug_infos.get(debug.0 as usize),
            self.strings.get(name.0 as usize),
        ) else {
            return;
        };
        self.container.debug_infos[did.idx()].parameters.push(sid);
    }

    // --- Annotations ---

    fn resolve_entity_by_tag(&self, tag: u8, handle: u32) -> Option<EntityItemRef> {
        match tag {
            b'C' | b'V' => self
                .strings
                .get(handle as usize)
                .copied()
                .map(EntityItemRef::String),
            b'D' | b'W' => self.resolve_class_handle(handle).map(EntityItemRef::Class),
            b'E' | b'X' => {
                if (handle & FOREIGN_HANDLE_BIT) != 0 {
                    let idx = (handle & FOREIGN_HANDLE_MASK) as usize;
                    self.foreign_methods
                        .get(idx)
                        .copied()
                        .map(EntityItemRef::ForeignMethod)
                } else {
                    self.methods
                        .get(handle as usize)
                        .copied()
                        .map(EntityItemRef::Method)
                }
            }
            b'F' | b'Y' => {
                if (handle & FOREIGN_HANDLE_BIT) != 0 {
                    let idx = (handle & FOREIGN_HANDLE_MASK) as usize;
                    self.foreign_fields
                        .get(idx)
                        .copied()
                        .map(EntityItemRef::ForeignField)
                } else {
                    self.fields
                        .get(handle as usize)
                        .copied()
                        .map(EntityItemRef::Field)
                }
            }
            b'G' | b'Z' => self
                .annotations
                .get(handle as usize)
                .copied()
                .map(EntityItemRef::Annotation),
            b'J' | b'@' => self
                .method_handle_items
                .get(handle as usize)
                .copied()
                .map(EntityItemRef::MethodHandle),
            b'#' => self
                .literal_arrays
                .get(handle as usize)
                .copied()
                .map(EntityItemRef::LiteralArray),
            _ => None,
        }
    }

    /// Create an annotation with simple elements.
    pub fn create_annotation(
        &mut self,
        cls: ClassHandle,
        elements: &[AnnotationElemDef],
    ) -> AnnotationHandle {
        let Some(cls_id) = self.resolve_class_handle(cls.0) else {
            return AnnotationHandle(u32::MAX);
        };
        let mut entries = Vec::with_capacity(elements.len());
        for e in elements {
            let name = self.strings.get(e.name.0 as usize).copied();
            let val = self
                .container
                .create_scalar_value(ScalarValueKind::Integer(e.value));
            entries.push(AnnotationElemEntry {
                name,
                value: ValueRef::Scalar(val),
                tag: e.tag,
            });
        }
        let aid = self.container.create_annotation(cls_id, entries);
        let idx = self.annotations.len() as u32;
        self.annotations.push(aid);
        AnnotationHandle(idx)
    }

    /// Create an annotation with extended elements (array and 64-bit support).
    pub fn create_annotation_ex(
        &mut self,
        cls: ClassHandle,
        elements: &[AnnotationElemDefEx],
    ) -> AnnotationHandle {
        let Some(cls_id) = self.resolve_class_handle(cls.0) else {
            return AnnotationHandle(u32::MAX);
        };
        let mut entries = Vec::with_capacity(elements.len());
        for e in elements {
            let name = self.strings.get(e.name.0 as usize).copied();
            let value = match &e.value {
                AnnotationElemValue::Scalar(v) => ValueRef::Scalar(
                    self.container
                        .create_scalar_value(ScalarValueKind::Integer(*v)),
                ),
                AnnotationElemValue::Scalar64(v) => {
                    let kind = if e.tag == b'B' {
                        ScalarValueKind::Double(*v)
                    } else {
                        ScalarValueKind::Long(*v)
                    };
                    ValueRef::Scalar(self.container.create_scalar_value(kind))
                }
                AnnotationElemValue::Array(arr) => {
                    let items: Vec<ScalarValueKind> = arr
                        .iter()
                        .map(|&x| scalar_kind_from_array_elem(e.tag, u64::from(x)))
                        .collect();
                    let comp = component_type_from_tag(e.tag);
                    ValueRef::Array(self.container.create_array_value(comp, items))
                }
                AnnotationElemValue::Array64(arr) => {
                    let items: Vec<ScalarValueKind> = arr
                        .iter()
                        .map(|&raw| scalar_kind_from_array_elem(e.tag, raw))
                        .collect();
                    let comp = component_type_from_tag(e.tag);
                    ValueRef::Array(self.container.create_array_value(comp, items))
                }
                AnnotationElemValue::EntityRef(h) => {
                    let kind = match self.resolve_entity_by_tag(e.tag, *h) {
                        Some(entity) => ScalarValueKind::Id(entity),
                        None => ScalarValueKind::Integer(*h),
                    };
                    ValueRef::Scalar(self.container.create_scalar_value(kind))
                }
                AnnotationElemValue::EntityArray(arr) => {
                    let items: Vec<ScalarValueKind> = arr
                        .iter()
                        .map(|&raw_h| match self.resolve_entity_by_tag(e.tag, raw_h) {
                            Some(entity) => ScalarValueKind::Id(entity),
                            None => ScalarValueKind::Integer(raw_h),
                        })
                        .collect();
                    let comp = component_type_from_tag(e.tag);
                    ValueRef::Array(self.container.create_array_value(comp, items))
                }
            };
            entries.push(AnnotationElemEntry {
                name,
                value,
                tag: e.tag,
            });
        }
        let aid = self.container.create_annotation(cls_id, entries);
        let idx = self.annotations.len() as u32;
        self.annotations.push(aid);
        AnnotationHandle(idx)
    }

    // Annotation attachment helpers (runtime/type buckets fold into unified
    // `ANNOTATION` list per upstream `ItemContainer`).

    /// Attach an annotation to a class (`ClassTag::ANNOTATION`).
    pub fn class_add_annotation(&mut self, cls: ClassHandle, ann: AnnotationHandle) {
        if let (Some(&cid), Some(&aid)) = (
            self.classes.get(cls.0 as usize),
            self.annotations.get(ann.0 as usize),
        ) {
            self.container.class_add_annotation(cid, aid);
        }
    }
    /// Attach a runtime annotation to a class (folded into `ClassItem::AddAnnotation`).
    pub fn class_add_runtime_annotation(&mut self, cls: ClassHandle, ann: AnnotationHandle) {
        self.class_add_annotation(cls, ann);
    }
    /// Attach a type annotation to a class (folded into `ClassItem::AddAnnotation`).
    pub fn class_add_type_annotation(&mut self, cls: ClassHandle, ann: AnnotationHandle) {
        self.class_add_annotation(cls, ann);
    }
    /// Attach a runtime type annotation to a class (folded into `ClassItem::AddAnnotation`).
    pub fn class_add_runtime_type_annotation(&mut self, cls: ClassHandle, ann: AnnotationHandle) {
        self.class_add_annotation(cls, ann);
    }

    /// Attach an annotation to a method (`MethodTag::ANNOTATION`).
    pub fn method_add_annotation(&mut self, m: MethodHandle, ann: AnnotationHandle) {
        if let (Some(&mid), Some(&aid)) = (
            self.methods.get(m.0 as usize),
            self.annotations.get(ann.0 as usize),
        ) {
            self.container.method_add_annotation(mid, aid);
        }
    }
    /// Attach a runtime annotation to a method (folded into `MethodItem::AddAnnotation`).
    pub fn method_add_runtime_annotation(&mut self, m: MethodHandle, ann: AnnotationHandle) {
        self.method_add_annotation(m, ann);
    }
    /// Attach a type annotation to a method (folded into `MethodItem::AddAnnotation`).
    pub fn method_add_type_annotation(&mut self, m: MethodHandle, ann: AnnotationHandle) {
        self.method_add_annotation(m, ann);
    }
    /// Attach a runtime type annotation to a method (folded into `MethodItem::AddAnnotation`).
    pub fn method_add_runtime_type_annotation(&mut self, m: MethodHandle, ann: AnnotationHandle) {
        self.method_add_annotation(m, ann);
    }

    /// Stage an annotation on a method parameter; call
    /// [`Self::method_seal_param_annotations`] to emit the table.
    pub fn method_param_add_annotation(
        &mut self,
        m: MethodHandle,
        param: ParamHandle,
        ann: AnnotationHandle,
    ) {
        let Some(&aid) = self.annotations.get(ann.0 as usize) else {
            return;
        };
        if let Some(bucket) = self
            .method_compile_param_anns
            .get_mut(m.0 as usize)
            .and_then(|b| b.get_mut(param.0 as usize))
        {
            bucket.push(aid);
        }
    }
    /// Stage a runtime parameter annotation.
    pub fn method_param_add_runtime_annotation(
        &mut self,
        m: MethodHandle,
        param: ParamHandle,
        ann: AnnotationHandle,
    ) {
        let Some(&aid) = self.annotations.get(ann.0 as usize) else {
            return;
        };
        if let Some(bucket) = self
            .method_runtime_param_anns
            .get_mut(m.0 as usize)
            .and_then(|b| b.get_mut(param.0 as usize))
        {
            bucket.push(aid);
        }
    }
    /// Stage a type parameter annotation (compile-time bucket).
    pub fn method_param_add_type_annotation(
        &mut self,
        m: MethodHandle,
        param: ParamHandle,
        ann: AnnotationHandle,
    ) {
        self.method_param_add_annotation(m, param, ann);
    }
    /// Stage a runtime type parameter annotation (runtime bucket).
    pub fn method_param_add_runtime_type_annotation(
        &mut self,
        m: MethodHandle,
        param: ParamHandle,
        ann: AnnotationHandle,
    ) {
        self.method_param_add_runtime_annotation(m, param, ann);
    }

    /// Attach an annotation to a field (`FieldTag::ANNOTATION`).
    pub fn field_add_annotation(&mut self, f: FieldHandle, ann: AnnotationHandle) {
        if let (Some(&fid), Some(&aid)) = (
            self.fields.get(f.0 as usize),
            self.annotations.get(ann.0 as usize),
        ) {
            self.container.field_add_annotation(fid, aid);
        }
    }
    /// Attach a runtime annotation to a field (folded into `FieldItem::AddAnnotation`).
    pub fn field_add_runtime_annotation(&mut self, f: FieldHandle, ann: AnnotationHandle) {
        self.field_add_annotation(f, ann);
    }
    /// Attach a type annotation to a field (folded into `FieldItem::AddAnnotation`).
    pub fn field_add_type_annotation(&mut self, f: FieldHandle, ann: AnnotationHandle) {
        self.field_add_annotation(f, ann);
    }
    /// Attach a runtime type annotation to a field (folded into `FieldItem::AddAnnotation`).
    pub fn field_add_runtime_type_annotation(&mut self, f: FieldHandle, ann: AnnotationHandle) {
        self.field_add_annotation(f, ann);
    }

    // --- Staging Flushes & Deduplication ---

    fn flush_literal_staging(&mut self) {
        for (i, staged) in self.literal_items_staging.iter().enumerate() {
            if !staged.is_empty() {
                let lid = self.literal_arrays[i];
                self.container.literal_array_set_items(lid, staged);
            }
        }
    }

    fn flush_lnp_staging(&mut self) -> Result<(), Error> {
        if self.lnp_staging.is_empty() {
            return Ok(());
        }
        self.flush_literal_staging();
        let bc_ver = self.bc_version();
        self.container.compute_layout(bc_ver)?;

        let ops = std::mem::take(&mut self.lnp_staging);
        for op in ops {
            match op {
                StagedLnpOp::End { lnp } => {
                    ItemContainer::lnp_emit_end(&mut self.container.lnps[lnp.idx()]);
                }
                StagedLnpOp::AdvancePc { lnp, debug, value } => {
                    let cp = &mut self.container.debug_infos[debug.idx()].constant_pool;
                    let lnp_item = &mut self.container.lnps[lnp.idx()];
                    ItemContainer::lnp_emit_advance_pc(lnp_item, cp, value);
                }
                StagedLnpOp::AdvanceLine { lnp, debug, value } => {
                    let cp = &mut self.container.debug_infos[debug.idx()].constant_pool;
                    let lnp_item = &mut self.container.lnps[lnp.idx()];
                    ItemContainer::lnp_emit_advance_line(lnp_item, cp, value);
                }
                StagedLnpOp::Special {
                    lnp,
                    debug,
                    pc_inc,
                    line_inc,
                } => {
                    let cp = &mut self.container.debug_infos[debug.idx()].constant_pool;
                    let lnp_item = &mut self.container.lnps[lnp.idx()];
                    ItemContainer::lnp_emit_special_with_fallback(lnp_item, cp, pc_inc, line_inc);
                }
                StagedLnpOp::Column {
                    lnp,
                    debug,
                    pc_inc,
                    column,
                } => {
                    let cp = &mut self.container.debug_infos[debug.idx()].constant_pool;
                    let lnp_item = &mut self.container.lnps[lnp.idx()];
                    ItemContainer::lnp_emit_column(lnp_item, cp, pc_inc, column);
                }
                StagedLnpOp::StartLocal {
                    lnp,
                    debug,
                    reg,
                    name,
                    ty,
                    sig,
                } => {
                    let name_off = self.container.string_offset(name);
                    let ty_off = self.container.string_offset(ty);
                    let sig_off = sig.map(|s| self.container.string_offset(s));
                    let cp = &mut self.container.debug_infos[debug.idx()].constant_pool;
                    let lnp_item = &mut self.container.lnps[lnp.idx()];
                    ItemContainer::lnp_emit_start_local(
                        lnp_item, cp, reg, name_off, ty_off, sig_off,
                    );
                }
                StagedLnpOp::EndLocal { lnp, reg } => {
                    ItemContainer::lnp_emit_end_local(&mut self.container.lnps[lnp.idx()], reg);
                }
                StagedLnpOp::SetFile { lnp, debug, file } => {
                    let file_off = self.container.string_offset(file);
                    let cp = &mut self.container.debug_infos[debug.idx()].constant_pool;
                    let lnp_item = &mut self.container.lnps[lnp.idx()];
                    ItemContainer::lnp_emit_set_file(lnp_item, cp, file_off);
                }
                StagedLnpOp::SetSourceCode { lnp, debug, code } => {
                    let code_off = self.container.string_offset(code);
                    let cp = &mut self.container.debug_infos[debug.idx()].constant_pool;
                    let lnp_item = &mut self.container.lnps[lnp.idx()];
                    ItemContainer::lnp_emit_set_source_code(lnp_item, cp, code_off);
                }
            }
        }
        self.container.invalidate_layout();
        Ok(())
    }

    #[inline]
    fn record_error(&mut self, err: Error) {
        if self.deferred_error.is_none() {
            self.deferred_error = Some(err);
        }
    }

    pub fn deduplicate(&mut self) {
        if self.deferred_error.is_some() {
            return;
        }
        let bc_ver = self.bc_version();
        let res = self
            .flush_lnp_staging()
            .and_then(|()| self.container.compute_layout(bc_ver).map(|_| ()))
            .and_then(|()| self.container.deduplicate_code_and_debug_info())
            .and_then(|()| self.container.deduplicate_annotations());
        self.container.invalidate_layout();
        if let Err(e) = res {
            self.record_error(e);
        }
    }

    pub fn deduplicate_code_and_debug_info(&mut self) {
        if self.deferred_error.is_some() {
            return;
        }
        let bc_ver = self.bc_version();
        let res = self
            .flush_lnp_staging()
            .and_then(|()| self.container.compute_layout(bc_ver).map(|_| ()))
            .and_then(|()| self.container.deduplicate_code_and_debug_info());
        self.container.invalidate_layout();
        if let Err(e) = res {
            self.record_error(e);
        }
    }

    pub fn deduplicate_annotations(&mut self) {
        if self.deferred_error.is_some() {
            return;
        }
        let bc_ver = self.bc_version();
        let res = self
            .flush_lnp_staging()
            .and_then(|()| self.container.compute_layout(bc_ver).map(|_| ()))
            .and_then(|()| self.container.deduplicate_annotations());
        self.container.invalidate_layout();
        if let Err(e) = res {
            self.record_error(e);
        }
    }

    // --- Relocation & Finalize ---

    /// Resolve an instruction's ID operand after layout assigns method-local indices.
    pub fn relocate_code_id(
        &mut self,
        method: MethodHandle,
        byte_offset: u32,
        operand: u32,
        target: CodeEntity,
    ) -> Result<(), Error> {
        let reject = || {
            Error::CodeRelocation(format!(
                "invalid builder target or code location at {byte_offset:#x}"
            ))
        };
        let owner = *self.methods.get(method.0 as usize).ok_or_else(reject)?;
        let code_id = self.container.methods[owner.idx()]
            .code
            .ok_or_else(reject)?;
        if (byte_offset as usize) >= self.container.codes[code_id.idx()].instructions.len() {
            return Err(reject());
        }

        let target_ref = match target {
            CodeEntity::String(h) => self
                .strings
                .get(h.0 as usize)
                .copied()
                .map(IndexedRef::String),
            CodeEntity::Method(h) => {
                if (h.0 & FOREIGN_HANDLE_BIT) != 0 {
                    let idx = (h.0 & FOREIGN_HANDLE_MASK) as usize;
                    self.foreign_methods
                        .get(idx)
                        .copied()
                        .map(IndexedRef::ForeignMethod)
                } else {
                    self.methods
                        .get(h.0 as usize)
                        .copied()
                        .map(IndexedRef::Method)
                }
            }
            CodeEntity::LiteralArray(h) => self
                .literal_arrays
                .get(h.0 as usize)
                .copied()
                .map(IndexedRef::LiteralArray),
            CodeEntity::Class(h) => self.resolve_class_handle(h.0).map(BaseClassId::as_indexed),
            CodeEntity::Field(h) => {
                if (h.0 & FOREIGN_HANDLE_BIT) != 0 {
                    let idx = (h.0 & FOREIGN_HANDLE_MASK) as usize;
                    self.foreign_fields
                        .get(idx)
                        .copied()
                        .map(IndexedRef::ForeignField)
                } else {
                    self.fields
                        .get(h.0 as usize)
                        .copied()
                        .map(IndexedRef::Field)
                }
            }
        }
        .ok_or_else(reject)?;

        self.container.method_add_index_dep(owner, target_ref);
        self.code_id_relocations.push(CodeIdRelocation {
            owner,
            byte_offset,
            operand,
            target: target_ref,
        });
        self.container.invalidate_layout();
        Ok(())
    }

    /// Finalize the builder and return the serialized `.abc` file bytes.
    pub fn finalize(&mut self) -> Result<Vec<u8>, Error> {
        if let Some(err) = &self.deferred_error {
            return Err(err.clone());
        }
        let bc_ver = self.bc_version();
        self.flush_lnp_staging()?;
        self.flush_literal_staging();
        self.container.compute_layout(bc_ver)?;

        for reloc in &self.code_id_relocations {
            let new_id = self
                .container
                .get_index_for_method(reloc.target, reloc.owner)
                .ok_or(Error::Finalize)?;
            let code_id = self.container.methods[reloc.owner.idx()]
                .code
                .ok_or(Error::Finalize)?;
            let insns = &mut self.container.codes[code_id.idx()].instructions;
            let start = reloc.byte_offset as usize;
            if start >= insns.len() {
                return Err(Error::Finalize);
            }
            erek_abc_isa::relocate_entity_id(
                &mut insns[start..],
                reloc.operand,
                erek_abc_isa::EntityId(new_id),
            )
            .map_err(|_| Error::Finalize)?;
        }

        self.container.write_bytes(bc_ver)
    }
}

impl Default for Builder {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn assert_send_sync<T: Send + Sync>() {}

    #[test]
    fn builder_is_send_and_sync() {
        assert_send_sync::<Builder>();
    }

    #[test]
    fn normalize_mutf8_encodes_astral_and_rejects_embedded_nul() {
        let raw_astral = "a\u{1F600}z".as_bytes();
        let norm = Builder::normalize_mutf8_raw(raw_astral).unwrap();
        assert_eq!(&*norm, &[b'a', 0xED, 0xA0, 0xBD, 0xED, 0xB8, 0x80, b'z']);
        assert!(Builder::normalize_mutf8_raw(b"bad\0nul").is_err());
    }

    #[test]
    fn conflicting_foreign_and_regular_class_descriptor_rejected_on_finalize() {
        // Foreign first, then regular with the same descriptor.
        let mut b1 = Builder::new();
        b1.set_api(12, "beta1");
        let _ext = b1.add_foreign_class("LX;");
        let _reg = b1.add_class("LX;");
        assert!(matches!(
            b1.finalize(),
            Err(Error::Malformed { field: "class", .. })
        ));
        // Repeated finalize remains idempotent.
        assert!(matches!(
            b1.finalize(),
            Err(Error::Malformed { field: "class", .. })
        ));

        // Regular first, then foreign with the same descriptor.
        let mut b2 = Builder::new();
        b2.set_api(12, "beta1");
        let _reg = b2.add_class("LY;");
        let _ext = b2.add_foreign_class("LY;");
        assert!(matches!(
            b2.finalize(),
            Err(Error::Malformed { field: "class", .. })
        ));

        // Global class (`_GLOBAL` -> `"L_GLOBAL;"`) conflicting with foreign `"L_GLOBAL;"`.
        let mut b3 = Builder::new();
        b3.set_api(12, "beta1");
        let _g = b3.add_global_class();
        let _fg = b3.add_foreign_class("L_GLOBAL;");
        assert!(matches!(
            b3.finalize(),
            Err(Error::Malformed { field: "class", .. })
        ));
    }

    #[test]
    fn non_ex_create_proto_with_reference_rejected_pre_v12() {
        let mut b = Builder::new();
        b.set_api(9, "");
        let cls = b.add_global_class();
        b.class_set_source_lang(cls, SourceLang::EcmaScript);
        let proto = b.create_proto(Type::Reference(crate::StringId::new(0)), &[Type::I32]);
        let _m = b.class_add_method(cls, "f", proto, AccessFlags::STATIC, &[0x65], 0, 1);
        assert!(matches!(
            b.finalize(),
            Err(Error::Malformed { field: "proto", .. })
        ));
    }

    #[test]
    fn deduplicate_annotations_surfaces_error_on_finalize() {
        let mut b = Builder::new();
        b.set_api(12, "beta1");
        let cls = b.add_global_class();
        b.class_set_source_lang(cls, SourceLang::EcmaScript);
        // Out-of-bounds StringHandle(999) leaves `elem.name = None`.
        let bad_ann = b.create_annotation(
            cls,
            &[AnnotationElemDef {
                name: StringHandle(999),
                tag: b'7',
                value: 1,
            }],
        );
        b.class_add_annotation(cls, bad_ann);
        b.deduplicate_annotations();
        assert_eq!(b.finalize(), Err(Error::Finalize));
    }
}
