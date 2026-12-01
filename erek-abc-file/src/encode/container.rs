//! Pure Safe Rust `.abc` binary container writer (`ItemContainer` replica).
//!
//! Mirrors upstream `panda::panda_file::ItemContainer`, `file_items.{h,cpp}`,
//! and `file_writer.{h,cpp}` with byte-for-byte layout, alignment, section
//! ordering, `IndexSection` region splitting (`MAX_INDEX_16 = 65_534`),
//! `MethodCompByName` sorting, `ItemDeduper` deduplication, and `N20`
//! determinism—with zero `unsafe`, zero FFI, and zero recursion.

use std::cmp::Reverse;
use std::collections::{BTreeMap, HashMap};

use erek_abc_isa::Version;

use crate::error::Error;
use crate::vendor_enums as sys;

const MAGIC: [u8; 8] = *b"PANDA\0\0\0";
const HEADER_SIZE: u32 = 60;
const ID_SIZE: u32 = 4;
const IDX_SIZE: u32 = 2;
const TAG_SIZE: u32 = 1;
const INDEX_HEADER_SIZE: u32 = 40;
const INVALID_OFFSET: u32 = u32::MAX;
const INVALID_INDEX: u32 = u32::MAX;
const INVALID_INDEX_16: u16 = u16::MAX;
const MAX_INDEX_16: usize = (u16::MAX as usize) - 1; // 65,534
const MAX_STRING_UTF16_LEN: u32 = 0x7fff_ffff;
const API_12_MAJOR: u8 = 12;
const LAST_LITERAL_IN_HEADER_VERSION: Version = Version::new(12, 0, 6, 0);

// ClassTag
const CLASS_TAG_NOTHING: u8 = 0x00;
const CLASS_TAG_INTERFACES: u8 = 0x01;
const CLASS_TAG_SOURCE_LANG: u8 = 0x02;
const CLASS_TAG_ANNOTATION: u8 = 0x04;
const CLASS_TAG_SOURCE_FILE: u8 = 0x07;

// MethodTag
const METHOD_TAG_NOTHING: u8 = 0x00;
const METHOD_TAG_CODE: u8 = 0x01;
const METHOD_TAG_SOURCE_LANG: u8 = 0x02;
const METHOD_TAG_RUNTIME_PARAM_ANNOTATION: u8 = 0x04;
const METHOD_TAG_DEBUG_INFO: u8 = 0x05;
const METHOD_TAG_ANNOTATION: u8 = 0x06;
const METHOD_TAG_PARAM_ANNOTATION: u8 = 0x07;

// FieldTag
const FIELD_TAG_NOTHING: u8 = 0x00;
const FIELD_TAG_INT_VALUE: u8 = 0x01;
const FIELD_TAG_VALUE: u8 = 0x02;
const FIELD_TAG_ANNOTATION: u8 = 0x04;

// LineNumberProgramItem::Opcode & DWARF parameters
const LNP_END_SEQUENCE: u8 = 0x00;
const LNP_ADVANCE_PC: u8 = 0x01;
const LNP_ADVANCE_LINE: u8 = 0x02;
const LNP_START_LOCAL: u8 = 0x03;
const LNP_START_LOCAL_EXTENDED: u8 = 0x04;
const LNP_END_LOCAL: u8 = 0x05;
const LNP_SET_FILE: u8 = 0x09;
const LNP_SET_SOURCE_CODE: u8 = 0x0a;
const LNP_SET_COLUMN: u8 = 0x0b;
const LNP_OPCODE_BASE: u64 = 0x0c;
const LNP_LINE_RANGE: i32 = 15;
const LNP_LINE_BASE: i32 = -4;

// ---------------------------------------------------------------------------
// Dense Arena Item Identifiers
// ---------------------------------------------------------------------------

macro_rules! item_id {
    ($name:ident) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub(super) struct $name(pub(super) u32);

        impl $name {
            #[inline]
            pub(super) const fn idx(self) -> usize {
                self.0 as usize
            }
        }
    };
}

item_id!(StringItemId);
item_id!(ClassItemId);
item_id!(ForeignClassItemId);
item_id!(FieldItemId);
item_id!(ForeignFieldItemId);
item_id!(MethodItemId);
item_id!(ForeignMethodItemId);
item_id!(ProtoItemId);
item_id!(PrimitiveTypeItemId);
item_id!(CodeItemId);
item_id!(ScalarValueItemId);
item_id!(ArrayValueItemId);
item_id!(LiteralArrayItemId);
item_id!(LnpItemId);
item_id!(DebugInfoItemId);
item_id!(AnnotationItemId);
item_id!(ParamAnnotationsItemId);
item_id!(MethodHandleItemId);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum BaseClassId {
    Regular(ClassItemId),
    Foreign(ForeignClassItemId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum TypeItemId {
    Primitive(PrimitiveTypeItemId),
    Class(BaseClassId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum IndexedRef {
    PrimitiveType(PrimitiveTypeItemId),
    Class(ClassItemId),
    ForeignClass(ForeignClassItemId),
    String(StringItemId),
    Method(MethodItemId),
    ForeignMethod(ForeignMethodItemId),
    LiteralArray(LiteralArrayItemId),
    Field(FieldItemId),
    ForeignField(ForeignFieldItemId),
    Proto(ProtoItemId),
}

impl BaseClassId {
    #[inline]
    pub(super) const fn as_indexed(self) -> IndexedRef {
        match self {
            Self::Regular(id) => IndexedRef::Class(id),
            Self::Foreign(id) => IndexedRef::ForeignClass(id),
        }
    }
}

impl TypeItemId {
    #[inline]
    pub(super) const fn as_indexed(self) -> IndexedRef {
        match self {
            Self::Primitive(id) => IndexedRef::PrimitiveType(id),
            Self::Class(cls) => cls.as_indexed(),
        }
    }
}

/// Entity targets that carry a file layout offset (`ScalarValueItem` `Type::ID`
/// and `MethodHandleItem`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum EntityItemRef {
    String(StringItemId),
    Class(BaseClassId),
    Method(MethodItemId),
    ForeignMethod(ForeignMethodItemId),
    Field(FieldItemId),
    ForeignField(ForeignFieldItemId),
    Annotation(AnnotationItemId),
    MethodHandle(MethodHandleItemId),
    LiteralArray(LiteralArrayItemId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum ValueRef {
    Scalar(ScalarValueItemId),
    Array(ArrayValueItemId),
}

#[derive(Clone, Copy, Debug)]
enum ForeignItem {
    Class(ForeignClassItemId),
    Field(ForeignFieldItemId),
    Method(ForeignMethodItemId),
}

/// Segment 1 of `ItemContainer::items_` (inserted before `items_end_`).
#[derive(Clone, Copy, Debug)]
enum RegularItem {
    Class(ClassItemId),
    String(StringItemId),
    LiteralArray(LiteralArrayItemId),
    ScalarValue(ScalarValueItemId),
    ArrayValue(ArrayValueItemId),
    Proto(ProtoItemId),
    PrimitiveType(PrimitiveTypeItemId),
    ParamAnnotations(ParamAnnotationsItemId),
    MethodHandle(MethodHandleItemId),
}

/// Segment 2 of `ItemContainer::items_` (inserted before `code_items_end_`).
#[derive(Clone, Copy, Debug)]
enum CodeOrAnnItem {
    Code(CodeItemId),
    Annotation(AnnotationItemId),
}

/// Segment 3 of `ItemContainer::items_` (inserted before `debug_items_end_`).
#[derive(Clone, Copy, Debug)]
enum DebugOrLnpItem {
    Lnp(LnpItemId),
    DebugInfo(DebugInfoItemId),
}

// ---------------------------------------------------------------------------
// LEB128, MUTF-8 & Alignment Primitives
// ---------------------------------------------------------------------------

#[inline]
pub(super) const fn uleb128_size(mut v: u64) -> u32 {
    let mut n = 1u32;
    while v >= 0x80 {
        v >>= 7;
        n += 1;
    }
    n
}

#[inline]
pub(super) fn write_uleb128(buf: &mut Vec<u8>, mut v: u64) {
    while v >= 0x80 {
        buf.push(((v as u8) & 0x7f) | 0x80);
        v >>= 7;
    }
    buf.push(v as u8);
}

#[inline]
pub(super) const fn sleb128_size_i32(mut v: i32) -> u32 {
    let mut n = 0u32;
    loop {
        let byte = (v as u8) & 0x7f;
        v >>= 7;
        n += 1;
        if (v == 0 && (byte & 0x40) == 0) || (v == -1 && (byte & 0x40) != 0) {
            return n;
        }
    }
}

#[inline]
pub(super) fn write_sleb128_i32(buf: &mut Vec<u8>, mut v: i32) {
    loop {
        let mut byte = (v as u8) & 0x7f;
        v >>= 7;
        let done = (v == 0 && (byte & 0x40) == 0) || (v == -1 && (byte & 0x40) != 0);
        if !done {
            byte |= 0x80;
        }
        buf.push(byte);
        if done {
            break;
        }
    }
}

#[inline]
const fn round_up_u64(v: u64, align: u64) -> Option<u64> {
    if align <= 1 {
        return Some(v);
    }
    let rem = v % align;
    if rem == 0 {
        Some(v)
    } else {
        v.checked_add(align - rem)
    }
}

#[inline]
fn align_vec(buf: &mut Vec<u8>, align: usize) {
    if align > 1 {
        let rem = buf.len() % align;
        if rem != 0 {
            let pad = align - rem;
            buf.resize(buf.len() + pad, 0);
        }
    }
}

/// Compute `(utf16_length, is_ascii)` matching `panda::utf::MUtf8ToUtf16Size`
/// and `StringItem::StringItem` (`file_items.cpp:197-209`) without reading past
/// slice bounds.
fn mutf8_string_stats(bytes_without_nul: &[u8]) -> Option<(u32, u8)> {
    let mut is_ascii = 1u8;
    for &b in bytes_without_nul {
        if b > 0x7f {
            is_ascii = 0;
            break;
        }
    }
    let len = bytes_without_nul.len();
    let mut pos = 0usize;
    let mut utf16_units = 0u64;
    while pos < len {
        let d0 = bytes_without_nul[pos];
        if (d0 & 0x80) == 0 {
            utf16_units += 1;
            pos += 1;
        } else if (d0 & 0x20) == 0 {
            if len - pos < 2 {
                utf16_units += 1;
                pos += 1;
            } else {
                utf16_units += 1;
                pos += 2;
            }
        } else if (d0 & 0x10) == 0 {
            if len - pos < 3 {
                utf16_units += 1;
                pos += 1;
            } else {
                utf16_units += 1;
                pos += 3;
            }
        } else if len - pos < 4 {
            utf16_units += 1;
            pos += 1;
        } else {
            utf16_units += 2;
            pos += 4;
        }
    }
    let utf16_len = u32::try_from(utf16_units).ok()?;
    (utf16_len <= MAX_STRING_UTF16_LEN).then_some((utf16_len, is_ascii))
}

#[inline]
const fn contains_literal_array_in_header(bc_version: Version) -> bool {
    let a = bc_version.as_bytes();
    let b = LAST_LITERAL_IN_HEADER_VERSION.as_bytes();
    let va = u32::from_be_bytes(*a);
    let vb = u32::from_be_bytes(*b);
    va <= vb
}

// ---------------------------------------------------------------------------
// Item Data Definitions
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
struct RegionIndex {
    start_order: u32,
    end_order: u32,
    index: u32,
}

#[derive(Clone, Debug, Default)]
struct IndexSlots {
    order_index: u32,
    regions: Vec<RegionIndex>,
}

impl IndexSlots {
    #[inline]
    fn clear_regions(&mut self) {
        self.regions.clear();
    }

    #[inline]
    fn find(&self, owner_order: u32) -> Option<u32> {
        self.regions
            .iter()
            .find(|r| r.start_order <= owner_order && owner_order < r.end_order)
            .map(|r| r.index)
    }
}

#[derive(Clone, Debug)]
struct InlineString {
    /// Raw MUTF-8 payload without trailing NUL.
    bytes: Box<[u8]>,
    /// `None` if input exceeded `MAX_STRING_UTF16_LEN` (fails cleanly at write).
    stats: Option<(u32, u8)>,
}

impl InlineString {
    fn new(bytes: &[u8]) -> Self {
        Self {
            bytes: bytes.into(),
            stats: mutf8_string_stats(bytes),
        }
    }

    #[inline]
    fn utf16_len(&self) -> u32 {
        self.stats.map_or(u32::MAX, |(n, _)| n)
    }

    #[inline]
    fn byte_size(&self) -> Option<u32> {
        let (utf16_len, is_ascii) = self.stats?;
        let tag = (utf16_len << 1) | u32::from(is_ascii);
        let payload = u32::try_from(self.bytes.len().checked_add(1)?).ok()?;
        uleb128_size(u64::from(tag)).checked_add(payload)
    }

    fn write(&self, buf: &mut Vec<u8>) -> Result<(), Error> {
        let (utf16_len, is_ascii) = self.stats.ok_or(Error::Finalize)?;
        write_uleb128(buf, u64::from((utf16_len << 1) | u32::from(is_ascii)));
        buf.extend_from_slice(&self.bytes);
        buf.push(0);
        Ok(())
    }
}

struct StringItemData {
    text: InlineString,
    offset: u32,
    idx_slots: IndexSlots,
}

struct PrimitiveTypeItemData {
    type_id: u8,
    offset: u32,
    idx_slots: IndexSlots,
}

struct ForeignClassItemData {
    name: InlineString,
    offset: u32,
    idx_slots: IndexSlots,
}

struct ClassItemData {
    name: InlineString,
    super_class: Option<BaseClassId>,
    access_flags: u32,
    source_lang: u8,
    ifaces: Vec<BaseClassId>,
    annotations: Vec<AnnotationItemId>,
    source_file: Option<StringItemId>,
    fields: Vec<FieldItemId>,
    /// Maintained in `ClassItem::MethodCompByName` multiset order.
    methods: Vec<MethodItemId>,
    index_deps: Vec<IndexedRef>,
    offset: u32,
    idx_slots: IndexSlots,
}

struct ForeignFieldItemData {
    cls: BaseClassId,
    name: StringItemId,
    ty: TypeItemId,
    index_deps: Vec<IndexedRef>,
    offset: u32,
    idx_slots: IndexSlots,
}

struct FieldItemData {
    cls: ClassItemId,
    name: StringItemId,
    ty: TypeItemId,
    access_flags: u32,
    value: Option<ValueRef>,
    annotations: Vec<AnnotationItemId>,
    index_deps: Vec<IndexedRef>,
    offset: u32,
    idx_slots: IndexSlots,
}

struct ForeignMethodItemData {
    cls: BaseClassId,
    name: StringItemId,
    proto: ProtoItemId,
    access_flags: u32,
    index_deps: Vec<IndexedRef>,
    offset: u32,
    idx_slots: IndexSlots,
}

pub(super) struct MethodItemData {
    cls: ClassItemId,
    name: StringItemId,
    proto: ProtoItemId,
    access_flags: u32,
    source_lang: u8,
    pub(super) num_params: u32,
    pub(super) code: Option<CodeItemId>,
    pub(super) debug_info: Option<DebugInfoItemId>,
    annotations: Vec<AnnotationItemId>,
    runtime_param_annotations: Option<ParamAnnotationsItemId>,
    param_annotations: Option<ParamAnnotationsItemId>,
    index_deps: Vec<IndexedRef>,
    offset: u32,
    idx_slots: IndexSlots,
}

struct ProtoItemData {
    shorty: Vec<u16>,
    reference_types: Vec<TypeItemId>,
    index_deps: Vec<IndexedRef>,
    needs_emit: bool,
    offset: u32,
    idx_slots: IndexSlots,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct CatchBlockData {
    pub(super) owner_method: MethodItemId,
    pub(super) type_class: Option<BaseClassId>,
    pub(super) handler_pc: u32,
    pub(super) code_size: u32,
}

#[derive(Clone, Debug)]
pub(super) struct TryBlockData {
    pub(super) start_pc: u32,
    pub(super) length: u32,
    pub(super) catches: Vec<CatchBlockData>,
}

pub(super) struct CodeItemData {
    pub(super) num_vregs: u32,
    pub(super) num_args: u32,
    pub(super) instructions: Vec<u8>,
    pub(super) try_blocks: Vec<TryBlockData>,
    offset: u32,
    order_index: u32,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum ScalarValueKind {
    Integer(u32),
    Long(u64),
    Float(u32),  // raw IEEE-754 bits
    Double(u64), // raw IEEE-754 bits
    Id(EntityItemRef),
}

impl ScalarValueKind {
    #[inline]
    pub(super) const fn is_32bit(self) -> bool {
        matches!(self, Self::Integer(_) | Self::Float(_) | Self::Id(_))
    }
}

struct ScalarValueItemData {
    kind: ScalarValueKind,
    needs_emit: bool,
    offset: u32,
    order_index: u32,
}

struct ArrayValueItemData {
    component_type_id: u8,
    items: Vec<ScalarValueKind>,
    needs_emit: bool,
    offset: u32,
    order_index: u32,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum LiteralItemData {
    B1(u8),
    B2(u16),
    B4(u32),
    B8(u64),
    String(StringItemId),
    Method(MethodItemId),
    LiteralArray(LiteralArrayItemId),
}

impl LiteralItemData {
    #[inline]
    const fn byte_size(self) -> u32 {
        match self {
            Self::B1(_) => 1,
            Self::B2(_) => 2,
            Self::B4(_) | Self::String(_) | Self::Method(_) | Self::LiteralArray(_) => 4,
            Self::B8(_) => 8,
        }
    }
}

struct LiteralArrayItemData {
    items: Vec<LiteralItemData>,
    offset: u32,
    idx_slots: IndexSlots,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct AnnotationElemEntry {
    pub(super) name: Option<StringItemId>,
    pub(super) value: ValueRef,
    pub(super) tag: u8,
}

struct AnnotationItemData {
    cls: BaseClassId,
    elements: Vec<AnnotationElemEntry>,
    index_deps: Vec<IndexedRef>,
    needs_emit: bool,
    offset: u32,
    order_index: u32,
}

struct ParamAnnotationsItemData {
    annotations: Vec<Vec<AnnotationItemId>>,
    offset: u32,
    order_index: u32,
}

struct MethodHandleItemData {
    handle_type: u8,
    entity: EntityItemRef,
    offset: u32,
    order_index: u32,
}

pub(super) struct LnpItemData {
    pub(super) data: Vec<u8>,
    needs_emit: bool,
    ref_count: usize,
    in_lnp_index: bool,
    global_index: Option<u32>,
    offset: u32,
    order_index: u32,
}

pub(super) struct DebugInfoItemData {
    pub(super) line_num: u32,
    pub(super) program: LnpItemId,
    pub(super) constant_pool: Vec<u8>,
    pub(super) parameters: Vec<StringItemId>,
    needs_emit: bool,
    offset: u32,
    order_index: u32,
}

// ---------------------------------------------------------------------------
// IndexSection State
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(usize)]
enum IndexKind {
    Class = 0,
    MethodStringLiteral = 1,
    Field = 2,
    Proto = 3,
}

struct IndexTable {
    needs_emit: bool,
    offset: u32,
    /// Deterministic ordered set matching `IndexItem::Comparator`:
    /// `(type_id_if_class_else_0, order_index) -> IndexedRef`.
    entries: BTreeMap<(u8, u32), IndexedRef>,
}

impl IndexTable {
    fn new(kind: IndexKind, bc_version: Version) -> Self {
        let needs_emit = !(bc_version.major() >= API_12_MAJOR
            && matches!(kind, IndexKind::Field | IndexKind::Proto));
        Self {
            needs_emit,
            offset: 0,
            entries: BTreeMap::new(),
        }
    }

    #[inline]
    fn byte_size(&self) -> u32 {
        if self.needs_emit {
            (self.entries.len() as u32) * ID_SIZE
        } else {
            0
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum BoundaryItem {
    Foreign(ForeignItem),
    Regular(RegularItem),
    CodeOrAnn(CodeOrAnnItem),
    DebugOrLnp(DebugOrLnpItem),
    Field(FieldItemId),
    Method(MethodItemId),
    End,
}

struct IndexRegionHeader {
    start: BoundaryItem,
    end: BoundaryItem,
    offset: u32,
    tables: [IndexTable; 4],
}

impl IndexRegionHeader {
    fn new(start: BoundaryItem, bc_version: Version) -> Self {
        Self {
            start,
            end: BoundaryItem::End,
            offset: 0,
            tables: [
                IndexTable::new(IndexKind::Class, bc_version),
                IndexTable::new(IndexKind::MethodStringLiteral, bc_version),
                IndexTable::new(IndexKind::Field, bc_version),
                IndexTable::new(IndexKind::Proto, bc_version),
            ],
        }
    }
}

// ---------------------------------------------------------------------------
// ItemContainer
// ---------------------------------------------------------------------------

#[derive(Default)]
pub(super) struct ItemContainer {
    strings: Vec<StringItemData>,
    primitive_types: Vec<PrimitiveTypeItemData>,
    foreign_classes: Vec<ForeignClassItemData>,
    classes: Vec<ClassItemData>,
    foreign_fields: Vec<ForeignFieldItemData>,
    fields: Vec<FieldItemData>,
    foreign_methods: Vec<ForeignMethodItemData>,
    pub(super) methods: Vec<MethodItemData>,
    protos: Vec<ProtoItemData>,
    pub(super) codes: Vec<CodeItemData>,
    scalars: Vec<ScalarValueItemData>,
    arrays: Vec<ArrayValueItemData>,
    literal_arrays: Vec<LiteralArrayItemData>,
    annotations: Vec<AnnotationItemData>,
    param_annotations: Vec<ParamAnnotationsItemData>,
    method_handles: Vec<MethodHandleItemData>,
    pub(super) lnps: Vec<LnpItemData>,
    pub(super) debug_infos: Vec<DebugInfoItemData>,

    // Deduplication lookup maps (never iterated directly; `N20`-safe).
    string_map: HashMap<Vec<u8>, StringItemId>,
    literalarray_map: HashMap<Vec<u8>, LiteralArrayItemId>,
    proto_map: HashMap<Vec<TypeItemId>, ProtoItemId>,
    primitive_type_map: HashMap<u8, PrimitiveTypeItemId>,
    id_value_map: HashMap<EntityItemRef, ScalarValueItemId>,

    /// Sorted MUTF-8 key -> `BaseClassId` (`std::map<std::string, BaseClassItem*>`).
    class_map: BTreeMap<Vec<u8>, BaseClassId>,
    /// Unique `LiteralArrayItemId` creation order for deterministic `header.literalarray_idx`.
    literal_array_order: Vec<LiteralArrayItemId>,

    // Container item lists matching `foreign_items_` and 3-segment `items_`.
    foreign_items: Vec<ForeignItem>,
    regular_items: Vec<RegularItem>,
    code_and_ann_items: Vec<CodeOrAnnItem>,
    debug_and_lnp_items: Vec<DebugOrLnpItem>,

    // Computed layout state
    index_headers: Vec<IndexRegionHeader>,
    index_section_offset: u32,
    index_section_size: u32,
    lnp_index_entries: Vec<LnpItemId>,
    lnp_index_offset: u32,
    end_offset: u32,
    end_order_index: u32,
    cur_offset: u32,
    /// Deferred structural conflict (e.g. same descriptor registered as both
    /// regular and foreign class), surfaced cleanly on layout / finalize.
    conflict_error: Option<Error>,
}

impl ItemContainer {
    pub(super) fn new() -> Self {
        Self::default()
    }

    #[inline]
    pub(super) fn invalidate_layout(&mut self) {
        self.cur_offset = 0;
        self.end_offset = 0;
    }

    // --- Item Creation & Lookup ---

    pub(super) fn get_or_create_string(&mut self, mutf8_bytes: &[u8]) -> StringItemId {
        if let Some(&existing) = self.string_map.get(mutf8_bytes) {
            return existing;
        }
        let id = StringItemId(self.strings.len() as u32);
        self.strings.push(StringItemData {
            text: InlineString::new(mutf8_bytes),
            offset: 0,
            idx_slots: IndexSlots::default(),
        });
        self.regular_items.push(RegularItem::String(id));
        self.string_map.insert(mutf8_bytes.to_vec(), id);
        id
    }

    pub(super) fn get_or_create_class(&mut self, key: &[u8], descriptor: &[u8]) -> ClassItemId {
        match self.class_map.get(key) {
            Some(&BaseClassId::Regular(existing)) => return existing,
            Some(&BaseClassId::Foreign(_)) => {
                self.conflict_error.get_or_insert_with(|| Error::Malformed {
                    field: "class",
                    context: format!(
                        "descriptor {:?} registered as both foreign and regular class",
                        String::from_utf8_lossy(descriptor)
                    ),
                });
            }
            None if (key == b"_GLOBAL" && self.class_map.contains_key(b"L_GLOBAL;".as_slice()))
                || (key == b"L_GLOBAL;" && self.class_map.contains_key(b"_GLOBAL".as_slice())) =>
            {
                self.conflict_error.get_or_insert_with(|| Error::Malformed {
                    field: "class",
                    context:
                        "descriptor \"L_GLOBAL;\" registered under conflicting global/class keys"
                            .to_owned(),
                });
            }
            None => {}
        }
        let id = ClassItemId(self.classes.len() as u32);
        self.classes.push(ClassItemData {
            name: InlineString::new(descriptor),
            super_class: None,
            access_flags: 0,
            source_lang: sys::SourceLang_PANDA_ASSEMBLY,
            ifaces: Vec::new(),
            annotations: Vec::new(),
            source_file: None,
            fields: Vec::new(),
            methods: Vec::new(),
            index_deps: Vec::new(),
            offset: 0,
            idx_slots: IndexSlots::default(),
        });
        self.regular_items.push(RegularItem::Class(id));
        self.class_map
            .entry(key.to_vec())
            .or_insert(BaseClassId::Regular(id));
        id
    }

    pub(super) fn get_or_create_global_class(&mut self) -> ClassItemId {
        self.get_or_create_class(b"_GLOBAL", b"L_GLOBAL;")
    }

    pub(super) fn get_or_create_foreign_class(&mut self, descriptor: &[u8]) -> ForeignClassItemId {
        match self.class_map.get(descriptor) {
            Some(&BaseClassId::Foreign(existing)) => return existing,
            Some(&BaseClassId::Regular(_)) => {
                self.conflict_error.get_or_insert_with(|| Error::Malformed {
                    field: "class",
                    context: format!(
                        "descriptor {:?} registered as both regular and foreign class",
                        String::from_utf8_lossy(descriptor)
                    ),
                });
            }
            None if descriptor == b"L_GLOBAL;"
                && self.class_map.contains_key(b"_GLOBAL".as_slice()) =>
            {
                self.conflict_error.get_or_insert_with(|| Error::Malformed {
                    field: "class",
                    context:
                        "descriptor \"L_GLOBAL;\" registered as both regular and foreign class"
                            .to_owned(),
                });
            }
            None => {}
        }
        let id = ForeignClassItemId(self.foreign_classes.len() as u32);
        self.foreign_classes.push(ForeignClassItemData {
            name: InlineString::new(descriptor),
            offset: 0,
            idx_slots: IndexSlots::default(),
        });
        self.foreign_items.push(ForeignItem::Class(id));
        self.class_map
            .entry(descriptor.to_vec())
            .or_insert(BaseClassId::Foreign(id));
        id
    }

    pub(super) fn get_or_create_literal_array(&mut self, id_bytes: &[u8]) -> LiteralArrayItemId {
        if let Some(&existing) = self.literalarray_map.get(id_bytes) {
            return existing;
        }
        let id = LiteralArrayItemId(self.literal_arrays.len() as u32);
        self.literal_arrays.push(LiteralArrayItemData {
            items: Vec::new(),
            offset: 0,
            idx_slots: IndexSlots::default(),
        });
        self.regular_items.push(RegularItem::LiteralArray(id));
        self.literalarray_map.insert(id_bytes.to_vec(), id);
        self.literal_array_order.push(id);
        id
    }

    pub(super) fn get_or_create_primitive_type(&mut self, type_id: u8) -> PrimitiveTypeItemId {
        if let Some(&existing) = self.primitive_type_map.get(&type_id) {
            return existing;
        }
        let id = PrimitiveTypeItemId(self.primitive_types.len() as u32);
        let field_enc = u32::from(type_id.wrapping_sub(sys::Type_TypeId_U1));
        self.primitive_types.push(PrimitiveTypeItemData {
            type_id,
            offset: field_enc,
            idx_slots: IndexSlots::default(),
        });
        self.regular_items.push(RegularItem::PrimitiveType(id));
        self.primitive_type_map.insert(type_id, id);
        id
    }

    pub(super) fn get_or_create_proto(
        &mut self,
        ret_type: TypeItemId,
        params: &[TypeItemId],
        bc_version: Version,
    ) -> ProtoItemId {
        let mut key = Vec::with_capacity(1 + params.len());
        key.push(ret_type);
        key.extend_from_slice(params);
        if let Some(&existing) = self.proto_map.get(&key) {
            return existing;
        }

        let mut shorty = vec![0u16];
        let mut reference_types = Vec::new();
        let mut index_deps = Vec::new();
        let mut n = 0usize;

        for &ty in &key {
            let type_enc = self.type_item_raw_id(ty);
            let shift = (n % 4) * 4;
            if let Some(last) = shorty.last_mut() {
                *last |= u16::from(type_enc) << shift;
            }
            if type_enc == sys::Type_TypeId_REFERENCE {
                reference_types.push(ty);
                index_deps.push(ty.as_indexed());
            }
            n += 1;
            if n.is_multiple_of(4) {
                shorty.push(0);
            }
        }

        let id = ProtoItemId(self.protos.len() as u32);
        self.protos.push(ProtoItemData {
            shorty,
            reference_types,
            index_deps,
            needs_emit: bc_version.major() < API_12_MAJOR,
            offset: 0,
            idx_slots: IndexSlots::default(),
        });
        self.regular_items.push(RegularItem::Proto(id));
        self.proto_map.insert(key, id);
        id
    }

    pub(super) fn create_scalar_value(&mut self, kind: ScalarValueKind) -> ScalarValueItemId {
        let id = ScalarValueItemId(self.scalars.len() as u32);
        self.scalars.push(ScalarValueItemData {
            kind,
            needs_emit: !kind.is_32bit(),
            offset: 0,
            order_index: INVALID_INDEX,
        });
        self.regular_items.push(RegularItem::ScalarValue(id));
        id
    }

    pub(super) fn get_or_create_id_value(&mut self, target: EntityItemRef) -> ScalarValueItemId {
        if let Some(&existing) = self.id_value_map.get(&target) {
            return existing;
        }
        let id = self.create_scalar_value(ScalarValueKind::Id(target));
        self.id_value_map.insert(target, id);
        id
    }

    pub(super) fn create_array_value(
        &mut self,
        component_type_id: u8,
        items: Vec<ScalarValueKind>,
    ) -> ArrayValueItemId {
        let id = ArrayValueItemId(self.arrays.len() as u32);
        self.arrays.push(ArrayValueItemData {
            component_type_id,
            items,
            needs_emit: true,
            offset: 0,
            order_index: INVALID_INDEX,
        });
        self.regular_items.push(RegularItem::ArrayValue(id));
        id
    }

    pub(super) fn class_add_field(
        &mut self,
        cls: ClassItemId,
        name: StringItemId,
        ty: TypeItemId,
        access_flags: u32,
    ) -> FieldItemId {
        let id = FieldItemId(self.fields.len() as u32);
        let index_deps = vec![IndexedRef::Class(cls), ty.as_indexed()];
        self.fields.push(FieldItemData {
            cls,
            name,
            ty,
            access_flags,
            value: None,
            annotations: Vec::new(),
            index_deps,
            offset: 0,
            idx_slots: IndexSlots::default(),
        });
        self.classes[cls.idx()].fields.push(id);
        id
    }

    pub(super) fn create_foreign_field(
        &mut self,
        cls: BaseClassId,
        name: StringItemId,
        ty: TypeItemId,
    ) -> ForeignFieldItemId {
        let id = ForeignFieldItemId(self.foreign_fields.len() as u32);
        let index_deps = vec![cls.as_indexed(), ty.as_indexed()];
        self.foreign_fields.push(ForeignFieldItemData {
            cls,
            name,
            ty,
            index_deps,
            offset: 0,
            idx_slots: IndexSlots::default(),
        });
        self.foreign_items.push(ForeignItem::Field(id));
        id
    }

    #[inline]
    fn method_key(&self, m: MethodItemId) -> (u32, &[u8]) {
        let s = &self.strings[self.methods[m.idx()].name.idx()].text;
        (s.utf16_len(), &s.bytes)
    }

    pub(super) fn class_add_method(
        &mut self,
        cls: ClassItemId,
        name: StringItemId,
        proto: ProtoItemId,
        access_flags: u32,
    ) -> MethodItemId {
        let id = MethodItemId(self.methods.len() as u32);
        let index_deps = vec![IndexedRef::Class(cls), IndexedRef::Proto(proto)];
        self.methods.push(MethodItemData {
            cls,
            name,
            proto,
            access_flags,
            source_lang: sys::SourceLang_PANDA_ASSEMBLY,
            num_params: 0,
            code: None,
            debug_info: None,
            annotations: Vec::new(),
            runtime_param_annotations: None,
            param_annotations: None,
            index_deps,
            offset: 0,
            idx_slots: IndexSlots::default(),
        });
        let insert_pos = {
            let new_s = &self.strings[name.idx()].text;
            let new_key: (u32, &[u8]) = (new_s.utf16_len(), &new_s.bytes);
            let methods = &self.classes[cls.idx()].methods;
            if methods
                .last()
                .is_none_or(|&last| self.method_key(last) <= new_key)
            {
                None
            } else {
                Some(methods.partition_point(|&existing| self.method_key(existing) <= new_key))
            }
        };
        match insert_pos {
            None => self.classes[cls.idx()].methods.push(id),
            Some(pos) => self.classes[cls.idx()].methods.insert(pos, id),
        }
        id
    }

    pub(super) fn create_foreign_method(
        &mut self,
        cls: BaseClassId,
        name: StringItemId,
        proto: ProtoItemId,
        access_flags: u32,
    ) -> ForeignMethodItemId {
        let id = ForeignMethodItemId(self.foreign_methods.len() as u32);
        let index_deps = vec![cls.as_indexed(), IndexedRef::Proto(proto)];
        self.foreign_methods.push(ForeignMethodItemData {
            cls,
            name,
            proto,
            access_flags,
            index_deps,
            offset: 0,
            idx_slots: IndexSlots::default(),
        });
        self.foreign_items.push(ForeignItem::Method(id));
        id
    }

    pub(super) fn create_code(
        &mut self,
        num_vregs: u32,
        num_args: u32,
        instructions: Vec<u8>,
    ) -> CodeItemId {
        let id = CodeItemId(self.codes.len() as u32);
        self.codes.push(CodeItemData {
            num_vregs,
            num_args,
            instructions,
            try_blocks: Vec::new(),
            offset: 0,
            order_index: INVALID_INDEX,
        });
        self.code_and_ann_items.push(CodeOrAnnItem::Code(id));
        id
    }

    pub(super) fn create_annotation(
        &mut self,
        cls: BaseClassId,
        elements: Vec<AnnotationElemEntry>,
    ) -> AnnotationItemId {
        for elem in &elements {
            match elem.value {
                ValueRef::Scalar(sid) => {
                    let is_32bit = self.scalars[sid.idx()].kind.is_32bit();
                    self.scalars[sid.idx()].needs_emit = !is_32bit;
                }
                ValueRef::Array(aid) => {
                    self.arrays[aid.idx()].needs_emit = true;
                }
            }
        }
        let id = AnnotationItemId(self.annotations.len() as u32);
        self.annotations.push(AnnotationItemData {
            cls,
            elements,
            index_deps: vec![cls.as_indexed()],
            needs_emit: true,
            offset: 0,
            order_index: INVALID_INDEX,
        });
        self.code_and_ann_items.push(CodeOrAnnItem::Annotation(id));
        id
    }

    pub(super) fn create_param_annotations(
        &mut self,
        method: MethodItemId,
        annotations: Vec<Vec<AnnotationItemId>>,
        is_runtime: bool,
    ) -> ParamAnnotationsItemId {
        let id = ParamAnnotationsItemId(self.param_annotations.len() as u32);
        self.param_annotations.push(ParamAnnotationsItemData {
            annotations,
            offset: 0,
            order_index: INVALID_INDEX,
        });
        self.regular_items.push(RegularItem::ParamAnnotations(id));
        if is_runtime {
            self.methods[method.idx()].runtime_param_annotations = Some(id);
        } else {
            self.methods[method.idx()].param_annotations = Some(id);
        }
        id
    }

    pub(super) fn create_method_handle(
        &mut self,
        handle_type: u8,
        entity: EntityItemRef,
    ) -> MethodHandleItemId {
        let id = MethodHandleItemId(self.method_handles.len() as u32);
        self.method_handles.push(MethodHandleItemData {
            handle_type,
            entity,
            offset: 0,
            order_index: INVALID_INDEX,
        });
        self.regular_items.push(RegularItem::MethodHandle(id));
        id
    }

    pub(super) fn create_lnp(&mut self) -> LnpItemId {
        let id = LnpItemId(self.lnps.len() as u32);
        self.lnps.push(LnpItemData {
            data: Vec::new(),
            needs_emit: true,
            ref_count: 1,
            in_lnp_index: false,
            global_index: None,
            offset: 0,
            order_index: INVALID_INDEX,
        });
        self.debug_and_lnp_items.push(DebugOrLnpItem::Lnp(id));
        id
    }

    pub(super) fn create_debug_info(&mut self, lnp: LnpItemId, line_num: u32) -> DebugInfoItemId {
        let id = DebugInfoItemId(self.debug_infos.len() as u32);
        self.debug_infos.push(DebugInfoItemData {
            line_num,
            program: lnp,
            constant_pool: Vec::new(),
            parameters: Vec::new(),
            needs_emit: true,
            offset: 0,
            order_index: INVALID_INDEX,
        });
        self.debug_and_lnp_items.push(DebugOrLnpItem::DebugInfo(id));
        id
    }

    // --- Mutators ---

    pub(super) fn class_set_access_flags(&mut self, cls: ClassItemId, flags: u32) {
        self.classes[cls.idx()].access_flags = flags;
    }

    pub(super) fn class_set_source_lang(&mut self, cls: ClassItemId, lang: u8) {
        self.classes[cls.idx()].source_lang = lang;
    }

    pub(super) fn class_set_super_class(&mut self, cls: ClassItemId, super_cls: BaseClassId) {
        self.classes[cls.idx()].super_class = Some(super_cls);
    }

    pub(super) fn class_add_interface(&mut self, cls: ClassItemId, iface: BaseClassId) {
        let c = &mut self.classes[cls.idx()];
        c.index_deps.push(iface.as_indexed());
        c.ifaces.push(iface);
    }

    pub(super) fn class_set_source_file(&mut self, cls: ClassItemId, file: StringItemId) {
        self.classes[cls.idx()].source_file = Some(file);
    }

    pub(super) fn class_add_annotation(&mut self, cls: ClassItemId, ann: AnnotationItemId) {
        self.classes[cls.idx()].annotations.push(ann);
    }

    pub(super) fn method_set_source_lang(&mut self, m: MethodItemId, lang: u8) {
        self.methods[m.idx()].source_lang = lang;
    }

    pub(super) fn method_set_function_kind(&mut self, m: MethodItemId, kind: u8) {
        let flags = &mut self.methods[m.idx()].access_flags;
        *flags = (*flags & !0xff00) | (u32::from(kind) << 8);
    }

    pub(super) fn method_add_index_dep(&mut self, m: MethodItemId, dep: IndexedRef) {
        self.methods[m.idx()].index_deps.push(dep);
    }

    pub(super) fn method_add_annotation(&mut self, m: MethodItemId, ann: AnnotationItemId) {
        self.methods[m.idx()].annotations.push(ann);
    }

    pub(super) fn field_set_value(&mut self, f: FieldItemId, val: ValueRef) {
        match val {
            ValueRef::Scalar(sid) => {
                let is_32bit = self.scalars[sid.idx()].kind.is_32bit();
                self.scalars[sid.idx()].needs_emit = !is_32bit;
            }
            ValueRef::Array(aid) => {
                self.arrays[aid.idx()].needs_emit = true;
            }
        }
        self.fields[f.idx()].value = Some(val);
    }

    pub(super) fn field_add_annotation(&mut self, f: FieldItemId, ann: AnnotationItemId) {
        self.fields[f.idx()].annotations.push(ann);
    }

    pub(super) fn literal_array_set_items(
        &mut self,
        la: LiteralArrayItemId,
        items: &[LiteralItemData],
    ) {
        let dst = &mut self.literal_arrays[la.idx()].items;
        dst.clear();
        dst.extend_from_slice(items);
    }

    #[inline]
    pub(super) fn string_offset(&self, id: StringItemId) -> u32 {
        self.strings[id.idx()].offset
    }

    // --- LNP Opcode Emission Helpers ---

    pub(super) fn lnp_emit_end(lnp: &mut LnpItemData) {
        lnp.data.push(LNP_END_SEQUENCE);
    }

    pub(super) fn lnp_emit_advance_pc(lnp: &mut LnpItemData, cp: &mut Vec<u8>, value: u32) {
        lnp.data.push(LNP_ADVANCE_PC);
        write_uleb128(cp, u64::from(value));
    }

    pub(super) fn lnp_emit_advance_line(lnp: &mut LnpItemData, cp: &mut Vec<u8>, value: i32) {
        lnp.data.push(LNP_ADVANCE_LINE);
        write_sleb128_i32(cp, value);
    }

    pub(super) fn lnp_try_emit_special(lnp: &mut LnpItemData, pc_inc: u32, line_inc: i32) -> bool {
        let Some(line_diff) = line_inc.checked_sub(LNP_LINE_BASE) else {
            return false;
        };
        if !(0..LNP_LINE_RANGE).contains(&line_diff) {
            return false;
        }
        let opcode =
            (line_diff as u64) + u64::from(pc_inc) * (LNP_LINE_RANGE as u64) + LNP_OPCODE_BASE;
        if opcode > u64::from(u8::MAX) {
            return false;
        }
        lnp.data.push(opcode as u8);
        true
    }

    pub(super) fn lnp_emit_special_with_fallback(
        lnp: &mut LnpItemData,
        cp: &mut Vec<u8>,
        pc_inc: u32,
        line_inc: i32,
    ) {
        if !Self::lnp_try_emit_special(lnp, pc_inc, line_inc) {
            if pc_inc != 0 {
                Self::lnp_emit_advance_pc(lnp, cp, pc_inc);
            }
            if line_inc != 0 {
                Self::lnp_emit_advance_line(lnp, cp, line_inc);
            }
            let _ = Self::lnp_try_emit_special(lnp, 0, 0);
        }
    }

    pub(super) fn lnp_emit_column(
        lnp: &mut LnpItemData,
        cp: &mut Vec<u8>,
        pc_inc: u32,
        column: u32,
    ) {
        if pc_inc != 0 {
            Self::lnp_emit_advance_pc(lnp, cp, pc_inc);
        }
        lnp.data.push(LNP_SET_COLUMN);
        write_uleb128(cp, u64::from(column));
    }

    pub(super) fn lnp_emit_start_local(
        lnp: &mut LnpItemData,
        cp: &mut Vec<u8>,
        reg: i32,
        name_off: u32,
        type_off: u32,
        sig_off: Option<u32>,
    ) {
        lnp.data.push(if sig_off.is_some() {
            LNP_START_LOCAL_EXTENDED
        } else {
            LNP_START_LOCAL
        });
        write_sleb128_i32(&mut lnp.data, reg);
        write_uleb128(cp, u64::from(name_off));
        write_uleb128(cp, u64::from(type_off));
        if let Some(sig) = sig_off {
            write_uleb128(cp, u64::from(sig));
        }
    }

    pub(super) fn lnp_emit_end_local(lnp: &mut LnpItemData, reg: i32) {
        lnp.data.push(LNP_END_LOCAL);
        write_sleb128_i32(&mut lnp.data, reg);
    }

    pub(super) fn lnp_emit_set_file(lnp: &mut LnpItemData, cp: &mut Vec<u8>, file_off: u32) {
        lnp.data.push(LNP_SET_FILE);
        write_uleb128(cp, u64::from(file_off));
    }

    pub(super) fn lnp_emit_set_source_code(lnp: &mut LnpItemData, cp: &mut Vec<u8>, code_off: u32) {
        lnp.data.push(LNP_SET_SOURCE_CODE);
        write_uleb128(cp, u64::from(code_off));
    }

    // --- Queries on Indexed & Entity Items ---

    #[inline]
    fn type_item_raw_id(&self, ty: TypeItemId) -> u8 {
        match ty {
            TypeItemId::Primitive(pid) => self.primitive_types[pid.idx()].type_id,
            TypeItemId::Class(_) => sys::Type_TypeId_REFERENCE,
        }
    }

    fn indexed_index_kind(&self, item: IndexedRef) -> IndexKind {
        match item {
            IndexedRef::PrimitiveType(_) | IndexedRef::Class(_) | IndexedRef::ForeignClass(_) => {
                IndexKind::Class
            }
            IndexedRef::String(_)
            | IndexedRef::Method(_)
            | IndexedRef::ForeignMethod(_)
            | IndexedRef::LiteralArray(_) => IndexKind::MethodStringLiteral,
            IndexedRef::Field(_) | IndexedRef::ForeignField(_) => IndexKind::Field,
            IndexedRef::Proto(_) => IndexKind::Proto,
        }
    }

    fn indexed_sort_key(&self, item: IndexedRef) -> (u8, u32) {
        match item {
            IndexedRef::PrimitiveType(id) => {
                let d = &self.primitive_types[id.idx()];
                (d.type_id, d.idx_slots.order_index)
            }
            IndexedRef::Class(id) => (
                sys::Type_TypeId_REFERENCE,
                self.classes[id.idx()].idx_slots.order_index,
            ),
            IndexedRef::ForeignClass(id) => (
                sys::Type_TypeId_REFERENCE,
                self.foreign_classes[id.idx()].idx_slots.order_index,
            ),
            IndexedRef::String(id) => (0, self.strings[id.idx()].idx_slots.order_index),
            IndexedRef::Method(id) => (0, self.methods[id.idx()].idx_slots.order_index),
            IndexedRef::ForeignMethod(id) => {
                (0, self.foreign_methods[id.idx()].idx_slots.order_index)
            }
            IndexedRef::LiteralArray(id) => {
                (0, self.literal_arrays[id.idx()].idx_slots.order_index)
            }
            IndexedRef::Field(id) => (0, self.fields[id.idx()].idx_slots.order_index),
            IndexedRef::ForeignField(id) => {
                (0, self.foreign_fields[id.idx()].idx_slots.order_index)
            }
            IndexedRef::Proto(id) => (0, self.protos[id.idx()].idx_slots.order_index),
        }
    }

    fn indexed_slots(&self, item: IndexedRef) -> &IndexSlots {
        match item {
            IndexedRef::PrimitiveType(id) => &self.primitive_types[id.idx()].idx_slots,
            IndexedRef::Class(id) => &self.classes[id.idx()].idx_slots,
            IndexedRef::ForeignClass(id) => &self.foreign_classes[id.idx()].idx_slots,
            IndexedRef::String(id) => &self.strings[id.idx()].idx_slots,
            IndexedRef::Method(id) => &self.methods[id.idx()].idx_slots,
            IndexedRef::ForeignMethod(id) => &self.foreign_methods[id.idx()].idx_slots,
            IndexedRef::LiteralArray(id) => &self.literal_arrays[id.idx()].idx_slots,
            IndexedRef::Field(id) => &self.fields[id.idx()].idx_slots,
            IndexedRef::ForeignField(id) => &self.foreign_fields[id.idx()].idx_slots,
            IndexedRef::Proto(id) => &self.protos[id.idx()].idx_slots,
        }
    }

    fn indexed_slots_mut(&mut self, item: IndexedRef) -> &mut IndexSlots {
        match item {
            IndexedRef::PrimitiveType(id) => &mut self.primitive_types[id.idx()].idx_slots,
            IndexedRef::Class(id) => &mut self.classes[id.idx()].idx_slots,
            IndexedRef::ForeignClass(id) => &mut self.foreign_classes[id.idx()].idx_slots,
            IndexedRef::String(id) => &mut self.strings[id.idx()].idx_slots,
            IndexedRef::Method(id) => &mut self.methods[id.idx()].idx_slots,
            IndexedRef::ForeignMethod(id) => &mut self.foreign_methods[id.idx()].idx_slots,
            IndexedRef::LiteralArray(id) => &mut self.literal_arrays[id.idx()].idx_slots,
            IndexedRef::Field(id) => &mut self.fields[id.idx()].idx_slots,
            IndexedRef::ForeignField(id) => &mut self.foreign_fields[id.idx()].idx_slots,
            IndexedRef::Proto(id) => &mut self.protos[id.idx()].idx_slots,
        }
    }

    fn indexed_offset(&self, item: IndexedRef) -> u32 {
        match item {
            IndexedRef::PrimitiveType(id) => self.primitive_types[id.idx()].offset,
            IndexedRef::Class(id) => self.classes[id.idx()].offset,
            IndexedRef::ForeignClass(id) => self.foreign_classes[id.idx()].offset,
            IndexedRef::String(id) => self.strings[id.idx()].offset,
            IndexedRef::Method(id) => self.methods[id.idx()].offset,
            IndexedRef::ForeignMethod(id) => self.foreign_methods[id.idx()].offset,
            IndexedRef::LiteralArray(id) => self.literal_arrays[id.idx()].offset,
            IndexedRef::Field(id) => self.fields[id.idx()].offset,
            IndexedRef::ForeignField(id) => self.foreign_fields[id.idx()].offset,
            IndexedRef::Proto(id) => self.protos[id.idx()].offset,
        }
    }

    fn entity_offset(&self, entity: EntityItemRef) -> u32 {
        match entity {
            EntityItemRef::String(id) => self.strings[id.idx()].offset,
            EntityItemRef::Class(BaseClassId::Regular(id)) => self.classes[id.idx()].offset,
            EntityItemRef::Class(BaseClassId::Foreign(id)) => self.foreign_classes[id.idx()].offset,
            EntityItemRef::Method(id) => self.methods[id.idx()].offset,
            EntityItemRef::ForeignMethod(id) => self.foreign_methods[id.idx()].offset,
            EntityItemRef::Field(id) => self.fields[id.idx()].offset,
            EntityItemRef::ForeignField(id) => self.foreign_fields[id.idx()].offset,
            EntityItemRef::Annotation(id) => self.annotations[id.idx()].offset,
            EntityItemRef::MethodHandle(id) => self.method_handles[id.idx()].offset,
            EntityItemRef::LiteralArray(id) => self.literal_arrays[id.idx()].offset,
        }
    }

    pub(super) fn get_index_for_method(
        &self,
        target: IndexedRef,
        owner: MethodItemId,
    ) -> Option<u32> {
        let owner_order = self.methods[owner.idx()].idx_slots.order_index;
        self.indexed_slots(target).find(owner_order)
    }

    fn boundary_order(&self, b: BoundaryItem) -> u32 {
        match b {
            BoundaryItem::Foreign(ForeignItem::Class(id)) => {
                self.foreign_classes[id.idx()].idx_slots.order_index
            }
            BoundaryItem::Foreign(ForeignItem::Field(id)) => {
                self.foreign_fields[id.idx()].idx_slots.order_index
            }
            BoundaryItem::Foreign(ForeignItem::Method(id)) => {
                self.foreign_methods[id.idx()].idx_slots.order_index
            }
            BoundaryItem::Regular(RegularItem::Class(id)) => {
                self.classes[id.idx()].idx_slots.order_index
            }
            BoundaryItem::Regular(RegularItem::String(id)) => {
                self.strings[id.idx()].idx_slots.order_index
            }
            BoundaryItem::Regular(RegularItem::LiteralArray(id)) => {
                self.literal_arrays[id.idx()].idx_slots.order_index
            }
            BoundaryItem::Regular(RegularItem::ScalarValue(id)) => {
                self.scalars[id.idx()].order_index
            }
            BoundaryItem::Regular(RegularItem::ArrayValue(id)) => self.arrays[id.idx()].order_index,
            BoundaryItem::Regular(RegularItem::Proto(id)) => {
                self.protos[id.idx()].idx_slots.order_index
            }
            BoundaryItem::Regular(RegularItem::PrimitiveType(id)) => {
                self.primitive_types[id.idx()].idx_slots.order_index
            }
            BoundaryItem::Regular(RegularItem::ParamAnnotations(id)) => {
                self.param_annotations[id.idx()].order_index
            }
            BoundaryItem::Regular(RegularItem::MethodHandle(id)) => {
                self.method_handles[id.idx()].order_index
            }
            BoundaryItem::CodeOrAnn(CodeOrAnnItem::Code(id)) => self.codes[id.idx()].order_index,
            BoundaryItem::CodeOrAnn(CodeOrAnnItem::Annotation(id)) => {
                self.annotations[id.idx()].order_index
            }
            BoundaryItem::DebugOrLnp(DebugOrLnpItem::Lnp(id)) => self.lnps[id.idx()].order_index,
            BoundaryItem::DebugOrLnp(DebugOrLnpItem::DebugInfo(id)) => {
                self.debug_infos[id.idx()].order_index
            }
            BoundaryItem::Field(id) => self.fields[id.idx()].idx_slots.order_index,
            BoundaryItem::Method(id) => self.methods[id.idx()].idx_slots.order_index,
            BoundaryItem::End => self.end_order_index,
        }
    }

    fn boundary_offset(&self, b: BoundaryItem) -> u32 {
        match b {
            BoundaryItem::Foreign(ForeignItem::Class(id)) => self.foreign_classes[id.idx()].offset,
            BoundaryItem::Foreign(ForeignItem::Field(id)) => self.foreign_fields[id.idx()].offset,
            BoundaryItem::Foreign(ForeignItem::Method(id)) => self.foreign_methods[id.idx()].offset,
            BoundaryItem::Regular(RegularItem::Class(id)) => self.classes[id.idx()].offset,
            BoundaryItem::Regular(RegularItem::String(id)) => self.strings[id.idx()].offset,
            BoundaryItem::Regular(RegularItem::LiteralArray(id)) => {
                self.literal_arrays[id.idx()].offset
            }
            BoundaryItem::Regular(RegularItem::ScalarValue(id)) => self.scalars[id.idx()].offset,
            BoundaryItem::Regular(RegularItem::ArrayValue(id)) => self.arrays[id.idx()].offset,
            BoundaryItem::Regular(RegularItem::Proto(id)) => self.protos[id.idx()].offset,
            BoundaryItem::Regular(RegularItem::PrimitiveType(id)) => {
                self.primitive_types[id.idx()].offset
            }
            BoundaryItem::Regular(RegularItem::ParamAnnotations(id)) => {
                self.param_annotations[id.idx()].offset
            }
            BoundaryItem::Regular(RegularItem::MethodHandle(id)) => {
                self.method_handles[id.idx()].offset
            }
            BoundaryItem::CodeOrAnn(CodeOrAnnItem::Code(id)) => self.codes[id.idx()].offset,
            BoundaryItem::CodeOrAnn(CodeOrAnnItem::Annotation(id)) => {
                self.annotations[id.idx()].offset
            }
            BoundaryItem::DebugOrLnp(DebugOrLnpItem::Lnp(id)) => self.lnps[id.idx()].offset,
            BoundaryItem::DebugOrLnp(DebugOrLnpItem::DebugInfo(id)) => {
                self.debug_infos[id.idx()].offset
            }
            BoundaryItem::Field(id) => self.fields[id.idx()].offset,
            BoundaryItem::Method(id) => self.methods[id.idx()].offset,
            BoundaryItem::End => self.end_offset,
        }
    }

    // --- OrderIndex, IndexSection, & LineNumberProgramIndex ---

    fn update_order_indexes(&mut self) {
        let mut idx = 0u32;

        for &fitem in &self.foreign_items {
            match fitem {
                ForeignItem::Class(id) => {
                    self.foreign_classes[id.idx()].idx_slots.order_index = idx
                }
                ForeignItem::Field(id) => self.foreign_fields[id.idx()].idx_slots.order_index = idx,
                ForeignItem::Method(id) => {
                    self.foreign_methods[id.idx()].idx_slots.order_index = idx;
                }
            }
            idx += 1;
        }

        for i in 0..self.regular_items.len() {
            let ritem = self.regular_items[i];
            match ritem {
                RegularItem::Class(cid) => {
                    self.classes[cid.idx()].idx_slots.order_index = idx;
                    idx += 1;
                    let fields_len = self.classes[cid.idx()].fields.len();
                    for fi in 0..fields_len {
                        let fid = self.classes[cid.idx()].fields[fi];
                        self.fields[fid.idx()].idx_slots.order_index = idx;
                        idx += 1;
                    }
                    let methods_len = self.classes[cid.idx()].methods.len();
                    for mi in 0..methods_len {
                        let mid = self.classes[cid.idx()].methods[mi];
                        self.methods[mid.idx()].idx_slots.order_index = idx;
                        idx += 1;
                    }
                }
                RegularItem::String(id) => {
                    self.strings[id.idx()].idx_slots.order_index = idx;
                    idx += 1;
                }
                RegularItem::LiteralArray(id) => {
                    self.literal_arrays[id.idx()].idx_slots.order_index = idx;
                    idx += 1;
                }
                RegularItem::ScalarValue(id) => {
                    self.scalars[id.idx()].order_index = idx;
                    idx += 1;
                }
                RegularItem::ArrayValue(id) => {
                    self.arrays[id.idx()].order_index = idx;
                    idx += 1;
                }
                RegularItem::Proto(id) => {
                    self.protos[id.idx()].idx_slots.order_index = idx;
                    idx += 1;
                }
                RegularItem::PrimitiveType(id) => {
                    self.primitive_types[id.idx()].idx_slots.order_index = idx;
                    idx += 1;
                }
                RegularItem::ParamAnnotations(id) => {
                    self.param_annotations[id.idx()].order_index = idx;
                    idx += 1;
                }
                RegularItem::MethodHandle(id) => {
                    self.method_handles[id.idx()].order_index = idx;
                    idx += 1;
                }
            }
        }
        // `items_end_` sentinel slot
        idx += 1;

        for &citem in &self.code_and_ann_items {
            match citem {
                CodeOrAnnItem::Code(id) => self.codes[id.idx()].order_index = idx,
                CodeOrAnnItem::Annotation(id) => self.annotations[id.idx()].order_index = idx,
            }
            idx += 1;
        }
        // `code_items_end_` sentinel slot
        idx += 1;

        for &ditem in &self.debug_and_lnp_items {
            match ditem {
                DebugOrLnpItem::Lnp(id) => self.lnps[id.idx()].order_index = idx,
                DebugOrLnpItem::DebugInfo(id) => self.debug_infos[id.idx()].order_index = idx,
            }
            idx += 1;
        }
        // `debug_items_end_` (`end_`)
        idx += 1;
        self.end_order_index = idx;
    }

    fn clear_all_index_regions(&mut self) {
        for x in &mut self.strings {
            x.idx_slots.clear_regions();
        }
        for x in &mut self.primitive_types {
            x.idx_slots.clear_regions();
        }
        for x in &mut self.foreign_classes {
            x.idx_slots.clear_regions();
        }
        for x in &mut self.classes {
            x.idx_slots.clear_regions();
        }
        for x in &mut self.foreign_fields {
            x.idx_slots.clear_regions();
        }
        for x in &mut self.fields {
            x.idx_slots.clear_regions();
        }
        for x in &mut self.foreign_methods {
            x.idx_slots.clear_regions();
        }
        for x in &mut self.methods {
            x.idx_slots.clear_regions();
        }
        for x in &mut self.protos {
            x.idx_slots.clear_regions();
        }
        for x in &mut self.literal_arrays {
            x.idx_slots.clear_regions();
        }
    }

    fn try_add_deps_to_current_header(&mut self, deps: &[IndexedRef]) -> bool {
        let mut added: Vec<(usize, (u8, u32))> = Vec::new();
        for &dep in deps {
            let kind = self.indexed_index_kind(dep) as usize;
            let key = self.indexed_sort_key(dep);
            let Some(hdr) = self.index_headers.last_mut() else {
                return false;
            };
            let table = &mut hdr.tables[kind];
            if table.entries.contains_key(&key) {
                continue;
            }
            if table.entries.len() == MAX_INDEX_16 {
                for (rk, rkey) in added {
                    hdr.tables[rk].entries.remove(&rkey);
                }
                return false;
            }
            table.entries.insert(key, dep);
            added.push((kind, key));
        }
        true
    }

    fn add_index_dependencies(
        &mut self,
        boundary: BoundaryItem,
        deps_opt: Option<&[IndexedRef]>,
        set_method_header: Option<MethodItemId>,
        bc_version: Version,
    ) -> Result<(), Error> {
        if self.index_headers.is_empty() {
            self.index_headers
                .push(IndexRegionHeader::new(boundary, bc_version));
        }
        let Some(deps) = deps_opt else {
            return Ok(());
        };
        if !self.try_add_deps_to_current_header(deps) {
            if let Some(prev) = self.index_headers.last_mut() {
                prev.end = boundary;
            }
            self.index_headers
                .push(IndexRegionHeader::new(boundary, bc_version));
            if !self.try_add_deps_to_current_header(deps) {
                return Err(Error::Finalize);
            }
        }
        if let Some(mid) = set_method_header {
            let hdr_idx =
                u16::try_from(self.index_headers.len() - 1).map_err(|_| Error::Finalize)?;
            let flags = &mut self.methods[mid.idx()].access_flags;
            *flags = (*flags & 0xffff) | (u32::from(hdr_idx) << 16);
        }
        Ok(())
    }

    fn rebuild_index_section(&mut self, bc_version: Version) -> Result<(), Error> {
        self.index_headers.clear();
        self.clear_all_index_regions();
        let mut scratch_deps = Vec::new();

        for i in 0..self.foreign_items.len() {
            let fitem = self.foreign_items[i];
            let boundary = BoundaryItem::Foreign(fitem);
            match fitem {
                ForeignItem::Class(_) => {
                    self.add_index_dependencies(boundary, None, None, bc_version)?;
                }
                ForeignItem::Field(id) => {
                    scratch_deps.clear();
                    scratch_deps.extend_from_slice(&self.foreign_fields[id.idx()].index_deps);
                    self.add_index_dependencies(boundary, Some(&scratch_deps), None, bc_version)?;
                }
                ForeignItem::Method(id) => {
                    scratch_deps.clear();
                    scratch_deps.extend_from_slice(&self.foreign_methods[id.idx()].index_deps);
                    self.add_index_dependencies(boundary, Some(&scratch_deps), None, bc_version)?;
                }
            }
        }

        for i in 0..self.regular_items.len() {
            let ritem = self.regular_items[i];
            let needs_emit = match ritem {
                RegularItem::Class(_)
                | RegularItem::String(_)
                | RegularItem::LiteralArray(_)
                | RegularItem::ParamAnnotations(_)
                | RegularItem::MethodHandle(_) => true,
                RegularItem::ScalarValue(id) => self.scalars[id.idx()].needs_emit,
                RegularItem::ArrayValue(id) => self.arrays[id.idx()].needs_emit,
                RegularItem::Proto(id) => self.protos[id.idx()].needs_emit,
                RegularItem::PrimitiveType(_) => false,
            };
            if !needs_emit {
                continue;
            }
            let boundary = BoundaryItem::Regular(ritem);
            match ritem {
                RegularItem::Class(cid) => {
                    scratch_deps.clear();
                    scratch_deps.extend_from_slice(&self.classes[cid.idx()].index_deps);
                    self.add_index_dependencies(boundary, Some(&scratch_deps), None, bc_version)?;

                    let num_fields = self.classes[cid.idx()].fields.len();
                    for fi in 0..num_fields {
                        let fid = self.classes[cid.idx()].fields[fi];
                        scratch_deps.clear();
                        scratch_deps.extend_from_slice(&self.fields[fid.idx()].index_deps);
                        self.add_index_dependencies(
                            BoundaryItem::Field(fid),
                            Some(&scratch_deps),
                            None,
                            bc_version,
                        )?;
                    }
                    let num_methods = self.classes[cid.idx()].methods.len();
                    for mi in 0..num_methods {
                        let mid = self.classes[cid.idx()].methods[mi];
                        scratch_deps.clear();
                        scratch_deps.extend_from_slice(&self.methods[mid.idx()].index_deps);
                        self.add_index_dependencies(
                            BoundaryItem::Method(mid),
                            Some(&scratch_deps),
                            Some(mid),
                            bc_version,
                        )?;
                    }
                }
                RegularItem::Proto(pid) => {
                    scratch_deps.clear();
                    scratch_deps.extend_from_slice(&self.protos[pid.idx()].index_deps);
                    self.add_index_dependencies(boundary, Some(&scratch_deps), None, bc_version)?;
                }
                RegularItem::String(_)
                | RegularItem::LiteralArray(_)
                | RegularItem::ScalarValue(_)
                | RegularItem::ArrayValue(_)
                | RegularItem::ParamAnnotations(_)
                | RegularItem::MethodHandle(_)
                | RegularItem::PrimitiveType(_) => {
                    self.add_index_dependencies(boundary, None, None, bc_version)?;
                }
            }
        }

        for i in 0..self.code_and_ann_items.len() {
            let citem = self.code_and_ann_items[i];
            match citem {
                CodeOrAnnItem::Code(_) => {
                    self.add_index_dependencies(
                        BoundaryItem::CodeOrAnn(citem),
                        None,
                        None,
                        bc_version,
                    )?;
                }
                CodeOrAnnItem::Annotation(aid) => {
                    if !self.annotations[aid.idx()].needs_emit {
                        continue;
                    }
                    scratch_deps.clear();
                    scratch_deps.extend_from_slice(&self.annotations[aid.idx()].index_deps);
                    self.add_index_dependencies(
                        BoundaryItem::CodeOrAnn(citem),
                        Some(&scratch_deps),
                        None,
                        bc_version,
                    )?;
                }
            }
        }

        for i in 0..self.debug_and_lnp_items.len() {
            let ditem = self.debug_and_lnp_items[i];
            let needs_emit = match ditem {
                DebugOrLnpItem::Lnp(id) => self.lnps[id.idx()].needs_emit,
                DebugOrLnpItem::DebugInfo(id) => self.debug_infos[id.idx()].needs_emit,
            };
            if !needs_emit {
                continue;
            }
            self.add_index_dependencies(BoundaryItem::DebugOrLnp(ditem), None, None, bc_version)?;
        }

        if let Some(last) = self.index_headers.last_mut() {
            last.end = BoundaryItem::End;
        }

        // Populate `RegionIndex` on every indexed item (`IndexSectionItem::UpdateItems`).
        let mut assignments: Vec<(IndexedRef, RegionIndex)> = Vec::new();
        for hdr in &self.index_headers {
            let start_order = self.boundary_order(hdr.start);
            let end_order = self.boundary_order(hdr.end);
            for table in &hdr.tables {
                for (i, &dep) in table.entries.values().enumerate() {
                    assignments.push((
                        dep,
                        RegionIndex {
                            start_order,
                            end_order,
                            index: i as u32,
                        },
                    ));
                }
            }
        }
        for (dep, reg) in assignments {
            self.indexed_slots_mut(dep).regions.push(reg);
        }

        Ok(())
    }

    fn rebuild_lnp_index(&mut self) {
        for &ditem in &self.debug_and_lnp_items {
            if let DebugOrLnpItem::Lnp(lid) = ditem {
                let lnp = &mut self.lnps[lid.idx()];
                if !lnp.in_lnp_index {
                    lnp.in_lnp_index = true;
                }
            }
        }

        self.lnp_index_entries.clear();
        for (i, lnp) in self.lnps.iter_mut().enumerate() {
            lnp.global_index = None;
            if lnp.in_lnp_index {
                self.lnp_index_entries.push(LnpItemId(i as u32));
            }
        }

        self.lnp_index_entries.sort_by_key(|&lid| {
            let lnp = &self.lnps[lid.idx()];
            (Reverse(lnp.ref_count), lnp.order_index)
        });

        for (i, &lid) in self.lnp_index_entries.iter().enumerate() {
            self.lnps[lid.idx()].global_index = Some(i as u32);
        }
    }

    // --- Item Size Calculations ---

    fn field_size(&self, fid: FieldItemId) -> Option<u32> {
        let f = &self.fields[fid.idx()];
        let mut size = IDX_SIZE + IDX_SIZE + ID_SIZE + uleb128_size(u64::from(f.access_flags));
        if let Some(vref) = f.value {
            match vref {
                ValueRef::Scalar(sid) => match self.scalars[sid.idx()].kind {
                    ScalarValueKind::Integer(bits) => {
                        size += TAG_SIZE + sleb128_size_i32(bits as i32);
                    }
                    _ => {
                        size += TAG_SIZE + ID_SIZE;
                    }
                },
                ValueRef::Array(_) => {
                    size += TAG_SIZE + ID_SIZE;
                }
            }
        }
        let ann_bytes = u32::try_from(f.annotations.len())
            .ok()?
            .checked_mul(TAG_SIZE + ID_SIZE)?;
        size.checked_add(ann_bytes)?.checked_add(TAG_SIZE)
    }

    fn method_size(&self, mid: MethodItemId) -> Option<u32> {
        let m = &self.methods[mid.idx()];
        let mut size = IDX_SIZE + IDX_SIZE + ID_SIZE + uleb128_size(u64::from(m.access_flags));
        if m.code.is_some() {
            size += TAG_SIZE + ID_SIZE;
        }
        if m.source_lang != sys::SourceLang_PANDA_ASSEMBLY {
            size += TAG_SIZE + 1;
        }
        if m.runtime_param_annotations.is_some() {
            size += TAG_SIZE + ID_SIZE;
        }
        let ann_bytes = u32::try_from(m.annotations.len())
            .ok()?
            .checked_mul(TAG_SIZE + ID_SIZE)?;
        size = size.checked_add(ann_bytes)?;
        if m.param_annotations.is_some() {
            size = size.checked_add(TAG_SIZE + ID_SIZE)?;
        }
        if m.debug_info.is_some() {
            size = size.checked_add(TAG_SIZE + ID_SIZE)?;
        }
        size.checked_add(TAG_SIZE)
    }

    fn class_header_size(&self, cid: ClassItemId) -> Option<u32> {
        let c = &self.classes[cid.idx()];
        let mut size = c
            .name
            .byte_size()?
            .checked_add(ID_SIZE)?
            .checked_add(uleb128_size(u64::from(c.access_flags)))?
            .checked_add(uleb128_size(c.fields.len() as u64))?
            .checked_add(uleb128_size(c.methods.len() as u64))?;
        if !c.ifaces.is_empty() {
            let iface_len = u32::try_from(c.ifaces.len()).ok()?;
            let iface_bytes = TAG_SIZE
                .checked_add(uleb128_size(u64::from(iface_len)))?
                .checked_add(iface_len.checked_mul(IDX_SIZE)?)?;
            size = size.checked_add(iface_bytes)?;
        }
        if c.source_lang != sys::SourceLang_PANDA_ASSEMBLY {
            size = size.checked_add(TAG_SIZE + 1)?;
        }
        let ann_bytes = u32::try_from(c.annotations.len())
            .ok()?
            .checked_mul(TAG_SIZE + ID_SIZE)?;
        size = size.checked_add(ann_bytes)?;
        if c.source_file.is_some() {
            size = size.checked_add(TAG_SIZE + ID_SIZE)?;
        }
        size.checked_add(TAG_SIZE)
    }

    fn array_component_size(type_id: u8) -> u32 {
        match type_id {
            sys::Type_TypeId_U1 | sys::Type_TypeId_I8 | sys::Type_TypeId_U8 => 1,
            sys::Type_TypeId_I16 | sys::Type_TypeId_U16 => 2,
            sys::Type_TypeId_I32
            | sys::Type_TypeId_U32
            | sys::Type_TypeId_F32
            | sys::Type_TypeId_REFERENCE => 4,
            sys::Type_TypeId_I64 | sys::Type_TypeId_U64 | sys::Type_TypeId_F64 => 8,
            _ => 0,
        }
    }

    fn array_value_size(&self, aid: ArrayValueItemId) -> Option<u32> {
        let a = &self.arrays[aid.idx()];
        let count = u32::try_from(a.items.len()).ok()?;
        let comp = Self::array_component_size(a.component_type_id);
        uleb128_size(u64::from(count)).checked_add(count.checked_mul(comp)?)
    }

    fn literal_array_size(&self, lid: LiteralArrayItemId) -> Option<u32> {
        let la = &self.literal_arrays[lid.idx()];
        let mut size = 4u32;
        for &item in &la.items {
            size = size.checked_add(item.byte_size())?;
        }
        Some(size)
    }

    fn param_annotations_size(&self, pid: ParamAnnotationsItemId) -> Option<u32> {
        let pa = &self.param_annotations[pid.idx()];
        let mut size = 4u32;
        for bucket in &pa.annotations {
            let count = u32::try_from(bucket.len()).ok()?;
            size = size
                .checked_add(4)?
                .checked_add(count.checked_mul(ID_SIZE)?)?;
        }
        Some(size)
    }

    fn code_item_size(&self, cid: CodeItemId) -> Option<u32> {
        let c = &self.codes[cid.idx()];
        let insn_len = u32::try_from(c.instructions.len()).ok()?;
        let mut size = uleb128_size(u64::from(c.num_vregs))
            .checked_add(uleb128_size(u64::from(c.num_args)))?
            .checked_add(uleb128_size(u64::from(insn_len)))?
            .checked_add(uleb128_size(c.try_blocks.len() as u64))?
            .checked_add(insn_len)?;

        for tb in &c.try_blocks {
            size = size
                .checked_add(uleb128_size(u64::from(tb.start_pc)))?
                .checked_add(uleb128_size(u64::from(tb.length)))?
                .checked_add(uleb128_size(tb.catches.len() as u64))?;
            for cb in &tb.catches {
                let type_off = match cb.type_class {
                    Some(cls) => {
                        let idx = self.get_index_for_method(cls.as_indexed(), cb.owner_method)?;
                        idx.checked_add(1)?
                    }
                    None => 0,
                };
                size = size
                    .checked_add(uleb128_size(u64::from(type_off)))?
                    .checked_add(uleb128_size(u64::from(cb.handler_pc)))?
                    .checked_add(uleb128_size(u64::from(cb.code_size)))?;
            }
        }
        Some(size)
    }

    fn annotation_item_size(&self, aid: AnnotationItemId) -> Option<u32> {
        let a = &self.annotations[aid.idx()];
        let count = u16::try_from(a.elements.len()).ok()?;
        let count_u32 = u32::from(count);
        (IDX_SIZE + 2)
            .checked_add(count_u32.checked_mul(ID_SIZE + ID_SIZE)?)?
            .checked_add(count_u32)
    }

    fn debug_info_size(&self, did: DebugInfoItemId) -> Option<u32> {
        let d = &self.debug_infos[did.idx()];
        let mut size = uleb128_size(u64::from(d.line_num))
            .checked_add(uleb128_size(d.parameters.len() as u64))?;
        for &p in &d.parameters {
            let off = self.strings[p.idx()].offset;
            size = size.checked_add(uleb128_size(u64::from(off)))?;
        }
        let cp_len = u32::try_from(d.constant_pool.len()).ok()?;
        let lnp_idx = self.lnps[d.program.idx()].global_index?;
        size.checked_add(uleb128_size(u64::from(cp_len)))?
            .checked_add(cp_len)?
            .checked_add(uleb128_size(u64::from(lnp_idx)))
    }

    // --- Two-Stage Layout Engine ---

    fn compute_layout_for_referenced_items(&mut self, bc_version: Version) -> Result<(), Error> {
        let num_classes = u64::try_from(self.class_map.len()).map_err(|_| Error::Finalize)?;
        let num_lits =
            u64::try_from(self.literal_array_order.len()).map_err(|_| Error::Finalize)?;
        let top_tables_count = if contains_literal_array_in_header(bc_version) {
            num_classes.checked_add(num_lits).ok_or(Error::Finalize)?
        } else {
            num_classes
        };
        let mut cur = u64::from(HEADER_SIZE)
            .checked_add(
                top_tables_count
                    .checked_mul(u64::from(ID_SIZE))
                    .ok_or(Error::Finalize)?,
            )
            .ok_or(Error::Finalize)?;

        self.update_order_indexes();
        self.rebuild_index_section(bc_version)?;
        self.rebuild_lnp_index();

        // Layout `IndexSectionItem` (`headers_` then `indexes_`).
        self.index_section_offset = u32::try_from(cur).map_err(|_| Error::Finalize)?;
        let mut idx_cur = cur;
        for hdr in &mut self.index_headers {
            hdr.offset = u32::try_from(idx_cur).map_err(|_| Error::Finalize)?;
            idx_cur = idx_cur
                .checked_add(u64::from(INDEX_HEADER_SIZE))
                .ok_or(Error::Finalize)?;
        }
        for hdr in &mut self.index_headers {
            for table in &mut hdr.tables {
                table.offset = u32::try_from(idx_cur).map_err(|_| Error::Finalize)?;
                idx_cur = idx_cur
                    .checked_add(u64::from(table.byte_size()))
                    .ok_or(Error::Finalize)?;
            }
        }
        self.index_section_size = u32::try_from(idx_cur - cur).map_err(|_| Error::Finalize)?;
        cur = idx_cur;

        // Layout `foreign_items_` (all have `Alignment() == 1`).
        for i in 0..self.foreign_items.len() {
            let off = u32::try_from(cur).map_err(|_| Error::Finalize)?;
            let sz = match self.foreign_items[i] {
                ForeignItem::Class(id) => {
                    self.foreign_classes[id.idx()].offset = off;
                    self.foreign_classes[id.idx()]
                        .name
                        .byte_size()
                        .ok_or(Error::Finalize)?
                }
                ForeignItem::Field(id) => {
                    self.foreign_fields[id.idx()].offset = off;
                    IDX_SIZE + IDX_SIZE + ID_SIZE
                }
                ForeignItem::Method(id) => {
                    let fm = &mut self.foreign_methods[id.idx()];
                    fm.offset = off;
                    IDX_SIZE + IDX_SIZE + ID_SIZE + uleb128_size(u64::from(fm.access_flags))
                }
            };
            cur = cur.checked_add(u64::from(sz)).ok_or(Error::Finalize)?;
        }

        // Layout Segment 1 (`items_.begin() .. items_end_`).
        for i in 0..self.regular_items.len() {
            let ritem = self.regular_items[i];
            match ritem {
                RegularItem::Class(cid) => {
                    let off = u32::try_from(cur).map_err(|_| Error::Finalize)?;
                    self.classes[cid.idx()].offset = off;
                    let hdr_sz = self.class_header_size(cid).ok_or(Error::Finalize)?;
                    let mut member_cur =
                        cur.checked_add(u64::from(hdr_sz)).ok_or(Error::Finalize)?;
                    let num_fields = self.classes[cid.idx()].fields.len();
                    for fi in 0..num_fields {
                        let fid = self.classes[cid.idx()].fields[fi];
                        let f_off = u32::try_from(member_cur).map_err(|_| Error::Finalize)?;
                        self.fields[fid.idx()].offset = f_off;
                        let f_sz = self.field_size(fid).ok_or(Error::Finalize)?;
                        member_cur = member_cur
                            .checked_add(u64::from(f_sz))
                            .ok_or(Error::Finalize)?;
                    }
                    let num_methods = self.classes[cid.idx()].methods.len();
                    for mi in 0..num_methods {
                        let mid = self.classes[cid.idx()].methods[mi];
                        let m_off = u32::try_from(member_cur).map_err(|_| Error::Finalize)?;
                        self.methods[mid.idx()].offset = m_off;
                        let m_sz = self.method_size(mid).ok_or(Error::Finalize)?;
                        member_cur = member_cur
                            .checked_add(u64::from(m_sz))
                            .ok_or(Error::Finalize)?;
                    }
                    cur = member_cur;
                }
                RegularItem::String(id) => {
                    let off = u32::try_from(cur).map_err(|_| Error::Finalize)?;
                    self.strings[id.idx()].offset = off;
                    let sz = self.strings[id.idx()]
                        .text
                        .byte_size()
                        .ok_or(Error::Finalize)?;
                    cur = cur.checked_add(u64::from(sz)).ok_or(Error::Finalize)?;
                }
                RegularItem::LiteralArray(id) => {
                    let off = u32::try_from(cur).map_err(|_| Error::Finalize)?;
                    self.literal_arrays[id.idx()].offset = off;
                    let sz = self.literal_array_size(id).ok_or(Error::Finalize)?;
                    cur = cur.checked_add(u64::from(sz)).ok_or(Error::Finalize)?;
                }
                RegularItem::ScalarValue(id) => {
                    if !self.scalars[id.idx()].needs_emit {
                        continue;
                    }
                    let sz = if self.scalars[id.idx()].kind.is_32bit() {
                        4u64
                    } else {
                        8u64
                    };
                    cur = round_up_u64(cur, sz).ok_or(Error::Finalize)?;
                    let off = u32::try_from(cur).map_err(|_| Error::Finalize)?;
                    self.scalars[id.idx()].offset = off;
                    cur = cur.checked_add(sz).ok_or(Error::Finalize)?;
                }
                RegularItem::ArrayValue(id) => {
                    if !self.arrays[id.idx()].needs_emit {
                        continue;
                    }
                    let off = u32::try_from(cur).map_err(|_| Error::Finalize)?;
                    self.arrays[id.idx()].offset = off;
                    let sz = self.array_value_size(id).ok_or(Error::Finalize)?;
                    cur = cur.checked_add(u64::from(sz)).ok_or(Error::Finalize)?;
                }
                RegularItem::Proto(id) => {
                    if !self.protos[id.idx()].needs_emit {
                        continue;
                    }
                    if self.protos[id.idx()]
                        .reference_types
                        .iter()
                        .any(|r| matches!(r, TypeItemId::Primitive(_)))
                    {
                        return Err(Error::Malformed {
                            field: "proto",
                            context:
                                "ProtoItem with Type::Reference requires a class handle (use Builder::create_proto_ex)"
                                    .to_owned(),
                        });
                    }
                    cur = round_up_u64(cur, 2).ok_or(Error::Finalize)?;
                    let off = u32::try_from(cur).map_err(|_| Error::Finalize)?;
                    let p = &mut self.protos[id.idx()];
                    p.offset = off;
                    let sz = ((p.shorty.len() + p.reference_types.len()) * 2) as u64;
                    cur = cur.checked_add(sz).ok_or(Error::Finalize)?;
                }
                RegularItem::PrimitiveType(_) => {}
                RegularItem::ParamAnnotations(id) => {
                    let off = u32::try_from(cur).map_err(|_| Error::Finalize)?;
                    self.param_annotations[id.idx()].offset = off;
                    let sz = self.param_annotations_size(id).ok_or(Error::Finalize)?;
                    cur = cur.checked_add(u64::from(sz)).ok_or(Error::Finalize)?;
                }
                RegularItem::MethodHandle(id) => {
                    let off = u32::try_from(cur).map_err(|_| Error::Finalize)?;
                    self.method_handles[id.idx()].offset = off;
                    let target_off = self.entity_offset(self.method_handles[id.idx()].entity);
                    let sz = 1 + uleb128_size(u64::from(target_off));
                    cur = cur.checked_add(u64::from(sz)).ok_or(Error::Finalize)?;
                }
            }
        }

        self.cur_offset = u32::try_from(cur).map_err(|_| Error::Finalize)?;
        Ok(())
    }

    fn compute_layout_for_rest(&mut self) -> Result<u32, Error> {
        let mut cur = u64::from(self.cur_offset);

        // Segment 2: `CodeItem` & `AnnotationItem` (`Alignment() == 1`).
        for i in 0..self.code_and_ann_items.len() {
            match self.code_and_ann_items[i] {
                CodeOrAnnItem::Code(id) => {
                    let off = u32::try_from(cur).map_err(|_| Error::Finalize)?;
                    self.codes[id.idx()].offset = off;
                    let sz = self.code_item_size(id).ok_or(Error::Finalize)?;
                    cur = cur.checked_add(u64::from(sz)).ok_or(Error::Finalize)?;
                }
                CodeOrAnnItem::Annotation(id) => {
                    if !self.annotations[id.idx()].needs_emit {
                        continue;
                    }
                    let off = u32::try_from(cur).map_err(|_| Error::Finalize)?;
                    self.annotations[id.idx()].offset = off;
                    let sz = self.annotation_item_size(id).ok_or(Error::Finalize)?;
                    cur = cur.checked_add(u64::from(sz)).ok_or(Error::Finalize)?;
                }
            }
        }

        // Segment 3: `LineNumberProgramItem` & `DebugInfoItem` (`Alignment() == 1`).
        for i in 0..self.debug_and_lnp_items.len() {
            match self.debug_and_lnp_items[i] {
                DebugOrLnpItem::Lnp(id) => {
                    if !self.lnps[id.idx()].needs_emit {
                        continue;
                    }
                    let off = u32::try_from(cur).map_err(|_| Error::Finalize)?;
                    self.lnps[id.idx()].offset = off;
                    let sz = u32::try_from(self.lnps[id.idx()].data.len())
                        .map_err(|_| Error::Finalize)?;
                    cur = cur.checked_add(u64::from(sz)).ok_or(Error::Finalize)?;
                }
                DebugOrLnpItem::DebugInfo(id) => {
                    if !self.debug_infos[id.idx()].needs_emit {
                        continue;
                    }
                    let off = u32::try_from(cur).map_err(|_| Error::Finalize)?;
                    self.debug_infos[id.idx()].offset = off;
                    let sz = self.debug_info_size(id).ok_or(Error::Finalize)?;
                    cur = cur.checked_add(u64::from(sz)).ok_or(Error::Finalize)?;
                }
            }
        }

        // `LineNumberProgramIndexItem` (`Alignment() == 4`).
        cur = round_up_u64(cur, 4).ok_or(Error::Finalize)?;
        self.lnp_index_offset = u32::try_from(cur).map_err(|_| Error::Finalize)?;
        let lnp_idx_bytes = (self.lnp_index_entries.len() as u64)
            .checked_mul(u64::from(ID_SIZE))
            .ok_or(Error::Finalize)?;
        cur = cur.checked_add(lnp_idx_bytes).ok_or(Error::Finalize)?;

        let final_off = u32::try_from(cur).map_err(|_| Error::Finalize)?;
        self.cur_offset = final_off;
        self.end_offset = final_off;
        Ok(final_off)
    }

    pub(super) fn compute_layout(&mut self, bc_version: Version) -> Result<u32, Error> {
        if let Some(err) = &self.conflict_error {
            return Err(err.clone());
        }
        self.cur_offset = 0;
        self.compute_layout_for_referenced_items(bc_version)?;
        self.compute_layout_for_rest()
    }

    // --- Item Serialization Helpers (Shared by Write & ItemDeduper) ---

    fn write_scalar_value(&self, sid: ScalarValueItemId, buf: &mut Vec<u8>) {
        match self.scalars[sid.idx()].kind {
            ScalarValueKind::Integer(v) | ScalarValueKind::Float(v) => {
                buf.extend_from_slice(&v.to_le_bytes());
            }
            ScalarValueKind::Long(v) | ScalarValueKind::Double(v) => {
                buf.extend_from_slice(&v.to_le_bytes());
            }
            ScalarValueKind::Id(target) => {
                buf.extend_from_slice(&self.entity_offset(target).to_le_bytes());
            }
        }
    }

    fn write_array_value(&self, aid: ArrayValueItemId, buf: &mut Vec<u8>) {
        let a = &self.arrays[aid.idx()];
        write_uleb128(buf, a.items.len() as u64);
        match a.component_type_id {
            sys::Type_TypeId_U1 | sys::Type_TypeId_I8 | sys::Type_TypeId_U8 => {
                for &item in &a.items {
                    if let ScalarValueKind::Integer(v) = item {
                        buf.push(v as u8);
                    }
                }
            }
            sys::Type_TypeId_I16 | sys::Type_TypeId_U16 => {
                for &item in &a.items {
                    if let ScalarValueKind::Integer(v) = item {
                        buf.extend_from_slice(&(v as u16).to_le_bytes());
                    }
                }
            }
            _ => {
                for &item in &a.items {
                    match item {
                        ScalarValueKind::Integer(v) | ScalarValueKind::Float(v) => {
                            buf.extend_from_slice(&v.to_le_bytes());
                        }
                        ScalarValueKind::Long(v) | ScalarValueKind::Double(v) => {
                            buf.extend_from_slice(&v.to_le_bytes());
                        }
                        ScalarValueKind::Id(target) => {
                            buf.extend_from_slice(&self.entity_offset(target).to_le_bytes());
                        }
                    }
                }
            }
        }
    }

    fn write_annotation_item(&self, aid: AnnotationItemId, buf: &mut Vec<u8>) -> Result<(), Error> {
        let a = &self.annotations[aid.idx()];
        let cls_idx = self
            .indexed_slots(a.cls.as_indexed())
            .find(a.order_index)
            .ok_or(Error::Finalize)?;
        let cls_idx_u16 = u16::try_from(cls_idx).map_err(|_| Error::Finalize)?;
        let count_u16 = u16::try_from(a.elements.len()).map_err(|_| Error::Finalize)?;

        buf.extend_from_slice(&cls_idx_u16.to_le_bytes());
        buf.extend_from_slice(&count_u16.to_le_bytes());

        for elem in &a.elements {
            let name_id = elem.name.ok_or(Error::Finalize)?;
            let name_off = self.strings[name_id.idx()].offset;
            if name_off == 0 {
                return Err(Error::Finalize);
            }
            buf.extend_from_slice(&name_off.to_le_bytes());
            let val_u32 = match elem.value {
                ValueRef::Scalar(sid) => {
                    let s = &self.scalars[sid.idx()];
                    match s.kind {
                        ScalarValueKind::Integer(v) | ScalarValueKind::Float(v) => v,
                        ScalarValueKind::Id(target) => self.entity_offset(target),
                        ScalarValueKind::Long(_) | ScalarValueKind::Double(_) => s.offset,
                    }
                }
                ValueRef::Array(arr_id) => self.arrays[arr_id.idx()].offset,
            };
            buf.extend_from_slice(&val_u32.to_le_bytes());
        }

        for elem in &a.elements {
            buf.push(elem.tag);
        }
        Ok(())
    }

    fn write_debug_info_item(&self, did: DebugInfoItemId, buf: &mut Vec<u8>) -> Result<(), Error> {
        let d = &self.debug_infos[did.idx()];
        write_uleb128(buf, u64::from(d.line_num));
        write_uleb128(buf, d.parameters.len() as u64);
        for &p in &d.parameters {
            let off = self.strings[p.idx()].offset;
            write_uleb128(buf, u64::from(off));
        }
        write_uleb128(buf, d.constant_pool.len() as u64);
        buf.extend_from_slice(&d.constant_pool);
        let lnp_idx = self.lnps[d.program.idx()]
            .global_index
            .ok_or(Error::Finalize)?;
        write_uleb128(buf, u64::from(lnp_idx));
        Ok(())
    }

    // --- Deduplication (`ItemDeduper`) ---

    pub(super) fn deduplicate_code_and_debug_info(&mut self) -> Result<(), Error> {
        let mut lnp_deduper: HashMap<Vec<u8>, LnpItemId> = HashMap::new();
        let mut debug_deduper: HashMap<Vec<u8>, DebugInfoItemId> = HashMap::new();
        let mut scratch = Vec::new();

        let regular_class_ids: Vec<ClassItemId> = self
            .class_map
            .values()
            .filter_map(|&c| match c {
                BaseClassId::Regular(id) => Some(id),
                BaseClassId::Foreign(_) => None,
            })
            .collect();

        for cid in regular_class_ids {
            let num_methods = self.classes[cid.idx()].methods.len();
            for mi in 0..num_methods {
                let mid = self.classes[cid.idx()].methods[mi];
                let Some(did) = self.methods[mid.idx()].debug_info else {
                    continue;
                };

                // 1. `DeduplicateLineNumberProgram`
                let lnp_id = self.debug_infos[did.idx()].program;
                let lnp_bytes = self.lnps[lnp_id.idx()].data.clone();
                let canon_lnp = *lnp_deduper.entry(lnp_bytes).or_insert(lnp_id);
                if canon_lnp != lnp_id {
                    self.lnps[lnp_id.idx()].needs_emit = false;
                    self.debug_infos[did.idx()].program = canon_lnp;
                    self.lnps[lnp_id.idx()].in_lnp_index = false;
                    self.lnps[canon_lnp.idx()].ref_count += 1;
                }

                // 2. `DeduplicateDebugInfo`
                scratch.clear();
                self.write_debug_info_item(did, &mut scratch)?;
                let canon_dbg = *debug_deduper.entry(scratch.clone()).or_insert(did);
                if canon_dbg != did {
                    self.debug_infos[did.idx()].needs_emit = false;
                    self.methods[mid.idx()].debug_info = Some(canon_dbg);
                    let prog = self.debug_infos[did.idx()].program;
                    self.lnps[prog.idx()].ref_count =
                        self.lnps[prog.idx()].ref_count.saturating_sub(1);
                }
            }
        }
        Ok(())
    }

    fn deduplicate_annotation_list(
        &mut self,
        ann_list: &mut [AnnotationItemId],
        ann_deduper: &mut HashMap<Vec<u8>, AnnotationItemId>,
        val_deduper: &mut HashMap<Vec<u8>, ValueRef>,
        scratch: &mut Vec<u8>,
    ) -> Result<(), Error> {
        for slot in ann_list.iter_mut() {
            let aid = *slot;
            if self.annotations[aid.idx()]
                .elements
                .iter()
                .any(|e| e.name.is_none_or(|n| self.strings[n.idx()].offset == 0))
            {
                return Err(Error::Finalize);
            }
            let elem_len = self.annotations[aid.idx()].elements.len();
            for ei in 0..elem_len {
                let elem = self.annotations[aid.idx()].elements[ei];
                if !matches!(elem.tag, b'K'..=b'Z' | b'@') {
                    continue;
                }
                scratch.clear();
                match elem.value {
                    ValueRef::Array(arr_id) => self.write_array_value(arr_id, scratch),
                    ValueRef::Scalar(sid) => self.write_scalar_value(sid, scratch),
                }
                let canon_val = *val_deduper.entry(scratch.clone()).or_insert(elem.value);
                if canon_val != elem.value {
                    match elem.value {
                        ValueRef::Array(arr_id) => self.arrays[arr_id.idx()].needs_emit = false,
                        ValueRef::Scalar(sid) => self.scalars[sid.idx()].needs_emit = false,
                    }
                    self.annotations[aid.idx()].elements[ei].value = canon_val;
                }
            }

            scratch.clear();
            self.write_annotation_item(aid, scratch)?;
            let canon_ann = *ann_deduper.entry(scratch.clone()).or_insert(aid);
            if canon_ann != aid {
                self.annotations[aid.idx()].needs_emit = false;
                *slot = canon_ann;
            }
        }
        Ok(())
    }

    pub(super) fn deduplicate_annotations(&mut self) -> Result<(), Error> {
        let mut val_deduper: HashMap<Vec<u8>, ValueRef> = HashMap::new();
        let mut ann_deduper: HashMap<Vec<u8>, AnnotationItemId> = HashMap::new();
        let mut scratch = Vec::new();
        let mut list_buf: Vec<AnnotationItemId> = Vec::new();
        let regular_class_ids: Vec<ClassItemId> = self
            .class_map
            .values()
            .filter_map(|&c| match c {
                BaseClassId::Regular(id) => Some(id),
                BaseClassId::Foreign(_) => None,
            })
            .collect();

        for cid in regular_class_ids {
            list_buf.clear();
            list_buf.extend_from_slice(&self.classes[cid.idx()].annotations);
            self.deduplicate_annotation_list(
                &mut list_buf,
                &mut ann_deduper,
                &mut val_deduper,
                &mut scratch,
            )?;
            self.classes[cid.idx()]
                .annotations
                .copy_from_slice(&list_buf);

            let num_methods = self.classes[cid.idx()].methods.len();
            for mi in 0..num_methods {
                let mid = self.classes[cid.idx()].methods[mi];
                list_buf.clear();
                list_buf.extend_from_slice(&self.methods[mid.idx()].annotations);
                self.deduplicate_annotation_list(
                    &mut list_buf,
                    &mut ann_deduper,
                    &mut val_deduper,
                    &mut scratch,
                )?;
                self.methods[mid.idx()]
                    .annotations
                    .copy_from_slice(&list_buf);
            }

            let num_fields = self.classes[cid.idx()].fields.len();
            for fi in 0..num_fields {
                let fid = self.classes[cid.idx()].fields[fi];
                list_buf.clear();
                list_buf.extend_from_slice(&self.fields[fid.idx()].annotations);
                self.deduplicate_annotation_list(
                    &mut list_buf,
                    &mut ann_deduper,
                    &mut val_deduper,
                    &mut scratch,
                )?;
                self.fields[fid.idx()]
                    .annotations
                    .copy_from_slice(&list_buf);
            }
        }
        Ok(())
    }

    // --- Full Binary Container Emission ---

    fn foreign_region_span(&self) -> Result<(u32, u32), Error> {
        let (Some(&first), Some(&last)) = (self.foreign_items.first(), self.foreign_items.last())
        else {
            return Ok((0, 0));
        };
        let begin = self.boundary_offset(BoundaryItem::Foreign(first));
        let last_off = self.boundary_offset(BoundaryItem::Foreign(last));
        let last_sz = match last {
            ForeignItem::Class(id) => self.foreign_classes[id.idx()]
                .name
                .byte_size()
                .ok_or(Error::Finalize)?,
            ForeignItem::Field(_) => IDX_SIZE + IDX_SIZE + ID_SIZE,
            ForeignItem::Method(id) => {
                IDX_SIZE
                    + IDX_SIZE
                    + ID_SIZE
                    + uleb128_size(u64::from(self.foreign_methods[id.idx()].access_flags))
            }
        };
        let end = last_off.checked_add(last_sz).ok_or(Error::Finalize)?;
        Ok((begin, end - begin))
    }

    fn write_field_item(&self, fid: FieldItemId, buf: &mut Vec<u8>) -> Result<(), Error> {
        let f = &self.fields[fid.idx()];
        let owner_order = f.idx_slots.order_index;
        let cls_idx = self
            .indexed_slots(IndexedRef::Class(f.cls))
            .find(owner_order)
            .ok_or(Error::Finalize)?;
        let ty_idx = self
            .indexed_slots(f.ty.as_indexed())
            .find(owner_order)
            .ok_or(Error::Finalize)?;

        buf.extend_from_slice(
            &u16::try_from(cls_idx)
                .map_err(|_| Error::Finalize)?
                .to_le_bytes(),
        );
        buf.extend_from_slice(
            &u16::try_from(ty_idx)
                .map_err(|_| Error::Finalize)?
                .to_le_bytes(),
        );
        buf.extend_from_slice(&self.strings[f.name.idx()].offset.to_le_bytes());
        write_uleb128(buf, u64::from(f.access_flags));

        if let Some(vref) = f.value {
            match vref {
                ValueRef::Scalar(sid) => {
                    let s = &self.scalars[sid.idx()];
                    match s.kind {
                        ScalarValueKind::Integer(bits) => {
                            buf.push(FIELD_TAG_INT_VALUE);
                            write_sleb128_i32(buf, bits as i32);
                        }
                        ScalarValueKind::Float(bits) => {
                            buf.push(FIELD_TAG_VALUE);
                            buf.extend_from_slice(&bits.to_le_bytes());
                        }
                        ScalarValueKind::Id(target) => {
                            buf.push(FIELD_TAG_VALUE);
                            buf.extend_from_slice(&self.entity_offset(target).to_le_bytes());
                        }
                        ScalarValueKind::Long(_) | ScalarValueKind::Double(_) => {
                            buf.push(FIELD_TAG_VALUE);
                            buf.extend_from_slice(&s.offset.to_le_bytes());
                        }
                    }
                }
                ValueRef::Array(aid) => {
                    buf.push(FIELD_TAG_VALUE);
                    buf.extend_from_slice(&self.arrays[aid.idx()].offset.to_le_bytes());
                }
            }
        }

        for &ann in &f.annotations {
            buf.push(FIELD_TAG_ANNOTATION);
            buf.extend_from_slice(&self.annotations[ann.idx()].offset.to_le_bytes());
        }
        buf.push(FIELD_TAG_NOTHING);
        Ok(())
    }

    fn write_method_item(
        &self,
        mid: MethodItemId,
        bc_version: Version,
        buf: &mut Vec<u8>,
    ) -> Result<(), Error> {
        let m = &self.methods[mid.idx()];
        let owner_order = m.idx_slots.order_index;
        let cls_idx = self
            .indexed_slots(IndexedRef::Class(m.cls))
            .find(owner_order)
            .ok_or(Error::Finalize)?;
        let proto_idx = if bc_version.major() >= API_12_MAJOR {
            INVALID_INDEX_16
        } else {
            let pidx = self
                .indexed_slots(IndexedRef::Proto(m.proto))
                .find(owner_order)
                .ok_or(Error::Finalize)?;
            u16::try_from(pidx).map_err(|_| Error::Finalize)?
        };

        buf.extend_from_slice(
            &u16::try_from(cls_idx)
                .map_err(|_| Error::Finalize)?
                .to_le_bytes(),
        );
        buf.extend_from_slice(&proto_idx.to_le_bytes());
        buf.extend_from_slice(&self.strings[m.name.idx()].offset.to_le_bytes());
        write_uleb128(buf, u64::from(m.access_flags));

        if let Some(cid) = m.code {
            buf.push(METHOD_TAG_CODE);
            buf.extend_from_slice(&self.codes[cid.idx()].offset.to_le_bytes());
        }
        if m.source_lang != sys::SourceLang_PANDA_ASSEMBLY {
            buf.push(METHOD_TAG_SOURCE_LANG);
            buf.push(m.source_lang);
        }
        if let Some(rpa) = m.runtime_param_annotations {
            buf.push(METHOD_TAG_RUNTIME_PARAM_ANNOTATION);
            buf.extend_from_slice(&self.param_annotations[rpa.idx()].offset.to_le_bytes());
        }
        if let Some(did) = m.debug_info {
            buf.push(METHOD_TAG_DEBUG_INFO);
            buf.extend_from_slice(&self.debug_infos[did.idx()].offset.to_le_bytes());
        }
        for &ann in &m.annotations {
            buf.push(METHOD_TAG_ANNOTATION);
            buf.extend_from_slice(&self.annotations[ann.idx()].offset.to_le_bytes());
        }
        if let Some(pa) = m.param_annotations {
            buf.push(METHOD_TAG_PARAM_ANNOTATION);
            buf.extend_from_slice(&self.param_annotations[pa.idx()].offset.to_le_bytes());
        }
        buf.push(METHOD_TAG_NOTHING);
        Ok(())
    }

    fn write_class_item(
        &self,
        cid: ClassItemId,
        bc_version: Version,
        buf: &mut Vec<u8>,
    ) -> Result<(), Error> {
        let c = &self.classes[cid.idx()];
        let owner_order = c.idx_slots.order_index;

        c.name.write(buf)?;
        let super_off = match c.super_class {
            Some(BaseClassId::Regular(id)) => self.classes[id.idx()].offset,
            Some(BaseClassId::Foreign(id)) => self.foreign_classes[id.idx()].offset,
            None => 0,
        };
        buf.extend_from_slice(&super_off.to_le_bytes());
        write_uleb128(buf, u64::from(c.access_flags));
        write_uleb128(buf, c.fields.len() as u64);
        write_uleb128(buf, c.methods.len() as u64);

        if !c.ifaces.is_empty() {
            buf.push(CLASS_TAG_INTERFACES);
            write_uleb128(buf, c.ifaces.len() as u64);
            for &iface in &c.ifaces {
                let idx = self
                    .indexed_slots(iface.as_indexed())
                    .find(owner_order)
                    .ok_or(Error::Finalize)?;
                let idx_u16 = u16::try_from(idx).map_err(|_| Error::Finalize)?;
                buf.extend_from_slice(&idx_u16.to_le_bytes());
            }
        }
        if c.source_lang != sys::SourceLang_PANDA_ASSEMBLY {
            buf.push(CLASS_TAG_SOURCE_LANG);
            buf.push(c.source_lang);
        }
        for &ann in &c.annotations {
            buf.push(CLASS_TAG_ANNOTATION);
            buf.extend_from_slice(&self.annotations[ann.idx()].offset.to_le_bytes());
        }
        if let Some(sf) = c.source_file {
            buf.push(CLASS_TAG_SOURCE_FILE);
            buf.extend_from_slice(&self.strings[sf.idx()].offset.to_le_bytes());
        }
        buf.push(CLASS_TAG_NOTHING);

        for &fid in &c.fields {
            self.write_field_item(fid, buf)?;
        }
        for &mid in &c.methods {
            self.write_method_item(mid, bc_version, buf)?;
        }
        Ok(())
    }

    pub(super) fn write_bytes(&self, bc_version: Version) -> Result<Vec<u8>, Error> {
        if let Some(err) = &self.conflict_error {
            return Err(err.clone());
        }
        let file_size = self.end_offset;
        if file_size < HEADER_SIZE {
            return Err(Error::Finalize);
        }
        let mut buf = Vec::with_capacity(file_size as usize);

        let (foreign_off, foreign_size) = self.foreign_region_span()?;
        let num_classes = u32::try_from(self.class_map.len()).map_err(|_| Error::Finalize)?;
        let num_lnps = u32::try_from(self.lnp_index_entries.len()).map_err(|_| Error::Finalize)?;
        let num_indexes = u32::try_from(self.index_headers.len()).map_err(|_| Error::Finalize)?;

        let class_idx_end = HEADER_SIZE
            .checked_add(num_classes.checked_mul(ID_SIZE).ok_or(Error::Finalize)?)
            .ok_or(Error::Finalize)?;

        let (num_literalarrays, literalarray_idx_off) =
            if contains_literal_array_in_header(bc_version) {
                let n =
                    u32::try_from(self.literal_array_order.len()).map_err(|_| Error::Finalize)?;
                (n, class_idx_end)
            } else {
                (INVALID_INDEX, INVALID_OFFSET)
            };

        // 1. 60-byte Header
        buf.extend_from_slice(&MAGIC);
        buf.extend_from_slice(&0u32.to_le_bytes()); // checksum placeholder at 8..12
        buf.extend_from_slice(bc_version.as_bytes());
        buf.extend_from_slice(&file_size.to_le_bytes());
        buf.extend_from_slice(&foreign_off.to_le_bytes());
        buf.extend_from_slice(&foreign_size.to_le_bytes());
        buf.extend_from_slice(&num_classes.to_le_bytes());
        buf.extend_from_slice(&HEADER_SIZE.to_le_bytes());
        buf.extend_from_slice(&num_lnps.to_le_bytes());
        buf.extend_from_slice(&self.lnp_index_offset.to_le_bytes());
        buf.extend_from_slice(&num_literalarrays.to_le_bytes());
        buf.extend_from_slice(&literalarray_idx_off.to_le_bytes());
        buf.extend_from_slice(&num_indexes.to_le_bytes());
        buf.extend_from_slice(&self.index_section_offset.to_le_bytes());

        // 2. `class_idx` (sorted by MUTF-8 key in `BTreeMap`)
        for &cls in self.class_map.values() {
            let off = match cls {
                BaseClassId::Regular(id) => self.classes[id.idx()].offset,
                BaseClassId::Foreign(id) => self.foreign_classes[id.idx()].offset,
            };
            buf.extend_from_slice(&off.to_le_bytes());
        }

        // 3. `literalarray_idx` (unique handle-creation order when `<= 12.0.6.0`)
        if contains_literal_array_in_header(bc_version) {
            for &lid in &self.literal_array_order {
                buf.extend_from_slice(&self.literal_arrays[lid.idx()].offset.to_le_bytes());
            }
        }

        // 4. `IndexSectionItem`
        for hdr in &self.index_headers {
            buf.extend_from_slice(&self.boundary_offset(hdr.start).to_le_bytes());
            buf.extend_from_slice(&self.boundary_offset(hdr.end).to_le_bytes());
            for table in &hdr.tables {
                if !table.needs_emit {
                    buf.extend_from_slice(&INVALID_INDEX.to_le_bytes());
                    buf.extend_from_slice(&INVALID_OFFSET.to_le_bytes());
                } else {
                    buf.extend_from_slice(&(table.entries.len() as u32).to_le_bytes());
                    buf.extend_from_slice(&table.offset.to_le_bytes());
                }
            }
        }
        for hdr in &self.index_headers {
            for table in &hdr.tables {
                if table.needs_emit {
                    for &dep in table.entries.values() {
                        buf.extend_from_slice(&self.indexed_offset(dep).to_le_bytes());
                    }
                }
            }
        }

        // 5. `foreign_items_`
        for &fitem in &self.foreign_items {
            match fitem {
                ForeignItem::Class(id) => self.foreign_classes[id.idx()].name.write(&mut buf)?,
                ForeignItem::Field(id) => {
                    let ff = &self.foreign_fields[id.idx()];
                    let ord = ff.idx_slots.order_index;
                    let cls_idx = self
                        .indexed_slots(ff.cls.as_indexed())
                        .find(ord)
                        .ok_or(Error::Finalize)?;
                    let ty_idx = self
                        .indexed_slots(ff.ty.as_indexed())
                        .find(ord)
                        .ok_or(Error::Finalize)?;
                    buf.extend_from_slice(
                        &u16::try_from(cls_idx)
                            .map_err(|_| Error::Finalize)?
                            .to_le_bytes(),
                    );
                    buf.extend_from_slice(
                        &u16::try_from(ty_idx)
                            .map_err(|_| Error::Finalize)?
                            .to_le_bytes(),
                    );
                    buf.extend_from_slice(&self.strings[ff.name.idx()].offset.to_le_bytes());
                }
                ForeignItem::Method(id) => {
                    let fm = &self.foreign_methods[id.idx()];
                    let ord = fm.idx_slots.order_index;
                    let cls_idx = self
                        .indexed_slots(fm.cls.as_indexed())
                        .find(ord)
                        .ok_or(Error::Finalize)?;
                    let proto_idx = if bc_version.major() >= API_12_MAJOR {
                        INVALID_INDEX_16
                    } else {
                        let pidx = self
                            .indexed_slots(IndexedRef::Proto(fm.proto))
                            .find(ord)
                            .ok_or(Error::Finalize)?;
                        u16::try_from(pidx).map_err(|_| Error::Finalize)?
                    };
                    buf.extend_from_slice(
                        &u16::try_from(cls_idx)
                            .map_err(|_| Error::Finalize)?
                            .to_le_bytes(),
                    );
                    buf.extend_from_slice(&proto_idx.to_le_bytes());
                    buf.extend_from_slice(&self.strings[fm.name.idx()].offset.to_le_bytes());
                    write_uleb128(&mut buf, u64::from(fm.access_flags));
                }
            }
        }

        // 6. Segment 1 (`regular_items`)
        for &ritem in &self.regular_items {
            match ritem {
                RegularItem::Class(cid) => self.write_class_item(cid, bc_version, &mut buf)?,
                RegularItem::String(id) => self.strings[id.idx()].text.write(&mut buf)?,
                RegularItem::LiteralArray(id) => {
                    let la = &self.literal_arrays[id.idx()];
                    buf.extend_from_slice(&(la.items.len() as u32).to_le_bytes());
                    for &lit in &la.items {
                        match lit {
                            LiteralItemData::B1(v) => buf.push(v),
                            LiteralItemData::B2(v) => buf.extend_from_slice(&v.to_le_bytes()),
                            LiteralItemData::B4(v) => buf.extend_from_slice(&v.to_le_bytes()),
                            LiteralItemData::B8(v) => buf.extend_from_slice(&v.to_le_bytes()),
                            LiteralItemData::String(sid) => {
                                buf.extend_from_slice(
                                    &self.strings[sid.idx()].offset.to_le_bytes(),
                                );
                            }
                            LiteralItemData::Method(mid) => {
                                buf.extend_from_slice(
                                    &self.methods[mid.idx()].offset.to_le_bytes(),
                                );
                            }
                            LiteralItemData::LiteralArray(target_la) => {
                                buf.extend_from_slice(
                                    &self.literal_arrays[target_la.idx()].offset.to_le_bytes(),
                                );
                            }
                        }
                    }
                }
                RegularItem::ScalarValue(id) => {
                    if !self.scalars[id.idx()].needs_emit {
                        continue;
                    }
                    let align = if self.scalars[id.idx()].kind.is_32bit() {
                        4
                    } else {
                        8
                    };
                    align_vec(&mut buf, align);
                    self.write_scalar_value(id, &mut buf);
                }
                RegularItem::ArrayValue(id) => {
                    if !self.arrays[id.idx()].needs_emit {
                        continue;
                    }
                    self.write_array_value(id, &mut buf);
                }
                RegularItem::Proto(id) => {
                    let p = &self.protos[id.idx()];
                    if !p.needs_emit {
                        continue;
                    }
                    align_vec(&mut buf, 2);
                    let ord = p.idx_slots.order_index;
                    for &s in &p.shorty {
                        buf.extend_from_slice(&s.to_le_bytes());
                    }
                    for &r in &p.reference_types {
                        let ridx = self
                            .indexed_slots(r.as_indexed())
                            .find(ord)
                            .ok_or(Error::Finalize)?;
                        buf.extend_from_slice(
                            &u16::try_from(ridx)
                                .map_err(|_| Error::Finalize)?
                                .to_le_bytes(),
                        );
                    }
                }
                RegularItem::PrimitiveType(_) => {}
                RegularItem::ParamAnnotations(id) => {
                    let pa = &self.param_annotations[id.idx()];
                    buf.extend_from_slice(&(pa.annotations.len() as u32).to_le_bytes());
                    for bucket in &pa.annotations {
                        buf.extend_from_slice(&(bucket.len() as u32).to_le_bytes());
                        for &ann in bucket {
                            buf.extend_from_slice(
                                &self.annotations[ann.idx()].offset.to_le_bytes(),
                            );
                        }
                    }
                }
                RegularItem::MethodHandle(id) => {
                    let mh = &self.method_handles[id.idx()];
                    buf.push(mh.handle_type);
                    write_uleb128(&mut buf, u64::from(self.entity_offset(mh.entity)));
                }
            }
        }

        // 7. Segment 2 (`code_and_ann_items`)
        for &citem in &self.code_and_ann_items {
            match citem {
                CodeOrAnnItem::Code(id) => {
                    let c = &self.codes[id.idx()];
                    write_uleb128(&mut buf, u64::from(c.num_vregs));
                    write_uleb128(&mut buf, u64::from(c.num_args));
                    write_uleb128(&mut buf, c.instructions.len() as u64);
                    write_uleb128(&mut buf, c.try_blocks.len() as u64);
                    buf.extend_from_slice(&c.instructions);
                    for tb in &c.try_blocks {
                        write_uleb128(&mut buf, u64::from(tb.start_pc));
                        write_uleb128(&mut buf, u64::from(tb.length));
                        write_uleb128(&mut buf, tb.catches.len() as u64);
                        for cb in &tb.catches {
                            let type_off = match cb.type_class {
                                Some(cls) => {
                                    let idx = self
                                        .get_index_for_method(cls.as_indexed(), cb.owner_method)
                                        .ok_or(Error::Finalize)?;
                                    idx.checked_add(1).ok_or(Error::Finalize)?
                                }
                                None => 0,
                            };
                            write_uleb128(&mut buf, u64::from(type_off));
                            write_uleb128(&mut buf, u64::from(cb.handler_pc));
                            write_uleb128(&mut buf, u64::from(cb.code_size));
                        }
                    }
                }
                CodeOrAnnItem::Annotation(id) => {
                    if !self.annotations[id.idx()].needs_emit {
                        continue;
                    }
                    self.write_annotation_item(id, &mut buf)?;
                }
            }
        }

        // 8. Segment 3 (`debug_and_lnp_items`)
        for &ditem in &self.debug_and_lnp_items {
            match ditem {
                DebugOrLnpItem::Lnp(id) => {
                    if !self.lnps[id.idx()].needs_emit {
                        continue;
                    }
                    buf.extend_from_slice(&self.lnps[id.idx()].data);
                }
                DebugOrLnpItem::DebugInfo(id) => {
                    if !self.debug_infos[id.idx()].needs_emit {
                        continue;
                    }
                    self.write_debug_info_item(id, &mut buf)?;
                }
            }
        }

        // 9. 4-byte align & `LineNumberProgramIndexItem`
        align_vec(&mut buf, 4);
        for &lid in &self.lnp_index_entries {
            buf.extend_from_slice(&self.lnps[lid.idx()].offset.to_le_bytes());
        }

        if buf.len() != file_size as usize {
            return Err(Error::Finalize);
        }

        // 10. Backfill Adler-32 checksum over `&buf[12..]`
        let checksum = crate::adler32_abc(&buf[12..]);
        buf[8..12].copy_from_slice(&checksum.to_le_bytes());

        Ok(buf)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proto_tracks_reference_slots_by_type_id_and_rejects_unbacked_pre_v12() {
        let mut c = ItemContainer::new();
        let ref_pt =
            TypeItemId::Primitive(c.get_or_create_primitive_type(sys::Type_TypeId_REFERENCE));
        let i32_pt = TypeItemId::Primitive(c.get_or_create_primitive_type(sys::Type_TypeId_I32));
        let pid = c.get_or_create_proto(ref_pt, &[i32_pt, ref_pt], Version::new(9, 0, 0, 0));
        assert_eq!(c.protos[pid.idx()].reference_types.len(), 2);
        assert!(matches!(
            c.compute_layout(Version::new(9, 0, 0, 0)),
            Err(Error::Malformed { field: "proto", .. })
        ));
    }

    #[test]
    fn deduplicate_annotations_error_leaves_attached_lists_intact() {
        let mut c = ItemContainer::new();
        let cls = c.get_or_create_global_class();
        let valid_name = c.get_or_create_string(b"k");
        let good_val = c.create_scalar_value(ScalarValueKind::Integer(1));
        let bad_val = c.create_scalar_value(ScalarValueKind::Integer(2));

        let good_ann = c.create_annotation(
            BaseClassId::Regular(cls),
            vec![AnnotationElemEntry {
                name: Some(valid_name),
                value: ValueRef::Scalar(good_val),
                tag: b'7',
            }],
        );
        let bad_ann = c.create_annotation(
            BaseClassId::Regular(cls),
            vec![AnnotationElemEntry {
                name: None,
                value: ValueRef::Scalar(bad_val),
                tag: b'7',
            }],
        );

        let void_pt = TypeItemId::Primitive(c.get_or_create_primitive_type(sys::Type_TypeId_VOID));
        let proto = c.get_or_create_proto(void_pt, &[], Version::new(12, 0, 2, 0));
        let m_name = c.get_or_create_string(b"m");
        let mid = c.class_add_method(cls, m_name, proto, 0);

        c.class_add_annotation(cls, good_ann);
        c.method_add_annotation(mid, bad_ann);
        c.compute_layout(Version::new(12, 0, 2, 0)).unwrap();

        assert_eq!(c.deduplicate_annotations(), Err(Error::Finalize));
        assert_eq!(c.classes[cls.idx()].annotations, vec![good_ann]);
        assert_eq!(c.methods[mid.idx()].annotations, vec![bad_ann]);
    }

    #[test]
    fn class_add_method_maintains_method_comp_by_name_and_overload_order() {
        let mut c = ItemContainer::new();
        let cls = c.get_or_create_global_class();
        let t_void = TypeItemId::Primitive(c.get_or_create_primitive_type(sys::Type_TypeId_VOID));
        let t_i32 = TypeItemId::Primitive(c.get_or_create_primitive_type(sys::Type_TypeId_I32));
        let p0 = c.get_or_create_proto(t_void, &[], Version::new(12, 0, 2, 0));
        let p1 = c.get_or_create_proto(t_void, &[t_i32], Version::new(12, 0, 2, 0));

        let s_zz = c.get_or_create_string(b"zz");
        let s_b = c.get_or_create_string(b"b");
        let s_dup = c.get_or_create_string(b"dup");
        let s_a = c.get_or_create_string(b"a");

        let m_zz = c.class_add_method(cls, s_zz, p0, 0);
        let m_dup0 = c.class_add_method(cls, s_dup, p0, 0);
        let m_b = c.class_add_method(cls, s_b, p0, 0);
        let m_dup1 = c.class_add_method(cls, s_dup, p1, 0);
        let m_a = c.class_add_method(cls, s_a, p0, 0);

        // Order by (utf16_len, mutf8_bytes), preserving insertion order on ties:
        // "a" (1), "b" (1), "zz" (2), "dup"#0 (3), "dup"#1 (3).
        assert_eq!(
            c.classes[cls.idx()].methods,
            vec![m_a, m_b, m_zz, m_dup0, m_dup1]
        );
    }
}
