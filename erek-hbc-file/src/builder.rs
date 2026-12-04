//! Pure-Rust deterministic (`N20`) `.hbc` container builder (`HbcBuilder`, `v84`–`v99`).
//!
//! Produces valid `.hbc` containers accepted directly by Meta's upstream `hermes` VM and
//! `hbcdump` disassembler across both Legacy (`v84`–`v96`) and Hermes V1 (`v98`–`v99`,
//! with `v99` as the canonical production emit target per `ADR-26` §2.2), including 4-byte
//! segment alignments, UTF-16 2-byte storage alignment, Jenkins identifier hashes,
//! `SmallStringTableEntry` + `OverflowStringTableEntry`, version-aware `SLD` buffers +
//! deduplicated `ShapeTableEntry` records, `12B`/`16B` `SmallFuncHeader` + automatic
//! `31B`/`37B`/`36B` overflow `FunctionHeader`, `SwitchImm` / `UIntSwitchImm` /
//! `StringSwitchImm` tables, `HBCExceptionHandlerInfo`, `DebugInfo`, and FIPS 180-4 SHA-1 footers.

use std::borrow::Cow;
use std::collections::BTreeMap;

use erek_hbc_isa::{
    BigIntId, FunctionId, HbcOp, HbcVersion, Label, RegExpId, ShapeId, StringId,
    encode as encode_isa,
};

use crate::debug::{FunctionDebugOffsets, HbcDebugInfo};
use crate::debug_encode::preencode_debug_section;
use crate::error::Error;
use crate::func_encode::{
    EncodedFnSpan, emit_legacy_function_header_and_info, emit_v1_function_header_and_info,
    pad_align4, prepare_v1_function_ops,
};
use crate::header::{BytecodeFileHeader, BytecodeOptions, HEADER_SIZE, V98Variant};
use crate::model::{
    CjsModuleEntry, ExceptionHandlerInfo, FuncKind, FunctionSourceEntry, ProhibitInvoke,
    ShapeTableEntry,
};
use crate::sha1::sha1;
use crate::sld::{SldValue, append_sld_items_for, encode_sld_elements_for};
use crate::strings::{
    HbcBigInt, OverflowStringTableEntry, SmallStringTableEntry, StringKind, StringKindEntry,
    jenkins_hash_ascii, jenkins_hash_utf16,
};

/// Symbolic `try`/`catch` handler expressed in instruction [`Label`]s (`[start, end) -> target`),
/// automatically resolved to byte offsets during [`HbcBuilder::build`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LabelExceptionHandler {
    /// First protected instruction label (inclusive).
    pub start: Label,
    /// First instruction label past the protected region (exclusive; may equal `Label(ops.len() as u32)`).
    pub end: Label,
    /// Target `Catch` landing-pad instruction label.
    pub target: Label,
}

/// Specification for a single function added to [`HbcBuilder`].
#[derive(Clone, Debug)]
pub struct FunctionSpec {
    /// Function display name `StringId`.
    pub name_id: StringId,
    /// Parameter count **including implicit `this` at slot `0`** (`>= 1` for JS functions).
    pub param_count_incl_this: u32,
    /// Virtual register frame size.
    pub frame_size: u32,
    /// Lexical environment slot count (`v84`–`v96`; ignored/zero in `v98`–`v99`).
    pub environment_size: u32,
    /// Property read inline-cache size/max index (combined via `.max(...)` with V1 auto-computed count).
    pub highest_read_cache_index: u8,
    /// Property write inline-cache size/max index (combined via `.max(...)` with V1 auto-computed count).
    pub highest_write_cache_index: u8,
    /// Maximum loop nesting depth (`v98`–`v99`).
    pub loop_depth: u8,
    /// Typed `Number` register bank count (`v98`–`v99`).
    pub number_reg_count: u8,
    /// Non-pointer register bank count (`v98`–`v99`).
    pub non_ptr_reg_count: u8,
    /// Private-name inline-cache slot count (`v98`–`v99`, combined via `.max(...)` with auto-computed count).
    pub private_name_cache_size: u8,
    /// `CacheNewObject` inline-cache slot count (`v98` only, combined via `.max(...)` with auto-computed count).
    pub num_cache_new_object: u8,
    /// Invocation restriction (`ProhibitNone` by default).
    pub prohibit_invoke: ProhibitInvoke,
    /// Function kind (`Normal` / `Generator` / `Async`, `v98`–`v99`).
    pub kind: FuncKind,
    /// ECMAScript `"use strict"` mode flag.
    pub strict_mode: bool,
    /// Semantic [`HbcOp`] instruction sequence assembled via `erek_hbc_isa::encode`.
    pub ops: Vec<HbcOp>,
    /// Explicit byte-offset exception handlers (`[start, end) -> target`).
    pub exception_handlers: Vec<ExceptionHandlerInfo>,
    /// Symbolic `Label`-based exception handlers resolved against `EncodedCode::inst_offsets`.
    pub label_exception_handlers: Vec<LabelExceptionHandler>,
    /// Optional per-function `DebugOffsets` into [`HbcBuilder::set_debug_info`].
    pub debug_offsets: Option<FunctionDebugOffsets>,
}

impl FunctionSpec {
    /// Construct a minimal non-strict [`FunctionSpec`] with `ops`, `param_count_incl_this`, and `frame_size`.
    #[must_use]
    pub fn new(
        name_id: StringId,
        param_count_incl_this: u32,
        frame_size: u32,
        ops: Vec<HbcOp>,
    ) -> Self {
        Self {
            name_id,
            param_count_incl_this,
            frame_size,
            environment_size: 0,
            highest_read_cache_index: 0,
            highest_write_cache_index: 0,
            loop_depth: 0,
            number_reg_count: 0,
            non_ptr_reg_count: 0,
            private_name_cache_size: 0,
            num_cache_new_object: 0,
            prohibit_invoke: ProhibitInvoke::ProhibitNone,
            kind: FuncKind::Normal,
            strict_mode: false,
            ops,
            exception_handlers: Vec::new(),
            label_exception_handlers: Vec::new(),
            debug_offsets: None,
        }
    }
}

#[derive(Clone, Debug)]
enum RawStringPayload {
    Latin1(Vec<u8>),
    Utf16(Vec<u16>),
}

#[derive(Clone, Debug)]
struct PendingString {
    payload: RawStringPayload,
    is_identifier: bool,
    hash: Option<u32>,
}

/// Deterministic pure-Rust `.hbc` container builder (`v84`–`v99`).
#[derive(Clone, Debug)]
pub struct HbcBuilder {
    version: HbcVersion,
    v98_variant: Option<V98Variant>,
    options: BytecodeOptions,
    source_hash: [u8; 20],
    global_code_index: u32,
    segment_id: u32,
    strings: Vec<PendingString>,
    array_buffer: Vec<u8>,
    obj_key_buffer: Vec<u8>,
    obj_value_buffer: Vec<u8>,
    obj_shapes: Vec<ShapeTableEntry>,
    shape_dedup: BTreeMap<Vec<u8>, ShapeId>,
    bigints: Vec<Vec<u8>>,
    regexps: Vec<Vec<u8>>,
    cjs_modules: Vec<CjsModuleEntry>,
    function_sources: Vec<FunctionSourceEntry>,
    functions: Vec<FunctionSpec>,
    debug_info: Option<HbcDebugInfo>,
    epilogue: Vec<u8>,
}

impl HbcBuilder {
    /// Create a new empty `.hbc` container builder targeting `version`.
    #[must_use]
    pub fn new(version: HbcVersion) -> Self {
        Self {
            version,
            v98_variant: (version == HbcVersion::V98).then_some(V98Variant::Release),
            options: BytecodeOptions::default(),
            source_hash: [0u8; 20],
            global_code_index: 0,
            segment_id: 0,
            strings: Vec::new(),
            array_buffer: Vec::new(),
            obj_key_buffer: Vec::new(),
            obj_value_buffer: Vec::new(),
            obj_shapes: Vec::new(),
            shape_dedup: BTreeMap::new(),
            bigints: Vec::new(),
            regexps: Vec::new(),
            cjs_modules: Vec::new(),
            function_sources: Vec::new(),
            functions: Vec::new(),
            debug_info: None,
            epilogue: Vec::new(),
        }
    }

    /// Select [`V98Variant::Release`] vs [`V98Variant::Early`] when targeting `HbcVersion::V98`.
    pub fn set_v98_variant(&mut self, variant: V98Variant) -> &mut Self {
        if self.version == HbcVersion::V98 {
            self.v98_variant = Some(variant);
        }
        self
    }

    /// Override `BytecodeOptions` flags in the header.
    pub fn set_options(&mut self, options: BytecodeOptions) -> &mut Self {
        self.options = options;
        self
    }

    /// Set the 20-byte `sourceHash` field in `BytecodeFileHeader`.
    pub fn set_source_hash(&mut self, source_hash: [u8; 20]) -> &mut Self {
        self.source_hash = source_hash;
        self
    }

    /// Set `globalCodeIndex` (defaults to `0`).
    pub fn set_global_code_index(&mut self, id: FunctionId) -> &mut Self {
        self.global_code_index = id.0;
        self
    }

    /// Set `segmentID` (defaults to `0`).
    pub fn set_segment_id(&mut self, segment_id: u32) -> &mut Self {
        self.segment_id = segment_id;
        self
    }

    /// Set trailing epilogue metadata appended after `BytecodeFileFooter`.
    pub fn set_epilogue(&mut self, epilogue: Vec<u8>) -> &mut Self {
        self.epilogue = epilogue;
        self
    }

    /// Append a non-identifier string (`ASCII` when all code points `<= 0x7F`, else `UTF-16LE`).
    pub fn add_string(&mut self, s: &str) -> StringId {
        let id = StringId(self.strings.len() as u32);
        let payload = if s.is_ascii() {
            RawStringPayload::Latin1(s.as_bytes().to_vec())
        } else {
            RawStringPayload::Utf16(s.encode_utf16().collect())
        };
        self.strings.push(PendingString {
            payload,
            is_identifier: false,
            hash: None,
        });
        id
    }

    /// Append an `Identifier`-kind string and compute its exact Jenkins hash (`HashString.h`).
    pub fn add_identifier(&mut self, s: &str) -> StringId {
        let id = StringId(self.strings.len() as u32);
        let (payload, hash) = if s.is_ascii() {
            let b = s.as_bytes().to_vec();
            let h = jenkins_hash_ascii(&b);
            (RawStringPayload::Latin1(b), h)
        } else {
            let u: Vec<u16> = s.encode_utf16().collect();
            let h = jenkins_hash_utf16(&u);
            (RawStringPayload::Utf16(u), h)
        };
        self.strings.push(PendingString {
            payload,
            is_identifier: true,
            hash: Some(hash),
        });
        id
    }

    /// Append a raw UTF-16 code-unit string (supporting unpaired surrogates like `0xD800`).
    pub fn add_utf16_string(&mut self, units: &[u16], is_identifier: bool) -> StringId {
        let id = StringId(self.strings.len() as u32);
        let hash = is_identifier.then(|| jenkins_hash_utf16(units));
        self.strings.push(PendingString {
            payload: RawStringPayload::Utf16(units.to_vec()),
            is_identifier,
            hash,
        });
        id
    }

    /// Append an 8-bit Latin-1 (`0x00..=0xFF`) string entry directly.
    pub fn add_latin1_string(&mut self, bytes: &[u8], is_identifier: bool) -> StringId {
        let id = StringId(self.strings.len() as u32);
        let hash = is_identifier.then(|| jenkins_hash_ascii(bytes));
        self.strings.push(PendingString {
            payload: RawStringPayload::Latin1(bytes.to_vec()),
            is_identifier,
            hash,
        });
        id
    }

    /// Append a `BigInt` from signed `i128` (`v89+`).
    pub fn add_bigint(&mut self, value: i128) -> Result<BigIntId, Error> {
        let bi = HbcBigInt::from_i128(value);
        self.add_bigint_bytes(bi.raw_bytes)
    }

    /// Append a `BigInt` from raw signed little-endian two's-complement bytes (`v89+`).
    pub fn add_bigint_bytes(&mut self, le_bytes: Vec<u8>) -> Result<BigIntId, Error> {
        if !self.version.has_bigint_table() {
            return Err(Error::VersionFeatureUnsupported {
                version: self.version,
                feature: "BigInt pool",
            });
        }
        let id = BigIntId(self.bigints.len() as u32);
        self.bigints.push(le_bytes);
        Ok(id)
    }

    /// Append a serialized `RegExp` bytecode program (`RegexBytecodeHeader` + instructions).
    pub fn add_regexp(&mut self, bytecode: Vec<u8>) -> RegExpId {
        let id = RegExpId(self.regexps.len() as u32);
        self.regexps.push(bytecode);
        id
    }

    /// Append `items` to `arrayBuffer` (`v84`–`v96`) or `literalValueBuffer` (`v98`–`v99`),
    /// returning `array_buf_idx`.
    pub fn append_array_sld(&mut self, items: &[SldValue]) -> Result<u32, Error> {
        append_sld_items_for(&mut self.array_buffer, items, self.version, false)
    }

    /// Encode `elements` into `arrayBuffer` / `literalValueBuffer` for `self.version`,
    /// returning `(byte_offset, element_count)`.
    pub fn add_array_literal(&mut self, elements: &[SldValue]) -> Result<(u32, u32), Error> {
        let count = u32::try_from(elements.len()).map_err(|_| Error::BuilderOverflow {
            context: "array literal element count",
        })?;
        let off = append_sld_items_for(&mut self.array_buffer, elements, self.version, false)?;
        Ok((off, count))
    }

    /// Register or deterministically deduplicate (`N20`) an object shape in `objShapeTable` (`v98`–`v99`),
    /// returning its [`ShapeId`].
    pub fn add_object_shape(&mut self, keys: &[SldValue]) -> Result<ShapeId, Error> {
        if !self.version.is_v1() {
            return Err(Error::VersionFeatureUnsupported {
                version: self.version,
                feature: "object shape table",
            });
        }
        let encoded_keys = encode_sld_elements_for(keys, self.version, true)?;
        if let Some(&existing_id) = self.shape_dedup.get(&encoded_keys) {
            return Ok(existing_id);
        }
        let key_buffer_offset =
            u32::try_from(self.obj_key_buffer.len()).map_err(|_| Error::BuilderOverflow {
                context: "objKeyBuffer offset",
            })?;
        let num_props = u32::try_from(keys.len()).map_err(|_| Error::BuilderOverflow {
            context: "ShapeTableEntry numProps",
        })?;
        let shape_id_u32 =
            u32::try_from(self.obj_shapes.len()).map_err(|_| Error::BuilderOverflow {
                context: "objShapeTableCount",
            })?;
        let new_key_len = self
            .obj_key_buffer
            .len()
            .checked_add(encoded_keys.len())
            .ok_or(Error::BuilderOverflow {
                context: "objKeyBuffer size",
            })?;
        let _ = u32::try_from(new_key_len).map_err(|_| Error::BuilderOverflow {
            context: "objKeyBuffer size",
        })?;

        self.obj_key_buffer.extend_from_slice(&encoded_keys);
        let shape_id = ShapeId(shape_id_u32);
        self.obj_shapes.push(ShapeTableEntry {
            key_buffer_offset,
            num_props,
        });
        self.shape_dedup.insert(encoded_keys, shape_id);
        Ok(shape_id)
    }

    /// Encode a Hermes V1 (`v98`–`v99`) object literal into deduplicated `objShapeTable` +
    /// `literalValueBuffer`, returning `(shape_id, val_buf_idx)`.
    pub fn add_v1_object_literal(
        &mut self,
        keys: &[SldValue],
        values: &[SldValue],
    ) -> Result<(ShapeId, u32), Error> {
        if !self.version.is_v1() {
            return Err(Error::VersionFeatureUnsupported {
                version: self.version,
                feature: "V1 shape-based object literal",
            });
        }
        if keys.len() != values.len() {
            return Err(Error::SldKeyValueLengthMismatch {
                keys: keys.len(),
                values: values.len(),
            });
        }
        let shape_id = self.add_object_shape(keys)?;
        let val_off = append_sld_items_for(&mut self.array_buffer, values, self.version, false)?;
        Ok((shape_id, val_off))
    }

    /// Append `(keys, values)` to Legacy `(objKeyBuffer, objValueBuffer)` (`v84`–`v96`),
    /// returning `(key_buf_idx, val_buf_idx)`.
    pub fn append_object_sld(
        &mut self,
        keys: &[SldValue],
        values: &[SldValue],
    ) -> Result<(u32, u32), Error> {
        if self.version.is_v1() {
            return Err(Error::VersionFeatureUnsupported {
                version: self.version,
                feature: "legacy dual-buffer object SLD (use add_v1_object_literal)",
            });
        }
        if keys.len() != values.len() {
            return Err(Error::SldKeyValueLengthMismatch {
                keys: keys.len(),
                values: values.len(),
            });
        }
        let k_off = append_sld_items_for(&mut self.obj_key_buffer, keys, self.version, true)?;
        let v_off = append_sld_items_for(&mut self.obj_value_buffer, values, self.version, false)?;
        Ok((k_off, v_off))
    }

    /// Append a CommonJS module table entry (`Dynamic` vs `Static` must match `options.cjs_modules_statically_resolved`).
    pub fn add_cjs_module(&mut self, entry: CjsModuleEntry) -> &mut Self {
        if matches!(entry, CjsModuleEntry::Static { .. }) {
            self.options.cjs_modules_statically_resolved = true;
        }
        self.cjs_modules.push(entry);
        self
    }

    /// Append a `(function_id, string_id)` entry to `functionSourceTable`.
    pub fn add_function_source(
        &mut self,
        function_id: FunctionId,
        string_id: StringId,
    ) -> &mut Self {
        self.function_sources.push(FunctionSourceEntry {
            function_id,
            string_id,
        });
        self
    }

    /// Append a function to the module and return its assigned [`FunctionId`].
    pub fn add_function(&mut self, spec: FunctionSpec) -> FunctionId {
        let id = FunctionId(self.functions.len() as u32);
        self.functions.push(spec);
        id
    }

    /// Attach a global [`HbcDebugInfo`] table to be serialized at `debugInfoOffset`.
    pub fn set_debug_info(&mut self, debug_info: HbcDebugInfo) -> &mut Self {
        self.debug_info = Some(debug_info);
        self
    }

    /// Assemble all tables, function bodies, jump/switch tables, metadata, debug info, and SHA-1 footer
    /// into a complete `.hbc` byte vector.
    pub fn build(&self) -> Result<Vec<u8>, Error> {
        let is_v1 = self.version.is_v1();
        let (prepared_ops, num_string_switch_imms): (Vec<Cow<'_, [HbcOp]>>, u32) = if is_v1 {
            let (ops_vec, ssi_cnt) = prepare_v1_function_ops(&self.functions)?;
            if self.version == HbcVersion::V98
                && self.v98_variant == Some(V98Variant::Early)
                && ssi_cnt > 0
            {
                return Err(Error::VersionFeatureUnsupported {
                    version: self.version,
                    feature: "StringSwitchImm in V98Variant::Early",
                });
            }
            (ops_vec, ssi_cnt)
        } else {
            (
                self.functions
                    .iter()
                    .map(|f| Cow::Borrowed(f.ops.as_slice()))
                    .collect(),
                0,
            )
        };

        let empty_dbg = HbcDebugInfo::default();
        let pre_dbg = preencode_debug_section(
            self.version,
            self.v98_variant,
            self.debug_info.as_ref().unwrap_or(&empty_dbg),
        )?;

        let mut string_kinds: Vec<StringKindEntry> = Vec::new();
        let mut ident_hashes: Vec<u32> = Vec::new();
        for ps in &self.strings {
            let kind = if ps.is_identifier {
                if let Some(h) = ps.hash {
                    ident_hashes.push(h);
                }
                StringKind::Identifier
            } else {
                StringKind::String
            };
            if let Some(last) = string_kinds.last_mut()
                && last.kind == kind
                && last.count < StringKindEntry::MAX_COUNT
            {
                last.count += 1;
            } else {
                string_kinds.push(StringKindEntry { kind, count: 1 });
            }
        }

        let mut string_storage: Vec<u8> = Vec::new();
        let mut raw_str_spans: Vec<(bool, u32, u32)> = vec![(false, 0, 0); self.strings.len()];
        for (idx, ps) in self.strings.iter().enumerate() {
            if let RawStringPayload::Latin1(b) = &ps.payload {
                let off =
                    u32::try_from(string_storage.len()).map_err(|_| Error::BuilderOverflow {
                        context: "stringStorage offset",
                    })?;
                let len = u32::try_from(b.len()).map_err(|_| Error::BuilderOverflow {
                    context: "Latin1 string length",
                })?;
                string_storage.extend_from_slice(b);
                raw_str_spans[idx] = (false, off, len);
            }
        }
        for (idx, ps) in self.strings.iter().enumerate() {
            if let RawStringPayload::Utf16(units) = &ps.payload {
                if !units.is_empty() && (string_storage.len() & 1) != 0 {
                    string_storage.push(0);
                }
                let off =
                    u32::try_from(string_storage.len()).map_err(|_| Error::BuilderOverflow {
                        context: "stringStorage UTF-16 offset",
                    })?;
                let len = u32::try_from(units.len()).map_err(|_| Error::BuilderOverflow {
                    context: "UTF-16 string length",
                })?;
                for &u in units {
                    string_storage.extend_from_slice(&u.to_le_bytes());
                }
                raw_str_spans[idx] = (true, off, len);
            }
        }

        let mut small_strings = Vec::with_capacity(self.strings.len());
        let mut overflow_strings: Vec<OverflowStringTableEntry> = Vec::new();
        for &(is_utf16, off, len) in &raw_str_spans {
            if off < SmallStringTableEntry::INVALID_OFFSET
                && len < u32::from(SmallStringTableEntry::INVALID_LENGTH)
            {
                small_strings.push(SmallStringTableEntry {
                    is_utf16,
                    offset: off,
                    length: len as u8,
                });
            } else {
                let ov_idx =
                    u32::try_from(overflow_strings.len()).map_err(|_| Error::BuilderOverflow {
                        context: "overflowStringCount",
                    })?;
                if ov_idx >= SmallStringTableEntry::INVALID_OFFSET {
                    return Err(Error::BuilderOverflow {
                        context: "overflowStringTable 23-bit index",
                    });
                }
                overflow_strings.push(OverflowStringTableEntry {
                    offset: off,
                    length: len,
                });
                small_strings.push(SmallStringTableEntry {
                    is_utf16,
                    offset: ov_idx,
                    length: SmallStringTableEntry::INVALID_LENGTH,
                });
            }
        }

        let mut bigint_table = Vec::with_capacity(self.bigints.len());
        let mut bigint_storage = Vec::new();
        for bi in &self.bigints {
            let off = u32::try_from(bigint_storage.len()).map_err(|_| Error::BuilderOverflow {
                context: "bigIntStorage",
            })?;
            let len = u32::try_from(bi.len()).map_err(|_| Error::BuilderOverflow {
                context: "BigInt byte length",
            })?;
            bigint_storage.extend_from_slice(bi);
            bigint_table.push((off, len));
        }

        let mut regexp_table = Vec::with_capacity(self.regexps.len());
        let mut regexp_storage = Vec::new();
        for re in &self.regexps {
            let off = u32::try_from(regexp_storage.len()).map_err(|_| Error::BuilderOverflow {
                context: "regExpStorage",
            })?;
            let len = u32::try_from(re.len()).map_err(|_| Error::BuilderOverflow {
                context: "RegExp byte length",
            })?;
            regexp_storage.extend_from_slice(re);
            regexp_table.push((off, len));
        }

        let mut buf = vec![0u8; HEADER_SIZE];
        let func_headers_pos = buf.len();
        let func_header_stride = if is_v1 { 12usize } else { 16usize };
        buf.resize(
            func_headers_pos + self.functions.len() * func_header_stride,
            0,
        );

        pad_align4(&mut buf);
        for sk in &string_kinds {
            buf.extend_from_slice(&sk.to_u32().to_le_bytes());
        }
        pad_align4(&mut buf);
        for &h in &ident_hashes {
            buf.extend_from_slice(&h.to_le_bytes());
        }
        pad_align4(&mut buf);
        for ss in &small_strings {
            buf.extend_from_slice(&ss.to_u32().to_le_bytes());
        }
        pad_align4(&mut buf);
        for ov in &overflow_strings {
            buf.extend_from_slice(&ov.offset.to_le_bytes());
            buf.extend_from_slice(&ov.length.to_le_bytes());
        }
        pad_align4(&mut buf);
        buf.extend_from_slice(&string_storage);

        if is_v1 {
            pad_align4(&mut buf);
            buf.extend_from_slice(&self.array_buffer);
            pad_align4(&mut buf);
            buf.extend_from_slice(&self.obj_key_buffer);
            pad_align4(&mut buf);
            for sh in &self.obj_shapes {
                buf.extend_from_slice(&sh.key_buffer_offset.to_le_bytes());
                buf.extend_from_slice(&sh.num_props.to_le_bytes());
            }
        } else {
            pad_align4(&mut buf);
            buf.extend_from_slice(&self.array_buffer);
            pad_align4(&mut buf);
            buf.extend_from_slice(&self.obj_key_buffer);
            pad_align4(&mut buf);
            buf.extend_from_slice(&self.obj_value_buffer);
        }

        if self.version.has_bigint_table() {
            pad_align4(&mut buf);
            for &(off, len) in &bigint_table {
                buf.extend_from_slice(&off.to_le_bytes());
                buf.extend_from_slice(&len.to_le_bytes());
            }
            pad_align4(&mut buf);
            buf.extend_from_slice(&bigint_storage);
        }

        pad_align4(&mut buf);
        for &(off, len) in &regexp_table {
            buf.extend_from_slice(&off.to_le_bytes());
            buf.extend_from_slice(&len.to_le_bytes());
        }
        pad_align4(&mut buf);
        buf.extend_from_slice(&regexp_storage);

        pad_align4(&mut buf);
        for entry in &self.cjs_modules {
            let (a, b) = match *entry {
                CjsModuleEntry::Dynamic {
                    filename_id,
                    function_id,
                } => (filename_id.0, function_id.0),
                CjsModuleEntry::Static {
                    module_id,
                    function_id,
                } => (module_id, function_id.0),
            };
            buf.extend_from_slice(&a.to_le_bytes());
            buf.extend_from_slice(&b.to_le_bytes());
        }
        pad_align4(&mut buf);
        for fs in &self.function_sources {
            buf.extend_from_slice(&fs.function_id.0.to_le_bytes());
            buf.extend_from_slice(&fs.string_id.0.to_le_bytes());
        }

        pad_align4(&mut buf);
        let mut assembled_spans: Vec<(u32, u32, Vec<ExceptionHandlerInfo>)> =
            Vec::with_capacity(self.functions.len());

        for (fn_idx, spec) in self.functions.iter().enumerate() {
            let func_offset = u32::try_from(buf.len()).map_err(|_| Error::BuilderOverflow {
                context: "function bytecode offset",
            })?;
            let base_align_mod4 = (func_offset & 3) as u8;
            let ops_slice = prepared_ops[fn_idx].as_ref();
            let enc = encode_isa(self.version, ops_slice, base_align_mod4).map_err(|source| {
                Error::BuilderIsaEncode {
                    func_id: fn_idx as u32,
                    source,
                }
            })?;
            let bc_size = u32::try_from(enc.code.len()).map_err(|_| Error::BuilderOverflow {
                context: "bytecode_size_in_bytes",
            })?;
            buf.extend_from_slice(&enc.code);
            buf.extend_from_slice(&enc.jump_tables);

            let mut handlers = spec.exception_handlers.clone();
            for lh in &spec.label_exception_handlers {
                let resolve_lbl = |lbl: Label| -> Result<u32, Error> {
                    if (lbl.0 as usize) == enc.inst_offsets.len() {
                        Ok(bc_size)
                    } else {
                        enc.inst_offsets.get(lbl.0 as usize).copied().ok_or(
                            Error::InvalidExceptionHandler {
                                func_id: fn_idx as u32,
                                handler_idx: handlers.len() as u32,
                                start: lbl.0,
                                end: lbl.0,
                                target: lbl.0,
                                bytecode_size: bc_size,
                            },
                        )
                    }
                };
                handlers.push(ExceptionHandlerInfo {
                    start: resolve_lbl(lh.start)?,
                    end: resolve_lbl(lh.end)?,
                    target: resolve_lbl(lh.target)?,
                });
            }
            assembled_spans.push((func_offset, bc_size, handlers));
        }

        pad_align4(&mut buf);
        for (fn_idx, spec) in self.functions.iter().enumerate() {
            let (func_offset, bc_size, ref handlers) = assembled_spans[fn_idx];
            let hdr_slot = func_headers_pos + fn_idx * func_header_stride;
            let span = EncodedFnSpan {
                fn_idx: fn_idx as u32,
                spec,
                effective_ops: prepared_ops[fn_idx].as_ref(),
                func_offset,
                bc_size,
                handlers,
            };
            if is_v1 {
                let small12 = emit_v1_function_header_and_info(
                    self.version,
                    &span,
                    &pre_dbg.func_src_offsets,
                    &mut buf,
                )?;
                buf[hdr_slot..hdr_slot + 12].copy_from_slice(&small12);
            } else {
                let small16 = emit_legacy_function_header_and_info(
                    self.version,
                    &span,
                    &pre_dbg.func_src_offsets,
                    &mut buf,
                )?;
                buf[hdr_slot..hdr_slot + 16].copy_from_slice(&small16);
            }
        }

        pad_align4(&mut buf);
        let debug_info_offset = u32::try_from(buf.len()).map_err(|_| Error::BuilderOverflow {
            context: "debugInfoOffset",
        })?;
        buf.extend_from_slice(&pre_dbg.bytes);

        let file_length =
            u32::try_from(buf.len().saturating_add(20)).map_err(|_| Error::BuilderOverflow {
                context: "fileLength",
            })?;
        let lit_val_size = if is_v1 {
            self.array_buffer.len() as u32
        } else {
            0
        };
        let mut effective_options = self.options;
        if is_v1 {
            effective_options.has_async = false;
        }
        let header = BytecodeFileHeader {
            version: self.version,
            source_hash: self.source_hash,
            file_length,
            global_code_index: self.global_code_index,
            function_count: self.functions.len() as u32,
            string_kind_count: string_kinds.len() as u32,
            identifier_count: ident_hashes.len() as u32,
            string_count: small_strings.len() as u32,
            overflow_string_count: overflow_strings.len() as u32,
            string_storage_size: string_storage.len() as u32,
            bigint_count: bigint_table.len() as u32,
            bigint_storage_size: bigint_storage.len() as u32,
            regexp_count: regexp_table.len() as u32,
            regexp_storage_size: regexp_storage.len() as u32,
            array_buffer_size: self.array_buffer.len() as u32,
            obj_key_buffer_size: self.obj_key_buffer.len() as u32,
            obj_value_buffer_size: if is_v1 {
                0
            } else {
                self.obj_value_buffer.len() as u32
            },
            literal_value_buffer_size: lit_val_size,
            obj_shape_table_count: self.obj_shapes.len() as u32,
            num_string_switch_imms,
            segment_id: self.segment_id,
            cjs_module_count: self.cjs_modules.len() as u32,
            function_source_count: self.function_sources.len() as u32,
            debug_info_offset,
            options: effective_options,
            v98_variant: if self.version == HbcVersion::V98 {
                Some(self.v98_variant.unwrap_or(V98Variant::Release))
            } else {
                None
            },
        };
        buf[..HEADER_SIZE].copy_from_slice(&header.to_bytes());

        let footer_digest = sha1(&buf);
        buf.extend_from_slice(&footer_digest);
        if !self.epilogue.is_empty() {
            buf.extend_from_slice(&self.epilogue);
        }

        Ok(buf)
    }
}
