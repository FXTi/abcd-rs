//! Pure-Rust deterministic (`N20`) `.hbc` container builder (`HbcBuilder`).
//!
//! Produces valid `.hbc` containers (`v84`–`v96`) accepted directly by Meta's upstream
//! `hermes` VM and `hbcdump` disassembler, including 4-byte segment alignments, UTF-16
//! 2-byte storage alignment, Jenkins identifier hashes, `SmallStringTableEntry` +
//! `OverflowStringTableEntry`, `SmallFuncHeader` + automatic 31-byte overflow `FunctionHeader`,
//! `SwitchImm` jump tables, `HBCExceptionHandlerInfo`, `DebugInfo`, and FIPS 180-4 SHA-1 footers.

use erek_hbc_isa::{
    BigIntId, FunctionId, HbcOp, HbcVersion, Label, RegExpId, StringId, encode as encode_isa,
};

use crate::debug::{FunctionDebugOffsets, HbcDebugInfo};
use crate::debug_encode::encode_debug_section;
use crate::error::Error;
use crate::func_decode::LARGE_FUNC_HEADER_SIZE;
use crate::header::{BytecodeFileHeader, BytecodeOptions, HEADER_SIZE};
use crate::model::{
    CjsModuleEntry, ExceptionHandlerInfo, FunctionHeaderFlags, FunctionSourceEntry, ProhibitInvoke,
};
use crate::sha1::sha1;
use crate::sld::{SldValue, append_sld_items};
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
    /// Lexical environment slot count.
    pub environment_size: u32,
    /// Highest property read inline-cache index (`0` = disabled).
    pub highest_read_cache_index: u8,
    /// Highest property write inline-cache index (`0` = disabled).
    pub highest_write_cache_index: u8,
    /// Invocation restriction (`ProhibitNone` by default).
    pub prohibit_invoke: ProhibitInvoke,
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
            prohibit_invoke: ProhibitInvoke::ProhibitNone,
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

/// Deterministic pure-Rust `.hbc` container builder (`v84`–`v96`).
#[derive(Clone, Debug)]
pub struct HbcBuilder {
    version: HbcVersion,
    options: BytecodeOptions,
    source_hash: [u8; 20],
    global_code_index: u32,
    segment_id: u32,
    strings: Vec<PendingString>,
    array_buffer: Vec<u8>,
    obj_key_buffer: Vec<u8>,
    obj_value_buffer: Vec<u8>,
    bigints: Vec<Vec<u8>>,
    regexps: Vec<Vec<u8>>,
    cjs_modules: Vec<CjsModuleEntry>,
    function_sources: Vec<FunctionSourceEntry>,
    functions: Vec<FunctionSpec>,
    debug_info: Option<HbcDebugInfo>,
    epilogue: Vec<u8>,
}

#[inline]
fn pad_align4(buf: &mut Vec<u8>) {
    while (buf.len() & 3) != 0 {
        buf.push(0);
    }
}

impl HbcBuilder {
    /// Create a new empty `.hbc` container builder targeting `version`.
    #[must_use]
    pub fn new(version: HbcVersion) -> Self {
        Self {
            version,
            options: BytecodeOptions::default(),
            source_hash: [0u8; 20],
            global_code_index: 0,
            segment_id: 0,
            strings: Vec::new(),
            array_buffer: Vec::new(),
            obj_key_buffer: Vec::new(),
            obj_value_buffer: Vec::new(),
            bigints: Vec::new(),
            regexps: Vec::new(),
            cjs_modules: Vec::new(),
            function_sources: Vec::new(),
            functions: Vec::new(),
            debug_info: None,
            epilogue: Vec::new(),
        }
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

    /// Append `items` to `arrayBuffer` in SLD RLE format, returning `array_buf_idx`.
    pub fn append_array_sld(&mut self, items: &[SldValue]) -> Result<u32, Error> {
        append_sld_items(&mut self.array_buffer, items)
    }

    /// Append `(keys, values)` to `(objKeyBuffer, objValueBuffer)`, returning `(key_buf_idx, val_buf_idx)`.
    pub fn append_object_sld(
        &mut self,
        keys: &[SldValue],
        values: &[SldValue],
    ) -> Result<(u32, u32), Error> {
        if keys.len() != values.len() {
            return Err(Error::SldKeyValueLengthMismatch {
                keys: keys.len(),
                values: values.len(),
            });
        }
        let k_off = append_sld_items(&mut self.obj_key_buffer, keys)?;
        let v_off = append_sld_items(&mut self.obj_value_buffer, values)?;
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

    /// Assemble all tables, function bodies, jump tables, metadata, debug info, and SHA-1 footer
    /// into a complete `.hbc` byte vector.
    pub fn build(&self) -> Result<Vec<u8>, Error> {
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
        buf.resize(func_headers_pos + self.functions.len() * 16, 0);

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
        pad_align4(&mut buf);
        buf.extend_from_slice(&self.array_buffer);
        pad_align4(&mut buf);
        buf.extend_from_slice(&self.obj_key_buffer);
        pad_align4(&mut buf);
        buf.extend_from_slice(&self.obj_value_buffer);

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
            let enc = encode_isa(self.version, &spec.ops, base_align_mod4).map_err(|source| {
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
            let has_eh = !handlers.is_empty();
            let has_dbg = spec.debug_offsets.is_some();
            let base_flags = FunctionHeaderFlags {
                prohibit_invoke: spec.prohibit_invoke,
                strict_mode: spec.strict_mode,
                has_exception_handler: has_eh,
                has_debug_info: has_dbg,
                overflowed: false,
            };

            pad_align4(&mut buf);
            let candidate_info_off =
                u32::try_from(buf.len()).map_err(|_| Error::BuilderOverflow {
                    context: "infoOffset",
                })?;

            let overflows = func_offset >= (1 << 25)
                || spec.param_count_incl_this >= (1 << 7)
                || bc_size >= (1 << 15)
                || spec.name_id.0 >= (1 << 17)
                || candidate_info_off >= (1 << 25)
                || spec.frame_size >= (1 << 7)
                || spec.environment_size >= (1 << 8);

            let small_bytes = if overflows {
                let large_off = u32::try_from(buf.len()).map_err(|_| Error::BuilderOverflow {
                    context: "large FunctionHeader offset",
                })?;
                buf.extend_from_slice(&func_offset.to_le_bytes());
                buf.extend_from_slice(&spec.param_count_incl_this.to_le_bytes());
                buf.extend_from_slice(&bc_size.to_le_bytes());
                buf.extend_from_slice(&spec.name_id.0.to_le_bytes());
                buf.extend_from_slice(&large_off.to_le_bytes());
                buf.extend_from_slice(&spec.frame_size.to_le_bytes());
                buf.extend_from_slice(&spec.environment_size.to_le_bytes());
                buf.push(spec.highest_read_cache_index);
                buf.push(spec.highest_write_cache_index);
                buf.push(base_flags.to_u8());
                debug_assert_eq!(buf.len() - (large_off as usize), LARGE_FUNC_HEADER_SIZE);

                let mut s_flags = base_flags;
                s_flags.overflowed = true;
                pack_small_func_header(
                    large_off & 0xFFFF,
                    0,
                    0,
                    0,
                    large_off >> 16,
                    0,
                    0,
                    0,
                    0,
                    s_flags,
                )
            } else {
                pack_small_func_header(
                    func_offset,
                    spec.param_count_incl_this,
                    bc_size,
                    spec.name_id.0,
                    candidate_info_off,
                    spec.frame_size,
                    spec.environment_size as u8,
                    spec.highest_read_cache_index,
                    spec.highest_write_cache_index,
                    base_flags,
                )
            };

            if has_eh {
                pad_align4(&mut buf);
                let eh_cnt = u32::try_from(handlers.len()).map_err(|_| Error::BuilderOverflow {
                    context: "exception handler count",
                })?;
                buf.extend_from_slice(&eh_cnt.to_le_bytes());
                for eh in handlers {
                    buf.extend_from_slice(&eh.start.to_le_bytes());
                    buf.extend_from_slice(&eh.end.to_le_bytes());
                    buf.extend_from_slice(&eh.target.to_le_bytes());
                }
            }
            if let Some(dbg_off) = spec.debug_offsets {
                pad_align4(&mut buf);
                buf.extend_from_slice(
                    &FunctionDebugOffsets::opt_to_u32(dbg_off.source_locations).to_le_bytes(),
                );
                buf.extend_from_slice(
                    &FunctionDebugOffsets::opt_to_u32(dbg_off.lexical_or_scope_data).to_le_bytes(),
                );
                if self.version.has_scope_desc_debug() {
                    buf.extend_from_slice(
                        &FunctionDebugOffsets::opt_to_u32(dbg_off.textified_callees).to_le_bytes(),
                    );
                }
            }

            let hdr_slot = func_headers_pos + fn_idx * 16;
            buf[hdr_slot..hdr_slot + 16].copy_from_slice(&small_bytes);
        }

        pad_align4(&mut buf);
        let debug_info_offset = u32::try_from(buf.len()).map_err(|_| Error::BuilderOverflow {
            context: "debugInfoOffset",
        })?;
        let empty_dbg = HbcDebugInfo::default();
        encode_debug_section(
            self.version,
            self.debug_info.as_ref().unwrap_or(&empty_dbg),
            &mut buf,
        )?;

        let file_length =
            u32::try_from(buf.len().saturating_add(20)).map_err(|_| Error::BuilderOverflow {
                context: "fileLength",
            })?;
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
            obj_value_buffer_size: self.obj_value_buffer.len() as u32,
            segment_id: self.segment_id,
            cjs_module_count: self.cjs_modules.len() as u32,
            function_source_count: self.function_sources.len() as u32,
            debug_info_offset,
            options: self.options,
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

#[allow(
    clippy::too_many_arguments,
    reason = "mirrors the 10-field SmallFuncHeader wire layout 1-to-1"
)]
fn pack_small_func_header(
    offset: u32,
    param_count: u32,
    bc_size: u32,
    name_id: u32,
    info_offset: u32,
    frame_size: u32,
    env_size: u8,
    rc: u8,
    wc: u8,
    flags: FunctionHeaderFlags,
) -> [u8; 16] {
    let mut out = [0u8; 16];
    let w0 = (offset & ((1 << 25) - 1)) | (param_count << 25);
    let w1 = (bc_size & ((1 << 15) - 1)) | (name_id << 15);
    let w2 = (info_offset & ((1 << 25) - 1)) | (frame_size << 25);
    out[0..4].copy_from_slice(&w0.to_le_bytes());
    out[4..8].copy_from_slice(&w1.to_le_bytes());
    out[8..12].copy_from_slice(&w2.to_le_bytes());
    out[12] = env_size;
    out[13] = rc;
    out[14] = wc;
    out[15] = flags.to_u8();
    out
}
