//! Owned `.hbc` container data model (`HbcFile`, `HbcFunction`, `HbcRegExp`,
//! `CjsModuleEntry`, `FunctionSourceEntry`, and literal helpers).

use std::borrow::Cow;

use erek_hbc_isa::{
    BigIntId, DecodedInst, FunctionId, HbcVersion, RegExpId, StringId, UnlinkedInst,
};

use crate::debug::{FunctionDebugOffsets, HbcDebugInfo};
use crate::error::{DecodeDiagnostic, DecodeOptions, Error};
use crate::header::BytecodeFileHeader;
use crate::regex::CompiledRegExp;
use crate::sld::{SldValue, decode_sld_slice};
use crate::strings::{HbcBigInt, HbcString, StringKindEntry};

/// 2-bit `FunctionHeaderFlag::prohibitInvoke` policy (`BytecodeFileFormat.h`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ProhibitInvoke {
    /// Ordinary calls prohibited (`class` constructors, `CFunction` in `hbcdump`).
    ProhibitCall = 0,
    /// `new` construction prohibited (arrow/async/method functions, `NCFunction` in `hbcdump`).
    ProhibitConstruct = 1,
    /// Both ordinary calls and `new` construction permitted (`Function` in `hbcdump`).
    #[default]
    ProhibitNone = 2,
    /// Reserved 2-bit pattern (`3`).
    Reserved3 = 3,
}

impl ProhibitInvoke {
    /// Decode 2-bit `prohibitInvoke` value.
    #[must_use]
    #[inline]
    pub const fn from_bits(bits: u8) -> Self {
        match bits & 0x03 {
            0 => Self::ProhibitCall,
            1 => Self::ProhibitConstruct,
            2 => Self::ProhibitNone,
            _ => Self::Reserved3,
        }
    }
}

/// 1-byte `FunctionHeaderFlag` bitfield on `SmallFuncHeader` and `FunctionHeader`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct FunctionHeaderFlags {
    /// Invocation restriction (`bits 0..2`).
    pub prohibit_invoke: ProhibitInvoke,
    /// Function runs in ECMAScript `"use strict"` mode (`bit 2`).
    pub strict_mode: bool,
    /// Function has an `ExceptionHandlerTableHeader` at its `infoOffset` (`bit 3`).
    pub has_exception_handler: bool,
    /// Function has a `DebugOffsets` record at its `infoOffset` (`bit 4`).
    pub has_debug_info: bool,
    /// `SmallFuncHeader` overflowed into a 31-byte `FunctionHeader` (`bit 5`).
    pub overflowed: bool,
}

impl FunctionHeaderFlags {
    /// Decode 1-byte `FunctionHeaderFlag`.
    #[must_use]
    #[inline]
    pub const fn from_u8(raw: u8) -> Self {
        Self {
            prohibit_invoke: ProhibitInvoke::from_bits(raw & 0x03),
            strict_mode: (raw & (1 << 2)) != 0,
            has_exception_handler: (raw & (1 << 3)) != 0,
            has_debug_info: (raw & (1 << 4)) != 0,
            overflowed: (raw & (1 << 5)) != 0,
        }
    }

    /// Encode `FunctionHeaderFlag` back into its wire byte.
    #[must_use]
    #[inline]
    pub const fn to_u8(self) -> u8 {
        let mut out = self.prohibit_invoke as u8;
        if self.strict_mode {
            out |= 1 << 2;
        }
        if self.has_exception_handler {
            out |= 1 << 3;
        }
        if self.has_debug_info {
            out |= 1 << 4;
        }
        if self.overflowed {
            out |= 1 << 5;
        }
        out
    }
}

/// 12-byte `HBCExceptionHandlerInfo` entry (`[start, end) -> target` byte offsets in function).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExceptionHandlerInfo {
    /// Protected region start byte offset (inclusive, relative to function `offset`).
    pub start: u32,
    /// Protected region end byte offset (exclusive, relative to function `offset`).
    pub end: u32,
    /// Catch landing-pad byte offset (`Catch` instruction, relative to function `offset`).
    pub target: u32,
}

/// Decoded Hermes function metadata, bytecode, instructions, exception table, and debug offsets.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HbcFunction {
    /// Dense function index (`0..header.function_count`).
    pub id: FunctionId,
    /// Function display name in `HbcFile::strings`.
    pub name_id: StringId,
    /// Absolute byte offset of this function's bytecode in the `.hbc` file.
    pub offset: u32,
    /// Byte length of this function's instruction stream (excluding trailing `SwitchImm` tables).
    pub bytecode_size_in_bytes: u32,
    /// Declared parameter count **including implicit `this` at parameter slot `0`**!
    ///
    /// For example, `function add(a, b)` has `param_count_incl_this == 3` (`this`, `a`, `b`),
    /// matching `SmallFuncHeader::paramCount` and `FrameAbi::HERMES_DEFAULT` (`ADR-05`).
    /// Use [`Self::explicit_param_count`] for the number of source-level formal parameters.
    pub param_count_incl_this: u32,
    /// Virtual register frame size (`r0 .. r{frame_size - 1}`).
    pub frame_size: u32,
    /// Lexical environment slot count.
    pub environment_size: u32,
    /// Highest property read inline-cache slot index (`0` = caching disabled).
    pub highest_read_cache_index: u8,
    /// Highest property write inline-cache slot index (`0` = caching disabled).
    pub highest_write_cache_index: u8,
    /// Decoded `FunctionHeaderFlag` bits (`flags.overflowed` reflects whether the `SmallFuncHeader`
    /// redirected through a 31-byte large `FunctionHeader`).
    pub flags: FunctionHeaderFlags,
    /// File byte offset of per-function metadata (`FunctionHeader` / exception table / `DebugOffsets`).
    pub info_offset: u32,
    /// Raw function instruction bytes (`[offset .. offset + bytecode_size_in_bytes)`).
    pub bytecode: Vec<u8>,
    /// Linked semantic instructions (`Label`-resolved `Jmp*` and `SwitchImm` targets).
    pub instructions: Vec<DecodedInst>,
    /// Populated only under [`DecodeMode::Forensic`](crate::DecodeMode::Forensic) when linked
    /// decoding failed and `decode_unlinked` recovered raw instructions.
    pub forensic_unlinked: Option<Vec<UnlinkedInst>>,
    /// Per-function `try`/`catch` handler ranges (`[start, end) -> target` byte offsets).
    pub exception_handlers: Vec<ExceptionHandlerInfo>,
    /// Optional offsets into the global `DebugInfo` section.
    pub debug_offsets: Option<FunctionDebugOffsets>,
}

impl HbcFunction {
    /// Number of explicit source-level formal parameters (`param_count_incl_this.saturating_sub(1)`).
    #[must_use]
    #[inline]
    pub const fn explicit_param_count(&self) -> u32 {
        self.param_count_incl_this.saturating_sub(1)
    }

    /// Resolve a function-relative byte offset (`0..=bytecode_size_in_bytes`) to an instruction index,
    /// returning `Some(instructions.len())` when `byte_offset == bytecode_size_in_bytes` (e.g. `handler.end`).
    #[must_use]
    pub fn instruction_index_at_offset(&self, byte_offset: u32) -> Option<usize> {
        if byte_offset == self.bytecode_size_in_bytes {
            return Some(self.instructions.len());
        }
        self.instructions
            .binary_search_by_key(&byte_offset, |i| i.byte_offset)
            .ok()
    }
}

/// Entry in `regExpTable` paired with its raw slice from `regExpStorage` and verified AST/stream.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct HbcRegExp {
    /// Relative byte offset in `regExpStorage`.
    pub offset: u32,
    /// Raw serialized regex bytecode (`RegexBytecodeHeader` + instructions).
    pub raw_bytes: Vec<u8>,
    /// Verified & decoded regex instruction stream (`None` only if empty or malformed in `Forensic`).
    pub compiled: Option<CompiledRegExp>,
}

/// Entry in `cjsModuleTable` (`8` bytes on disk).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CjsModuleEntry {
    /// `!options.cjs_modules_statically_resolved`: `(filename_string_id, function_id)`.
    Dynamic {
        /// Module filename `StringId`.
        filename_id: StringId,
        /// Module factory `FunctionId`.
        function_id: FunctionId,
    },
    /// `options.cjs_modules_statically_resolved`: `(module_id, function_id)`.
    Static {
        /// Numeric CommonJS module ID.
        module_id: u32,
        /// Module factory `FunctionId`.
        function_id: FunctionId,
    },
}

/// Entry in `functionSourceTable` (`(function_id, string_id)`, `8` bytes on disk).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FunctionSourceEntry {
    /// Owning function index.
    pub function_id: FunctionId,
    /// Preserved `Function.prototype.toString` source `StringId`.
    pub string_id: StringId,
}

/// Fully decoded Meta Hermes Bytecode (`.hbc`) container (`v84`–`v96`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HbcFile {
    /// Validated HBC format version.
    pub version: HbcVersion,
    /// Parsed 128-byte `BytecodeFileHeader`.
    pub header: BytecodeFileHeader,
    /// Decoded function table (`0..header.function_count`).
    pub functions: Vec<HbcFunction>,
    /// Global string table (`0..header.string_count`).
    pub strings: Vec<HbcString>,
    /// Run-length encoded `StringKind` table.
    pub string_kinds: Vec<StringKindEntry>,
    /// Jenkins hash table for `Identifier`-kind strings.
    pub identifier_hashes: Vec<u32>,
    /// Raw `arrayBuffer` serialized literal bytes.
    pub array_buffer: Vec<u8>,
    /// Raw `objKeyBuffer` serialized literal bytes.
    pub obj_key_buffer: Vec<u8>,
    /// Raw `objValueBuffer` serialized literal bytes.
    pub obj_value_buffer: Vec<u8>,
    /// Global `BigInt` pool (`v89+`; empty in `v84`/`v85`).
    pub bigints: Vec<HbcBigInt>,
    /// Compiled `RegExp` pool.
    pub regexps: Vec<HbcRegExp>,
    /// CommonJS module table.
    pub cjs_modules: Vec<CjsModuleEntry>,
    /// Preserved function source string table.
    pub function_sources: Vec<FunctionSourceEntry>,
    /// Optional global `DebugInfo` section.
    pub debug_info: Option<HbcDebugInfo>,
    /// 20-byte `BytecodeFileFooter` SHA-1 digest.
    pub footer_hash: [u8; 20],
    /// Trailing epilogue metadata bytes appended after `header.file_length` (`BCProvider::getEpilogue`).
    pub epilogue: Vec<u8>,
    /// Non-fatal anomalies recorded during [`DecodeMode::Forensic`](crate::DecodeMode::Forensic) decoding.
    pub diagnostics: Vec<DecodeDiagnostic>,
}

impl HbcFile {
    /// Decode a `.hbc` container in [`DecodeMode::Strict`](crate::DecodeMode::Strict).
    pub fn decode(bytes: &[u8]) -> Result<Self, Error> {
        crate::decode::decode_hbc(bytes, DecodeOptions::strict())
    }

    /// Decode a `.hbc` container with explicit [`DecodeOptions`].
    pub fn decode_with_options(bytes: &[u8], options: DecodeOptions) -> Result<Self, Error> {
        crate::decode::decode_hbc(bytes, options)
    }

    /// Return the top-level global entry function (`header.global_code_index`).
    #[must_use]
    pub fn global_function(&self) -> Option<&HbcFunction> {
        self.functions.get(self.header.global_code_index as usize)
    }

    /// Look up a function by [`FunctionId`].
    #[must_use]
    pub fn function(&self, id: FunctionId) -> Option<&HbcFunction> {
        self.functions.get(id.0 as usize)
    }

    /// Look up a string entry by [`StringId`].
    #[must_use]
    pub fn string(&self, id: StringId) -> Option<&HbcString> {
        self.strings.get(id.0 as usize)
    }

    /// Borrow display UTF-8 (or `U+FFFD`-lossy UTF-8 for lone surrogates) for `id`.
    #[must_use]
    pub fn string_lossy(&self, id: StringId) -> Option<Cow<'_, str>> {
        self.string(id).map(HbcString::to_lossy_str)
    }

    /// Look up a `BigInt` entry by [`BigIntId`].
    #[must_use]
    pub fn bigint(&self, id: BigIntId) -> Option<&HbcBigInt> {
        self.bigints.get(id.0 as usize)
    }

    /// Look up a compiled `RegExp` entry by [`RegExpId`].
    #[must_use]
    pub fn regexp(&self, id: RegExpId) -> Option<&HbcRegExp> {
        self.regexps.get(id.0 as usize)
    }

    /// Decode `num_literals` elements starting at `offset` in `self.array_buffer`
    /// (for `HbcOp::NewArrayWithBuffer`).
    pub fn decode_array_literal(
        &self,
        offset: u32,
        num_literals: u32,
    ) -> Result<Vec<SldValue>, Error> {
        decode_sld_slice(
            &self.array_buffer,
            offset,
            num_literals as usize,
            "array",
            self.strings.len() as u32,
        )
    }

    /// Decode `num_literals` `(key, value)` pairs starting at `(key_idx, val_idx)` in
    /// `(self.obj_key_buffer, self.obj_value_buffer)` (for `HbcOp::NewObjectWithBuffer`).
    pub fn decode_object_literal(
        &self,
        key_idx: u32,
        val_idx: u32,
        num_literals: u32,
    ) -> Result<Vec<(SldValue, SldValue)>, Error> {
        let count = num_literals as usize;
        let str_cnt = self.strings.len() as u32;
        let keys = decode_sld_slice(&self.obj_key_buffer, key_idx, count, "object key", str_cnt)?;
        let vals = decode_sld_slice(
            &self.obj_value_buffer,
            val_idx,
            count,
            "object value",
            str_cnt,
        )?;
        Ok(keys.into_iter().zip(vals).collect())
    }
}
