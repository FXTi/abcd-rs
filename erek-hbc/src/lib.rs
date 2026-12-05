//! Pure Safe Rust Meta Hermes Bytecode (`.hbc` `v84`–`v99`) ISA codec, container reader,
//! programmatic `v99` [`HbcBuilder`], literal/string/regex/debug decoders, and `.hasm`
//! disassembler (`ADR-26`, `ADR-27`, `#110`, `#111`, `#125`).
//!
//! Operates in 100% pure Safe Rust (`#![forbid(unsafe_code)]`) with zero workspace, C/C++, or
//! crypto crate dependencies, symmetric to `erek-abc`:
//!
//! - [`isa`] (`erek_hbc::isa`) — multi-version (`v84`–`v99`) Hermes ISA tables, width-erased
//!   [`HbcOp`] (`202` variants), [`isa::decode`] / [`isa::CodeSlice`], [`isa::decode_unlinked`],
//!   and deterministic Fenwick-tree branch-relaxing [`isa::encode`] / [`isa::EncodedCode`].
//! - [`HbcFile::decode`] & [`HbcFile::decode_with_options`] — parses Legacy (`v84`–`v96`) and
//!   Hermes V1 (`v98` Early/Release & `v99`) containers (`BytecodeFileHeader` with/without
//!   `BigInt` fields and `V98Variant` layout auto-detection, 4-byte aligned segment tables,
//!   8-bit Latin-1/ASCII + 16-bit UTF-16LE strings with lossless lone-surrogate MUTF-8/CESU-8
//!   preservation, `16B`/`31B` Legacy & `12B`/`37B`/`36B` V1 `SmallFuncHeader`/overflow
//!   `FunctionHeader`, `SwitchImm` / `UIntSwitchImm` / `StringSwitchImm` tables,
//!   `HBCExceptionHandlerInfo`, `v84`–`v90` / `v94`–`v96` / `v98`–`v99` `DebugInfo`, and
//!   FIPS 180-4 SHA-1 `BytecodeFileFooter` verification) under [`DecodeMode::Strict`] or
//!   [`DecodeMode::Forensic`].
//! - [`inspect_summary`], [`is_hbc_magic`], & [`validate_footer_hash`] — lightweight header +
//!   SHA-1 footer inspection without materializing global string or instruction tables.
//! - [`HbcFile::decode_array_literal`], [`HbcFile::decode_object_literal`],
//!   [`HbcFile::decode_v1_shape_keys`], & [`HbcFile::decode_v1_object_literal`] — `SLD` RLE
//!   literal buffer & V1 `ShapeTableEntry` readers (`SerializedLiteralParser`).
//! - [`HbcBuilder`] — deterministic (`N20`) programmatic `.hbc` container assembler across
//!   `v84`–`v99` (including V1 `ShapeTable` deduplication, `12B`/`37B`/`36B` function packing,
//!   `0xFF` property-cache auto-sizing, `StringSwitchImm` table-ID normalization, and `DebugInfo`
//!   encoding) producing valid `.hbc` binaries directly executable by Meta's upstream `hermes` VM.
//! - [`disassemble_hbc`], [`disassemble_hbc_to_writer`], & [`disassemble_function`] —
//!   deterministic `hbcdump`-style `.hasm` disassembly across all `202` [`HbcOp`] variants.
//!
//! # Quick Start
//!
//! ```
//! use erek_hbc::{
//!     FunctionSpec, HbcBuilder, HbcFile, HbcOp, HbcVersion, Reg, disassemble_hbc,
//! };
//!
//! let mut builder = HbcBuilder::new(HbcVersion::V99);
//! let global_name = builder.add_string("global");
//! let hello = builder.add_string("hello hermes v99");
//! builder.add_function(FunctionSpec::new(
//!     global_name,
//!     1,
//!     2,
//!     vec![
//!         HbcOp::LoadConstString { dst: Reg(0), str_id: hello },
//!         HbcOp::Ret { value: Reg(0) },
//!     ],
//! ));
//!
//! let bytes = builder.build().unwrap();
//! let file = HbcFile::decode(&bytes).unwrap();
//! assert_eq!(file.functions.len(), 1);
//! assert_eq!(file.string_lossy(hello).as_deref(), Some("hello hermes v99"));
//! assert!(disassemble_hbc(&file).contains("LoadConstString"));
//! ```

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![cfg_attr(not(test), deny(clippy::unwrap_used))]

mod builder;
mod debug;
mod debug_encode;
mod decode;
mod error;
mod func_decode;
mod func_encode;
mod hasm;
mod hasm_inst;
mod header;
pub mod isa;
mod model;
mod regex;
mod sha1;
mod sld;
mod strings;

pub use builder::{FunctionSpec, HbcBuilder, LabelExceptionHandler};
pub use debug::{
    DEBUG_NO_OFFSET, DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID, DebugFileRegion, DebugSourceLocation,
    FunctionDebugOffsets, FunctionSourceLocations, HbcDebugInfo, LexicalScopeEntry, ScopeDescEntry,
    SourceLocationEntry, TextifiedCalleeEntry, parse_debug_info, parse_debug_info_v98,
    read_sleb128, write_sleb128,
};
pub use error::{
    DEFAULT_MAX_DECODE_BUDGET, DEFAULT_MIN_DECODE_BUDGET, DecodeDiagnostic, DecodeMode,
    DecodeOptions, Error, HbcFormatError,
};
pub use func_encode::V1_PROPERTY_CACHING_DISABLED;
pub use hasm::{disassemble_function, disassemble_hbc, disassemble_hbc_to_writer};
pub use header::{
    BYTECODE_ALIGNMENT, BytecodeFileHeader, BytecodeOptions, FOOTER_SIZE, HBC_DELTA_MAGIC,
    HBC_MAGIC, HEADER_SIZE, HbcSummary, MIN_FILE_SIZE, V98Variant, align4, inspect_summary,
    is_hbc_magic, validate_footer_hash,
};
pub use isa::{
    BigIntId, DecodedInst, FunctionId, HbcBuiltin, HbcBuiltinKind, HbcOp, HbcOpFlags,
    HbcRegexOpcode, HbcVersion, IsaError, Label, RawMnemonic, RawOperand, Reg, RegExpId, ShapeId,
    StringId, UnlinkedInst, call_arg_reg_for, call_this_reg_for, caller_extra_registers_at_end,
};
pub use model::{
    CjsModuleEntry, ExceptionHandlerInfo, FuncKind, FunctionHeaderFlags, FunctionSourceEntry,
    HbcFile, HbcFunction, HbcRegExp, ProhibitInvoke, ShapeTableEntry,
};
pub use regex::{
    BracketRange32, CompiledRegExp, REGEX_HEADER_SIZE, RegexBytecodeHeader, RegexInsn, RegexOp,
    RegexSyntaxFlags, parse_regex_bytecode,
};
pub use sha1::sha1;
pub use sld::{
    MAX_SLD_DISASM_ITEMS, MAX_SLD_DUMP_ITEMS, SLD_SEQUENCE_MAX, SldValue, append_sld_items,
    append_sld_items_for, decode_entire_sld_buffer, decode_entire_sld_buffer_for,
    decode_sld_elements_for, decode_sld_slice, decode_sld_slice_for, encode_sld_elements_for,
};
pub use strings::{
    HbcBigInt, HbcString, OverflowStringTableEntry, SmallStringTableEntry, StringKind,
    StringKindEntry, jenkins_hash_ascii, jenkins_hash_str, jenkins_hash_utf16,
};
