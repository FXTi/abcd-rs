//! Pure-Rust Meta Hermes Bytecode (`.hbc`) container reader, programmatic builder,
//! literal/string/regex/debug decoders, and `.hasm` disassembler (`ADR-26` §2.2, `#110`).
//!
//! Operates in 100% pure Safe Rust (`#![forbid(unsafe_code)]`) with zero C/C++ or crypto
//! crate dependencies, symmetric to `erek-abc-file`:
//!
//! - [`HbcFile::decode`] & [`HbcFile::decode_with_options`] — parses `v84`–`v96` containers
//!   (`BytecodeFileHeader` with/without `BigInt` fields, 4-byte aligned segment tables,
//!   8-bit Latin-1/ASCII + 16-bit UTF-16LE strings with lossless lone-surrogate MUTF-8/CESU-8
//!   preservation, `SmallFuncHeader` + 31-byte overflow `FunctionHeader`, `SwitchImm` jump tables,
//!   `HBCExceptionHandlerInfo`, `v84`–`v90` & `v94`–`v96` `DebugInfo`, and FIPS 180-4 SHA-1
//!   `BytecodeFileFooter` verification) under [`DecodeMode::Strict`] or [`DecodeMode::Forensic`].
//! - [`inspect_summary`], [`is_hbc_magic`], & [`validate_footer_hash`] — lightweight header +
//!   SHA-1 footer inspection without materializing global string or instruction tables.
//! - [`HbcFile::decode_array_literal`] & [`HbcFile::decode_object_literal`] — `SLD` RLE literal
//!   buffer reader (`SerializedLiteralParserBase`).
//! - [`HbcBuilder`] — deterministic (`N20`) programmatic `.hbc` container assembler producing
//!   valid `.hbc` binaries directly executable by Meta's upstream `hermes` VM.
//! - [`disassemble_hbc`], [`disassemble_hbc_to_writer`], & [`disassemble_function`] —
//!   deterministic `hbcdump`-style `.hasm` disassembly (including streaming `io::Write` output
//!   and bounded RLE `SLD` dumping).
//!
//! # Quick Start
//!
//! ```
//! use erek_hbc_file::{
//!     FunctionSpec, HbcBuilder, HbcFile, HbcOp, HbcVersion, Reg, disassemble_hbc,
//! };
//!
//! let mut builder = HbcBuilder::new(HbcVersion::V96);
//! let global_name = builder.add_string("global");
//! let hello = builder.add_string("hello hermes");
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
//! assert_eq!(file.string_lossy(hello).as_deref(), Some("hello hermes"));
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
mod hasm;
mod hasm_inst;
mod header;
mod model;
mod regex;
mod sha1;
mod sld;
mod strings;

pub use builder::{FunctionSpec, HbcBuilder, LabelExceptionHandler};
pub use debug::{
    DEBUG_NO_OFFSET, DebugFileRegion, DebugSourceLocation, FunctionDebugOffsets,
    FunctionSourceLocations, HbcDebugInfo, LexicalScopeEntry, ScopeDescEntry, TextifiedCalleeEntry,
    parse_debug_info, read_sleb128, write_sleb128,
};
pub use erek_hbc_isa::{
    BigIntId, DecodedInst, FunctionId, HbcBuiltin, HbcBuiltinKind, HbcOp, HbcOpFlags,
    HbcRegexOpcode, HbcVersion, IsaError, Label, RawMnemonic, RawOperand, Reg, RegExpId, StringId,
    UnlinkedInst,
};
pub use error::{
    DEFAULT_MAX_DECODE_BUDGET, DEFAULT_MIN_DECODE_BUDGET, DecodeDiagnostic, DecodeMode,
    DecodeOptions, Error,
};
pub use hasm::{disassemble_function, disassemble_hbc, disassemble_hbc_to_writer};
pub use header::{
    BYTECODE_ALIGNMENT, BytecodeFileHeader, BytecodeOptions, FOOTER_SIZE, HBC_DELTA_MAGIC,
    HBC_MAGIC, HEADER_SIZE, HbcSummary, MIN_FILE_SIZE, align4, inspect_summary, is_hbc_magic,
    validate_footer_hash,
};
pub use model::{
    CjsModuleEntry, ExceptionHandlerInfo, FunctionHeaderFlags, FunctionSourceEntry, HbcFile,
    HbcFunction, HbcRegExp, ProhibitInvoke,
};
pub use regex::{
    BracketRange32, CompiledRegExp, REGEX_HEADER_SIZE, RegexBytecodeHeader, RegexInsn, RegexOp,
    RegexSyntaxFlags, parse_regex_bytecode,
};
pub use sha1::sha1;
pub use sld::{
    MAX_SLD_DISASM_ITEMS, MAX_SLD_DUMP_ITEMS, SLD_SEQUENCE_MAX, SldValue, append_sld_items,
    decode_entire_sld_buffer, decode_sld_slice,
};
pub use strings::{
    HbcBigInt, HbcString, OverflowStringTableEntry, SmallStringTableEntry, StringKind,
    StringKindEntry, jenkins_hash_ascii, jenkins_hash_str, jenkins_hash_utf16,
};
