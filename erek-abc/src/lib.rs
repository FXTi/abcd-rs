//! Pure Safe Rust ArkCompiler (`.abc`) bytecode ISA, container reader/writer,
//! and `pandasm` `.pa` assembler/disassembler.
//!
//! This crate reads, writes, inspects, and assembles `.abc` (ArkCompiler
//! Bytecode) files and bytecode instruction streams used by HarmonyOS /
//! OpenHarmony for JavaScript, TypeScript, and ArkTS.
//!
//! # Quick Start
//!
//! ```no_run
//! use erek_abc::{File, decode, encode};
//!
//! // Decode
//! let data: Vec<u8> = std::fs::read("input.abc").unwrap();
//! let file: File = decode(&data).unwrap();
//!
//! for (desc_id, class) in &file.classes {
//!     let desc = file.strings.resolve(*desc_id).unwrap();
//!     println!("{desc}: {} methods", class.methods.len());
//! }
//!
//! // Re-encode (semantic roundtrip)
//! let output = encode(&file).unwrap();
//! std::fs::write("output.abc", &output).unwrap();
//! ```
//!
//! # Core Modules & Types
//!
//! - [`isa`] — instruction set decoder/encoder ([`isa::decode`], [`isa::decode_for`], [`isa::decode_legacy`], [`isa::encode`], [`isa::relocate_entity_id`]), [`Bytecode`], [`insn`] constructors, [`Operand`], [`Version`]
//! - [`File`] / [`Dialect`] — fully-decoded ABC file, container dialect classification (`DynamicModern`, `DynamicLegacy`, `Static`), classes, and literal arrays
//! - [`EntityRef`] / [`MethodIdx`] / [`FieldIdx`] / [`LiteralArrayIdx`] — container-independent dense entity handles decoupling model consumers from raw `.abc` file offsets
//! - [`Class`] / [`Method`] / [`Field`] — class hierarchy with access flags and annotations
//! - [`MethodBody`] / [`MethodCode`] / [`MethodSpan`] / [`MethodEntities`] — dual-mode eager or zero-copy lazy bytecode bodies and compact sorted `(EntityKind, u32) -> EntityRef` tables
//! - [`DecodeMode`] / [`DecodeOptions`] / [`DecodeDiagnostic`] / [`decode_arc`] / [`decode_lazy`] / [`decode_with_options`] — strict vs. forensic container decoding and zero-copy lazy method spans
//! - [`Annotations`] / [`AnnotationValue`] — four retention policies, fully-typed values
//! - [`LiteralArray`] / [`LiteralValue`] — literal data (strings, methods, typed arrays)
//! - [`ModuleData`] / [`ModuleRecord`] — ES module import/export declarations
//! - [`MethodDebugInfo`] — source mapping, local variables, and parameter info decoded via a pure-Rust bounded DWARF/LNP state machine
//! - [`StringPool`] / [`StringPoolOverflow`] — flat-arena lossless MUTF-8 / UTF-8 string interner with droppable SipHash lookup indices (`drop_index`) and canonical `es2abc` MUTF-8 emission
//! - [`EncodeOptions`] / [`encode_with_options`] / [`Builder`] / [`pandasm`] — configurable re-encoding, programmatic ABC file construction, and `ark_disasm`-compatible `.pa` text emission/assembly
//!
//! # Safety
//!
//! All public types are safe, owned structs with no lifetimes.
//! The entire crate—including the `.abc` bytecode ISA codec, container reader,
//! header/checksum validator, DWARF/LNP decoder, `StringPool`, `.abc` container
//! writer (`Builder` / `encode`), and `pandasm` emitter/assembler—is 100% pure
//! Safe Rust (`#![forbid(unsafe_code)]`) with zero workspace or C/C++ FFI
//! dependencies.

#![forbid(unsafe_code)]
#![cfg_attr(not(test), deny(clippy::unwrap_used))]

#[allow(
    non_upper_case_globals,
    non_camel_case_types,
    non_snake_case,
    dead_code,
    reason = "pre-generated vendor enum constants emitted by scripts/vendor-gen.py"
)]
pub(crate) mod vendor_enums {
    include!("generated/vendor_enums.rs");
}

pub mod isa;
pub use isa::{
    Bytecode, BytecodeFlags, EntityId, EntityKind, ExceptionType, Imm, Label, MIN_PREFIX_OPCODE,
    ModernDecodeFault, Operand, Reg, Version, insn,
};

pub mod string_pool;
pub use string_pool::{StringId, StringPool, StringPoolOverflow};

mod error;
pub use error::Error;

mod types;
pub use types::{AccessFlags, Dialect, FileType, FunctionKind, HasAccessFlags, SourceLang, Type};

mod model;
pub use model::*;

mod decode;
pub use decode::{
    DecodeDiagnostic, DecodeDiagnostics, DecodeMode, DecodeOptions, FileSummary, VerifySummary,
    decode, decode_arc, decode_lazy, decode_with_options, inspect_summary,
    inspect_summary_zeropadded,
};
// V-I1 vendor-name pins: compared against the vendor's own constants by
// oracles/abc-cpp/abc-cpp-oracle/tests/vendor_name_pins.rs (via the bridge's
// abc_vendor_* exports) or behaviorally pinned in tests/integration/module_record_fields.rs.
pub use decode::{
    ES_MODULE_RECORD_DESCRIPTOR, ES_SCOPE_NAMES_RECORD_DESCRIPTOR, JSON_FILE_CONTENT_FIELD,
    MODULE_RECORD_IDX_FIELD, MODULE_REQUEST_PHASE_FIELD, SCOPE_NAMES_FIELD,
    TYPE_SUMMARY_OFFSET_FIELD,
};

// Internal modules (data types re-exported via model).
mod annotation;
mod code;
mod debug;
pub(crate) mod file;
pub use file::{adler32_abc, file_type, validate_checksum};
mod literal;
mod module;

pub mod pandasm;

mod encode;
pub use encode::{
    AnnotationElemDef, AnnotationElemDefEx, AnnotationElemValue, AnnotationHandle, Builder,
    CatchBlockDef, ClassHandle, CodeEntity, CodeHandle, DebugInfoHandle, EncodeOptions,
    FieldHandle, LiteralArrayHandle, LnpHandle, MethodHandle, MethodHandleItemHandle,
    ModuleRecordDef, ParamHandle, ProtoHandle, StringHandle, encode, encode_with_options,
};
