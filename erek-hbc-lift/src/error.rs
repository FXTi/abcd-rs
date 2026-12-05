//! Typed error taxonomy for `.hbc` → `erek_ir::Module` lifting (`ADR-07`, `ADR-26` §2).
//!
//! Malformed or truncated untrusted `.hbc` containers return typed [`LiftError`]
//! variants without panicking or aborting. Per `ADR-07`, zero `Unsupported*`
//! error variants exist: every valid Meta Hermes `v84`–`v99` bytecode construct
//! lifts to verified `erek_ir::Module` IR.

use erek_hbc_isa::{BigIntId, FunctionId, HbcVersion, RegExpId, ShapeId, StringId};
use erek_ir::ssa_build::CfgError;

/// Errors returned when lifting an [`erek_hbc_file::HbcFile`] into [`erek_ir::Module`].
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum LiftError {
    /// `BytecodeFileHeader::global_code_index` points outside `HbcFile::functions`
    /// (or the container has zero functions).
    #[error("invalid global_code_index {index} for container with {function_count} functions")]
    InvalidGlobalCodeIndex {
        /// Header `global_code_index`.
        index: u32,
        /// Number of functions in `HbcFile::functions`.
        function_count: usize,
    },

    /// A `StringId` operand or metadata entry exceeds `HbcFile::strings`.
    #[error("invalid StringId {id} (string_count = {string_count})")]
    InvalidStringId {
        /// Out-of-bounds string ID.
        id: StringId,
        /// Total strings in container.
        string_count: usize,
    },

    /// A `FunctionId` operand or module-table entry exceeds `HbcFile::functions`.
    #[error("invalid FunctionId {id} (function_count = {function_count})")]
    InvalidFunctionId {
        /// Out-of-bounds function ID.
        id: FunctionId,
        /// Total functions in container.
        function_count: usize,
    },

    /// A `BigIntId` operand exceeds `HbcFile::bigints`.
    #[error("invalid BigIntId {id} (bigint_count = {bigint_count})")]
    InvalidBigIntId {
        /// Out-of-bounds BigInt ID.
        id: BigIntId,
        /// Total BigInts in container.
        bigint_count: usize,
    },

    /// A `RegExpId` operand exceeds `HbcFile::regexps`.
    #[error("invalid RegExpId {id} (regexp_count = {regexp_count})")]
    InvalidRegExpId {
        /// Out-of-bounds RegExp ID.
        id: RegExpId,
        /// Total RegExps in container.
        regexp_count: usize,
    },

    /// A Hermes V1 `ShapeId` operand exceeds `HbcFile::obj_shape_table`.
    #[error("invalid ShapeId {id} (shape_count = {shape_count})")]
    InvalidShapeId {
        /// Out-of-bounds object shape table ID.
        id: ShapeId,
        /// Total shapes in `HbcFile::obj_shape_table`.
        shape_count: usize,
    },

    /// `CallBuiltin`, `GetBuiltinClosure`, or `JmpBuiltinIs*` carries an unknown builtin index for `version`.
    #[error("invalid builtin index {builtin_idx} for Hermes {version:?}")]
    InvalidBuiltinIndex {
        /// Container bytecode version.
        version: HbcVersion,
        /// Unrecognized builtin table index.
        builtin_idx: u8,
    },

    /// `NewArrayWithBuffer` or `NewObjectWithBuffer` failed SLD buffer decoding.
    #[error("invalid serialized literal buffer in {func_id} at pc #{pc}: {detail}")]
    InvalidSldLiteral {
        /// Owning function ID.
        func_id: FunctionId,
        /// Instruction index in `HbcFunction::instructions`.
        pc: usize,
        /// Underlying SLD decode error description.
        detail: String,
    },

    /// Outgoing `Call` / `Construct` / `CallDirect` / `CallBuiltin` argument count
    /// is `0` or underflows `StackFrameLayout` (`frame_size < 7 + argc - 1`).
    #[error(
        "invalid outgoing call frame slot in {func_id} at pc #{pc}: argc {argc} exceeds frame_size {frame_size}"
    )]
    InvalidCallFrameSlot {
        /// Owning function ID.
        func_id: FunctionId,
        /// Instruction index in `HbcFunction::instructions`.
        pc: usize,
        /// Encoded argument count including `this`.
        argc: u32,
        /// Declared function `frame_size`.
        frame_size: u32,
    },

    /// `HbcFunction::param_count_incl_this` exceeds `u16::MAX`.
    #[error("function {func_id} declares param_count_incl_this {count} exceeding u16::MAX")]
    ParamCountOverflow {
        /// Owning function ID.
        func_id: FunctionId,
        /// Declared parameter count including `this`.
        count: u32,
    },

    /// A virtual register index (`Reg(r)`) exceeds `u16::MAX`.
    #[error("function {func_id} uses virtual register r{reg} exceeding u16::MAX")]
    RegIndexOverflow {
        /// Owning function ID.
        func_id: FunctionId,
        /// Virtual register index.
        reg: u32,
    },

    /// An `ExceptionHandlerInfo` byte offset does not align to a decoded instruction
    /// boundary or has `start > end`.
    #[error(
        "invalid exception handler [{start}..{end}) -> {target} in {func_id} (bytecode_size = {bytecode_size})"
    )]
    InvalidExceptionHandler {
        /// Owning function ID.
        func_id: FunctionId,
        /// Handler protected start byte offset.
        start: u32,
        /// Handler protected end byte offset.
        end: u32,
        /// Handler landing-pad byte offset.
        target: u32,
        /// Function bytecode byte length.
        bytecode_size: u32,
    },

    /// Function was decoded in `DecodeMode::Forensic` with unlinked raw bytecode
    /// (`forensic_unlinked.is_some()` and `instructions.is_empty()`).
    #[error("function {func_id} has unlinked forensic bytecode and cannot be SSA-lifted")]
    UnlinkedForensicFunction {
        /// Owning function ID.
        func_id: FunctionId,
    },

    /// Basic-block CFG partitioning or bounds check failed in [`erek_ir::ssa_build`].
    #[error("CFG error in {func_id}: {source}")]
    Cfg {
        /// Owning function ID.
        func_id: FunctionId,
        /// Underlying `erek_ir::ssa_build` CFG error.
        #[source]
        source: CfgError,
    },

    /// Arena or symbol/constant table size overflowed `u32::MAX`.
    #[error("IR arena or table capacity overflow: {context}")]
    ArenaOverflow {
        /// Overflowed arena/table description.
        context: &'static str,
    },
}
