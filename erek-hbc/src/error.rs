//! Typed container errors, `DecodeMode`, `DecodeOptions`, and forensic diagnostics.

use crate::isa::{HbcVersion, IsaError};

/// Decoding strictness mode for `.hbc` containers (symmetric to `erek_abc::DecodeMode`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum DecodeMode {
    /// Enforce all structural bounds, counts, SHA-1 footer digest, instruction decoding,
    /// `RegExp` bytecode headers, and `DebugInfo` streams, returning `Err` on violation.
    #[default]
    Strict,
    /// Best-effort recovery for damaged or patched mobile bundles: record non-fatal anomalies
    /// in [`HbcFile::diagnostics`](crate::HbcFile::diagnostics) and fall back to
    /// [`crate::isa::decode_unlinked`] when branch or jump-table resolution fails.
    Forensic,
}

/// Minimum automatic decoded memory budget (`32 MiB`) for small `.hbc` containers.
pub const DEFAULT_MIN_DECODE_BUDGET: usize = 32 * 1024 * 1024;

/// Maximum automatic decoded memory budget (`1536 MiB` = `1.5 GiB`) for large `.hbc` containers.
pub const DEFAULT_MAX_DECODE_BUDGET: usize = 1536 * 1024 * 1024;

/// Options controlling `.hbc` container decoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DecodeOptions {
    /// Strict vs. forensic recovery policy.
    pub mode: DecodeMode,
    /// Recompute Jenkins hashes for every `Identifier`-kind string entry and verify against
    /// `identifierHashes` (`true` by default).
    pub verify_identifier_hashes: bool,
    /// Optional upper bound (in bytes) on cumulative decoded heap allocations.
    ///
    /// When `None`, defaults to `bytes.len().saturating_mul(16).clamp(32 MiB, 1536 MiB)`.
    pub max_decoded_bytes: Option<usize>,
}

impl Default for DecodeOptions {
    fn default() -> Self {
        Self {
            mode: DecodeMode::Strict,
            verify_identifier_hashes: true,
            max_decoded_bytes: None,
        }
    }
}

impl DecodeOptions {
    /// Construct [`DecodeOptions`] with [`DecodeMode::Strict`].
    #[must_use]
    pub const fn strict() -> Self {
        Self {
            mode: DecodeMode::Strict,
            verify_identifier_hashes: true,
            max_decoded_bytes: None,
        }
    }

    /// Construct [`DecodeOptions`] with [`DecodeMode::Forensic`].
    #[must_use]
    pub const fn forensic() -> Self {
        Self {
            mode: DecodeMode::Forensic,
            verify_identifier_hashes: true,
            max_decoded_bytes: None,
        }
    }

    /// Override the cumulative decoded memory budget (in bytes).
    #[must_use]
    pub const fn with_max_decoded_bytes(mut self, limit: usize) -> Self {
        self.max_decoded_bytes = Some(limit);
        self
    }
}

/// Internal cumulative allocation tracker preventing memory-amplification bombs (`H1`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct DecodeBudget {
    pub(crate) used: usize,
    pub(crate) limit: usize,
}

impl DecodeBudget {
    #[inline]
    pub(crate) fn new(input_len: usize, override_limit: Option<usize>) -> Self {
        let limit = override_limit.unwrap_or_else(|| {
            input_len
                .saturating_mul(16)
                .clamp(DEFAULT_MIN_DECODE_BUDGET, DEFAULT_MAX_DECODE_BUDGET)
        });
        Self { used: 0, limit }
    }

    #[inline]
    pub(crate) fn charge(&mut self, add: usize) -> Result<(), Error> {
        let next = self.used.saturating_add(add);
        if next > self.limit {
            return Err(Error::DecodeBudgetExceeded {
                accumulated: next,
                limit: self.limit,
            });
        }
        self.used = next;
        Ok(())
    }
}

/// Non-fatal container anomaly recorded when decoding under [`DecodeMode::Forensic`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DecodeDiagnostic {
    /// `BytecodeFileFooter` SHA-1 digest did not match `sha1(&bytes[..file_length - 20])`.
    FooterHashMismatch {
        /// Digest stored in the 20-byte footer.
        expected: [u8; 20],
        /// Computed SHA-1 digest over `bytes[..file_length - 20]`.
        actual: [u8; 20],
    },
    /// `stringKinds` run-length counts did not sum to `header.string_count`.
    StringKindCountMismatch {
        /// Sum of `StringKindEntry::count` values.
        sum: u64,
        /// Declared `header.string_count`.
        string_count: u32,
    },
    /// `Identifier`-kind count in `stringKinds` did not match `header.identifier_count`.
    IdentifierCountMismatch {
        /// Sum of `Identifier` runs in `stringKinds`.
        kind_identifiers: u64,
        /// Declared `header.identifier_count`.
        header_identifier_count: u32,
    },
    /// Stored `identifierHashes[idx]` differed from computed Jenkins hash.
    IdentifierHashMismatch {
        /// Sequential index in `identifierHashes`.
        identifier_idx: u32,
        /// Global string table index.
        string_id: u32,
        /// Stored hash in `identifierHashes`.
        expected: u32,
        /// Computed Jenkins hash of the string contents.
        actual: u32,
    },
    /// String table entry pointed past `overflowStringTable` or `stringStorage`.
    StringOutOfBounds {
        /// Global string table index.
        string_id: u32,
    },
    /// Overflowed `SmallFuncHeader` pointed outside the container payload.
    LargeFunctionHeaderOutOfBounds {
        /// Function index.
        func_id: u32,
        /// Raw `getLargeHeaderOffset()` value.
        large_offset: u32,
    },
    /// Function bytecode range `[offset, offset + size)` exceeded container payload.
    FunctionBytecodeOutOfBounds {
        /// Function index.
        func_id: u32,
        /// Declared bytecode start offset.
        offset: u32,
        /// Declared bytecode byte length.
        size: u32,
    },
    /// Per-function exception handler table or `DebugOffsets` exceeded container payload.
    FunctionInfoOutOfBounds {
        /// Function index.
        func_id: u32,
        /// Offset where truncation occurred.
        offset: usize,
    },
    /// Linked instruction decoding failed; function fell back to `decode_unlinked` (or empty).
    InstructionDecodeFallback {
        /// Function index.
        func_id: u32,
        /// Underlying ISA decode failure message.
        reason: String,
    },
    /// `RegExp` table entry or bytecode stream was truncated or malformed.
    RegExpMalformed {
        /// RegExp table index.
        regexp_id: u32,
        /// Reason description.
        reason: String,
    },
    /// `BigInt`, `ShapeTable`, `CJS`, or `FunctionSource` entry referenced an out-of-bounds offset or ID.
    TableEntryOutOfBounds {
        /// Table name.
        table: &'static str,
        /// Entry index.
        index: u32,
    },
    /// Global `DebugInfo` section at `header.debug_info_offset` was truncated or malformed.
    DebugInfoMalformed {
        /// Reason description.
        reason: String,
    },
}

/// Errors produced when decoding, inspecting, building, or disassembling `.hbc` containers.
#[derive(Debug, thiserror::Error)]
pub enum Error {
    /// Input buffer is shorter than the 128-byte `BytecodeFileHeader`.
    #[error("truncated HBC header: got {actual} bytes, need at least {expected}")]
    TruncatedHeader {
        /// Provided buffer length.
        actual: usize,
        /// Minimum header byte size (`128`).
        expected: usize,
    },

    /// Leading 8-byte magic number is neither `HBC_MAGIC` nor `HBC_DELTA_MAGIC`.
    #[error("invalid HBC magic {actual:#018x} (expected 0x1f1903c103bc1fc6)")]
    InvalidMagic {
        /// Observed little-endian `u64` magic.
        actual: u64,
    },

    /// File carries `HBC_DELTA_MAGIC` (`~HBC_MAGIC`), which upstream Hermes marks as a
    /// non-executable binary-diff form (`BytecodeForm::Delta`).
    #[error("HBC delta-form file (version {version}) is a non-executable diff artifact")]
    DeltaFormUnsupported {
        /// Raw header version field.
        version: u32,
    },

    /// Wire format version is outside supported HBC versions (`84, 85, 89, 90, 94, 96, 98, 99`).
    #[error("unsupported HBC bytecode version {0} (supported: 84, 85, 89, 90, 94, 96, 98, 99)")]
    UnsupportedVersion(u32),

    /// `header.file_length` is smaller than `HEADER_SIZE + FOOTER_SIZE` (`148` bytes).
    #[error("invalid HBC fileLength {file_length} (minimum valid container size is {min_length})")]
    InvalidFileLength {
        /// Declared `header.file_length`.
        file_length: u32,
        /// Minimum valid byte length (`148`).
        min_length: usize,
    },

    /// Input buffer is shorter than `header.file_length`.
    #[error(
        "truncated HBC container: header declares {declared_file_length} bytes, got {actual_len}"
    )]
    TruncatedFile {
        /// Declared `header.file_length`.
        declared_file_length: u32,
        /// Actual slice length.
        actual_len: usize,
    },

    /// `BytecodeFileFooter` SHA-1 digest mismatch in [`DecodeMode::Strict`].
    #[error("HBC SHA-1 footer mismatch: footer has {expected:02x?}, computed {actual:02x?}")]
    FooterHashMismatch {
        /// Digest stored in `BytecodeFileFooter`.
        expected: [u8; 20],
        /// Computed FIPS 180-4 SHA-1 over `bytes[..file_length - 20]`.
        actual: [u8; 20],
    },

    /// Segment table or storage region overflowed the container payload (`file_length - 20`).
    #[error(
        "HBC section `{section}` at offset {offset} (size {size}) exceeds payload limit {limit}"
    )]
    SectionOutOfBounds {
        /// Name of the overflowing segment.
        section: &'static str,
        /// Aligned start offset of the segment.
        offset: usize,
        /// Byte size of the segment.
        size: usize,
        /// Upper byte limit (`file_length - 20`).
        limit: usize,
    },

    /// `stringKinds` RLE counts do not sum to `header.string_count`.
    #[error("HBC stringKinds count sum ({sum}) does not equal header.stringCount ({string_count})")]
    StringKindCountMismatch {
        /// Sum of RLE run lengths.
        sum: u64,
        /// Declared `header.string_count`.
        string_count: u32,
    },

    /// `Identifier` runs in `stringKinds` do not match `header.identifier_count`.
    #[error(
        "HBC Identifier run sum ({kind_identifiers}) does not equal header.identifierCount ({header_identifier_count})"
    )]
    IdentifierCountMismatch {
        /// Sum of `Identifier` runs in `stringKinds`.
        kind_identifiers: u64,
        /// Declared `header.identifier_count`.
        header_identifier_count: u32,
    },

    /// Overflowed `SmallStringTableEntry` referenced an out-of-bounds `overflowStringTable` slot.
    #[error(
        "string s{string_id} overflow index {overflow_idx} out of bounds (overflowStringCount = {overflow_count})"
    )]
    OverflowStringIndexOutOfBounds {
        /// Global string table index.
        string_id: u32,
        /// Index into `overflowStringTable`.
        overflow_idx: u32,
        /// Declared `header.overflow_string_count`.
        overflow_count: u32,
    },

    /// String character slice `[byte_offset, byte_offset + byte_len)` exceeded `stringStorage`.
    #[error(
        "string s{string_id} slice [{byte_offset}..+{byte_len}) exceeds stringStorage ({storage_len} bytes)"
    )]
    StringStorageOutOfBounds {
        /// Global string table index.
        string_id: u32,
        /// Start byte offset in `stringStorage`.
        byte_offset: usize,
        /// Byte length (`length` for ASCII/Latin-1, `2 * length` for UTF-16).
        byte_len: usize,
        /// Total `stringStorage` length.
        storage_len: usize,
    },

    /// Stored Jenkins hash in `identifierHashes` did not match string contents.
    #[error(
        "identifier #{identifier_idx} (s{string_id}) Jenkins hash mismatch: table has {expected:#010x}, computed {actual:#010x}"
    )]
    IdentifierHashMismatch {
        /// Index in `identifierHashes`.
        identifier_idx: u32,
        /// Global string ID.
        string_id: u32,
        /// Stored `u32` hash.
        expected: u32,
        /// Computed Jenkins hash.
        actual: u32,
    },

    /// `header.global_code_index` is out of bounds for `header.function_count`.
    #[error("globalCodeIndex {global_code_index} out of bounds for functionCount {function_count}")]
    GlobalCodeIndexOutOfBounds {
        /// Declared `global_code_index`.
        global_code_index: u32,
        /// Declared `function_count`.
        function_count: u32,
    },

    /// Overflowed `SmallFuncHeader` large offset exceeded payload bounds.
    #[error(
        "function fn{func_id} overflow FunctionHeader at {large_offset} exceeds payload limit {limit}"
    )]
    FunctionHeaderOutOfBounds {
        /// Function ID.
        func_id: u32,
        /// Offset of the large `FunctionHeader`.
        large_offset: u32,
        /// Container payload byte limit.
        limit: usize,
    },

    /// Invalid `FunctionHeaderFlag` bits (such as `FuncKind` bit pattern `3` in `v98`–`v99`).
    #[error("function fn{func_id} carries invalid FunctionHeaderFlag byte {raw_flags:#04x}")]
    InvalidFunctionHeaderFlags {
        /// Function ID.
        func_id: u32,
        /// Raw flags byte.
        raw_flags: u8,
    },

    /// Function `functionName` string ID exceeded `header.string_count`.
    #[error(
        "function fn{func_id} name StringId({name_id}) out of bounds (stringCount = {string_count})"
    )]
    FunctionNameOutOfBounds {
        /// Function ID.
        func_id: u32,
        /// Referenced name `StringId`.
        name_id: u32,
        /// Total string count.
        string_count: u32,
    },

    /// Function bytecode slice `[offset, offset + size)` exceeded payload bounds.
    #[error(
        "function fn{func_id} bytecode [{offset}..+{size}) exceeds container payload limit {limit}"
    )]
    FunctionBytecodeOutOfBounds {
        /// Function ID.
        func_id: u32,
        /// Bytecode start offset.
        offset: u32,
        /// Bytecode length in bytes.
        size: u32,
        /// Container payload byte limit.
        limit: usize,
    },

    /// Per-function exception handler table or `DebugOffsets` exceeded payload bounds.
    #[error(
        "function fn{func_id} metadata at {offset} (size {size}) exceeds payload limit {limit}"
    )]
    FunctionInfoOutOfBounds {
        /// Function ID.
        func_id: u32,
        /// Metadata offset.
        offset: usize,
        /// Required byte count.
        size: usize,
        /// Container payload byte limit.
        limit: usize,
    },

    /// Exception handler range `[start, end)` or `target` is invalid for the function body.
    #[error(
        "function fn{func_id} exception handler #{handler_idx} [{start}, {end}) -> {target} invalid for bytecode size {bytecode_size}"
    )]
    InvalidExceptionHandler {
        /// Function ID.
        func_id: u32,
        /// Handler index.
        handler_idx: u32,
        /// Protected start offset.
        start: u32,
        /// Protected end offset.
        end: u32,
        /// Catch target offset.
        target: u32,
        /// Function `bytecode_size_in_bytes`.
        bytecode_size: u32,
    },

    /// Bytecode instruction decoding failed inside `fn{func_id}`.
    #[error("function fn{func_id} bytecode decode error: {source}")]
    InstructionDecode {
        /// Function ID.
        func_id: u32,
        /// Underlying [`IsaError`] (`erek_hbc::isa`).
        #[source]
        source: IsaError,
    },

    /// `BigIntTableEntry` slice `[offset, offset + length)` exceeded `bigIntStorage`.
    #[error(
        "BigInt bi{bigint_id} [{offset}..+{length}) exceeds bigIntStorage ({storage_len} bytes)"
    )]
    BigIntStorageOutOfBounds {
        /// BigInt index.
        bigint_id: u32,
        /// Start offset in `bigIntStorage`.
        offset: u32,
        /// Byte length.
        length: u32,
        /// Total `bigIntStorage` size.
        storage_len: usize,
    },

    /// `RegExpTableEntry` slice `[offset, offset + length)` exceeded `regExpStorage`.
    #[error(
        "RegExp re{regexp_id} [{offset}..+{length}) exceeds regExpStorage ({storage_len} bytes)"
    )]
    RegExpStorageOutOfBounds {
        /// RegExp index.
        regexp_id: u32,
        /// Start offset in `regExpStorage`.
        offset: u32,
        /// Byte length.
        length: u32,
        /// Total `regExpStorage` size.
        storage_len: usize,
    },

    /// Compiled `RegExp` bytecode stream was truncated or carried an invalid opcode.
    #[error("invalid RegExp re{regexp_id} bytecode at offset {offset}: {reason}")]
    InvalidRegExpBytecode {
        /// RegExp index.
        regexp_id: u32,
        /// Relative offset inside the RegExp bytecode blob.
        offset: usize,
        /// Static description of the malformation.
        reason: &'static str,
    },

    /// `cjsModuleTable` entry referenced an out-of-bounds `StringId` or `FunctionId`.
    #[error("CJS module entry #{index} {field} {id} out of bounds (count = {count})")]
    CjsModuleOutOfBounds {
        /// Entry index.
        index: u32,
        /// Field name (`"filename_id"` or `"function_id"`).
        field: &'static str,
        /// Invalid ID value.
        id: u32,
        /// Upper bound count.
        count: u32,
    },

    /// `functionSourceTable` entry referenced an out-of-bounds `FunctionId` or `StringId`.
    #[error("functionSourceTable entry #{index} {field} {id} out of bounds (count = {count})")]
    FunctionSourceOutOfBounds {
        /// Entry index.
        index: u32,
        /// Field name (`"function_id"` or `"string_id"`).
        field: &'static str,
        /// Invalid ID value.
        id: u32,
        /// Upper bound count.
        count: u32,
    },

    /// Requested `ShapeId` does not exist in `HbcFile::obj_shape_table`.
    #[error("ShapeId({shape_id}) out of bounds (objShapeTableCount = {shape_count})")]
    ShapeIdOutOfBounds {
        /// Requested shape table index.
        shape_id: u32,
        /// Total shapes in `objShapeTable`.
        shape_count: u32,
    },

    /// `ShapeTableEntry` pointed past `objKeyBuffer`.
    #[error(
        "ShapeTableEntry sh{shape_id} keyBufferOffset {key_buffer_offset} (numProps = {num_props}) exceeds objKeyBuffer ({buffer_len} bytes)"
    )]
    ShapeKeyOffsetOutOfBounds {
        /// Shape index.
        shape_id: u32,
        /// Declared `keyBufferOffset`.
        key_buffer_offset: u32,
        /// Declared `numProps`.
        num_props: u32,
        /// Total `objKeyBuffer` byte length.
        buffer_len: usize,
    },

    /// Serialized literal buffer (`SLD`) read exceeded buffer bounds.
    #[error(
        "SLD {buffer_kind} buffer truncated at offset {offset}: needed {needed} bytes, available {available}"
    )]
    SldOutOfBounds {
        /// `"array"`, `"literal value"`, `"object key"`, or `"object value"`.
        buffer_kind: &'static str,
        /// Byte offset inside the SLD buffer.
        offset: usize,
        /// Bytes required.
        needed: usize,
        /// Remaining bytes in buffer.
        available: usize,
    },

    /// Serialized literal buffer referenced an out-of-bounds `StringId`.
    #[error("SLD {buffer_kind} StringId({string_id}) out of bounds (stringCount = {string_count})")]
    SldStringIdOutOfBounds {
        /// `"array"`, `"literal value"`, `"object key"`, or `"object value"`.
        buffer_kind: &'static str,
        /// Decoded `StringId`.
        string_id: u32,
        /// Total string table count.
        string_count: u32,
    },

    /// Serialized literal buffer carried a tag disallowed in the target buffer kind / version.
    #[error("invalid SLD tag {tag:#04x} in {buffer_kind} buffer at offset {offset}")]
    SldInvalidTagForBuffer {
        /// Buffer kind description.
        buffer_kind: &'static str,
        /// Masked SLD tag (`0x00..=0x70`).
        tag: u8,
        /// Byte offset or item index where invalid tag occurred.
        offset: usize,
    },

    /// `append_object_sld` / `add_v1_object_literal` received mismatched key and value slice lengths.
    #[error("object SLD key count ({keys}) does not match value count ({values})")]
    SldKeyValueLengthMismatch {
        /// Number of keys.
        keys: usize,
        /// Number of values.
        values: usize,
    },

    /// Global `DebugInfo` section exceeded bounds or violated sub-table monotonic offsets.
    #[error("malformed HBC DebugInfo at offset {offset} (limit {limit}): {reason}")]
    DebugInfoOutOfBounds {
        /// Description of the malformed region.
        reason: &'static str,
        /// Offset where error was detected.
        offset: usize,
        /// Section limit.
        limit: usize,
    },

    /// Malformed or unterminated SLEB128 value inside `DebugInfo`.
    #[error("invalid SLEB128 in {context} at offset {offset}")]
    InvalidLeb128 {
        /// Sub-stream context name.
        context: &'static str,
        /// Byte offset inside sub-stream.
        offset: usize,
    },

    /// Requested `FunctionId` does not exist in `HbcFile::functions`.
    #[error("FunctionId({func_id}) out of bounds (functionCount = {function_count})")]
    FunctionIdOutOfBounds {
        /// Requested function index.
        func_id: u32,
        /// Total functions in container.
        function_count: u32,
    },

    /// Feature is unavailable in the target [`HbcVersion`] (e.g. `BigInt` table prior to `v89`).
    #[error("{feature} is not supported in HBC version {}", version.as_u32())]
    VersionFeatureUnsupported {
        /// Target HBC version.
        version: HbcVersion,
        /// Feature description.
        feature: &'static str,
    },

    /// ISA encoding failure while assembling a function in [`HbcBuilder`](crate::HbcBuilder).
    #[error("HbcBuilder failed encoding function fn{func_id}: {source}")]
    BuilderIsaEncode {
        /// Function index being built.
        func_id: u32,
        /// Underlying [`IsaError`] (`erek_hbc::isa`).
        #[source]
        source: IsaError,
    },

    /// Container offset or table count exceeded 32-bit `.hbc` format limits in `HbcBuilder`.
    #[error("HbcBuilder capacity overflow in {context}")]
    BuilderOverflow {
        /// Context where `u32` capacity overflowed.
        context: &'static str,
    },

    /// Cumulative decoded allocation budget (or bounded dump limit) was exceeded.
    #[error("HBC decode budget exceeded: accumulated {accumulated} exceeds limit {limit}")]
    DecodeBudgetExceeded {
        /// Accumulated byte or item count that exceeded `limit`.
        accumulated: usize,
        /// Configured maximum budget.
        limit: usize,
    },
}

/// Canonical container format error alias (`Error`).
pub type HbcFormatError = Error;
