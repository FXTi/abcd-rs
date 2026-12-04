//! Typed error definitions for Meta Hermes bytecode decoding and encoding.

use crate::generated::{HbcVersion, RawMnemonic};
use crate::op::Label;

/// Errors returned by [`decode`](crate::decode), [`decode_unlinked`](crate::decode_unlinked),
/// and [`encode`](crate::encode).
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum IsaError {
    /// An unrecognized opcode byte was encountered for `version` at `offset`.
    #[error("invalid opcode 0x{opcode:02x} for HBC v{} at byte offset {offset}", version.as_u32())]
    InvalidOpcode {
        /// Target HBC format version.
        version: HbcVersion,
        /// Byte offset of the unrecognized opcode in `code`.
        offset: u32,
        /// Raw unrecognized opcode byte.
        opcode: u8,
    },

    /// The instruction stream ended before all operand bytes of `mnemonic` could be read.
    #[error(
        "truncated `{}` at byte offset {offset}: expected {expected_len} bytes, only {remaining} remaining",
        mnemonic.name()
    )]
    TruncatedInstruction {
        /// Byte offset of the truncated instruction in `code`.
        offset: u32,
        /// Decoded mnemonic of the truncated opcode.
        mnemonic: RawMnemonic,
        /// Expected full instruction byte length (`1 + operand bytes`).
        expected_len: u8,
        /// Remaining bytes available from `offset` to `code.len()`.
        remaining: usize,
    },

    /// A relative branch (`Addr8`/`Addr32`) or switch (`SwitchImm`/`UIntSwitchImm`/`StringSwitchImm`)
    /// target did not land on a valid decoded instruction boundary in `0..code.len()`.
    #[error("jump at byte offset {offset} targets invalid byte offset {target}")]
    InvalidJumpTarget {
        /// Byte offset of the jump or switch instruction in `code`.
        offset: u32,
        /// Computed target byte offset relative to `code[0]`.
        target: i64,
    },

    /// `SwitchImm`, `UIntSwitchImm`, or `StringSwitchImm` bounds violated `min <= max`,
    /// exceeded [`MAX_SWITCH_CASES`](crate::MAX_SWITCH_CASES), or overflowed table byte size arithmetic.
    #[error("invalid SwitchImm bounds at byte offset {offset}: min={min}, max={max}")]
    InvalidSwitchBounds {
        /// Byte offset of the switch instruction in `code`.
        offset: u32,
        /// Decoded unsigned `min` case value (or `0` for `StringSwitchImm`).
        min: u32,
        /// Decoded unsigned `max` case value (or `num_cases` for `StringSwitchImm`).
        max: u32,
    },

    /// Cumulative switch case count across a single function exceeded
    /// [`MAX_FUNC_SWITCH_CASES`](crate::MAX_FUNC_SWITCH_CASES).
    #[error(
        "SwitchImm case budget exceeded at byte offset {offset}: accumulated {accumulated} cases (limit {limit})"
    )]
    SwitchBudgetExceeded {
        /// Byte offset of the switch instruction that exceeded the per-function budget.
        offset: u32,
        /// Cumulative switch cases decoded across the function including this instruction.
        accumulated: usize,
        /// Maximum permitted cumulative switch cases per function.
        limit: usize,
    },

    /// A 4-byte-aligned switch jump/string table extended past `code || tail`.
    #[error(
        "truncated SwitchImm jump table for instruction at byte offset {offset} (aligned start {aligned_offset}, required end {required_end}, available {available_len})"
    )]
    TruncatedSwitchTable {
        /// Byte offset of the switch instruction in `code`.
        offset: u32,
        /// Computed 4-byte-aligned table byte offset from `code[0]`.
        aligned_offset: usize,
        /// Required virtual slice end (`aligned_offset + entry_bytes`).
        required_end: usize,
        /// Total available bytes in `code.len() + tail.len()`.
        available_len: usize,
    },

    /// Encoding `SwitchImm`, `UIntSwitchImm`, or `StringSwitchImm` received malformed or oversized cases.
    #[error(
        "invalid SwitchImm case list for range {min}..={max} (got {cases_len} cases; expected dense ascending entries)"
    )]
    InvalidSwitchCases {
        /// Minimum case value specified on the switch instruction (`0` for `StringSwitchImm`).
        min: u32,
        /// Maximum case value specified on the switch instruction (`cases_len` for `StringSwitchImm`).
        max: u32,
        /// Actual length of `cases`.
        cases_len: usize,
    },

    /// Encoding referenced a [`Label`] outside `0..inst_count`.
    #[error("label index {} is out of bounds (instruction count: {inst_count})", label.0)]
    LabelOutOfBounds {
        /// Out-of-bounds target instruction label.
        label: Label,
        /// Total number of instructions being encoded.
        inst_count: usize,
    },

    /// An instruction operand exceeded the maximum encodable width in HBC (`Reg8`, `Addr32`, etc.).
    #[error("operand `{field}` = {value} on `{op_name}` exceeds maximum encodable value {max}")]
    OperandOutOfRange {
        /// Semantic instruction name.
        op_name: &'static str,
        /// Operand field name.
        field: &'static str,
        /// Provided value (or magnitude).
        value: u64,
        /// Maximum encodable value for this field.
        max: u64,
    },

    /// The instruction or version-specific operand layout does not exist in `version`.
    #[error("instruction `{op_name}` is not supported in HBC v{}", version.as_u32())]
    UnsupportedInVersion {
        /// Target HBC format version.
        version: HbcVersion,
        /// Semantic instruction (or signature variant) name.
        op_name: &'static str,
    },

    /// Instruction count or bytecode length exceeded 32-bit index/offset limits.
    #[error("instruction or byte count {count} exceeds u32 capacity")]
    TooManyInstructions {
        /// Overflowing instruction or byte count.
        count: usize,
    },
}
