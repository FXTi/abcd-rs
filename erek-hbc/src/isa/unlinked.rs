//! Wire-level operand scanner and unlinked forensic instruction decoder.

use super::error::IsaError;
use super::generated::{HbcVersion, OperandType, RawMnemonic};
use super::op::Reg;

/// Maximum number of wire operands on any HBC instruction across `v84`–`v99` (`Call4` has 6).
pub const MAX_RAW_OPERANDS: usize = 6;

/// Width-normalized wire operand value decoded directly from an [`OperandType`] slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RawOperand {
    /// Unused trailing slot in [`UnlinkedInst::operands`].
    Unused,
    /// Virtual register index (`Reg8` or `Reg32`).
    Reg(u32),
    /// Unsigned integer immediate (`UInt8`, `UInt16`, or `UInt32`).
    UInt(u32),
    /// Signed PC-relative byte branch displacement (`Addr8` or `Addr32`).
    Addr(i32),
    /// Signed 32-bit integer immediate (`Imm32`).
    Imm32(i32),
    /// Raw IEEE-754 `f64` bit pattern (`Double`).
    DoubleBits(u64),
}

impl RawOperand {
    #[inline]
    pub(crate) const fn as_reg(self) -> Reg {
        match self {
            Self::Reg(r) => Reg(r),
            _ => Reg(0),
        }
    }

    #[inline]
    pub(crate) const fn as_u32(self) -> u32 {
        match self {
            Self::UInt(v) => v,
            _ => 0,
        }
    }

    #[inline]
    pub(crate) const fn as_addr(self) -> i32 {
        match self {
            Self::Addr(d) => d,
            _ => 0,
        }
    }

    #[inline]
    pub(crate) const fn as_imm32(self) -> i32 {
        match self {
            Self::Imm32(v) => v,
            _ => 0,
        }
    }

    #[inline]
    pub(crate) const fn as_double_bits(self) -> u64 {
        match self {
            Self::DoubleBits(b) => b,
            _ => 0,
        }
    }
}

/// Single instruction decoded with raw PC-relative byte displacements (prior to `Label` linking).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct UnlinkedInst {
    /// Byte offset of this instruction from `code[0]`.
    pub byte_offset: u32,
    /// Encoded byte length (`1 + sum(operand widths)`).
    pub byte_len: u8,
    /// Raw opcode byte on the wire.
    pub raw_opcode: u8,
    /// Upstream mnemonic in `version`.
    pub raw_mnemonic: RawMnemonic,
    /// Decoded wire operands (`operands[..operand_count as usize]`).
    pub operands: [RawOperand; MAX_RAW_OPERANDS],
    /// Number of active operands in [`Self::operands`].
    pub operand_count: u8,
}

impl UnlinkedInst {
    /// Active slice of decoded wire operands.
    #[must_use]
    #[inline]
    pub fn operands(&self) -> &[RawOperand] {
        &self.operands[..usize::from(self.operand_count)]
    }
}

#[inline]
fn le_u16(s: &[u8]) -> u16 {
    u16::from_le_bytes([s[0], s[1]])
}

#[inline]
fn le_u32(s: &[u8]) -> u32 {
    u32::from_le_bytes([s[0], s[1], s[2], s[3]])
}

#[inline]
fn le_u64(s: &[u8]) -> u64 {
    u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]])
}

/// Decode a single instruction at `offset` in `code` without resolving jump targets.
pub(crate) fn decode_one_unlinked(
    version: HbcVersion,
    code: &[u8],
    offset: usize,
) -> Result<UnlinkedInst, IsaError> {
    let byte_offset =
        u32::try_from(offset).map_err(|_| IsaError::TooManyInstructions { count: offset })?;
    let raw_opcode = code[offset];
    let raw_mnemonic =
        RawMnemonic::from_raw_opcode(version, raw_opcode).ok_or(IsaError::InvalidOpcode {
            version,
            offset: byte_offset,
            opcode: raw_opcode,
        })?;
    let sig = raw_mnemonic
        .operand_types(version)
        .ok_or(IsaError::InvalidOpcode {
            version,
            offset: byte_offset,
            opcode: raw_opcode,
        })?;

    let mut expected_len = 1usize;
    for &ot in sig {
        expected_len += ot.byte_width();
    }
    let remaining = code.len() - offset;
    if remaining < expected_len {
        return Err(IsaError::TruncatedInstruction {
            offset: byte_offset,
            mnemonic: raw_mnemonic,
            expected_len: expected_len as u8,
            remaining,
        });
    }

    let mut operands = [RawOperand::Unused; MAX_RAW_OPERANDS];
    let mut cur = offset + 1;
    for (idx, &ot) in sig.iter().enumerate() {
        let w = ot.byte_width();
        let slice = &code[cur..cur + w];
        cur += w;
        operands[idx] = match ot {
            OperandType::Reg8 => RawOperand::Reg(u32::from(slice[0])),
            OperandType::Reg32 => RawOperand::Reg(le_u32(slice)),
            OperandType::UInt8 => RawOperand::UInt(u32::from(slice[0])),
            OperandType::UInt16 => RawOperand::UInt(u32::from(le_u16(slice))),
            OperandType::UInt32 => RawOperand::UInt(le_u32(slice)),
            OperandType::Addr8 => RawOperand::Addr(i32::from(slice[0] as i8)),
            OperandType::Addr32 => RawOperand::Addr(le_u32(slice) as i32),
            OperandType::Imm32 => RawOperand::Imm32(le_u32(slice) as i32),
            OperandType::Double => RawOperand::DoubleBits(le_u64(slice)),
        };
    }

    Ok(UnlinkedInst {
        byte_offset,
        byte_len: expected_len as u8,
        raw_opcode,
        raw_mnemonic,
        operands,
        operand_count: sig.len() as u8,
    })
}

/// Scan `code` sequentially into [`UnlinkedInst`] records without resolving jump labels or
/// reading `SwitchImm` jump tables (suitable for raw byte-offset / forensic inspection).
pub fn decode_unlinked(version: HbcVersion, code: &[u8]) -> Result<Vec<UnlinkedInst>, IsaError> {
    if code.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(code.len() / 3);
    let mut offset = 0usize;
    while offset < code.len() {
        let inst = decode_one_unlinked(version, code, offset)?;
        offset += usize::from(inst.byte_len);
        out.push(inst);
    }
    if out.len() > u32::MAX as usize {
        return Err(IsaError::TooManyInstructions { count: out.len() });
    }
    Ok(out)
}
