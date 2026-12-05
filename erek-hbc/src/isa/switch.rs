//! `CodeSlice` view and 4-byte file-aligned `SwitchImm` / `UIntSwitchImm` / `StringSwitchImm` codec (`ADR-26` §2.1–§2.2).

use super::error::IsaError;
use super::op::{Label, StringId};

/// Maximum permitted jump/string-table entries for a single switch instruction (`65,536` cases).
pub const MAX_SWITCH_CASES: u32 = 65_536;

/// Maximum permitted cumulative switch table entries across a single function (`262,144` cases).
pub const MAX_FUNC_SWITCH_CASES: usize = 262_144;

/// Container-decoupled view of a single Hermes function's bytecode and trailing jump/string-switch table region.
#[derive(Clone, Copy, Debug)]
pub struct CodeSlice<'a> {
    /// Function instruction bytes (`[0..bytecode_size_in_bytes)`).
    pub code: &'a [u8],
    /// Trailing bytes following `code` in the container where switch jump/string tables reside.
    pub tail: &'a [u8],
    /// `(function_bytecode_file_offset & 3) as u8` (`0..=3`), enabling exact 4-byte file alignment
    /// of switch tables without coupling `erek_hbc::isa` to `.hbc` headers.
    pub base_align_mod4: u8,
}

impl<'a> CodeSlice<'a> {
    /// Construct a [`CodeSlice`] from `code`, `tail`, and `base_align_mod4` (`0..=3`).
    #[must_use]
    #[inline]
    pub const fn new(code: &'a [u8], tail: &'a [u8], base_align_mod4: u8) -> Self {
        Self {
            code,
            tail,
            base_align_mod4: base_align_mod4 & 3,
        }
    }

    /// Construct a 4-byte-aligned [`CodeSlice`] over standalone `code` with an empty `tail`.
    #[must_use]
    #[inline]
    pub const fn from_code(code: &'a [u8]) -> Self {
        Self {
            code,
            tail: &[],
            base_align_mod4: 0,
        }
    }

    /// Total virtual byte length across `code || tail`.
    #[must_use]
    #[inline]
    pub const fn virtual_len(&self) -> usize {
        self.code.len().saturating_add(self.tail.len())
    }

    /// Read a little-endian `u32` at `virtual_offset` across the virtual concatenation `code || tail`.
    #[must_use]
    pub fn read_u32_le_virtual(&self, virtual_offset: usize) -> Option<u32> {
        let end = virtual_offset.checked_add(4)?;
        if end <= self.code.len() {
            let bytes: [u8; 4] = self.code.get(virtual_offset..end)?.try_into().ok()?;
            return Some(u32::from_le_bytes(bytes));
        }
        if virtual_offset >= self.code.len() {
            let tail_off = virtual_offset - self.code.len();
            let tail_end = tail_off.checked_add(4)?;
            let bytes: [u8; 4] = self.tail.get(tail_off..tail_end)?.try_into().ok()?;
            return Some(u32::from_le_bytes(bytes));
        }
        // Straddling the `code` / `tail` boundary (`1..=3` bytes in `code`, remainder in `tail`).
        let in_code = self.code.len() - virtual_offset;
        let in_tail = 4 - in_code;
        if self.tail.len() < in_tail {
            return None;
        }
        let mut buf = [0u8; 4];
        buf[..in_code].copy_from_slice(&self.code[virtual_offset..]);
        buf[in_code..].copy_from_slice(&self.tail[..in_tail]);
        Some(u32::from_le_bytes(buf))
    }

    /// Read a little-endian `i32` at `virtual_offset` across the virtual concatenation `code || tail`.
    #[must_use]
    #[inline]
    pub fn read_i32_le_virtual(&self, virtual_offset: usize) -> Option<i32> {
        self.read_u32_le_virtual(virtual_offset).map(|v| v as i32)
    }
}

/// Compute the 4-byte file-aligned jump-table offset relative to `code[0]`.
///
/// Mirrors upstream `Interpreter.cpp` / `BytecodeDisassembler.cpp`:
/// `aligned = ((inst_byte_offset + table_offset + align_bias + 3) & !3) - align_bias`
/// where `align_bias = (base_align_mod4 & 3)`.
#[must_use]
#[inline]
pub fn aligned_switch_table_offset(
    inst_byte_offset: u32,
    table_offset: u32,
    base_align_mod4: u8,
) -> Option<usize> {
    let unaligned = u64::from(inst_byte_offset).checked_add(u64::from(table_offset))?;
    let bias = u64::from(base_align_mod4 & 3);
    let aligned_u64 = unaligned
        .checked_add(bias)?
        .checked_add(3)
        .map(|v| (v & !3u64) - bias)?;
    usize::try_from(aligned_u64).ok()
}

/// Compute `0..=3` alignment pad bytes required at the start of `jump_tables` (`tail`)
/// so `code_len + pad` lands on a 4-byte file boundary under `base_align_mod4`.
#[must_use]
#[inline]
pub const fn jump_table_padding_len(code_len: usize, base_align_mod4: u8) -> usize {
    let rem = (code_len + ((base_align_mod4 & 3) as usize)) & 3;
    (4 - rem) & 3
}

/// Decode a `SwitchImm` jump table from `slice` into `(case_value, target_byte_offset)` pairs.
///
/// Bounds-checks `min <= max`, `count <= MAX_SWITCH_CASES`, and
/// `aligned + count * 4 <= code.len() + tail.len()` **before** allocating so malformed
/// `min = 0, max = u32::MAX` inputs fail in `O(1)` with zero allocation.
pub(crate) fn decode_switch_raw_targets(
    slice: CodeSlice<'_>,
    inst_byte_offset: u32,
    table_offset: u32,
    min: u32,
    max: u32,
) -> Result<Vec<(u32, i64)>, IsaError> {
    if min > max {
        return Err(IsaError::InvalidSwitchBounds {
            offset: inst_byte_offset,
            min,
            max,
        });
    }
    let count_u64 = u64::from(max) - u64::from(min) + 1;
    if count_u64 > u64::from(MAX_SWITCH_CASES) {
        return Err(IsaError::InvalidSwitchBounds {
            offset: inst_byte_offset,
            min,
            max,
        });
    }
    let byte_len_u64 = count_u64
        .checked_mul(4)
        .ok_or(IsaError::InvalidSwitchBounds {
            offset: inst_byte_offset,
            min,
            max,
        })?;

    let available_len = slice.virtual_len();
    let Some(aligned_offset) =
        aligned_switch_table_offset(inst_byte_offset, table_offset, slice.base_align_mod4)
    else {
        return Err(IsaError::TruncatedSwitchTable {
            offset: inst_byte_offset,
            aligned_offset: usize::MAX,
            required_end: usize::MAX,
            available_len,
        });
    };

    let Ok(byte_len) = usize::try_from(byte_len_u64) else {
        return Err(IsaError::TruncatedSwitchTable {
            offset: inst_byte_offset,
            aligned_offset,
            required_end: usize::MAX,
            available_len,
        });
    };
    let Some(required_end) = aligned_offset.checked_add(byte_len) else {
        return Err(IsaError::TruncatedSwitchTable {
            offset: inst_byte_offset,
            aligned_offset,
            required_end: usize::MAX,
            available_len,
        });
    };
    if required_end > available_len {
        return Err(IsaError::TruncatedSwitchTable {
            offset: inst_byte_offset,
            aligned_offset,
            required_end,
            available_len,
        });
    }

    // Safe to allocate: `count * 4 <= available_len`.
    let count = count_u64 as usize;
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let entry_off = aligned_offset + i * 4;
        let rel = slice
            .read_i32_le_virtual(entry_off)
            .ok_or(IsaError::TruncatedSwitchTable {
                offset: inst_byte_offset,
                aligned_offset,
                required_end,
                available_len,
            })?;
        let case_val = min + (i as u32);
        let target_byte = i64::from(inst_byte_offset) + i64::from(rel);
        out.push((case_val, target_byte));
    }
    Ok(out)
}

/// Validate `HbcOp::SwitchImm` or `HbcOp::UIntSwitchImm` cases prior to encoding.
pub(crate) fn validate_switch_cases(
    min: u32,
    max: u32,
    cases: &[(u32, Label)],
    inst_count: usize,
) -> Result<(), IsaError> {
    if min > max {
        return Err(IsaError::InvalidSwitchCases {
            min,
            max,
            cases_len: cases.len(),
        });
    }
    let expected_len = u64::from(max) - u64::from(min) + 1;
    if expected_len > u64::from(MAX_SWITCH_CASES) || (cases.len() as u64) != expected_len {
        return Err(IsaError::InvalidSwitchCases {
            min,
            max,
            cases_len: cases.len(),
        });
    }
    for (idx, &(case_val, lbl)) in cases.iter().enumerate() {
        if u64::from(case_val) != u64::from(min) + (idx as u64) {
            return Err(IsaError::InvalidSwitchCases {
                min,
                max,
                cases_len: cases.len(),
            });
        }
        if (lbl.0 as usize) >= inst_count {
            return Err(IsaError::LabelOutOfBounds {
                label: lbl,
                inst_count,
            });
        }
    }
    Ok(())
}

/// Decode a `StringSwitchImm` string switch table (`(u32 string_id, i32 target_rel)` pairs) from `slice`.
///
/// Bounds-checks `num_cases <= MAX_SWITCH_CASES` and `aligned + num_cases * 8 <= slice.virtual_len()`
/// **before** allocating so malformed `num_cases = u32::MAX` inputs fail in `O(1)` with zero allocation.
pub(crate) fn decode_string_switch_raw_targets(
    slice: CodeSlice<'_>,
    inst_byte_offset: u32,
    table_offset: u32,
    num_cases: u32,
) -> Result<Vec<(StringId, i64)>, IsaError> {
    if num_cases > MAX_SWITCH_CASES {
        return Err(IsaError::InvalidSwitchBounds {
            offset: inst_byte_offset,
            min: 0,
            max: num_cases,
        });
    }
    let byte_len_u64 =
        u64::from(num_cases)
            .checked_mul(8)
            .ok_or(IsaError::InvalidSwitchBounds {
                offset: inst_byte_offset,
                min: 0,
                max: num_cases,
            })?;

    let available_len = slice.virtual_len();
    let Some(aligned_offset) =
        aligned_switch_table_offset(inst_byte_offset, table_offset, slice.base_align_mod4)
    else {
        return Err(IsaError::TruncatedSwitchTable {
            offset: inst_byte_offset,
            aligned_offset: usize::MAX,
            required_end: usize::MAX,
            available_len,
        });
    };

    let Ok(byte_len) = usize::try_from(byte_len_u64) else {
        return Err(IsaError::TruncatedSwitchTable {
            offset: inst_byte_offset,
            aligned_offset,
            required_end: usize::MAX,
            available_len,
        });
    };
    let Some(required_end) = aligned_offset.checked_add(byte_len) else {
        return Err(IsaError::TruncatedSwitchTable {
            offset: inst_byte_offset,
            aligned_offset,
            required_end: usize::MAX,
            available_len,
        });
    };
    if required_end > available_len {
        return Err(IsaError::TruncatedSwitchTable {
            offset: inst_byte_offset,
            aligned_offset,
            required_end,
            available_len,
        });
    }

    // Safe to allocate: `num_cases * 8 <= available_len`.
    let count = num_cases as usize;
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let entry_off = aligned_offset + i * 8;
        let str_id =
            slice
                .read_u32_le_virtual(entry_off)
                .ok_or(IsaError::TruncatedSwitchTable {
                    offset: inst_byte_offset,
                    aligned_offset,
                    required_end,
                    available_len,
                })?;
        let rel =
            slice
                .read_i32_le_virtual(entry_off + 4)
                .ok_or(IsaError::TruncatedSwitchTable {
                    offset: inst_byte_offset,
                    aligned_offset,
                    required_end,
                    available_len,
                })?;
        let target_byte = i64::from(inst_byte_offset) + i64::from(rel);
        out.push((StringId(str_id), target_byte));
    }
    Ok(out)
}

/// Validate `HbcOp::StringSwitchImm` cases prior to encoding.
pub(crate) fn validate_string_switch_cases(
    cases: &[(StringId, Label)],
    inst_count: usize,
) -> Result<(), IsaError> {
    if cases.len() > MAX_SWITCH_CASES as usize {
        return Err(IsaError::InvalidSwitchCases {
            min: 0,
            max: u32::try_from(cases.len()).unwrap_or(u32::MAX),
            cases_len: cases.len(),
        });
    }
    for &(_, lbl) in cases {
        if (lbl.0 as usize) >= inst_count {
            return Err(IsaError::LabelOutOfBounds {
                label: lbl,
                inst_count,
            });
        }
    }
    Ok(())
}
