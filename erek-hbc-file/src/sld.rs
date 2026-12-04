//! Serialized Literal Buffer (`SLD`) codec (`SerializedLiteralGenerator.h` /
//! `SerializedLiteralParserBase.h` / `SerializedLiteralParser.h`, `ADR-26` §2.2).
//!
//! Decodes and encodes variable-length RLE literal sequences across both Legacy HBC (`v84`–`v96`,
//! where tag `6 << 4` is `ByteStringTag`) and Hermes V1 (`v98`–`v99`, where tag `6 << 4` is
//! zero-width `UndefinedTag` and tag `0` in `v99` `objKeyBuffer` is zero-width `PrivateName`).

use std::io::Write;

use erek_hbc_isa::{HbcVersion, StringId};

use crate::error::Error;
use crate::hasm_inst::format_f64_deterministic;

/// Maximum items encoded in a single 2-byte RLE tag (`(1 << 12) - 1 = 4095`).
pub const SLD_SEQUENCE_MAX: usize = (1 << 12) - 1;

/// Maximum materialized items allowed in [`decode_entire_sld_buffer`] / [`decode_sld_slice`]
/// before returning [`Error::DecodeBudgetExceeded`].
pub const MAX_SLD_DUMP_ITEMS: usize = 262_144;

/// Maximum logical literal items emitted per `SLD` buffer during `.hasm` disassembly before
/// truncating with `... (truncated)`.
pub const MAX_SLD_DISASM_ITEMS: usize = 65_536;

const NULL_OR_PRIVATE_TAG: u8 = 0 << 4;
const TRUE_TAG: u8 = 1 << 4;
const FALSE_TAG: u8 = 2 << 4;
const NUMBER_TAG: u8 = 3 << 4;
const LONG_STRING_TAG: u8 = 4 << 4;
const SHORT_STRING_TAG: u8 = 5 << 4;
const BYTE_STRING_OR_UNDEFINED_TAG: u8 = 6 << 4;
const INTEGER_TAG: u8 = 7 << 4;
const TAG_MASK: u8 = 0x70;

/// Single decoded literal value from an `SLD` buffer (`arrayBuffer`, `literalValueBuffer`,
/// `objKeyBuffer`, or `objValueBuffer`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SldValue {
    /// `null` literal (`NullTag` in value/array buffers, or Legacy key buffers).
    Null,
    /// `undefined` literal (`UndefinedTag` = `6 << 4`, Hermes V1 `v98`–`v99` value buffers).
    Undefined,
    /// Private-name key placeholder (`ValueNullOrKeyPrivateNameTag` = `0`, `v99+` key buffers).
    PrivateName,
    /// `true` or `false` boolean literal (`TrueTag` / `FalseTag`).
    Bool(bool),
    /// 32-bit signed integer literal (`IntegerTag`).
    Integer(i32),
    /// IEEE-754 `f64` literal stored as exact `to_bits()` bit pattern (`NumberTag`, `N20`).
    Number(u64),
    /// Global string table reference (`ByteStringTag` in Legacy, `ShortStringTag` / `LongStringTag` in all versions).
    String(StringId),
}

impl SldValue {
    /// Construct [`SldValue::Number`] from an `f64`, preserving `-0.0` and `NaN` payloads.
    #[must_use]
    #[inline]
    pub const fn from_f64(value: f64) -> Self {
        Self::Number(value.to_bits())
    }

    /// Return the `f64` value when `self` is [`SldValue::Number`].
    #[must_use]
    #[inline]
    pub const fn as_f64(self) -> Option<f64> {
        match self {
            Self::Number(bits) => Some(f64::from_bits(bits)),
            _ => None,
        }
    }

    fn wire_tag_for(
        self,
        version: HbcVersion,
        is_key_buffer: bool,
        item_idx: usize,
    ) -> Result<u8, Error> {
        let is_v99_key = version >= HbcVersion::V99 && is_key_buffer;
        if version.is_v1() {
            match self {
                Self::Null => {
                    if is_v99_key {
                        Err(Error::SldInvalidTagForBuffer {
                            buffer_kind: "object key",
                            tag: NULL_OR_PRIVATE_TAG,
                            offset: item_idx,
                        })
                    } else {
                        Ok(NULL_OR_PRIVATE_TAG)
                    }
                }
                Self::PrivateName => {
                    if is_v99_key {
                        Ok(NULL_OR_PRIVATE_TAG)
                    } else if version < HbcVersion::V99 {
                        Err(Error::VersionFeatureUnsupported {
                            version,
                            feature: "PrivateName SLD key tag",
                        })
                    } else {
                        Err(Error::SldInvalidTagForBuffer {
                            buffer_kind: "literal value",
                            tag: NULL_OR_PRIVATE_TAG,
                            offset: item_idx,
                        })
                    }
                }
                Self::Undefined => {
                    if is_v99_key {
                        Err(Error::SldInvalidTagForBuffer {
                            buffer_kind: "object key",
                            tag: BYTE_STRING_OR_UNDEFINED_TAG,
                            offset: item_idx,
                        })
                    } else {
                        Ok(BYTE_STRING_OR_UNDEFINED_TAG)
                    }
                }
                Self::Bool(b) => {
                    let tag = if b { TRUE_TAG } else { FALSE_TAG };
                    if is_v99_key {
                        Err(Error::SldInvalidTagForBuffer {
                            buffer_kind: "object key",
                            tag,
                            offset: item_idx,
                        })
                    } else {
                        Ok(tag)
                    }
                }
                Self::Number(_) => Ok(NUMBER_TAG),
                Self::String(id) => {
                    if id.0 <= 0xFFFF {
                        Ok(SHORT_STRING_TAG)
                    } else {
                        Ok(LONG_STRING_TAG)
                    }
                }
                Self::Integer(_) => Ok(INTEGER_TAG),
            }
        } else {
            match self {
                Self::Null => Ok(NULL_OR_PRIVATE_TAG),
                Self::Undefined => Err(Error::VersionFeatureUnsupported {
                    version,
                    feature: "Undefined SLD tag",
                }),
                Self::PrivateName => Err(Error::VersionFeatureUnsupported {
                    version,
                    feature: "PrivateName SLD tag",
                }),
                Self::Bool(true) => Ok(TRUE_TAG),
                Self::Bool(false) => Ok(FALSE_TAG),
                Self::Number(_) => Ok(NUMBER_TAG),
                Self::String(id) => {
                    if id.0 <= 0xFF {
                        Ok(BYTE_STRING_OR_UNDEFINED_TAG)
                    } else if id.0 <= 0xFFFF {
                        Ok(SHORT_STRING_TAG)
                    } else {
                        Ok(LONG_STRING_TAG)
                    }
                }
                Self::Integer(_) => Ok(INTEGER_TAG),
            }
        }
    }
}

/// Read a 1-byte (`0_ttt_llll` for `0..=15`) or 2-byte (`1_ttt_llll,llllllll` big-endian length
/// for `>= 16`) RLE tag at `buffer[cursor]`, returning `(tag_masked, seq_len, next_cursor)`.
fn parse_tag_and_seq_len(
    buffer: &[u8],
    cursor: usize,
    buffer_kind: &'static str,
) -> Result<(u8, usize, usize), Error> {
    if cursor >= buffer.len() {
        return Err(Error::SldOutOfBounds {
            buffer_kind,
            offset: cursor,
            needed: 1,
            available: 0,
        });
    }
    let b0 = buffer[cursor];
    let tag = b0 & TAG_MASK;
    if (b0 & 0x80) == 0 {
        let len = usize::from(b0 & 0x0F);
        Ok((tag, len, cursor + 1))
    } else {
        if cursor + 1 >= buffer.len() {
            return Err(Error::SldOutOfBounds {
                buffer_kind,
                offset: cursor,
                needed: 2,
                available: buffer.len() - cursor,
            });
        }
        let b1 = buffer[cursor + 1];
        let len = (usize::from(b0 & 0x0F) << 8) | usize::from(b1);
        Ok((tag, len, cursor + 2))
    }
}

#[inline]
const fn item_payload_width(tag: u8, is_v1: bool) -> usize {
    match tag {
        NULL_OR_PRIVATE_TAG | TRUE_TAG | FALSE_TAG => 0,
        BYTE_STRING_OR_UNDEFINED_TAG => {
            if is_v1 {
                0
            } else {
                1
            }
        }
        SHORT_STRING_TAG => 2,
        LONG_STRING_TAG | INTEGER_TAG => 4,
        NUMBER_TAG => 8,
        _ => 0,
    }
}

fn read_one_item(
    buffer: &[u8],
    cursor: usize,
    tag: u8,
    buffer_kind: &'static str,
    string_count: u32,
    version: HbcVersion,
    is_key_buffer: bool,
) -> Result<(SldValue, usize), Error> {
    let is_v1 = version.is_v1();
    let is_v99_key = version >= HbcVersion::V99 && is_key_buffer;
    if is_v99_key && matches!(tag, BYTE_STRING_OR_UNDEFINED_TAG | TRUE_TAG | FALSE_TAG) {
        return Err(Error::SldInvalidTagForBuffer {
            buffer_kind,
            tag,
            offset: cursor,
        });
    }

    let width = item_payload_width(tag, is_v1);
    let available = buffer.len().saturating_sub(cursor);
    if available < width {
        return Err(Error::SldOutOfBounds {
            buffer_kind,
            offset: cursor,
            needed: width,
            available,
        });
    }
    let s = &buffer[cursor..cursor + width];
    let val = match tag {
        NULL_OR_PRIVATE_TAG => {
            if is_v99_key {
                SldValue::PrivateName
            } else {
                SldValue::Null
            }
        }
        TRUE_TAG => SldValue::Bool(true),
        FALSE_TAG => SldValue::Bool(false),
        NUMBER_TAG => SldValue::Number(u64::from_le_bytes([
            s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
        ])),
        BYTE_STRING_OR_UNDEFINED_TAG => {
            if is_v1 {
                SldValue::Undefined
            } else {
                let id = u32::from(s[0]);
                if id >= string_count {
                    return Err(Error::SldStringIdOutOfBounds {
                        buffer_kind,
                        string_id: id,
                        string_count,
                    });
                }
                SldValue::String(StringId(id))
            }
        }
        SHORT_STRING_TAG => {
            let id = u32::from(u16::from_le_bytes([s[0], s[1]]));
            if id >= string_count {
                return Err(Error::SldStringIdOutOfBounds {
                    buffer_kind,
                    string_id: id,
                    string_count,
                });
            }
            SldValue::String(StringId(id))
        }
        LONG_STRING_TAG => {
            let id = u32::from_le_bytes([s[0], s[1], s[2], s[3]]);
            if id >= string_count {
                return Err(Error::SldStringIdOutOfBounds {
                    buffer_kind,
                    string_id: id,
                    string_count,
                });
            }
            SldValue::String(StringId(id))
        }
        INTEGER_TAG => SldValue::Integer(i32::from_le_bytes([s[0], s[1], s[2], s[3]])),
        _ => unreachable!("tag is masked by 0x70"),
    };
    Ok((val, cursor + width))
}

/// Version-aware `SLD` slice decoder (`v84`–`v99`), checking `StringId < string_count`.
///
/// Matches `SerializedLiteralParserBase` / `SerializedLiteralParser::parseImpl`, where a single
/// RLE run at the end of a slice may hold more elements than `num_items`; reading stops cleanly
/// once `num_items` elements have been materialized.
pub fn decode_sld_slice_for(
    buffer: &[u8],
    byte_offset: u32,
    num_items: usize,
    buffer_kind: &'static str,
    string_count: u32,
    version: HbcVersion,
    is_key_buffer: bool,
) -> Result<Vec<SldValue>, Error> {
    if num_items == 0 {
        return Ok(Vec::new());
    }
    if num_items > MAX_SLD_DUMP_ITEMS {
        return Err(Error::DecodeBudgetExceeded {
            accumulated: num_items,
            limit: MAX_SLD_DUMP_ITEMS,
        });
    }
    let start = byte_offset as usize;
    if start >= buffer.len() {
        return Err(Error::SldOutOfBounds {
            buffer_kind,
            offset: start,
            needed: 1,
            available: 0,
        });
    }

    let max_plausible = buffer.len().saturating_sub(start).saturating_mul(2048);
    let mut out = Vec::with_capacity(num_items.min(max_plausible));
    let mut cursor = start;
    let mut elems_left = num_items;
    let mut left_in_seq = 0usize;
    let mut cur_tag = 0u8;

    while elems_left > 0 {
        while left_in_seq == 0 {
            let (tag, seq_len, next) = parse_tag_and_seq_len(buffer, cursor, buffer_kind)?;
            cursor = next;
            cur_tag = tag;
            left_in_seq = seq_len;
            if seq_len == 0 && cursor >= buffer.len() {
                return Err(Error::SldOutOfBounds {
                    buffer_kind,
                    offset: cursor,
                    needed: 1,
                    available: 0,
                });
            }
        }
        let (val, next) = read_one_item(
            buffer,
            cursor,
            cur_tag,
            buffer_kind,
            string_count,
            version,
            is_key_buffer,
        )?;
        cursor = next;
        left_in_seq -= 1;
        elems_left -= 1;
        out.push(val);
    }

    Ok(out)
}

/// Version-aware standalone `SLD` slice decoder (`v84`–`v99`) without an external `string_count` cap.
pub fn decode_sld_elements_for(
    buffer: &[u8],
    byte_offset: u32,
    count: usize,
    version: HbcVersion,
    is_key_buffer: bool,
) -> Result<Vec<SldValue>, Error> {
    let kind = if is_key_buffer {
        "object key"
    } else if version.is_v1() {
        "literal value"
    } else {
        "array"
    };
    decode_sld_slice_for(
        buffer,
        byte_offset,
        count,
        kind,
        u32::MAX,
        version,
        is_key_buffer,
    )
}

/// Legacy (`v84`–`v96`) `SLD` slice decoder wrapper (`ByteStringTag` enabled, `!is_key_buffer`).
pub fn decode_sld_slice(
    buffer: &[u8],
    byte_offset: u32,
    num_items: usize,
    buffer_kind: &'static str,
    string_count: u32,
) -> Result<Vec<SldValue>, Error> {
    decode_sld_slice_for(
        buffer,
        byte_offset,
        num_items,
        buffer_kind,
        string_count,
        HbcVersion::V96,
        false,
    )
}

/// Decode an entire `SLD` buffer (`0..buffer.len()`) sequentially for `(version, is_key_buffer)`,
/// bounded by [`MAX_SLD_DUMP_ITEMS`] to prevent RLE amplification OOMs on zero-width tags.
pub fn decode_entire_sld_buffer_for(
    buffer: &[u8],
    buffer_kind: &'static str,
    string_count: u32,
    version: HbcVersion,
    is_key_buffer: bool,
) -> Result<Vec<SldValue>, Error> {
    let mut out = Vec::new();
    let mut cursor = 0usize;
    while cursor < buffer.len() {
        let (tag, seq_len, mut next) = parse_tag_and_seq_len(buffer, cursor, buffer_kind)?;
        let next_total = out.len().saturating_add(seq_len);
        if next_total > MAX_SLD_DUMP_ITEMS {
            return Err(Error::DecodeBudgetExceeded {
                accumulated: next_total,
                limit: MAX_SLD_DUMP_ITEMS,
            });
        }
        for _ in 0..seq_len {
            let (val, after) = read_one_item(
                buffer,
                next,
                tag,
                buffer_kind,
                string_count,
                version,
                is_key_buffer,
            )?;
            next = after;
            out.push(val);
        }
        cursor = next;
    }
    Ok(out)
}

/// Legacy (`v84`–`v96`) whole-buffer `SLD` decoder wrapper.
pub fn decode_entire_sld_buffer(
    buffer: &[u8],
    buffer_kind: &'static str,
    string_count: u32,
) -> Result<Vec<SldValue>, Error> {
    decode_entire_sld_buffer_for(buffer, buffer_kind, string_count, HbcVersion::V96, false)
}

/// Stream an `SLD` buffer directly to `.hasm` output without materializing `Vec<SldValue>`,
/// collapsing zero-width RLE runs (`seq_len > 16`) and capping output at [`MAX_SLD_DISASM_ITEMS`].
pub(crate) fn write_sld_buffer_hasm<W: Write>(
    out: &mut W,
    buffer: &[u8],
    buffer_kind: &'static str,
    string_count: u32,
    version: HbcVersion,
    is_key_buffer: bool,
) -> std::io::Result<()> {
    let is_v1 = version.is_v1();
    let is_v99_key = version >= HbcVersion::V99 && is_key_buffer;
    let mut cursor = 0usize;
    let mut emitted_items = 0usize;
    let mut runs_seen = 0usize;
    while cursor < buffer.len() {
        if emitted_items >= MAX_SLD_DISASM_ITEMS || runs_seen >= MAX_SLD_DISASM_ITEMS {
            writeln!(out, "... (truncated)")?;
            break;
        }
        runs_seen += 1;
        let Ok((tag, seq_len, mut next)) = parse_tag_and_seq_len(buffer, cursor, buffer_kind)
        else {
            break;
        };
        let zero_width_label = match tag {
            NULL_OR_PRIVATE_TAG if is_v99_key => Some("PrivateName"),
            NULL_OR_PRIVATE_TAG => Some("Null"),
            TRUE_TAG if !is_v99_key => Some("true"),
            FALSE_TAG if !is_v99_key => Some("false"),
            BYTE_STRING_OR_UNDEFINED_TAG if is_v1 && !is_v99_key => Some("Undefined"),
            _ => None,
        };
        if let Some(label) = zero_width_label
            && seq_len > 16
        {
            writeln!(out, "[{label} x {seq_len}]")?;
            emitted_items = emitted_items.saturating_add(seq_len);
            cursor = next;
            continue;
        }
        let mut stop = false;
        for _ in 0..seq_len {
            if emitted_items >= MAX_SLD_DISASM_ITEMS {
                writeln!(out, "... (truncated)")?;
                stop = true;
                break;
            }
            let Ok((val, after)) = read_one_item(
                buffer,
                next,
                tag,
                buffer_kind,
                string_count,
                version,
                is_key_buffer,
            ) else {
                stop = true;
                break;
            };
            next = after;
            emitted_items += 1;
            match val {
                SldValue::Null => out.write_all(b"null\n")?,
                SldValue::Undefined => out.write_all(b"undefined\n")?,
                SldValue::PrivateName => out.write_all(b"private\n")?,
                SldValue::Bool(true) => out.write_all(b"true\n")?,
                SldValue::Bool(false) => out.write_all(b"false\n")?,
                SldValue::Integer(v) => writeln!(out, "[int {v}]")?,
                SldValue::Number(bits) => {
                    writeln!(out, "[double {}]", format_f64_deterministic(bits))?;
                }
                SldValue::String(id) => writeln!(out, "[String {}]", id.0)?,
            }
        }
        if stop {
            break;
        }
        cursor = next;
    }
    Ok(())
}

/// Serialize `items` into `out` using Hermes's RLE `SerializedLiteralGenerator` wire encoding
/// for `(version, is_key_buffer)`, returning the starting byte offset inside `out`.
pub fn append_sld_items_for(
    out: &mut Vec<u8>,
    items: &[SldValue],
    version: HbcVersion,
    is_key_buffer: bool,
) -> Result<u32, Error> {
    let start_offset = u32::try_from(out.len()).map_err(|_| Error::BuilderOverflow {
        context: "SLD buffer offset",
    })?;
    let mut i = 0usize;
    while i < items.len() {
        let tag = items[i].wire_tag_for(version, is_key_buffer, i)?;
        let mut run_len = 1usize;
        while i + run_len < items.len() && run_len < SLD_SEQUENCE_MAX {
            let next_tag = items[i + run_len].wire_tag_for(version, is_key_buffer, i + run_len)?;
            if next_tag != tag {
                break;
            }
            run_len += 1;
        }

        if run_len <= 15 {
            out.push(tag | (run_len as u8));
        } else {
            out.push(0x80 | tag | (((run_len >> 8) & 0x0F) as u8));
            out.push((run_len & 0xFF) as u8);
        }

        for item in &items[i..i + run_len] {
            match *item {
                SldValue::Null
                | SldValue::Undefined
                | SldValue::PrivateName
                | SldValue::Bool(_) => {}
                SldValue::Number(bits) => out.extend_from_slice(&bits.to_le_bytes()),
                SldValue::Integer(v) => out.extend_from_slice(&v.to_le_bytes()),
                SldValue::String(id) => match tag {
                    BYTE_STRING_OR_UNDEFINED_TAG => out.push(id.0 as u8),
                    SHORT_STRING_TAG => out.extend_from_slice(&(id.0 as u16).to_le_bytes()),
                    LONG_STRING_TAG => out.extend_from_slice(&id.0.to_le_bytes()),
                    _ => unreachable!(),
                },
            }
        }
        i += run_len;
    }
    let _ = u32::try_from(out.len()).map_err(|_| Error::BuilderOverflow {
        context: "SLD buffer size",
    })?;
    Ok(start_offset)
}

/// Encode `values` into a fresh `SLD` byte vector for `(version, is_key_buffer)`.
pub fn encode_sld_elements_for(
    values: &[SldValue],
    version: HbcVersion,
    is_key_buffer: bool,
) -> Result<Vec<u8>, Error> {
    let mut out = Vec::new();
    let _ = append_sld_items_for(&mut out, values, version, is_key_buffer)?;
    Ok(out)
}

/// Legacy (`v84`–`v96`) `SLD` serializer wrapper (`ByteStringTag` enabled, `!is_key_buffer`).
pub fn append_sld_items(out: &mut Vec<u8>, items: &[SldValue]) -> Result<u32, Error> {
    append_sld_items_for(out, items, HbcVersion::V96, false)
}
