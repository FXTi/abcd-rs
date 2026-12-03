//! Serialized Literal Buffer (`SLD`) codec (`SerializedLiteralGenerator.h` /
//! `SerializedLiteralParserBase.h`, `ADR-26` §2.2).
//!
//! Decodes and encodes variable-length RLE literal sequences backing
//! `NewArrayWithBuffer[Long]` and `NewObjectWithBuffer[Long]`.

use std::io::Write;

use erek_hbc_isa::StringId;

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

const NULL_TAG: u8 = 0 << 4;
const TRUE_TAG: u8 = 1 << 4;
const FALSE_TAG: u8 = 2 << 4;
const NUMBER_TAG: u8 = 3 << 4;
const LONG_STRING_TAG: u8 = 4 << 4;
const SHORT_STRING_TAG: u8 = 5 << 4;
const BYTE_STRING_TAG: u8 = 6 << 4;
const INTEGER_TAG: u8 = 7 << 4;
const TAG_MASK: u8 = 0x70;

/// Single decoded literal value from an `SLD` buffer (`arrayBuffer`, `objKeyBuffer`, `objValueBuffer`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SldValue {
    /// `null` literal (`NullTag`).
    Null,
    /// `true` or `false` boolean literal (`TrueTag` / `FalseTag`).
    Bool(bool),
    /// 32-bit signed integer literal (`IntegerTag`).
    Integer(i32),
    /// IEEE-754 `f64` literal stored as exact `to_bits()` bit pattern (`NumberTag`, `N20`).
    Number(u64),
    /// Global string table reference (`ByteStringTag` / `ShortStringTag` / `LongStringTag`).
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

    #[inline]
    const fn wire_tag(self) -> u8 {
        match self {
            Self::Null => NULL_TAG,
            Self::Bool(true) => TRUE_TAG,
            Self::Bool(false) => FALSE_TAG,
            Self::Number(_) => NUMBER_TAG,
            Self::String(id) => {
                if id.0 <= 0xFF {
                    BYTE_STRING_TAG
                } else if id.0 <= 0xFFFF {
                    SHORT_STRING_TAG
                } else {
                    LONG_STRING_TAG
                }
            }
            Self::Integer(_) => INTEGER_TAG,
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
const fn item_payload_width(tag: u8) -> usize {
    match tag {
        NULL_TAG | TRUE_TAG | FALSE_TAG => 0,
        BYTE_STRING_TAG => 1,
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
) -> Result<(SldValue, usize), Error> {
    let width = item_payload_width(tag);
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
        NULL_TAG => SldValue::Null,
        TRUE_TAG => SldValue::Bool(true),
        FALSE_TAG => SldValue::Bool(false),
        NUMBER_TAG => SldValue::Number(u64::from_le_bytes([
            s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
        ])),
        BYTE_STRING_TAG => {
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

/// Decode `num_items` literal values starting at `byte_offset` in `buffer`.
///
/// Matches `SerializedLiteralParserBase` (`ADR-26` §2.2), where a single RLE run at the end of a
/// slice may hold more elements than `elemsLeft_` (when the compiler shares or coalesces runs);
/// reading stops cleanly once `num_items` elements have been materialized.
pub fn decode_sld_slice(
    buffer: &[u8],
    byte_offset: u32,
    num_items: usize,
    buffer_kind: &'static str,
    string_count: u32,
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

    // Cap preallocation against remaining buffer length to avoid untrusted OOMs
    // (even zero-payload Null/Bool runs encode at most 4095 items per 2-byte tag).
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
        let (val, next) = read_one_item(buffer, cursor, cur_tag, buffer_kind, string_count)?;
        cursor = next;
        left_in_seq -= 1;
        elems_left -= 1;
        out.push(val);
    }

    Ok(out)
}

/// Decode an entire `SLD` buffer (`0..buffer.len()`) sequentially (bounded by
/// [`MAX_SLD_DUMP_ITEMS`] to prevent RLE amplification OOMs on zero-width tags).
pub fn decode_entire_sld_buffer(
    buffer: &[u8],
    buffer_kind: &'static str,
    string_count: u32,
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
            let (val, after) = read_one_item(buffer, next, tag, buffer_kind, string_count)?;
            next = after;
            out.push(val);
        }
        cursor = next;
    }
    Ok(out)
}

/// Stream an `SLD` buffer directly to `.hasm` output without materializing `Vec<SldValue>`,
/// collapsing zero-width RLE runs (`seq_len > 16`) and capping output at [`MAX_SLD_DISASM_ITEMS`].
pub(crate) fn write_sld_buffer_hasm<W: Write>(
    out: &mut W,
    buffer: &[u8],
    buffer_kind: &'static str,
    string_count: u32,
) -> std::io::Result<()> {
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
        if matches!(tag, NULL_TAG | TRUE_TAG | FALSE_TAG) && seq_len > 16 {
            let label = match tag {
                NULL_TAG => "Null",
                TRUE_TAG => "true",
                _ => "false",
            };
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
            let Ok((val, after)) = read_one_item(buffer, next, tag, buffer_kind, string_count)
            else {
                stop = true;
                break;
            };
            next = after;
            emitted_items += 1;
            match val {
                SldValue::Null => out.write_all(b"null\n")?,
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

/// Serialize `items` into `out` using Hermes's RLE `SerializedLiteralGenerator` wire encoding,
/// returning the starting byte offset inside `out`.
pub fn append_sld_items(out: &mut Vec<u8>, items: &[SldValue]) -> Result<u32, Error> {
    let start_offset = u32::try_from(out.len()).map_err(|_| Error::BuilderOverflow {
        context: "SLD buffer offset",
    })?;
    let mut i = 0usize;
    while i < items.len() {
        let tag = items[i].wire_tag();
        let mut run_len = 1usize;
        while i + run_len < items.len()
            && run_len < SLD_SEQUENCE_MAX
            && items[i + run_len].wire_tag() == tag
        {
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
                SldValue::Null | SldValue::Bool(_) => {}
                SldValue::Number(bits) => out.extend_from_slice(&bits.to_le_bytes()),
                SldValue::Integer(v) => out.extend_from_slice(&v.to_le_bytes()),
                SldValue::String(id) => match tag {
                    BYTE_STRING_TAG => out.push(id.0 as u8),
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
