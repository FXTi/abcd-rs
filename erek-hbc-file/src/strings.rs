//! Global string table entries, Jenkins identifier hashing (`HashString.h`),
//! lossless lone-surrogate CESU-8/MUTF-8 preservation (`ADR-09`), and `BigInt` formatting.

use std::borrow::Cow;

/// Classification of an entry in a Hermes bytecode string table (`StringKind.h`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StringKind {
    /// Ordinary string literal (`bit 31 == 0`).
    String,
    /// Identifier string with a corresponding Jenkins hash in `identifierHashes` (`bit 31 == 1`).
    Identifier,
}

/// Run-length encoded `StringKind::Entry` (`4` bytes on disk).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StringKindEntry {
    /// Whether this run consists of `String` or `Identifier` entries.
    pub kind: StringKind,
    /// Number of consecutive string table entries sharing `kind` (`1..=(1 << 31) - 1`).
    pub count: u32,
}

impl StringKindEntry {
    /// Maximum count representable in a single 31-bit RLE `StringKindEntry`.
    pub const MAX_COUNT: u32 = (1u32 << 31) - 1;

    /// Decode a 4-byte little-endian `StringKind::Entry` word.
    #[must_use]
    #[inline]
    pub const fn from_u32(datum: u32) -> Self {
        let kind = if (datum >> 31) != 0 {
            StringKind::Identifier
        } else {
            StringKind::String
        };
        Self {
            kind,
            count: datum & Self::MAX_COUNT,
        }
    }

    /// Encode this `StringKindEntry` into its 4-byte wire word.
    #[must_use]
    #[inline]
    pub const fn to_u32(self) -> u32 {
        let tag = match self.kind {
            StringKind::String => 0u32,
            StringKind::Identifier => 1u32 << 31,
        };
        tag | (self.count & Self::MAX_COUNT)
    }
}

/// 4-byte `SmallStringTableEntry` (`isUTF16 : 1`, `offset : 23`, `length : 8`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SmallStringTableEntry {
    /// `true` if stored as UTF-16LE code units (`2 * length` bytes), `false` for 8-bit Latin-1/ASCII.
    pub is_utf16: bool,
    /// Byte offset into `stringStorage` (or index into `overflowStringTable` when `length == 0xFF`).
    pub offset: u32,
    /// Length in code units (`0..=254`), or `0xFF` (`INVALID_LENGTH`) when overflowed.
    pub length: u8,
}

impl SmallStringTableEntry {
    /// Exclusive upper bound on inline 23-bit `offset`.
    pub const INVALID_OFFSET: u32 = 1 << 23;
    /// Sentinel 8-bit `length` indicating `offset` indexes `overflowStringTable`.
    pub const INVALID_LENGTH: u8 = 0xFF;

    /// Whether this entry overflows into `overflowStringTable`.
    #[must_use]
    #[inline]
    pub const fn is_overflowed(self) -> bool {
        self.length == Self::INVALID_LENGTH
    }

    /// Decode a 4-byte little-endian `SmallStringTableEntry` bitfield.
    #[must_use]
    #[inline]
    pub const fn from_u32(word: u32) -> Self {
        Self {
            is_utf16: (word & 1) != 0,
            offset: (word >> 1) & ((1 << 23) - 1),
            length: (word >> 24) as u8,
        }
    }

    /// Pack into a 4-byte little-endian `SmallStringTableEntry` word.
    #[must_use]
    #[inline]
    pub const fn to_u32(self) -> u32 {
        let b0 = self.is_utf16 as u32;
        let off = (self.offset & ((1 << 23) - 1)) << 1;
        let len = (self.length as u32) << 24;
        b0 | off | len
    }
}

/// 8-byte `OverflowStringTableEntry` (`offset: u32`, `length: u32`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OverflowStringTableEntry {
    /// Byte offset into `stringStorage`.
    pub offset: u32,
    /// Length in code units (`u8` units for Latin-1/ASCII, `u16` units for UTF-16).
    pub length: u32,
}

/// Compute Hermes's unfinalized Jenkins hash over 8-bit ASCII / Latin-1 code units (`HashString.h`).
#[must_use]
pub fn jenkins_hash_ascii(bytes: &[u8]) -> u32 {
    let mut hash = 0u32;
    for &b in bytes {
        hash = update_jenkins(hash, u32::from(b));
    }
    hash
}

/// Compute Hermes's unfinalized Jenkins hash over 16-bit UTF-16 code units (`HashString.h`).
#[must_use]
pub fn jenkins_hash_utf16(units: &[u16]) -> u32 {
    let mut hash = 0u32;
    for &u in units {
        hash = update_jenkins(hash, u32::from(u));
    }
    hash
}

/// Compute Hermes's Jenkins identifier hash for any Rust `&str`.
#[must_use]
pub fn jenkins_hash_str(s: &str) -> u32 {
    if s.is_ascii() {
        jenkins_hash_ascii(s.as_bytes())
    } else {
        let mut hash = 0u32;
        for u in s.encode_utf16() {
            hash = update_jenkins(hash, u32::from(u));
        }
        hash
    }
}

#[inline]
const fn update_jenkins(mut hash: u32, unit: u32) -> u32 {
    hash = hash.wrapping_add(unit);
    hash = hash.wrapping_add(hash << 10);
    hash ^ (hash >> 6)
}

/// Decoded Hermes string preserving lossless UTF-8 when valid and lossless MUTF-8/CESU-8 + UTF-16
/// code units when unpaired UTF-16 surrogates (`0xD800..=0xDFFF`) are present (`ADR-09`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct HbcString {
    /// Exact UTF-8 string when all UTF-16 code units form valid Unicode scalar values;
    /// `None` if the string contains one or more unpaired UTF-16 surrogates.
    pub utf8: Option<String>,
    /// Lossless MUTF-8 / CESU-8 byte encoding compatible with `erek_ir::SymbolTable::intern_raw_mutf8`
    /// (`U+0000` -> `C0 80`, surrogates and astral pairs -> 3-byte CESU-8 per UTF-16 code unit).
    pub raw_wtf8_or_cesu8: Vec<u8>,
    /// Whether this string entry is marked `StringKind::Identifier`.
    pub is_identifier: bool,
    /// Whether this string was encoded as 16-bit UTF-16LE on the wire (`true`) or 8-bit Latin-1/ASCII (`false`).
    pub is_utf16: bool,
    /// Stored (or computed) Jenkins hash when `is_identifier` is `true`.
    pub identifier_hash: Option<u32>,
}

impl HbcString {
    /// Decode an 8-bit Latin-1 / ASCII slice (`0x00..=0xFF` code points) into an [`HbcString`].
    #[must_use]
    pub fn from_latin1(bytes: &[u8], is_identifier: bool, identifier_hash: Option<u32>) -> Self {
        if bytes.is_ascii() && !bytes.contains(&0) {
            // Fast path: pure non-NUL ASCII is identical in UTF-8 and MUTF-8/CESU-8.
            let text = String::from_utf8_lossy(bytes).into_owned();
            let raw = bytes.to_vec();
            return Self {
                utf8: Some(text),
                raw_wtf8_or_cesu8: raw,
                is_identifier,
                is_utf16: false,
                identifier_hash,
            };
        }

        let mut text = String::with_capacity(bytes.len());
        let mut cesu8 = Vec::with_capacity(bytes.len());
        for &b in bytes {
            let ch = char::from(b);
            text.push(ch);
            push_cesu8_unit(&mut cesu8, u16::from(b));
        }
        Self {
            utf8: Some(text),
            raw_wtf8_or_cesu8: cesu8,
            is_identifier,
            is_utf16: false,
            identifier_hash,
        }
    }

    /// Decode a UTF-16LE byte slice (`2 * unit_count` bytes) losslessly into an [`HbcString`].
    #[must_use]
    pub fn from_utf16le_bytes(
        raw_bytes: &[u8],
        is_identifier: bool,
        identifier_hash: Option<u32>,
    ) -> Self {
        let unit_count = raw_bytes.len() / 2;
        let mut units = Vec::with_capacity(unit_count);
        for &pair in raw_bytes.as_chunks::<2>().0 {
            units.push(u16::from_le_bytes(pair));
        }
        Self::from_utf16_units(&units, is_identifier, identifier_hash)
    }

    /// Construct an [`HbcString`] from UTF-16 code units, preserving lone surrogates losslessly.
    #[must_use]
    pub fn from_utf16_units(
        units: &[u16],
        is_identifier: bool,
        identifier_hash: Option<u32>,
    ) -> Self {
        let mut cesu8 = Vec::with_capacity(units.len() * 2);
        for &u in units {
            push_cesu8_unit(&mut cesu8, u);
        }
        let utf8 = String::from_utf16(units).ok();
        Self {
            utf8,
            raw_wtf8_or_cesu8: cesu8,
            is_identifier,
            is_utf16: true,
            identifier_hash,
        }
    }

    /// Borrow the lossless UTF-8 `&str` if this string has no unpaired surrogates.
    #[must_use]
    #[inline]
    pub fn as_str(&self) -> Option<&str> {
        self.utf8.as_deref()
    }

    /// Return exact UTF-8 when valid, or `U+FFFD`-substituted UTF-8 when lone surrogates exist.
    #[must_use]
    pub fn to_lossy_str(&self) -> Cow<'_, str> {
        if let Some(s) = &self.utf8 {
            return Cow::Borrowed(s);
        }
        let units = self.to_utf16_units();
        Cow::Owned(String::from_utf16_lossy(&units))
    }

    /// Reconstruct the exact UTF-16 code-unit sequence (including any unpaired surrogates).
    #[must_use]
    pub fn to_utf16_units(&self) -> Vec<u16> {
        if let Some(s) = &self.utf8 {
            return s.encode_utf16().collect();
        }
        cesu8_to_utf16_units(&self.raw_wtf8_or_cesu8)
    }

    /// Compute Hermes's Jenkins identifier hash for this string.
    #[must_use]
    pub fn compute_jenkins_hash(&self) -> u32 {
        if let Some(s) = &self.utf8 {
            return jenkins_hash_str(s);
        }
        let units = self.to_utf16_units();
        jenkins_hash_utf16(&units)
    }
}

#[inline]
fn push_cesu8_unit(out: &mut Vec<u8>, unit: u16) {
    if unit == 0 {
        out.extend_from_slice(&[0xC0, 0x80]);
    } else if unit < 0x80 {
        out.push(unit as u8);
    } else if unit < 0x800 {
        out.push(0xC0 | ((unit >> 6) as u8));
        out.push(0x80 | ((unit & 0x3F) as u8));
    } else {
        out.push(0xE0 | ((unit >> 12) as u8));
        out.push(0x80 | (((unit >> 6) & 0x3F) as u8));
        out.push(0x80 | ((unit & 0x3F) as u8));
    }
}

fn cesu8_to_utf16_units(raw: &[u8]) -> Vec<u16> {
    let mut units = Vec::with_capacity(raw.len());
    let mut i = 0usize;
    while i < raw.len() {
        let b0 = raw[i];
        if b0 < 0x80 {
            units.push(u16::from(b0));
            i += 1;
        } else if b0 == 0xC0 && i + 1 < raw.len() && raw[i + 1] == 0x80 {
            units.push(0);
            i += 2;
        } else if (0xC2..0xE0).contains(&b0) && i + 1 < raw.len() {
            let u = (u16::from(b0 & 0x1F) << 6) | u16::from(raw[i + 1] & 0x3F);
            units.push(u);
            i += 2;
        } else if (0xE0..0xF0).contains(&b0) && i + 2 < raw.len() {
            let u = (u16::from(b0 & 0x0F) << 12)
                | (u16::from(raw[i + 1] & 0x3F) << 6)
                | u16::from(raw[i + 2] & 0x3F);
            units.push(u);
            i += 3;
        } else {
            units.push(0xFFFD);
            i += 1;
        }
    }
    units
}

/// Arbitrary-precision signed little-endian two's-complement `BigInt` entry (`v89+`).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct HbcBigInt {
    /// Signed little-endian two's-complement byte representation (`empty` == `0n`).
    pub raw_bytes: Vec<u8>,
}

impl HbcBigInt {
    /// Encode a signed `i128` into Hermes's minimal signed little-endian two's-complement form.
    #[must_use]
    pub fn from_i128(value: i128) -> Self {
        if value == 0 {
            return Self {
                raw_bytes: Vec::new(),
            };
        }
        let le = value.to_le_bytes();
        let mut len = 16usize;
        if value > 0 {
            while len > 1 && le[len - 1] == 0x00 && (le[len - 2] & 0x80) == 0 {
                len -= 1;
            }
        } else {
            while len > 1 && le[len - 1] == 0xFF && (le[len - 2] & 0x80) != 0 {
                len -= 1;
            }
        }
        Self {
            raw_bytes: le[..len].to_vec(),
        }
    }

    /// Convert to `i128` if the signed two's-complement payload fits in 128 bits.
    #[must_use]
    pub fn to_i128(&self) -> Option<i128> {
        if self.raw_bytes.is_empty() {
            return Some(0);
        }
        let neg = (self.raw_bytes[self.raw_bytes.len() - 1] & 0x80) != 0;
        let fill = if neg { 0xFFu8 } else { 0x00u8 };
        if self.raw_bytes.len() > 16 {
            for &hi in &self.raw_bytes[16..] {
                if hi != fill {
                    return None;
                }
            }
            if ((self.raw_bytes[15] & 0x80) != 0) != neg {
                return None;
            }
        }
        let mut buf = [fill; 16];
        let copy_len = self.raw_bytes.len().min(16);
        buf[..copy_len].copy_from_slice(&self.raw_bytes[..copy_len]);
        Some(i128::from_le_bytes(buf))
    }

    /// Format this `BigInt` as an exact base-10 string (`0` external bignum crates).
    #[must_use]
    pub fn to_decimal_string(&self) -> String {
        if let Some(v) = self.to_i128() {
            return v.to_string();
        }
        let neg = (self.raw_bytes[self.raw_bytes.len() - 1] & 0x80) != 0;
        // Compute unsigned magnitude in little-endian bytes.
        let mut mag = self.raw_bytes.clone();
        if neg {
            let mut carry = 1u16;
            for b in &mut mag {
                let inv = u16::from(!*b) + carry;
                *b = inv as u8;
                carry = inv >> 8;
            }
            if carry != 0 {
                mag.push(carry as u8);
            }
        }
        while mag.last() == Some(&0) {
            mag.pop();
        }
        if mag.is_empty() {
            return "0".to_owned();
        }

        // Convert little-endian base-256 limbs into base-10^9 chunks iteratively.
        let mut chunks: Vec<u32> = Vec::new();
        while !mag.is_empty() {
            let mut rem = 0u64;
            for b in mag.iter_mut().rev() {
                let cur = (rem << 8) | u64::from(*b);
                *b = (cur / 1_000_000_000) as u8;
                rem = cur % 1_000_000_000;
            }
            while mag.last() == Some(&0) {
                mag.pop();
            }
            chunks.push(rem as u32);
        }

        let mut out = String::with_capacity(chunks.len() * 9 + usize::from(neg));
        if neg {
            out.push('-');
        }
        if let Some(&top) = chunks.last() {
            use core::fmt::Write as _;
            let _ = write!(out, "{top}");
            for &limb in chunks[..chunks.len() - 1].iter().rev() {
                let _ = write!(out, "{limb:09}");
            }
        }
        out
    }
}
