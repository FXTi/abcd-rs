//! Compiled Hermes `RegExp` bytecode header & instruction decoder (`RegexBytecode.h`).

use bitflags::bitflags;
use erek_hbc_isa::HbcRegexOpcode;

use crate::error::Error;

/// Fixed byte size of `RegexBytecodeHeader` (`6` bytes).
pub const REGEX_HEADER_SIZE: usize = 6;

bitflags! {
    /// Syntax flags stored in `RegexBytecodeHeader::syntaxFlags`.
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
    pub struct RegexSyntaxFlags: u8 {
        /// Case-insensitive matching (`i`).
        const IGNORE_CASE = 1 << 0;
        /// Global matching (`g`).
        const GLOBAL = 1 << 1;
        /// Multiline anchors (`m`).
        const MULTILINE = 1 << 2;
        /// Unicode mode (`u`).
        const UNICODE = 1 << 3;
        /// Dot matches newline (`s`).
        const DOT_ALL = 1 << 4;
        /// Sticky matching (`y`).
        const STICKY = 1 << 5;
    }
}

/// 6-byte `RegexBytecodeHeader` preceding every compiled `RegExp` instruction stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RegexBytecodeHeader {
    /// Number of marked capture groups.
    pub marked_count: u16,
    /// Number of loop state slots.
    pub loop_count: u16,
    /// Raw `syntaxFlags` bitmask.
    pub syntax_flags: u8,
    /// Match-constraint bitmask (`MatchConstraintSet`).
    pub constraints: u8,
}

impl RegexBytecodeHeader {
    /// Parse the 6-byte `RegexBytecodeHeader` at the start of `bytes`.
    pub fn parse(regexp_id: u32, bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() < REGEX_HEADER_SIZE {
            return Err(Error::InvalidRegExpBytecode {
                regexp_id,
                offset: 0,
                reason: "truncated 6-byte RegexBytecodeHeader",
            });
        }
        Ok(Self {
            marked_count: u16::from_le_bytes([bytes[0], bytes[1]]),
            loop_count: u16::from_le_bytes([bytes[2], bytes[3]]),
            syntax_flags: bytes[4],
            constraints: bytes[5],
        })
    }

    /// Serialize this header into its 6-byte wire representation.
    #[must_use]
    pub const fn to_bytes(self) -> [u8; REGEX_HEADER_SIZE] {
        let mc = self.marked_count.to_le_bytes();
        let lc = self.loop_count.to_le_bytes();
        [
            mc[0],
            mc[1],
            lc[0],
            lc[1],
            self.syntax_flags,
            self.constraints,
        ]
    }

    /// Typed view of `syntax_flags`.
    #[must_use]
    #[inline]
    pub const fn flags(self) -> RegexSyntaxFlags {
        RegexSyntaxFlags::from_bits_truncate(self.syntax_flags)
    }
}

/// Inclusive character range `[start, end]` inside a `Bracket` / `U16Bracket` regex instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BracketRange32 {
    /// Inclusive lower code point / code unit.
    pub start: u32,
    /// Inclusive upper code point / code unit.
    pub end: u32,
}

/// Decoded payload of a single Hermes `RegExp` bytecode instruction (`RegexBytecode.h`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RegexOp {
    /// `Goal` — match succeeded.
    Goal,
    /// `LeftAnchor` (`^`).
    LeftAnchor,
    /// `RightAnchor` (`$`).
    RightAnchor,
    /// `MatchAny` (`/./s`).
    MatchAny,
    /// `U16MatchAny` (`/./su`).
    U16MatchAny,
    /// `MatchAnyButNewline` (`/./`).
    MatchAnyButNewline,
    /// `U16MatchAnyButNewline` (`/./u`).
    U16MatchAnyButNewline,
    /// `MatchChar8` or `MatchCharICase8`.
    MatchChar8 {
        /// Matched 8-bit character.
        ch: u8,
        /// Whether case-insensitive (`MatchCharICase8`).
        icase: bool,
    },
    /// `MatchChar16` or `MatchCharICase16`.
    MatchChar16 {
        /// Matched UTF-16 code unit.
        ch: u16,
        /// Whether case-insensitive (`MatchCharICase16`).
        icase: bool,
    },
    /// `U16MatchChar32` or `U16MatchCharICase32`.
    U16MatchChar32 {
        /// Matched 32-bit code point.
        ch: u32,
        /// Whether case-insensitive (`U16MatchCharICase32`).
        icase: bool,
    },
    /// `MatchNChar8` or `MatchNCharICase8`.
    MatchNChar8 {
        /// Matched 8-bit byte sequence.
        bytes: Vec<u8>,
        /// Whether case-insensitive (`MatchNCharICase8`).
        icase: bool,
    },
    /// `Alternation` (`a|b`).
    Alternation {
        /// Secondary branch byte target (relative to instruction stream start after header).
        secondary_branch: u32,
        /// Primary branch constraints.
        primary_constraints: u8,
        /// Secondary branch constraints.
        secondary_constraints: u8,
    },
    /// `Jump32` unconditional jump.
    Jump32 {
        /// Target byte offset in regex instruction stream.
        target: u32,
    },
    /// `Bracket` or `U16Bracket` character class (`[...]`).
    Bracket {
        /// `true` for `U16Bracket`.
        u16_mode: bool,
        /// `true` for negated class (`[^...]`).
        negate: bool,
        /// Positive character classes bitmask (`\d \s \w`, 3 bits).
        positive_char_classes: u8,
        /// Negative character classes bitmask (`\D \S \W`, 3 bits).
        negative_char_classes: u8,
        /// Explicit inclusive `[start, end]` ranges.
        ranges: Vec<BracketRange32>,
    },
    /// `BeginMarkedSubexpression` (`(`).
    BeginMarkedSubexpression {
        /// Capture group index.
        mexp: u16,
    },
    /// `EndMarkedSubexpression` (`)`).
    EndMarkedSubexpression {
        /// Capture group index.
        mexp: u16,
    },
    /// `BackRef` (`\1`).
    BackRef {
        /// Referenced capture group index.
        mexp: u16,
    },
    /// `WordBoundary` (`\b` or `\B`).
    WordBoundary {
        /// `true` for `\B`.
        invert: bool,
    },
    /// `Lookaround` (`(?=...)`, `(?!...)`, `(?<=...)`, `(?<!...)`).
    Lookaround {
        /// `true` if negative (`!`).
        invert: bool,
        /// `true` if lookahead, `false` if lookbehind.
        forwards: bool,
        /// Contained expression constraints.
        constraints: u8,
        /// Start of enclosed capture group range.
        mexp_begin: u16,
        /// End of enclosed capture group range.
        mexp_end: u16,
        /// Continuation jump target after lookaround body.
        continuation: u32,
    },
    /// `BeginLoop` general counted/capture loop.
    BeginLoop {
        /// Loop state slot ID.
        loop_id: u32,
        /// Minimum iteration count.
        min: u32,
        /// Maximum iteration count (`u32::MAX` = unbounded).
        max: u32,
        /// Start of enclosed capture groups.
        mexp_begin: u16,
        /// End of enclosed capture groups.
        mexp_end: u16,
        /// `true` if greedy.
        greedy: bool,
        /// Loop body constraints.
        loopee_constraints: u8,
        /// Jump target when loop exits / skips.
        not_taken_target: u32,
    },
    /// `EndLoop` closing jump back to `BeginLoop`.
    EndLoop {
        /// Target offset of `BeginLoop`.
        target: u32,
    },
    /// `BeginSimpleLoop` (`*` / `+` without captures or empty matches).
    BeginSimpleLoop {
        /// Loop body constraints.
        loopee_constraints: u8,
        /// Exit jump target.
        not_taken_target: u32,
    },
    /// `EndSimpleLoop` closing jump back to `BeginSimpleLoop`.
    EndSimpleLoop {
        /// Target offset of `BeginSimpleLoop`.
        target: u32,
    },
    /// `Width1Loop` single-character counted loop.
    Width1Loop {
        /// Loop state slot ID.
        loop_id: u32,
        /// Minimum iteration count.
        min: u32,
        /// Maximum iteration count (`u32::MAX` = unbounded).
        max: u32,
        /// `true` if greedy.
        greedy: bool,
        /// Exit jump target.
        not_taken_target: u32,
    },
}

/// Single decoded Hermes `RegExp` bytecode instruction with stream-relative offset.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RegexInsn {
    /// Byte offset from the end of `RegexBytecodeHeader` (`0..stream_len`).
    pub byte_offset: u32,
    /// Raw wire opcode enum (`0..=28`).
    pub opcode: HbcRegexOpcode,
    /// Decoded structured instruction operands.
    pub op: RegexOp,
}

/// Verified, decoded Hermes `RegExp` bytecode program (`header` + `insns`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CompiledRegExp {
    /// 6-byte header.
    pub header: RegexBytecodeHeader,
    /// Decoded instruction stream.
    pub insns: Vec<RegexInsn>,
}

#[inline]
fn need(stream: &[u8], cursor: usize, len: usize, regexp_id: u32) -> Result<&[u8], Error> {
    let end = cursor
        .checked_add(len)
        .ok_or(Error::InvalidRegExpBytecode {
            regexp_id,
            offset: REGEX_HEADER_SIZE.saturating_add(cursor),
            reason: "instruction length overflow",
        })?;
    stream.get(cursor..end).ok_or(Error::InvalidRegExpBytecode {
        regexp_id,
        offset: REGEX_HEADER_SIZE.saturating_add(cursor),
        reason: "truncated regex instruction operands",
    })
}

#[inline]
fn u16_le(s: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([s[off], s[off + 1]])
}

#[inline]
fn u32_le(s: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([s[off], s[off + 1], s[off + 2], s[off + 3]])
}

/// Parse and verify a compiled Hermes `RegExp` bytecode blob (`RegexBytecodeHeader` + `Insn`s).
pub fn parse_regex_bytecode(regexp_id: u32, bytes: &[u8]) -> Result<CompiledRegExp, Error> {
    let header = RegexBytecodeHeader::parse(regexp_id, bytes)?;
    let stream = &bytes[REGEX_HEADER_SIZE..];
    let mut insns = Vec::new();
    let mut cursor = 0usize;

    while cursor < stream.len() {
        let byte_offset = u32::try_from(cursor).map_err(|_| Error::InvalidRegExpBytecode {
            regexp_id,
            offset: REGEX_HEADER_SIZE.saturating_add(cursor),
            reason: "regex stream exceeds u32",
        })?;
        let raw_op = stream[cursor];
        let opcode = HbcRegexOpcode::from_u8(raw_op).ok_or(Error::InvalidRegExpBytecode {
            regexp_id,
            offset: REGEX_HEADER_SIZE + cursor,
            reason: "unknown regex opcode byte",
        })?;
        cursor += 1;

        let op = match opcode {
            HbcRegexOpcode::Goal => RegexOp::Goal,
            HbcRegexOpcode::LeftAnchor => RegexOp::LeftAnchor,
            HbcRegexOpcode::RightAnchor => RegexOp::RightAnchor,
            HbcRegexOpcode::MatchAny => RegexOp::MatchAny,
            HbcRegexOpcode::U16MatchAny => RegexOp::U16MatchAny,
            HbcRegexOpcode::MatchAnyButNewline => RegexOp::MatchAnyButNewline,
            HbcRegexOpcode::U16MatchAnyButNewline => RegexOp::U16MatchAnyButNewline,
            HbcRegexOpcode::MatchChar8 | HbcRegexOpcode::MatchCharICase8 => {
                let s = need(stream, cursor, 1, regexp_id)?;
                cursor += 1;
                RegexOp::MatchChar8 {
                    ch: s[0],
                    icase: opcode == HbcRegexOpcode::MatchCharICase8,
                }
            }
            HbcRegexOpcode::MatchChar16 | HbcRegexOpcode::MatchCharICase16 => {
                let s = need(stream, cursor, 2, regexp_id)?;
                cursor += 2;
                RegexOp::MatchChar16 {
                    ch: u16_le(s, 0),
                    icase: opcode == HbcRegexOpcode::MatchCharICase16,
                }
            }
            HbcRegexOpcode::U16MatchChar32 | HbcRegexOpcode::U16MatchCharICase32 => {
                let s = need(stream, cursor, 4, regexp_id)?;
                cursor += 4;
                RegexOp::U16MatchChar32 {
                    ch: u32_le(s, 0),
                    icase: opcode == HbcRegexOpcode::U16MatchCharICase32,
                }
            }
            HbcRegexOpcode::MatchNChar8 | HbcRegexOpcode::MatchNCharICase8 => {
                let cnt_s = need(stream, cursor, 1, regexp_id)?;
                let count = usize::from(cnt_s[0]);
                cursor += 1;
                let chars = need(stream, cursor, count, regexp_id)?;
                cursor += count;
                RegexOp::MatchNChar8 {
                    bytes: chars.to_vec(),
                    icase: opcode == HbcRegexOpcode::MatchNCharICase8,
                }
            }
            HbcRegexOpcode::Alternation => {
                let s = need(stream, cursor, 6, regexp_id)?;
                cursor += 6;
                RegexOp::Alternation {
                    secondary_branch: u32_le(s, 0),
                    primary_constraints: s[4],
                    secondary_constraints: s[5],
                }
            }
            HbcRegexOpcode::Jump32 => {
                let s = need(stream, cursor, 4, regexp_id)?;
                cursor += 4;
                RegexOp::Jump32 {
                    target: u32_le(s, 0),
                }
            }
            HbcRegexOpcode::Bracket | HbcRegexOpcode::U16Bracket => {
                let s = need(stream, cursor, 5, regexp_id)?;
                let range_count = u32_le(s, 0);
                let bf = s[4];
                cursor += 5;
                let ranges_bytes_len = usize::try_from(u64::from(range_count).saturating_mul(8))
                    .map_err(|_| Error::InvalidRegExpBytecode {
                        regexp_id,
                        offset: REGEX_HEADER_SIZE + cursor,
                        reason: "bracket rangeCount overflow",
                    })?;
                let rs = need(stream, cursor, ranges_bytes_len, regexp_id)?;
                cursor += ranges_bytes_len;
                let mut ranges = Vec::with_capacity(range_count as usize);
                for chunk in rs.as_chunks::<8>().0 {
                    ranges.push(BracketRange32 {
                        start: u32_le(chunk, 0),
                        end: u32_le(chunk, 4),
                    });
                }
                RegexOp::Bracket {
                    u16_mode: opcode == HbcRegexOpcode::U16Bracket,
                    negate: (bf & 1) != 0,
                    positive_char_classes: (bf >> 1) & 0x07,
                    negative_char_classes: (bf >> 4) & 0x07,
                    ranges,
                }
            }
            HbcRegexOpcode::BeginMarkedSubexpression => {
                let s = need(stream, cursor, 2, regexp_id)?;
                cursor += 2;
                RegexOp::BeginMarkedSubexpression { mexp: u16_le(s, 0) }
            }
            HbcRegexOpcode::EndMarkedSubexpression => {
                let s = need(stream, cursor, 2, regexp_id)?;
                cursor += 2;
                RegexOp::EndMarkedSubexpression { mexp: u16_le(s, 0) }
            }
            HbcRegexOpcode::BackRef => {
                let s = need(stream, cursor, 2, regexp_id)?;
                cursor += 2;
                RegexOp::BackRef { mexp: u16_le(s, 0) }
            }
            HbcRegexOpcode::WordBoundary => {
                let s = need(stream, cursor, 1, regexp_id)?;
                cursor += 1;
                RegexOp::WordBoundary { invert: s[0] != 0 }
            }
            HbcRegexOpcode::Lookaround => {
                let s = need(stream, cursor, 11, regexp_id)?;
                cursor += 11;
                RegexOp::Lookaround {
                    invert: s[0] != 0,
                    forwards: s[1] != 0,
                    constraints: s[2],
                    mexp_begin: u16_le(s, 3),
                    mexp_end: u16_le(s, 5),
                    continuation: u32_le(s, 7),
                }
            }
            HbcRegexOpcode::BeginLoop => {
                let s = need(stream, cursor, 22, regexp_id)?;
                cursor += 22;
                RegexOp::BeginLoop {
                    loop_id: u32_le(s, 0),
                    min: u32_le(s, 4),
                    max: u32_le(s, 8),
                    mexp_begin: u16_le(s, 12),
                    mexp_end: u16_le(s, 14),
                    greedy: s[16] != 0,
                    loopee_constraints: s[17],
                    not_taken_target: u32_le(s, 18),
                }
            }
            HbcRegexOpcode::EndLoop => {
                let s = need(stream, cursor, 4, regexp_id)?;
                cursor += 4;
                RegexOp::EndLoop {
                    target: u32_le(s, 0),
                }
            }
            HbcRegexOpcode::BeginSimpleLoop => {
                let s = need(stream, cursor, 5, regexp_id)?;
                cursor += 5;
                RegexOp::BeginSimpleLoop {
                    loopee_constraints: s[0],
                    not_taken_target: u32_le(s, 1),
                }
            }
            HbcRegexOpcode::EndSimpleLoop => {
                let s = need(stream, cursor, 4, regexp_id)?;
                cursor += 4;
                RegexOp::EndSimpleLoop {
                    target: u32_le(s, 0),
                }
            }
            HbcRegexOpcode::Width1Loop => {
                let s = need(stream, cursor, 17, regexp_id)?;
                cursor += 17;
                RegexOp::Width1Loop {
                    loop_id: u32_le(s, 0),
                    min: u32_le(s, 4),
                    max: u32_le(s, 8),
                    greedy: s[12] != 0,
                    not_taken_target: u32_le(s, 13),
                }
            }
        };

        insns.push(RegexInsn {
            byte_offset,
            opcode,
            op,
        });
    }

    Ok(CompiledRegExp { header, insns })
}
