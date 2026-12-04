//! Global `DebugInfo` & per-function `DebugOffsets` codec across `v84`–`v99` (`DebugInfo.h`).
//!
//! Handles all four upstream layouts:
//! - `v84`–`v90`: `20`-byte `DebugInfoHeader`, `8`-byte per-function `DebugOffsets`,
//!   3/4-field SLEB128 `sourceLocations`, and inline SLEB128-prefixed `lexicalData`.
//! - `v94`–`v96` (`version.has_scope_desc_debug()`): `28`-byte `DebugInfoHeader`, `12`-byte
//!   per-function `DebugOffsets`, 5/6-field SLEB128 `sourceLocations` (`scopeAddress` + `envReg`),
//!   `scopeDescData`, `textifiedCallees`, and shared `stringTable`.
//! - Early `v98` (`V98Variant::Early`): `20`-byte `DebugInfoHeader` (`lexicalDataOffset`),
//!   `4`-byte per-function `DebugOffsets { source_locations }`, and V1 4-header SLEB128
//!   `sourceLocations`.
//! - Release `v98` & `v99`: `16`-byte `DebugInfoHeader`, `4`-byte per-function
//!   `DebugOffsets { source_locations }`, and V1 4-header SLEB128 `sourceLocations`
//!   (`(ltag & 1)` presence bit, `(ltag & 2)` `hasStmt`, `(ltag & 4)` `hasEnv`, `ltag >> 3`
//!   `lineDelta`).

use erek_hbc_isa::HbcVersion;

use crate::error::{DecodeBudget, Error};
use crate::header::V98Variant;
use crate::strings::HbcString;

/// Sentinel offset `UINT32_MAX` (`DebugOffsets::NO_OFFSET` / `DebugSourceLocation::NO_REG` / Legacy invalid `sourceMappingUrlId`).
pub const DEBUG_NO_OFFSET: u32 = u32::MAX;

/// Hermes V1 (`v98`–`v99`) sentinel `0` (`kInvalidSourceMappingUrlId`) for an absent `sourceMappingURL`.
pub const DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID: u32 = 0;

/// Per-function offsets into the global `DebugInfo` streams.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct FunctionDebugOffsets {
    /// Offset into `sourceLocations` (`None` when `NO_OFFSET`).
    pub source_locations: Option<u32>,
    /// Offset into `lexicalData` (`v84`–`v90`) or `scopeDescData` (`v94`–`v96`; `None` in `v98`–`v99`).
    pub lexical_or_scope_data: Option<u32>,
    /// Offset into `textifiedCallees` (`v94`–`v96` only; `None` in `v84`–`v90`, `v98`–`v99`, or `NO_OFFSET`).
    pub textified_callees: Option<u32>,
}

impl FunctionDebugOffsets {
    /// Construct V1-compatible `FunctionDebugOffsets` with only `source_locations` populated.
    #[must_use]
    #[inline]
    pub const fn source_only(source_offset: u32) -> Self {
        Self {
            source_locations: Some(source_offset),
            lexical_or_scope_data: None,
            textified_callees: None,
        }
    }

    #[inline]
    pub(crate) const fn opt_from_u32(v: u32) -> Option<u32> {
        if v == DEBUG_NO_OFFSET { None } else { Some(v) }
    }

    #[inline]
    pub(crate) const fn opt_to_u32(v: Option<u32>) -> u32 {
        match v {
            Some(x) => x,
            None => DEBUG_NO_OFFSET,
        }
    }
}

/// 12-byte `DebugFileRegion` mapping a range of `sourceLocations` bytes to a filename & source map.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DebugFileRegion {
    /// Starting byte offset inside `sourceLocations`.
    pub from_address: u32,
    /// Index into [`HbcDebugInfo::filenames`].
    pub filename_id: u32,
    /// Index into [`HbcDebugInfo::filenames`] for `sourceMappingURL` ([`DEBUG_NO_OFFSET`] in
    /// Legacy `v84`–`v96`, [`DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID`] in V1 `v98`–`v99` when absent).
    pub source_mapping_url_id: u32,
}

/// Decoded source mapping entry for a single bytecode instruction inside a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DebugSourceLocation {
    /// Bytecode offset from the start of the function (`0..bytecode_size_in_bytes`).
    pub address: u32,
    /// Resolved `filename_id` from [`DebugFileRegion`].
    pub filename_id: u32,
    /// 1-based source line number (`0` when encoding an explicit V1 absent-location marker).
    pub line: u32,
    /// 1-based source column number (`0` when encoding an explicit V1 absent-location marker).
    pub column: u32,
    /// 1-based statement counter (`0` = compiler-synthesized prologue).
    pub statement: u32,
    /// Active `scopeDescData` offset (`Some` in `v94`–`v96`, `None` in `v84`–`v90` and `v98`–`v99`).
    pub scope_address: Option<u32>,
    /// Register holding the active lexical environment (`None` when `NO_REG`, `v84`–`v90`, or `v98`–`v99`).
    pub env_reg: Option<u32>,
    /// 1-based V1 `DebugScopingInfo` index (`v98`–`v99`; `0` when absent or in `v84`–`v96`).
    pub env_idx: u32,
}

/// Alias for [`DebugSourceLocation`].
pub type SourceLocationEntry = DebugSourceLocation;

/// Decoded function source-location block inside `DebugInfo::sourceLocations`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FunctionSourceLocations {
    /// Starting byte offset of this block in `sourceLocations` (matches `DebugOffsets::source_locations`).
    pub offset: u32,
    /// Function index (`FunctionId.0`) recorded in the block header.
    pub function_id: u32,
    /// Resolved `filename_id` from `file_regions` (or `0` when regions are empty).
    pub filename_id: u32,
    /// 1-based function start line.
    pub start_line: u32,
    /// 1-based function start column.
    pub start_column: u32,
    /// Initial `envIdx` recorded in V1 function header (`0` in Legacy or when absent).
    pub start_env_idx: u32,
    /// Instruction-level source location entries in ascending `address` order.
    pub locations: Vec<DebugSourceLocation>,
}

/// `v84`–`v90` (and Early `v98`) `lexicalData` scope entry (`parent_function_id` + variable names).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LexicalScopeEntry {
    /// Byte offset of this entry in `lexicalData`.
    pub offset: u32,
    /// Enclosing lexical parent function index (`None` when `-1`).
    pub parent_function_id: Option<u32>,
    /// Local variable names in environment slot order.
    pub variable_names: Vec<String>,
}

/// `v94`–`v96` `scopeDescData` entry (`parent_scope_offset` + flags + variable names).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ScopeDescEntry {
    /// Byte offset of this entry in `scopeDescData`.
    pub offset: u32,
    /// Parent scope descriptor byte offset in `scopeDescData` (`None` when `-1`).
    pub parent_scope_offset: Option<u32>,
    /// `DebugScopeDescriptor::Flags::isInnerScope` (bit 0).
    pub is_inner_scope: bool,
    /// `DebugScopeDescriptor::Flags::isDynamic` (bit 1).
    pub is_dynamic: bool,
    /// Raw serialized `flags` bits.
    pub raw_flags: u32,
    /// Variable names resolved from the debug `stringTable`.
    pub variable_names: Vec<String>,
}

/// `v94`–`v96` `textifiedCallees` per-function table entry.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TextifiedCalleeEntry {
    /// Byte offset of this entry in `textifiedCallees`.
    pub offset: u32,
    /// `(bytecode_offset, callee_utf8_name)` pairs.
    pub callees: Vec<(u32, String)>,
}

/// Decoded global `DebugInfo` section of a `.hbc` container (`v84`–`v99`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HbcDebugInfo {
    /// Filename string table (`StringTableEntry` + `filenameStorage`).
    pub filenames: Vec<HbcString>,
    /// Sorted `DebugFileRegion` spans mapping `sourceLocations` offsets to `filenames`.
    pub file_regions: Vec<DebugFileRegion>,
    /// Decoded per-function source location streams (sorted by `offset`).
    pub function_locations: Vec<FunctionSourceLocations>,
    /// `v84`–`v90` (and Early `v98`) lexical variable tables (sorted by `offset`).
    pub lexical_entries: Vec<LexicalScopeEntry>,
    /// `v94`–`v96` scope descriptor tables (sorted by `offset`).
    pub scope_descriptors: Vec<ScopeDescEntry>,
    /// `v94`–`v96` textified callee tables (sorted by `offset`).
    pub textified_callees: Vec<TextifiedCalleeEntry>,
}

impl HbcDebugInfo {
    /// Look up a filename by `filename_id`.
    #[must_use]
    pub fn filename(&self, id: u32) -> Option<&HbcString> {
        self.filenames.get(id as usize)
    }

    /// Look up the [`FunctionSourceLocations`] block starting at `source_offset`.
    #[must_use]
    pub fn locations_at_offset(&self, source_offset: u32) -> Option<&FunctionSourceLocations> {
        self.function_locations
            .binary_search_by_key(&source_offset, |f| f.offset)
            .ok()
            .map(|idx| &self.function_locations[idx])
    }

    /// Find the exact [`DebugSourceLocation`] matching `(source_offset, bytecode_offset)`.
    #[must_use]
    pub fn location_for_bytecode(
        &self,
        source_offset: u32,
        bytecode_offset: u32,
    ) -> Option<&DebugSourceLocation> {
        let block = self.locations_at_offset(source_offset)?;
        block
            .locations
            .binary_search_by_key(&bytecode_offset, |l| l.address)
            .ok()
            .map(|idx| &block.locations[idx])
    }

    /// Count of local symbol names for `debug_offsets` (used in Legacy `Function<name>(..., K symbols)`).
    #[must_use]
    pub fn symbol_count_for(&self, debug_offsets: Option<FunctionDebugOffsets>) -> usize {
        let Some(off) = debug_offsets.and_then(|d| d.lexical_or_scope_data) else {
            return 0;
        };
        if let Ok(idx) = self
            .scope_descriptors
            .binary_search_by_key(&off, |s| s.offset)
        {
            return self.scope_descriptors[idx].variable_names.len();
        }
        if let Ok(idx) = self
            .lexical_entries
            .binary_search_by_key(&off, |l| l.offset)
        {
            return self.lexical_entries[idx].variable_names.len();
        }
        0
    }
}

/// Read a bounded signed LEB128 (`i64`, max 10 bytes) from `buf[*cursor..]`.
pub fn read_sleb128(buf: &[u8], cursor: &mut usize, context: &'static str) -> Result<i64, Error> {
    let start = *cursor;
    let mut result = 0i64;
    let mut shift = 0u32;
    for step in 0..10usize {
        let Some(&byte) = buf.get(*cursor) else {
            return Err(Error::InvalidLeb128 {
                context,
                offset: start,
            });
        };
        *cursor += 1;
        if step == 9 && byte != 0x00 && byte != 0x7F {
            return Err(Error::InvalidLeb128 {
                context,
                offset: start,
            });
        }
        result |= i64::from(byte & 0x7F) << shift;
        shift += 7;
        if (byte & 0x80) == 0 {
            if shift < 64 && (byte & 0x40) != 0 {
                result |= !0i64 << shift;
            }
            return Ok(result);
        }
    }
    Err(Error::InvalidLeb128 {
        context,
        offset: start,
    })
}

/// Append a signed LEB128 (`i64`) into `out`.
pub fn write_sleb128(out: &mut Vec<u8>, mut value: i64) {
    loop {
        let mut byte = (value as u8) & 0x7F;
        value >>= 7;
        let done = (value == 0 && (byte & 0x40) == 0) || (value == -1 && (byte & 0x40) != 0);
        if !done {
            byte |= 0x80;
        }
        out.push(byte);
        if done {
            break;
        }
    }
}

#[inline]
fn u32_le(s: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([s[off], s[off + 1], s[off + 2], s[off + 3]])
}

fn resolve_region_filename(regions: &[DebugFileRegion], src_offset: u32) -> u32 {
    let idx = regions.partition_point(|reg| reg.from_address <= src_offset);
    idx.checked_sub(1).map_or(0, |i| regions[i].filename_id)
}

/// Parse the global `DebugInfo` blob starting at `section` (`bytes[debug_info_offset .. file_length - 20]`).
///
/// For `HbcVersion::V98`, defaults to [`V98Variant::Release`]; use [`parse_debug_info_v98`] when
/// parsing a standalone Early `v98` debug section outside [`crate::HbcFile::decode`].
pub fn parse_debug_info(version: HbcVersion, section: &[u8]) -> Result<HbcDebugInfo, Error> {
    let variant = (version == HbcVersion::V98).then_some(V98Variant::Release);
    let mut budget = DecodeBudget::new(section.len(), None);
    parse_debug_info_with_budget(version, variant, section, &mut budget)
}

/// Parse a `v98` `DebugInfo` blob with an explicit [`V98Variant`] (`Release` `16B` vs `Early` `20B`).
pub fn parse_debug_info_v98(variant: V98Variant, section: &[u8]) -> Result<HbcDebugInfo, Error> {
    let mut budget = DecodeBudget::new(section.len(), None);
    parse_debug_info_with_budget(HbcVersion::V98, Some(variant), section, &mut budget)
}

pub(crate) fn parse_debug_info_with_budget(
    version: HbcVersion,
    v98_variant: Option<V98Variant>,
    section: &[u8],
    budget: &mut DecodeBudget,
) -> Result<HbcDebugInfo, Error> {
    let is_v1 = version.is_v1();
    let is_early_v98 = version == HbcVersion::V98 && v98_variant == Some(V98Variant::Early);
    let has_scope = version.has_scope_desc_debug();

    let hdr_len = if is_v1 {
        if is_early_v98 { 20usize } else { 16usize }
    } else if has_scope {
        28usize
    } else {
        20usize
    };

    if section.len() < hdr_len {
        return Err(Error::DebugInfoOutOfBounds {
            reason: "truncated DebugInfoHeader",
            offset: 0,
            limit: section.len(),
        });
    }

    let filename_count = u32_le(section, 0) as usize;
    let filename_storage_size = u32_le(section, 4) as usize;
    let file_region_count = u32_le(section, 8) as usize;

    let (src_end, scope_or_lex_end, callee_end, debug_data_size) = if is_v1 {
        if is_early_v98 {
            let lex_off = u32_le(section, 12) as usize;
            let total_sz = u32_le(section, 16) as usize;
            if lex_off > total_sz {
                return Err(Error::DebugInfoOutOfBounds {
                    reason: "Early v98 lexicalDataOffset exceeds debugDataSize",
                    offset: 12,
                    limit: total_sz,
                });
            }
            (lex_off, total_sz, total_sz, total_sz)
        } else {
            let total_sz = u32_le(section, 12) as usize;
            (total_sz, total_sz, total_sz, total_sz)
        }
    } else if has_scope {
        let scope_off = u32_le(section, 12) as usize;
        let callee_off = u32_le(section, 16) as usize;
        let str_off = u32_le(section, 20) as usize;
        let total_sz = u32_le(section, 24) as usize;
        if !(scope_off <= callee_off && callee_off <= str_off && str_off <= total_sz) {
            return Err(Error::DebugInfoOutOfBounds {
                reason: "non-monotonic DebugInfoHeader v94+ sub-table offsets",
                offset: 12,
                limit: total_sz,
            });
        }
        (scope_off, callee_off, str_off, total_sz)
    } else {
        let lex_off = u32_le(section, 12) as usize;
        let total_sz = u32_le(section, 16) as usize;
        if lex_off > total_sz {
            return Err(Error::DebugInfoOutOfBounds {
                reason: "lexicalDataOffset exceeds debugDataSize",
                offset: 12,
                limit: total_sz,
            });
        }
        (lex_off, total_sz, total_sz, total_sz)
    };

    let fn_table_bytes = filename_count
        .checked_mul(8)
        .ok_or(Error::DebugInfoOutOfBounds {
            reason: "filenameCount overflow",
            offset: hdr_len,
            limit: section.len(),
        })?;
    let regions_bytes = file_region_count
        .checked_mul(12)
        .ok_or(Error::DebugInfoOutOfBounds {
            reason: "fileRegionCount overflow",
            offset: hdr_len,
            limit: section.len(),
        })?;
    let fn_stor_start = hdr_len
        .checked_add(fn_table_bytes)
        .ok_or(Error::DebugInfoOutOfBounds {
            reason: "filenameTable offset overflow",
            offset: hdr_len,
            limit: section.len(),
        })?;
    let regions_start =
        fn_stor_start
            .checked_add(filename_storage_size)
            .ok_or(Error::DebugInfoOutOfBounds {
                reason: "filenameStorage offset overflow",
                offset: fn_stor_start,
                limit: section.len(),
            })?;
    let data_start =
        regions_start
            .checked_add(regions_bytes)
            .ok_or(Error::DebugInfoOutOfBounds {
                reason: "DebugFileRegion offset overflow",
                offset: regions_start,
                limit: section.len(),
            })?;
    let data_end = data_start
        .checked_add(debug_data_size)
        .ok_or(Error::DebugInfoOutOfBounds {
            reason: "debugDataSize overflow",
            offset: data_start,
            limit: section.len(),
        })?;
    if data_end > section.len() {
        return Err(Error::DebugInfoOutOfBounds {
            reason: "DebugInfo tables exceed container footer boundary",
            offset: data_end,
            limit: section.len(),
        });
    }

    let fn_table_slice = &section[hdr_len..fn_stor_start];
    let fn_stor_slice = &section[fn_stor_start..regions_start];
    budget.charge(filename_count.saturating_mul(core::mem::size_of::<HbcString>()))?;
    let mut filenames = Vec::with_capacity(filename_count);
    for (idx, chunk) in fn_table_slice.as_chunks::<8>().0.iter().enumerate() {
        let off = u32_le(chunk, 0) as usize;
        let len_word = u32_le(chunk, 4);
        let is_utf16 = (len_word >> 31) != 0;
        let unit_len = (len_word & 0x7FFF_FFFF) as usize;
        let byte_len = if is_utf16 {
            unit_len.checked_mul(2)
        } else {
            Some(unit_len)
        }
        .ok_or(Error::DebugInfoOutOfBounds {
            reason: "filename UTF-16 byte length overflow",
            offset: hdr_len + idx * 8,
            limit: fn_stor_slice.len(),
        })?;
        let end = off
            .checked_add(byte_len)
            .ok_or(Error::DebugInfoOutOfBounds {
                reason: "filename slice overflow",
                offset: off,
                limit: fn_stor_slice.len(),
            })?;
        if end > fn_stor_slice.len() {
            return Err(Error::DebugInfoOutOfBounds {
                reason: "filename entry exceeds filenameStorage",
                offset: end,
                limit: fn_stor_slice.len(),
            });
        }
        budget.charge(byte_len.saturating_mul(3))?;
        let raw = &fn_stor_slice[off..end];
        if is_utf16 {
            filenames.push(HbcString::from_utf16le_bytes(raw, false, None));
        } else {
            filenames.push(HbcString::from_latin1(raw, false, None));
        }
    }

    budget.charge(file_region_count.saturating_mul(core::mem::size_of::<DebugFileRegion>()))?;
    let mut file_regions = Vec::with_capacity(file_region_count);
    for (idx, chunk) in section[regions_start..data_start]
        .as_chunks::<12>()
        .0
        .iter()
        .enumerate()
    {
        let reg = DebugFileRegion {
            from_address: u32_le(chunk, 0),
            filename_id: u32_le(chunk, 4),
            source_mapping_url_id: u32_le(chunk, 8),
        };
        let reg_off = regions_start + idx * 12;
        if (reg.filename_id as usize) >= filenames.len() {
            return Err(Error::DebugInfoOutOfBounds {
                reason: "DebugFileRegion filename_id out of bounds",
                offset: reg_off + 4,
                limit: filenames.len(),
            });
        }
        let valid_src_map = if is_v1 {
            reg.source_mapping_url_id == DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID
                || (reg.source_mapping_url_id as usize) < filenames.len()
        } else {
            reg.source_mapping_url_id == DEBUG_NO_OFFSET
                || (reg.source_mapping_url_id as usize) < filenames.len()
        };
        if !valid_src_map {
            return Err(Error::DebugInfoOutOfBounds {
                reason: "DebugFileRegion source_mapping_url_id out of bounds",
                offset: reg_off + 8,
                limit: filenames.len(),
            });
        }
        file_regions.push(reg);
    }

    let debug_data = &section[data_start..data_end];
    let src_slice = &debug_data[..src_end];
    let function_locations = if is_v1 {
        parse_v1_source_locations(src_slice, &file_regions, budget)?
    } else {
        parse_legacy_source_locations(src_slice, &file_regions, has_scope, budget)?
    };

    let mut lexical_entries = Vec::new();
    let mut scope_descriptors = Vec::new();
    let mut textified_callees = Vec::new();

    if is_v1 {
        if is_early_v98 && src_end < scope_or_lex_end {
            let lex_slice = &debug_data[src_end..scope_or_lex_end];
            lexical_entries = parse_lexical_entries(lex_slice, budget)?;
        }
    } else if has_scope {
        let scope_slice = &debug_data[src_end..scope_or_lex_end];
        let callee_slice = &debug_data[scope_or_lex_end..callee_end];
        let str_slice = &debug_data[callee_end..];
        scope_descriptors = parse_scope_descriptors(scope_slice, str_slice, budget)?;
        textified_callees = parse_textified_callees(callee_slice, str_slice, budget)?;
    } else {
        let lex_slice = &debug_data[src_end..scope_or_lex_end];
        lexical_entries = parse_lexical_entries(lex_slice, budget)?;
    }

    Ok(HbcDebugInfo {
        filenames,
        file_regions,
        function_locations,
        lexical_entries,
        scope_descriptors,
        textified_callees,
    })
}

fn parse_v1_source_locations(
    src_slice: &[u8],
    regions: &[DebugFileRegion],
    budget: &mut DecodeBudget,
) -> Result<Vec<FunctionSourceLocations>, Error> {
    let mut blocks = Vec::new();
    let mut cur = 0usize;
    while cur < src_slice.len() {
        let block_offset = cur as u32;
        let fn_id_raw = read_sleb128(src_slice, &mut cur, "sourceLocations.functionIndex")?;
        let line_raw = read_sleb128(src_slice, &mut cur, "sourceLocations.startLine")?;
        let col_raw = read_sleb128(src_slice, &mut cur, "sourceLocations.startColumn")?;
        let env_raw = read_sleb128(src_slice, &mut cur, "sourceLocations.startEnvIdx")?;

        let function_id = u32::try_from(fn_id_raw).map_err(|_| Error::DebugInfoOutOfBounds {
            reason: "invalid functionIndex in V1 sourceLocations",
            offset: block_offset as usize,
            limit: src_slice.len(),
        })?;
        let start_line = u32::try_from(line_raw).map_err(|_| Error::DebugInfoOutOfBounds {
            reason: "negative startLine in V1 sourceLocations",
            offset: block_offset as usize,
            limit: src_slice.len(),
        })?;
        let start_column = u32::try_from(col_raw).map_err(|_| Error::DebugInfoOutOfBounds {
            reason: "negative startColumn in V1 sourceLocations",
            offset: block_offset as usize,
            limit: src_slice.len(),
        })?;
        let start_env_idx = u32::try_from(env_raw).map_err(|_| Error::DebugInfoOutOfBounds {
            reason: "negative startEnvIdx in V1 sourceLocations",
            offset: block_offset as usize,
            limit: src_slice.len(),
        })?;

        let mut address = 0i64;
        let mut line = line_raw;
        let mut column = col_raw;
        let mut statement = 0i64;
        let mut env_idx = env_raw;
        let block_filename_id = resolve_region_filename(regions, block_offset);
        let mut locations = Vec::new();

        loop {
            let entry_pos = cur;
            let addr_delta = read_sleb128(src_slice, &mut cur, "sourceLocations.addressDelta")?;
            if addr_delta == -1 {
                break;
            }
            if addr_delta < 0 {
                return Err(Error::DebugInfoOutOfBounds {
                    reason: "negative addressDelta in V1 sourceLocations",
                    offset: entry_pos,
                    limit: src_slice.len(),
                });
            }
            address = address
                .checked_add(addr_delta)
                .ok_or(Error::DebugInfoOutOfBounds {
                    reason: "address overflow in V1 sourceLocations",
                    offset: entry_pos,
                    limit: src_slice.len(),
                })?;

            let ltag = read_sleb128(src_slice, &mut cur, "sourceLocations.lineDelta")?;
            if (ltag & 1) == 0 {
                // `isPresent == false`: explicit V1 absent-location marker (`line = 0, column = 0`).
                let addr_u32 = u32::try_from(address).map_err(|_| Error::DebugInfoOutOfBounds {
                    reason: "address exceeds u32 in V1 sourceLocations",
                    offset: entry_pos,
                    limit: src_slice.len(),
                })?;
                budget.charge(core::mem::size_of::<DebugSourceLocation>())?;
                locations.push(DebugSourceLocation {
                    address: addr_u32,
                    filename_id: resolve_region_filename(regions, entry_pos as u32),
                    line: 0,
                    column: 0,
                    statement: 0,
                    scope_address: None,
                    env_reg: None,
                    env_idx: 0,
                });
                continue;
            }

            let has_stmt = (ltag & 2) != 0;
            let has_env = (ltag & 4) != 0;
            let line_delta = ltag >> 3;
            let col_delta = read_sleb128(src_slice, &mut cur, "sourceLocations.columnDelta")?;
            let stmt_delta = if has_stmt {
                read_sleb128(src_slice, &mut cur, "sourceLocations.statementDelta")?
            } else {
                0
            };
            let env_delta = if has_env {
                read_sleb128(src_slice, &mut cur, "sourceLocations.envIdxDelta")?
            } else {
                0
            };

            line = line.saturating_add(line_delta);
            column = column.saturating_add(col_delta);
            statement = statement.saturating_add(stmt_delta);
            env_idx = env_idx.saturating_add(env_delta);

            let Ok(addr_u32) = u32::try_from(address) else {
                return Err(Error::DebugInfoOutOfBounds {
                    reason: "address out of u32 bounds in V1 sourceLocations",
                    offset: entry_pos,
                    limit: src_slice.len(),
                });
            };
            let (Ok(line_u32), Ok(col_u32), Ok(stmt_u32), Ok(env_u32)) = (
                u32::try_from(line),
                u32::try_from(column),
                u32::try_from(statement),
                u32::try_from(env_idx),
            ) else {
                return Err(Error::DebugInfoOutOfBounds {
                    reason: "negative or overflowing coordinate in V1 sourceLocations",
                    offset: entry_pos,
                    limit: src_slice.len(),
                });
            };

            let entry_filename_id = resolve_region_filename(regions, entry_pos as u32);
            budget.charge(core::mem::size_of::<DebugSourceLocation>())?;
            locations.push(DebugSourceLocation {
                address: addr_u32,
                filename_id: entry_filename_id,
                line: line_u32,
                column: col_u32,
                statement: stmt_u32,
                scope_address: None,
                env_reg: None,
                env_idx: env_u32,
            });
        }

        budget.charge(core::mem::size_of::<FunctionSourceLocations>())?;
        blocks.push(FunctionSourceLocations {
            offset: block_offset,
            function_id,
            filename_id: block_filename_id,
            start_line,
            start_column,
            start_env_idx,
            locations,
        });
    }
    Ok(blocks)
}

fn parse_legacy_source_locations(
    src_slice: &[u8],
    regions: &[DebugFileRegion],
    has_scope: bool,
    budget: &mut DecodeBudget,
) -> Result<Vec<FunctionSourceLocations>, Error> {
    let mut blocks = Vec::new();
    let mut cur = 0usize;
    while cur < src_slice.len() {
        let block_offset = cur as u32;
        let fn_id_raw = read_sleb128(src_slice, &mut cur, "sourceLocations.functionIndex")?;
        let line_raw = read_sleb128(src_slice, &mut cur, "sourceLocations.startLine")?;
        let col_raw = read_sleb128(src_slice, &mut cur, "sourceLocations.startColumn")?;

        let function_id = u32::try_from(fn_id_raw).map_err(|_| Error::DebugInfoOutOfBounds {
            reason: "negative functionIndex in sourceLocations",
            offset: block_offset as usize,
            limit: src_slice.len(),
        })?;
        let mut line = line_raw;
        let mut column = col_raw;
        let mut address = 0i64;
        let mut statement = 0i64;
        let filename_id = resolve_region_filename(regions, block_offset);
        let mut locations = Vec::new();

        loop {
            let entry_pos = cur;
            let bc_delta = read_sleb128(src_slice, &mut cur, "sourceLocations.addressDelta")?;
            if bc_delta == -1 {
                break;
            }
            address = address.saturating_add(bc_delta);
            let ltag = read_sleb128(src_slice, &mut cur, "sourceLocations.lineDelta")?;
            let has_stmt = (ltag & 1) != 0;
            line = line.saturating_add(ltag >> 1);
            let col_delta = read_sleb128(src_slice, &mut cur, "sourceLocations.columnDelta")?;
            column = column.saturating_add(col_delta);

            let (scope_address, env_reg) = if has_scope {
                let sc = read_sleb128(src_slice, &mut cur, "sourceLocations.scopeAddress")?;
                let er = read_sleb128(src_slice, &mut cur, "sourceLocations.envReg")?;
                let sc_u32 = sc as u32;
                let er_u32 = er as u32;
                (
                    FunctionDebugOffsets::opt_from_u32(sc_u32),
                    FunctionDebugOffsets::opt_from_u32(er_u32),
                )
            } else {
                (None, None)
            };

            if has_stmt {
                let st_delta = read_sleb128(src_slice, &mut cur, "sourceLocations.statementDelta")?;
                statement = statement.saturating_add(st_delta);
            }

            if address < 0 || line < 0 || column < 0 || statement < 0 {
                return Err(Error::DebugInfoOutOfBounds {
                    reason: "negative source location coordinate after delta",
                    offset: entry_pos,
                    limit: src_slice.len(),
                });
            }

            budget.charge(core::mem::size_of::<DebugSourceLocation>())?;
            locations.push(DebugSourceLocation {
                address: address as u32,
                filename_id,
                line: line as u32,
                column: column as u32,
                statement: statement as u32,
                scope_address,
                env_reg,
                env_idx: 0,
            });
        }

        budget.charge(core::mem::size_of::<FunctionSourceLocations>())?;
        blocks.push(FunctionSourceLocations {
            offset: block_offset,
            function_id,
            filename_id,
            start_line: u32::try_from(line_raw).unwrap_or(0),
            start_column: u32::try_from(col_raw).unwrap_or(0),
            start_env_idx: 0,
            locations,
        });
    }
    Ok(blocks)
}

fn read_debug_string_at(
    str_table: &[u8],
    offset: usize,
    budget: &mut DecodeBudget,
) -> Result<String, Error> {
    if offset >= str_table.len() {
        return Err(Error::DebugInfoOutOfBounds {
            reason: "debug stringTable offset out of bounds",
            offset,
            limit: str_table.len(),
        });
    }
    let mut cur = offset;
    let len_raw = read_sleb128(str_table, &mut cur, "debug.stringTable.length")?;
    let len = usize::try_from(len_raw).map_err(|_| Error::DebugInfoOutOfBounds {
        reason: "negative string length in debug stringTable",
        offset,
        limit: str_table.len(),
    })?;
    let end = cur.checked_add(len).ok_or(Error::DebugInfoOutOfBounds {
        reason: "debug string length overflow",
        offset: cur,
        limit: str_table.len(),
    })?;
    let bytes = str_table.get(cur..end).ok_or(Error::DebugInfoOutOfBounds {
        reason: "truncated string in debug stringTable",
        offset: cur,
        limit: str_table.len(),
    })?;
    budget.charge(core::mem::size_of::<String>().saturating_add(len.saturating_mul(3)))?;
    Ok(String::from_utf8_lossy(bytes).into_owned())
}

fn parse_scope_descriptors(
    scope_slice: &[u8],
    str_table: &[u8],
    budget: &mut DecodeBudget,
) -> Result<Vec<ScopeDescEntry>, Error> {
    let mut out = Vec::new();
    let mut cur = 0usize;
    while cur < scope_slice.len() {
        let entry_offset = cur as u32;
        let parent_raw = read_sleb128(scope_slice, &mut cur, "scopeDesc.parent")?;
        let flags_raw = read_sleb128(scope_slice, &mut cur, "scopeDesc.flags")?;
        let count_raw = read_sleb128(scope_slice, &mut cur, "scopeDesc.count")?;
        let parent_scope_offset = if parent_raw < 0 {
            None
        } else {
            u32::try_from(parent_raw).ok()
        };
        let raw_flags = flags_raw as u32;
        let count = usize::try_from(count_raw).map_err(|_| Error::DebugInfoOutOfBounds {
            reason: "negative variable count in scopeDescData",
            offset: entry_offset as usize,
            limit: scope_slice.len(),
        })?;
        let max_cap = count.min(scope_slice.len().saturating_sub(cur));
        budget.charge(core::mem::size_of::<ScopeDescEntry>())?;
        let mut variable_names = Vec::with_capacity(max_cap);
        for _ in 0..count {
            let str_off_raw = read_sleb128(scope_slice, &mut cur, "scopeDesc.nameOffset")?;
            let str_off =
                usize::try_from(str_off_raw).map_err(|_| Error::DebugInfoOutOfBounds {
                    reason: "negative string offset in scopeDescData",
                    offset: cur,
                    limit: str_table.len(),
                })?;
            variable_names.push(read_debug_string_at(str_table, str_off, budget)?);
        }
        out.push(ScopeDescEntry {
            offset: entry_offset,
            parent_scope_offset,
            is_inner_scope: (raw_flags & (1 << 0)) != 0,
            is_dynamic: (raw_flags & (1 << 1)) != 0,
            raw_flags,
            variable_names,
        });
    }
    Ok(out)
}

fn parse_textified_callees(
    callee_slice: &[u8],
    str_table: &[u8],
    budget: &mut DecodeBudget,
) -> Result<Vec<TextifiedCalleeEntry>, Error> {
    let mut out = Vec::new();
    let mut cur = 0usize;
    while cur < callee_slice.len() {
        let entry_offset = cur as u32;
        let count_raw = read_sleb128(callee_slice, &mut cur, "textifiedCallee.count")?;
        let count = usize::try_from(count_raw).map_err(|_| Error::DebugInfoOutOfBounds {
            reason: "negative count in textifiedCallees",
            offset: entry_offset as usize,
            limit: callee_slice.len(),
        })?;
        let max_cap = count.min(callee_slice.len().saturating_sub(cur) / 2);
        budget.charge(core::mem::size_of::<TextifiedCalleeEntry>())?;
        let mut callees = Vec::with_capacity(max_cap);
        for _ in 0..count {
            let addr_raw = read_sleb128(callee_slice, &mut cur, "textifiedCallee.address")?;
            let str_off_raw = read_sleb128(callee_slice, &mut cur, "textifiedCallee.nameOffset")?;
            let addr = u32::try_from(addr_raw).map_err(|_| Error::DebugInfoOutOfBounds {
                reason: "negative address in textifiedCallees",
                offset: cur,
                limit: callee_slice.len(),
            })?;
            let str_off =
                usize::try_from(str_off_raw).map_err(|_| Error::DebugInfoOutOfBounds {
                    reason: "negative string offset in textifiedCallees",
                    offset: cur,
                    limit: str_table.len(),
                })?;
            budget.charge(core::mem::size_of::<u32>())?;
            callees.push((addr, read_debug_string_at(str_table, str_off, budget)?));
        }
        out.push(TextifiedCalleeEntry {
            offset: entry_offset,
            callees,
        });
    }
    Ok(out)
}

fn parse_lexical_entries(
    lex_slice: &[u8],
    budget: &mut DecodeBudget,
) -> Result<Vec<LexicalScopeEntry>, Error> {
    let mut out = Vec::new();
    let mut cur = 0usize;
    while cur < lex_slice.len() {
        let entry_offset = cur as u32;
        let parent_raw = read_sleb128(lex_slice, &mut cur, "lexicalData.parent")?;
        let count_raw = read_sleb128(lex_slice, &mut cur, "lexicalData.count")?;
        let parent_function_id = if parent_raw < 0 {
            None
        } else {
            u32::try_from(parent_raw).ok()
        };
        let count = usize::try_from(count_raw).map_err(|_| Error::DebugInfoOutOfBounds {
            reason: "negative variable count in lexicalData",
            offset: entry_offset as usize,
            limit: lex_slice.len(),
        })?;
        let max_cap = count.min(lex_slice.len().saturating_sub(cur));
        budget.charge(core::mem::size_of::<LexicalScopeEntry>())?;
        let mut variable_names = Vec::with_capacity(max_cap);
        for _ in 0..count {
            let len_raw = read_sleb128(lex_slice, &mut cur, "lexicalData.nameLen")?;
            let len = usize::try_from(len_raw).map_err(|_| Error::DebugInfoOutOfBounds {
                reason: "negative name length in lexicalData",
                offset: cur,
                limit: lex_slice.len(),
            })?;
            let end = cur.checked_add(len).ok_or(Error::DebugInfoOutOfBounds {
                reason: "lexicalData name overflow",
                offset: cur,
                limit: lex_slice.len(),
            })?;
            let bytes = lex_slice.get(cur..end).ok_or(Error::DebugInfoOutOfBounds {
                reason: "truncated name in lexicalData",
                offset: cur,
                limit: lex_slice.len(),
            })?;
            cur = end;
            budget.charge(core::mem::size_of::<String>().saturating_add(len.saturating_mul(3)))?;
            variable_names.push(String::from_utf8_lossy(bytes).into_owned());
        }
        out.push(LexicalScopeEntry {
            offset: entry_offset,
            parent_function_id,
            variable_names,
        });
    }
    Ok(out)
}
