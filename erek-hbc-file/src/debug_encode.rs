//! Deterministic (`N20`) `DebugInfo` wire serializer (`v84`–`v99`) used by [`HbcBuilder`](crate::HbcBuilder).

use std::collections::BTreeMap;

use erek_hbc_isa::HbcVersion;

use crate::debug::{
    DEBUG_NO_OFFSET, DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID, HbcDebugInfo, write_sleb128,
};
use crate::error::Error;
use crate::header::V98Variant;

pub(crate) struct PreencodedDebug {
    pub(crate) bytes: Vec<u8>,
    /// Maps `function_id -> (declared_block_offset, actual_encoded_offset)` for unique per-function blocks.
    pub(crate) func_src_offsets: BTreeMap<u32, (u32, u32)>,
}

pub(crate) fn preencode_debug_section(
    version: HbcVersion,
    v98_variant: Option<V98Variant>,
    dbg: &HbcDebugInfo,
) -> Result<PreencodedDebug, Error> {
    let is_v1 = version.is_v1();
    let is_early_v98 = version == HbcVersion::V98 && v98_variant == Some(V98Variant::Early);
    let has_scope = version.has_scope_desc_debug();

    let mut fn_table = Vec::with_capacity(dbg.filenames.len() * 8);
    let mut fn_storage = Vec::new();

    for f in &dbg.filenames {
        if let Some(s) = &f.utf8
            && s.is_ascii()
        {
            let off = u32::try_from(fn_storage.len()).map_err(|_| Error::BuilderOverflow {
                context: "DebugInfo filenameStorage offset",
            })?;
            let len = u32::try_from(s.len()).map_err(|_| Error::BuilderOverflow {
                context: "DebugInfo filename ASCII length",
            })?;
            fn_storage.extend_from_slice(s.as_bytes());
            fn_table.extend_from_slice(&off.to_le_bytes());
            fn_table.extend_from_slice(&len.to_le_bytes());
        } else {
            if (fn_storage.len() & 1) != 0 {
                fn_storage.push(0);
            }
            let units = f.to_utf16_units();
            let off = u32::try_from(fn_storage.len()).map_err(|_| Error::BuilderOverflow {
                context: "DebugInfo filenameStorage UTF-16 offset",
            })?;
            let unit_len = u32::try_from(units.len()).map_err(|_| Error::BuilderOverflow {
                context: "DebugInfo filename UTF-16 length",
            })?;
            if unit_len >= (1u32 << 31) {
                return Err(Error::BuilderOverflow {
                    context: "DebugInfo filename 31-bit length",
                });
            }
            let len_word = unit_len | (1u32 << 31);
            for u in units {
                fn_storage.extend_from_slice(&u.to_le_bytes());
            }
            fn_table.extend_from_slice(&off.to_le_bytes());
            fn_table.extend_from_slice(&len_word.to_le_bytes());
        }
    }

    let mut src_data = Vec::new();
    let mut func_src_offsets: BTreeMap<u32, (u32, u32)> = BTreeMap::new();

    for block in &dbg.function_locations {
        let actual_block_off =
            u32::try_from(src_data.len()).map_err(|_| Error::BuilderOverflow {
                context: "DebugInfo sourceLocations offset",
            })?;
        func_src_offsets
            .entry(block.function_id)
            .or_insert((block.offset, actual_block_off));

        write_sleb128(&mut src_data, i64::from(block.function_id));
        write_sleb128(&mut src_data, i64::from(block.start_line));
        write_sleb128(&mut src_data, i64::from(block.start_column));
        if is_v1 {
            write_sleb128(&mut src_data, i64::from(block.start_env_idx));
        }

        let mut prev_addr = 0i64;
        let mut prev_line = i64::from(block.start_line);
        let mut prev_col = i64::from(block.start_column);
        let mut prev_stmt = 0i64;
        let mut prev_env = i64::from(block.start_env_idx);

        for loc in &block.locations {
            let bc_delta = i64::from(loc.address) - prev_addr;
            if bc_delta < 0 {
                return Err(Error::DebugInfoOutOfBounds {
                    reason: "non-monotonic DebugSourceLocation address in HbcBuilder",
                    offset: loc.address as usize,
                    limit: prev_addr as usize,
                });
            }

            if is_v1 {
                if loc.line == 0 && loc.column == 0 {
                    write_sleb128(&mut src_data, bc_delta);
                    write_sleb128(&mut src_data, 0);
                    prev_addr = i64::from(loc.address);
                    continue;
                }
                let line_delta = i64::from(loc.line) - prev_line;
                let col_delta = i64::from(loc.column) - prev_col;
                let stmt_delta = i64::from(loc.statement) - prev_stmt;
                let env_delta = i64::from(loc.env_idx) - prev_env;
                let has_stmt = stmt_delta != 0;
                let has_env = env_delta != 0;
                let ltag = (line_delta << 3)
                    | (if has_env { 4 } else { 0 })
                    | (if has_stmt { 2 } else { 0 })
                    | 1;

                write_sleb128(&mut src_data, bc_delta);
                write_sleb128(&mut src_data, ltag);
                write_sleb128(&mut src_data, col_delta);
                if has_stmt {
                    write_sleb128(&mut src_data, stmt_delta);
                }
                if has_env {
                    write_sleb128(&mut src_data, env_delta);
                }
                prev_addr = i64::from(loc.address);
                prev_line = i64::from(loc.line);
                prev_col = i64::from(loc.column);
                prev_stmt = i64::from(loc.statement);
                prev_env = i64::from(loc.env_idx);
            } else {
                let line_delta = i64::from(loc.line) - prev_line;
                let col_delta = i64::from(loc.column) - prev_col;
                let stmt_delta = i64::from(loc.statement) - prev_stmt;
                let has_stmt = stmt_delta != 0;
                let ltag = (line_delta << 1) | i64::from(has_stmt);

                write_sleb128(&mut src_data, bc_delta);
                write_sleb128(&mut src_data, ltag);
                write_sleb128(&mut src_data, col_delta);
                if has_scope {
                    let sc = loc.scope_address.unwrap_or(DEBUG_NO_OFFSET);
                    let er = loc.env_reg.unwrap_or(DEBUG_NO_OFFSET);
                    write_sleb128(&mut src_data, i64::from(sc));
                    write_sleb128(&mut src_data, i64::from(er));
                }
                if has_stmt {
                    write_sleb128(&mut src_data, stmt_delta);
                }
                prev_addr = i64::from(loc.address);
                prev_line = i64::from(loc.line);
                prev_col = i64::from(loc.column);
                prev_stmt = i64::from(loc.statement);
            }
        }
        write_sleb128(&mut src_data, -1);
    }

    let mut debug_data = src_data;
    let src_end = u32::try_from(debug_data.len()).map_err(|_| Error::BuilderOverflow {
        context: "DebugInfo sourceLocations size",
    })?;

    let mut out = Vec::new();
    let fn_count_u32 = u32::try_from(dbg.filenames.len()).map_err(|_| Error::BuilderOverflow {
        context: "DebugInfo filenameCount",
    })?;
    let fn_stor_u32 = u32::try_from(fn_storage.len()).map_err(|_| Error::BuilderOverflow {
        context: "DebugInfo filenameStorageSize",
    })?;
    let reg_count_u32 =
        u32::try_from(dbg.file_regions.len()).map_err(|_| Error::BuilderOverflow {
            context: "DebugInfo fileRegionCount",
        })?;

    if is_v1 {
        if is_early_v98 {
            for le in &dbg.lexical_entries {
                let p = le.parent_function_id.map_or(-1i64, i64::from);
                write_sleb128(&mut debug_data, p);
                write_sleb128(&mut debug_data, le.variable_names.len() as i64);
                for v in &le.variable_names {
                    write_sleb128(&mut debug_data, v.len() as i64);
                    debug_data.extend_from_slice(v.as_bytes());
                }
            }
            let total_sz = u32::try_from(debug_data.len()).map_err(|_| Error::BuilderOverflow {
                context: "debugDataSize",
            })?;
            out.extend_from_slice(&fn_count_u32.to_le_bytes());
            out.extend_from_slice(&fn_stor_u32.to_le_bytes());
            out.extend_from_slice(&reg_count_u32.to_le_bytes());
            out.extend_from_slice(&src_end.to_le_bytes());
            out.extend_from_slice(&total_sz.to_le_bytes());
        } else {
            out.extend_from_slice(&fn_count_u32.to_le_bytes());
            out.extend_from_slice(&fn_stor_u32.to_le_bytes());
            out.extend_from_slice(&reg_count_u32.to_le_bytes());
            out.extend_from_slice(&src_end.to_le_bytes());
        }
    } else if has_scope {
        let mut str_table = Vec::new();
        let mut intern_str = |s: &str| -> u32 {
            let off = str_table.len() as u32;
            write_sleb128(&mut str_table, s.len() as i64);
            str_table.extend_from_slice(s.as_bytes());
            off
        };
        for sd in &dbg.scope_descriptors {
            let p = sd.parent_scope_offset.map_or(-1i64, i64::from);
            write_sleb128(&mut debug_data, p);
            write_sleb128(&mut debug_data, i64::from(sd.raw_flags));
            write_sleb128(&mut debug_data, sd.variable_names.len() as i64);
            for v in &sd.variable_names {
                let off = intern_str(v);
                write_sleb128(&mut debug_data, i64::from(off));
            }
        }
        let callee_off = u32::try_from(debug_data.len()).map_err(|_| Error::BuilderOverflow {
            context: "DebugInfo textifiedDataOffset",
        })?;
        for tc in &dbg.textified_callees {
            write_sleb128(&mut debug_data, tc.callees.len() as i64);
            for (addr, cname) in &tc.callees {
                let off = intern_str(cname);
                write_sleb128(&mut debug_data, i64::from(*addr));
                write_sleb128(&mut debug_data, i64::from(off));
            }
        }
        let str_off = u32::try_from(debug_data.len()).map_err(|_| Error::BuilderOverflow {
            context: "DebugInfo stringTableOffset",
        })?;
        debug_data.extend_from_slice(&str_table);
        let total_sz = u32::try_from(debug_data.len()).map_err(|_| Error::BuilderOverflow {
            context: "debugDataSize",
        })?;

        out.extend_from_slice(&fn_count_u32.to_le_bytes());
        out.extend_from_slice(&fn_stor_u32.to_le_bytes());
        out.extend_from_slice(&reg_count_u32.to_le_bytes());
        out.extend_from_slice(&src_end.to_le_bytes());
        out.extend_from_slice(&callee_off.to_le_bytes());
        out.extend_from_slice(&str_off.to_le_bytes());
        out.extend_from_slice(&total_sz.to_le_bytes());
    } else {
        for le in &dbg.lexical_entries {
            let p = le.parent_function_id.map_or(-1i64, i64::from);
            write_sleb128(&mut debug_data, p);
            write_sleb128(&mut debug_data, le.variable_names.len() as i64);
            for v in &le.variable_names {
                write_sleb128(&mut debug_data, v.len() as i64);
                debug_data.extend_from_slice(v.as_bytes());
            }
        }
        let total_sz = u32::try_from(debug_data.len()).map_err(|_| Error::BuilderOverflow {
            context: "debugDataSize",
        })?;
        out.extend_from_slice(&fn_count_u32.to_le_bytes());
        out.extend_from_slice(&fn_stor_u32.to_le_bytes());
        out.extend_from_slice(&reg_count_u32.to_le_bytes());
        out.extend_from_slice(&src_end.to_le_bytes());
        out.extend_from_slice(&total_sz.to_le_bytes());
    }

    out.extend_from_slice(&fn_table);
    out.extend_from_slice(&fn_storage);
    for (idx, reg) in dbg.file_regions.iter().enumerate() {
        if (reg.filename_id as usize) >= dbg.filenames.len() {
            return Err(Error::DebugInfoOutOfBounds {
                reason: "DebugFileRegion filename_id out of bounds in HbcBuilder",
                offset: idx,
                limit: dbg.filenames.len(),
            });
        }
        let valid_src_map = if is_v1 {
            reg.source_mapping_url_id == DEBUG_V1_INVALID_SOURCE_MAPPING_URL_ID
                || (reg.source_mapping_url_id as usize) < dbg.filenames.len()
        } else {
            reg.source_mapping_url_id == DEBUG_NO_OFFSET
                || (reg.source_mapping_url_id as usize) < dbg.filenames.len()
        };
        if !valid_src_map {
            return Err(Error::DebugInfoOutOfBounds {
                reason: "DebugFileRegion source_mapping_url_id out of bounds in HbcBuilder",
                offset: idx,
                limit: dbg.filenames.len(),
            });
        }
        out.extend_from_slice(&reg.from_address.to_le_bytes());
        out.extend_from_slice(&reg.filename_id.to_le_bytes());
        out.extend_from_slice(&reg.source_mapping_url_id.to_le_bytes());
    }
    out.extend_from_slice(&debug_data);

    Ok(PreencodedDebug {
        bytes: out,
        func_src_offsets,
    })
}
