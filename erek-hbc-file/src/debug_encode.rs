//! Deterministic (`N20`) `DebugInfo` wire serializer (`v84`–`v96`) used by [`HbcBuilder`](crate::HbcBuilder).

use erek_hbc_isa::HbcVersion;

use crate::debug::{DEBUG_NO_OFFSET, HbcDebugInfo, write_sleb128};
use crate::error::Error;

pub(crate) fn encode_debug_section(
    version: HbcVersion,
    dbg: &HbcDebugInfo,
    out: &mut Vec<u8>,
) -> Result<(), Error> {
    let has_scope = version.has_scope_desc_debug();
    let mut fn_table = Vec::with_capacity(dbg.filenames.len() * 8);
    let mut fn_storage = Vec::new();

    for f in &dbg.filenames {
        if let Some(s) = &f.utf8
            && s.is_ascii()
        {
            let off = fn_storage.len() as u32;
            let len = s.len() as u32;
            fn_storage.extend_from_slice(s.as_bytes());
            fn_table.extend_from_slice(&off.to_le_bytes());
            fn_table.extend_from_slice(&len.to_le_bytes());
        } else {
            if (fn_storage.len() & 1) != 0 {
                fn_storage.push(0);
            }
            let units = f.to_utf16_units();
            let off = fn_storage.len() as u32;
            let len_word = (units.len() as u32) | (1u32 << 31);
            for u in units {
                fn_storage.extend_from_slice(&u.to_le_bytes());
            }
            fn_table.extend_from_slice(&off.to_le_bytes());
            fn_table.extend_from_slice(&len_word.to_le_bytes());
        }
    }

    let mut src_data = Vec::new();
    for block in &dbg.function_locations {
        write_sleb128(&mut src_data, i64::from(block.function_id));
        write_sleb128(&mut src_data, i64::from(block.start_line));
        write_sleb128(&mut src_data, i64::from(block.start_column));
        let mut prev_addr = 0i64;
        let mut prev_line = i64::from(block.start_line);
        let mut prev_col = i64::from(block.start_column);
        let mut prev_stmt = 0i64;
        for loc in &block.locations {
            let bc_delta = i64::from(loc.address) - prev_addr;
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
        write_sleb128(&mut src_data, -1);
    }

    let mut debug_data = src_data;
    let src_end = debug_data.len() as u32;

    if has_scope {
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
        let callee_off = debug_data.len() as u32;
        for tc in &dbg.textified_callees {
            write_sleb128(&mut debug_data, tc.callees.len() as i64);
            for (addr, cname) in &tc.callees {
                let off = intern_str(cname);
                write_sleb128(&mut debug_data, i64::from(*addr));
                write_sleb128(&mut debug_data, i64::from(off));
            }
        }
        let str_off = debug_data.len() as u32;
        debug_data.extend_from_slice(&str_table);
        let total_sz = u32::try_from(debug_data.len()).map_err(|_| Error::BuilderOverflow {
            context: "debugDataSize",
        })?;

        out.extend_from_slice(&(dbg.filenames.len() as u32).to_le_bytes());
        out.extend_from_slice(&(fn_storage.len() as u32).to_le_bytes());
        out.extend_from_slice(&(dbg.file_regions.len() as u32).to_le_bytes());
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
        out.extend_from_slice(&(dbg.filenames.len() as u32).to_le_bytes());
        out.extend_from_slice(&(fn_storage.len() as u32).to_le_bytes());
        out.extend_from_slice(&(dbg.file_regions.len() as u32).to_le_bytes());
        out.extend_from_slice(&src_end.to_le_bytes());
        out.extend_from_slice(&total_sz.to_le_bytes());
    }

    out.extend_from_slice(&fn_table);
    out.extend_from_slice(&fn_storage);
    for reg in &dbg.file_regions {
        out.extend_from_slice(&reg.from_address.to_le_bytes());
        out.extend_from_slice(&reg.filename_id.to_le_bytes());
        out.extend_from_slice(&reg.source_mapping_url_id.to_le_bytes());
    }
    out.extend_from_slice(&debug_data);
    Ok(())
}
