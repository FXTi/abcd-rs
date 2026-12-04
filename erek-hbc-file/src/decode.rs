//! Pure-Rust `.hbc` container decoder (`BytecodeFileFields` + global pool tables, `v84`–`v99`).

use erek_hbc_isa::{FunctionId, StringId};

use crate::debug::parse_debug_info_with_budget;
use crate::error::{DecodeBudget, DecodeDiagnostic, DecodeMode, DecodeOptions, Error};
use crate::func_decode::decode_functions;
use crate::header::{BytecodeFileHeader, FOOTER_SIZE, HEADER_SIZE, MIN_FILE_SIZE, align4};
use crate::model::{CjsModuleEntry, FunctionSourceEntry, HbcFile, HbcRegExp, ShapeTableEntry};
use crate::regex::{BracketRange32, RegexInsn, RegexOp, parse_regex_bytecode};
use crate::sha1::sha1;
use crate::strings::{
    HbcBigInt, HbcString, OverflowStringTableEntry, SmallStringTableEntry, StringKind,
    StringKindEntry,
};

struct DecodedStringTables {
    kinds: Vec<StringKindEntry>,
    hashes: Vec<u32>,
    strings: Vec<HbcString>,
}

#[inline]
fn u32_le(bytes: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]])
}

fn take_aligned_section<'a>(
    bytes: &'a [u8],
    cursor: &mut usize,
    limit: usize,
    count: u32,
    elem_size: usize,
    section: &'static str,
) -> Result<&'a [u8], Error> {
    let aligned = align4(*cursor).ok_or(Error::SectionOutOfBounds {
        section,
        offset: *cursor,
        size: usize::MAX,
        limit,
    })?;
    let size = (count as usize)
        .checked_mul(elem_size)
        .ok_or(Error::SectionOutOfBounds {
            section,
            offset: aligned,
            size: usize::MAX,
            limit,
        })?;
    let end = aligned.checked_add(size).ok_or(Error::SectionOutOfBounds {
        section,
        offset: aligned,
        size,
        limit,
    })?;
    if end > limit {
        return Err(Error::SectionOutOfBounds {
            section,
            offset: aligned,
            size,
            limit,
        });
    }
    *cursor = end;
    Ok(&bytes[aligned..end])
}

/// Decode a `.hbc` container buffer according to `options`.
pub(crate) fn decode_hbc(bytes: &[u8], options: DecodeOptions) -> Result<HbcFile, Error> {
    let header = BytecodeFileHeader::parse(bytes)?;
    let version = header.version;
    let is_v1 = version.is_v1();
    let strict = options.mode == DecodeMode::Strict;
    let mut diagnostics: Vec<DecodeDiagnostic> = Vec::new();

    let file_len = header.file_length as usize;
    if file_len < MIN_FILE_SIZE {
        return Err(Error::InvalidFileLength {
            file_length: header.file_length,
            min_length: MIN_FILE_SIZE,
        });
    }
    if bytes.len() < file_len {
        return Err(Error::TruncatedFile {
            declared_file_length: header.file_length,
            actual_len: bytes.len(),
        });
    }

    let body_end = file_len - FOOTER_SIZE;
    let mut footer_hash = [0u8; FOOTER_SIZE];
    footer_hash.copy_from_slice(&bytes[body_end..file_len]);
    let computed_hash = sha1(&bytes[..body_end]);
    if footer_hash != computed_hash {
        if strict {
            return Err(Error::FooterHashMismatch {
                expected: footer_hash,
                actual: computed_hash,
            });
        }
        diagnostics.push(DecodeDiagnostic::FooterHashMismatch {
            expected: footer_hash,
            actual: computed_hash,
        });
    }

    if header.function_count > 0 && header.global_code_index >= header.function_count && strict {
        return Err(Error::GlobalCodeIndexOutOfBounds {
            global_code_index: header.global_code_index,
            function_count: header.function_count,
        });
    }

    let mut cursor = HEADER_SIZE;
    let func_header_elem_size = if is_v1 { 12 } else { 16 };
    let raw_func_headers = take_aligned_section(
        bytes,
        &mut cursor,
        body_end,
        header.function_count,
        func_header_elem_size,
        "functionHeaders",
    )?;
    let raw_string_kinds = take_aligned_section(
        bytes,
        &mut cursor,
        body_end,
        header.string_kind_count,
        4,
        "stringKinds",
    )?;
    let raw_ident_hashes = take_aligned_section(
        bytes,
        &mut cursor,
        body_end,
        header.identifier_count,
        4,
        "identifierHashes",
    )?;
    let raw_small_strings = take_aligned_section(
        bytes,
        &mut cursor,
        body_end,
        header.string_count,
        4,
        "smallStringTable",
    )?;
    let raw_overflow_strings = take_aligned_section(
        bytes,
        &mut cursor,
        body_end,
        header.overflow_string_count,
        8,
        "overflowStringTable",
    )?;
    let raw_string_storage = take_aligned_section(
        bytes,
        &mut cursor,
        body_end,
        header.string_storage_size,
        1,
        "stringStorage",
    )?;

    let (raw_array_buf, raw_obj_key_buf, raw_obj_val_buf, raw_obj_shape_table) = if is_v1 {
        let lit_val_buf = take_aligned_section(
            bytes,
            &mut cursor,
            body_end,
            header.literal_value_buffer_size,
            1,
            "literalValueBuffer",
        )?;
        let obj_key_buf = take_aligned_section(
            bytes,
            &mut cursor,
            body_end,
            header.obj_key_buffer_size,
            1,
            "objKeyBuffer",
        )?;
        let shape_tbl = take_aligned_section(
            bytes,
            &mut cursor,
            body_end,
            header.obj_shape_table_count,
            8,
            "objShapeTable",
        )?;
        (lit_val_buf, obj_key_buf, &[][..], shape_tbl)
    } else {
        let arr_buf = take_aligned_section(
            bytes,
            &mut cursor,
            body_end,
            header.array_buffer_size,
            1,
            "arrayBuffer",
        )?;
        let obj_key_buf = take_aligned_section(
            bytes,
            &mut cursor,
            body_end,
            header.obj_key_buffer_size,
            1,
            "objKeyBuffer",
        )?;
        let obj_val_buf = take_aligned_section(
            bytes,
            &mut cursor,
            body_end,
            header.obj_value_buffer_size,
            1,
            "objValueBuffer",
        )?;
        (arr_buf, obj_key_buf, obj_val_buf, &[][..])
    };

    let (raw_bigint_table, raw_bigint_storage) = if version.has_bigint_table() {
        let bit = take_aligned_section(
            bytes,
            &mut cursor,
            body_end,
            header.bigint_count,
            8,
            "bigIntTable",
        )?;
        let bis = take_aligned_section(
            bytes,
            &mut cursor,
            body_end,
            header.bigint_storage_size,
            1,
            "bigIntStorage",
        )?;
        (bit, bis)
    } else {
        (&[][..], &[][..])
    };

    let raw_regexp_table = take_aligned_section(
        bytes,
        &mut cursor,
        body_end,
        header.regexp_count,
        8,
        "regExpTable",
    )?;
    let raw_regexp_storage = take_aligned_section(
        bytes,
        &mut cursor,
        body_end,
        header.regexp_storage_size,
        1,
        "regExpStorage",
    )?;
    let raw_cjs_table = take_aligned_section(
        bytes,
        &mut cursor,
        body_end,
        header.cjs_module_count,
        8,
        "cjsModuleTable",
    )?;
    let raw_func_src_table = take_aligned_section(
        bytes,
        &mut cursor,
        body_end,
        header.function_source_count,
        8,
        "functionSourceTable",
    )?;

    let mut budget = DecodeBudget::new(bytes.len(), options.max_decoded_bytes);
    budget.charge(
        raw_array_buf
            .len()
            .saturating_add(raw_obj_key_buf.len())
            .saturating_add(raw_obj_val_buf.len())
            .saturating_add(bytes[file_len..].len()),
    )?;

    let obj_shape_table = decode_obj_shape_table(
        header.obj_shape_table_count,
        raw_obj_shape_table,
        raw_obj_key_buf.len(),
        strict,
        &mut budget,
        &mut diagnostics,
    )?;

    let str_tables = decode_string_tables(
        &header,
        raw_string_kinds,
        raw_ident_hashes,
        raw_small_strings,
        raw_overflow_strings,
        raw_string_storage,
        options,
        &mut budget,
        &mut diagnostics,
    )?;
    let bigints = decode_bigints(
        header.bigint_count,
        raw_bigint_table,
        raw_bigint_storage,
        strict,
        &mut budget,
        &mut diagnostics,
    )?;
    let regexps = decode_regexps(
        header.regexp_count,
        raw_regexp_table,
        raw_regexp_storage,
        strict,
        &mut budget,
        &mut diagnostics,
    )?;
    let cjs_modules = decode_cjs_modules(
        &header,
        raw_cjs_table,
        strict,
        &mut budget,
        &mut diagnostics,
    )?;
    let function_sources = decode_function_sources(
        &header,
        raw_func_src_table,
        strict,
        &mut budget,
        &mut diagnostics,
    )?;

    let functions = decode_functions(
        bytes,
        body_end,
        version,
        &header,
        raw_func_headers,
        strict,
        &mut budget,
        &mut diagnostics,
    )?;

    let debug_info = if header.debug_info_offset > 0 {
        let dbg_off = header.debug_info_offset as usize;
        if dbg_off >= body_end {
            if strict {
                return Err(Error::DebugInfoOutOfBounds {
                    reason: "debugInfoOffset points at or past footer",
                    offset: dbg_off,
                    limit: body_end,
                });
            }
            diagnostics.push(DecodeDiagnostic::DebugInfoMalformed {
                reason: format!("debugInfoOffset {dbg_off} >= payload end {body_end}"),
            });
            None
        } else {
            match parse_debug_info_with_budget(
                version,
                header.v98_variant,
                &bytes[dbg_off..body_end],
                &mut budget,
            ) {
                Ok(dbg) => Some(dbg),
                Err(err @ Error::DecodeBudgetExceeded { .. }) => return Err(err),
                Err(err) => {
                    if strict {
                        return Err(err);
                    }
                    let reason = err.to_string();
                    budget.charge(reason.len())?;
                    diagnostics.push(DecodeDiagnostic::DebugInfoMalformed { reason });
                    None
                }
            }
        }
    } else {
        None
    };

    Ok(HbcFile {
        version,
        header,
        functions,
        strings: str_tables.strings,
        string_kinds: str_tables.kinds,
        identifier_hashes: str_tables.hashes,
        array_buffer: raw_array_buf.to_vec(),
        obj_key_buffer: raw_obj_key_buf.to_vec(),
        obj_value_buffer: raw_obj_val_buf.to_vec(),
        obj_shape_table,
        bigints,
        regexps,
        cjs_modules,
        function_sources,
        debug_info,
        footer_hash,
        epilogue: bytes[file_len..].to_vec(),
        diagnostics,
    })
}

fn decode_obj_shape_table(
    count: u32,
    raw_table: &[u8],
    key_buf_len: usize,
    strict: bool,
    budget: &mut DecodeBudget,
    diagnostics: &mut Vec<DecodeDiagnostic>,
) -> Result<Vec<ShapeTableEntry>, Error> {
    let cap = count as usize;
    budget.charge(cap.saturating_mul(core::mem::size_of::<ShapeTableEntry>()))?;
    let mut out = Vec::with_capacity(cap);
    for (idx, chunk) in raw_table.as_chunks::<8>().0.iter().enumerate() {
        let key_buffer_offset = u32_le(chunk, 0);
        let num_props = u32_le(chunk, 4);
        if num_props > 0 && (key_buffer_offset as usize) >= key_buf_len {
            if strict {
                return Err(Error::ShapeKeyOffsetOutOfBounds {
                    shape_id: idx as u32,
                    key_buffer_offset,
                    num_props,
                    buffer_len: key_buf_len,
                });
            }
            diagnostics.push(DecodeDiagnostic::TableEntryOutOfBounds {
                table: "objShapeTable",
                index: idx as u32,
            });
        }
        out.push(ShapeTableEntry {
            key_buffer_offset,
            num_props,
        });
    }
    Ok(out)
}

#[allow(
    clippy::too_many_arguments,
    reason = "string-table decoding borrows all 5 consecutive wire segments directly without intermediate wrapper structs"
)]
fn decode_string_tables(
    header: &BytecodeFileHeader,
    raw_kinds: &[u8],
    raw_hashes: &[u8],
    raw_small: &[u8],
    raw_overflow: &[u8],
    storage: &[u8],
    options: DecodeOptions,
    budget: &mut DecodeBudget,
    diagnostics: &mut Vec<DecodeDiagnostic>,
) -> Result<DecodedStringTables, Error> {
    let strict = options.mode == DecodeMode::Strict;
    let string_count = header.string_count as usize;
    let kinds_count = raw_kinds.len() / 4;
    let hashes_count = raw_hashes.len() / 4;
    let overflow_count = raw_overflow.len() / 8;

    budget.charge(
        kinds_count
            .saturating_mul(core::mem::size_of::<StringKindEntry>())
            .saturating_add(string_count)
            .saturating_add(hashes_count.saturating_mul(core::mem::size_of::<u32>()))
            .saturating_add(
                overflow_count.saturating_mul(core::mem::size_of::<OverflowStringTableEntry>()),
            )
            .saturating_add(string_count.saturating_mul(core::mem::size_of::<HbcString>())),
    )?;

    let mut kinds = Vec::with_capacity(kinds_count);
    let mut kind_sum = 0u64;
    let mut ident_sum = 0u64;
    for chunk in raw_kinds.as_chunks::<4>().0 {
        let entry = StringKindEntry::from_u32(u32_le(chunk, 0));
        kind_sum += u64::from(entry.count);
        if entry.kind == StringKind::Identifier {
            ident_sum += u64::from(entry.count);
        }
        kinds.push(entry);
    }

    if kind_sum != u64::from(header.string_count) {
        if strict {
            return Err(Error::StringKindCountMismatch {
                sum: kind_sum,
                string_count: header.string_count,
            });
        }
        diagnostics.push(DecodeDiagnostic::StringKindCountMismatch {
            sum: kind_sum,
            string_count: header.string_count,
        });
    }
    if ident_sum != u64::from(header.identifier_count) {
        if strict {
            return Err(Error::IdentifierCountMismatch {
                kind_identifiers: ident_sum,
                header_identifier_count: header.identifier_count,
            });
        }
        diagnostics.push(DecodeDiagnostic::IdentifierCountMismatch {
            kind_identifiers: ident_sum,
            header_identifier_count: header.identifier_count,
        });
    }

    let mut is_ident_vec = vec![false; string_count];
    let mut fill_idx = 0usize;
    for entry in &kinds {
        let run = (entry.count as usize).min(string_count.saturating_sub(fill_idx));
        if entry.kind == StringKind::Identifier {
            for flag in &mut is_ident_vec[fill_idx..fill_idx + run] {
                *flag = true;
            }
        }
        fill_idx += run;
    }

    let mut hashes = Vec::with_capacity(raw_hashes.len() / 4);
    for chunk in raw_hashes.as_chunks::<4>().0 {
        hashes.push(u32_le(chunk, 0));
    }

    let mut overflow_entries = Vec::with_capacity(raw_overflow.len() / 8);
    for chunk in raw_overflow.as_chunks::<8>().0 {
        overflow_entries.push(OverflowStringTableEntry {
            offset: u32_le(chunk, 0),
            length: u32_le(chunk, 4),
        });
    }

    let mut strings = Vec::with_capacity(string_count);
    let mut ident_cursor = 0usize;
    for (idx, chunk) in raw_small.as_chunks::<4>().0.iter().enumerate() {
        let string_id = idx as u32;
        let small = SmallStringTableEntry::from_u32(u32_le(chunk, 0));
        let is_ident = is_ident_vec[idx];
        let stored_hash = if is_ident {
            let h = hashes.get(ident_cursor).copied();
            ident_cursor += 1;
            h
        } else {
            None
        };

        let (byte_off, unit_len) = if small.is_overflowed() {
            if let Some(ov) = overflow_entries.get(small.offset as usize) {
                (ov.offset as usize, ov.length as usize)
            } else {
                if strict {
                    return Err(Error::OverflowStringIndexOutOfBounds {
                        string_id,
                        overflow_idx: small.offset,
                        overflow_count: header.overflow_string_count,
                    });
                }
                diagnostics.push(DecodeDiagnostic::StringOutOfBounds { string_id });
                strings.push(HbcString::from_latin1(b"", is_ident, stored_hash));
                continue;
            }
        } else {
            (small.offset as usize, usize::from(small.length))
        };

        let byte_len_opt = if small.is_utf16 {
            unit_len.checked_mul(2)
        } else {
            Some(unit_len)
        };
        let Some(byte_len) = byte_len_opt else {
            if strict {
                return Err(Error::StringStorageOutOfBounds {
                    string_id,
                    byte_offset: byte_off,
                    byte_len: usize::MAX,
                    storage_len: storage.len(),
                });
            }
            diagnostics.push(DecodeDiagnostic::StringOutOfBounds { string_id });
            strings.push(HbcString::from_latin1(b"", is_ident, stored_hash));
            continue;
        };

        let Some(end) = byte_off.checked_add(byte_len) else {
            if strict {
                return Err(Error::StringStorageOutOfBounds {
                    string_id,
                    byte_offset: byte_off,
                    byte_len,
                    storage_len: storage.len(),
                });
            }
            diagnostics.push(DecodeDiagnostic::StringOutOfBounds { string_id });
            strings.push(HbcString::from_latin1(b"", is_ident, stored_hash));
            continue;
        };

        if end > storage.len() {
            if strict {
                return Err(Error::StringStorageOutOfBounds {
                    string_id,
                    byte_offset: byte_off,
                    byte_len,
                    storage_len: storage.len(),
                });
            }
            diagnostics.push(DecodeDiagnostic::StringOutOfBounds { string_id });
            strings.push(HbcString::from_latin1(b"", is_ident, stored_hash));
            continue;
        }

        budget.charge(byte_len.saturating_mul(3))?;
        let slice = &storage[byte_off..end];
        let decoded = if small.is_utf16 {
            HbcString::from_utf16le_bytes(slice, is_ident, stored_hash)
        } else {
            HbcString::from_latin1(slice, is_ident, stored_hash)
        };

        if options.verify_identifier_hashes
            && is_ident
            && let Some(expected) = stored_hash
        {
            let actual = decoded.compute_jenkins_hash();
            if expected != actual {
                let ident_idx = (ident_cursor - 1) as u32;
                if strict {
                    return Err(Error::IdentifierHashMismatch {
                        identifier_idx: ident_idx,
                        string_id,
                        expected,
                        actual,
                    });
                }
                diagnostics.push(DecodeDiagnostic::IdentifierHashMismatch {
                    identifier_idx: ident_idx,
                    string_id,
                    expected,
                    actual,
                });
            }
        }

        strings.push(decoded);
    }

    Ok(DecodedStringTables {
        kinds,
        hashes,
        strings,
    })
}

fn decode_bigints(
    count: u32,
    raw_table: &[u8],
    storage: &[u8],
    strict: bool,
    budget: &mut DecodeBudget,
    diagnostics: &mut Vec<DecodeDiagnostic>,
) -> Result<Vec<HbcBigInt>, Error> {
    let cap = count as usize;
    budget.charge(cap.saturating_mul(core::mem::size_of::<HbcBigInt>()))?;
    let mut out = Vec::with_capacity(cap);
    for (idx, chunk) in raw_table.as_chunks::<8>().0.iter().enumerate() {
        let off = u32_le(chunk, 0);
        let len = u32_le(chunk, 4);
        let end = (off as usize).checked_add(len as usize);
        if let Some(e) = end
            && e <= storage.len()
        {
            budget.charge(e - off as usize)?;
            out.push(HbcBigInt {
                raw_bytes: storage[off as usize..e].to_vec(),
            });
        } else if strict {
            return Err(Error::BigIntStorageOutOfBounds {
                bigint_id: idx as u32,
                offset: off,
                length: len,
                storage_len: storage.len(),
            });
        } else {
            diagnostics.push(DecodeDiagnostic::TableEntryOutOfBounds {
                table: "bigIntTable",
                index: idx as u32,
            });
            out.push(HbcBigInt::default());
        }
    }
    Ok(out)
}

fn decode_regexps(
    count: u32,
    raw_table: &[u8],
    storage: &[u8],
    strict: bool,
    budget: &mut DecodeBudget,
    diagnostics: &mut Vec<DecodeDiagnostic>,
) -> Result<Vec<HbcRegExp>, Error> {
    let cap = count as usize;
    budget.charge(cap.saturating_mul(core::mem::size_of::<HbcRegExp>()))?;
    let mut out = Vec::with_capacity(cap);
    for (idx, chunk) in raw_table.as_chunks::<8>().0.iter().enumerate() {
        let re_id = idx as u32;
        let off = u32_le(chunk, 0);
        let len = u32_le(chunk, 4);
        let end = (off as usize).checked_add(len as usize);
        let Some(e) = end.filter(|&e| e <= storage.len()) else {
            if strict {
                return Err(Error::RegExpStorageOutOfBounds {
                    regexp_id: re_id,
                    offset: off,
                    length: len,
                    storage_len: storage.len(),
                });
            }
            diagnostics.push(DecodeDiagnostic::TableEntryOutOfBounds {
                table: "regExpTable",
                index: re_id,
            });
            out.push(HbcRegExp {
                offset: off,
                raw_bytes: Vec::new(),
                compiled: None,
            });
            continue;
        };

        let raw = &storage[off as usize..e];
        budget.charge(raw.len())?;
        let compiled = if raw.is_empty() {
            None
        } else {
            match parse_regex_bytecode(re_id, raw) {
                Ok(c) => {
                    budget.charge(
                        c.insns
                            .len()
                            .saturating_mul(core::mem::size_of::<RegexInsn>()),
                    )?;
                    for insn in &c.insns {
                        match &insn.op {
                            RegexOp::MatchNChar8 { bytes, .. } => budget.charge(bytes.len())?,
                            RegexOp::Bracket { ranges, .. } => budget.charge(
                                ranges
                                    .len()
                                    .saturating_mul(core::mem::size_of::<BracketRange32>()),
                            )?,
                            _ => {}
                        }
                    }
                    Some(c)
                }
                Err(err) => {
                    if strict {
                        return Err(err);
                    }
                    let reason = err.to_string();
                    budget.charge(reason.len())?;
                    diagnostics.push(DecodeDiagnostic::RegExpMalformed {
                        regexp_id: re_id,
                        reason,
                    });
                    None
                }
            }
        };
        out.push(HbcRegExp {
            offset: off,
            raw_bytes: raw.to_vec(),
            compiled,
        });
    }
    Ok(out)
}

fn decode_cjs_modules(
    header: &BytecodeFileHeader,
    raw_table: &[u8],
    strict: bool,
    budget: &mut DecodeBudget,
    diagnostics: &mut Vec<DecodeDiagnostic>,
) -> Result<Vec<CjsModuleEntry>, Error> {
    let cap = header.cjs_module_count as usize;
    budget.charge(cap.saturating_mul(core::mem::size_of::<CjsModuleEntry>()))?;
    let mut out = Vec::with_capacity(cap);
    let is_static = header.options.cjs_modules_statically_resolved;
    for (idx, chunk) in raw_table.as_chunks::<8>().0.iter().enumerate() {
        let first = u32_le(chunk, 0);
        let func_id = u32_le(chunk, 4);
        if func_id >= header.function_count {
            if strict {
                return Err(Error::CjsModuleOutOfBounds {
                    index: idx as u32,
                    field: "function_id",
                    id: func_id,
                    count: header.function_count,
                });
            }
            diagnostics.push(DecodeDiagnostic::TableEntryOutOfBounds {
                table: "cjsModuleTable",
                index: idx as u32,
            });
        }
        if is_static {
            out.push(CjsModuleEntry::Static {
                module_id: first,
                function_id: FunctionId(func_id),
            });
        } else {
            if first >= header.string_count {
                if strict {
                    return Err(Error::CjsModuleOutOfBounds {
                        index: idx as u32,
                        field: "filename_id",
                        id: first,
                        count: header.string_count,
                    });
                }
                diagnostics.push(DecodeDiagnostic::TableEntryOutOfBounds {
                    table: "cjsModuleTable",
                    index: idx as u32,
                });
            }
            out.push(CjsModuleEntry::Dynamic {
                filename_id: StringId(first),
                function_id: FunctionId(func_id),
            });
        }
    }
    Ok(out)
}

fn decode_function_sources(
    header: &BytecodeFileHeader,
    raw_table: &[u8],
    strict: bool,
    budget: &mut DecodeBudget,
    diagnostics: &mut Vec<DecodeDiagnostic>,
) -> Result<Vec<FunctionSourceEntry>, Error> {
    let cap = header.function_source_count as usize;
    budget.charge(cap.saturating_mul(core::mem::size_of::<FunctionSourceEntry>()))?;
    let mut out = Vec::with_capacity(cap);
    for (idx, chunk) in raw_table.as_chunks::<8>().0.iter().enumerate() {
        let func_id = u32_le(chunk, 0);
        let str_id = u32_le(chunk, 4);
        if func_id >= header.function_count {
            if strict {
                return Err(Error::FunctionSourceOutOfBounds {
                    index: idx as u32,
                    field: "function_id",
                    id: func_id,
                    count: header.function_count,
                });
            }
            diagnostics.push(DecodeDiagnostic::TableEntryOutOfBounds {
                table: "functionSourceTable",
                index: idx as u32,
            });
        }
        if str_id >= header.string_count {
            if strict {
                return Err(Error::FunctionSourceOutOfBounds {
                    index: idx as u32,
                    field: "string_id",
                    id: str_id,
                    count: header.string_count,
                });
            }
            diagnostics.push(DecodeDiagnostic::TableEntryOutOfBounds {
                table: "functionSourceTable",
                index: idx as u32,
            });
        }
        out.push(FunctionSourceEntry {
            function_id: FunctionId(func_id),
            string_id: StringId(str_id),
        });
    }
    Ok(out)
}
