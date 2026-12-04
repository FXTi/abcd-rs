//! Per-function header (`16B` Legacy / `12B` V1 `SmallFuncHeader` + `31B` / `37B` / `36B`
//! overflow `FunctionHeader`), `ExceptionHandlerTable`, `DebugOffsets`, and `CodeSlice`
//! bytecode decoding across `v84`–`v99`.

use erek_hbc_isa::{
    CodeSlice, DecodedInst, FunctionId, HbcOp, HbcVersion, Label, StringId, UnlinkedInst,
    decode as decode_isa, decode_unlinked,
};

use crate::debug::FunctionDebugOffsets;
use crate::error::{DecodeBudget, DecodeDiagnostic, Error};
use crate::header::{BytecodeFileHeader, V98Variant, align4};
use crate::model::{ExceptionHandlerInfo, FunctionHeaderFlags, HbcFunction};

/// Packed wire byte size of a Legacy (`v84`–`v96`) large `FunctionHeader` (`7 * u32 + 3 * u8 = 31` bytes).
pub(crate) const LARGE_FUNC_HEADER_SIZE_LEGACY: usize = 31;

/// Packed wire byte size of a `v98` large `FunctionHeader` (`8 * u32 + 5 * u8 = 37` bytes).
pub(crate) const LARGE_FUNC_HEADER_SIZE_V98: usize = 37;

/// Packed wire byte size of a `v99` large `FunctionHeader` (`8 * u32 + 4 * u8 = 36` bytes).
pub(crate) const LARGE_FUNC_HEADER_SIZE_V99: usize = 36;

#[inline]
fn u32_le(bytes: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]])
}

struct ParsedFuncHeader {
    offset: u32,
    param_count_incl_this: u32,
    bytecode_size_in_bytes: u32,
    name_id: u32,
    info_offset: u32,
    frame_size: u32,
    environment_size: u32,
    highest_read_cache_index: u8,
    highest_write_cache_index: u8,
    loop_depth: u8,
    number_reg_count: u8,
    non_ptr_reg_count: u8,
    private_name_cache_size: u8,
    num_cache_new_object: u8,
    flags: FunctionHeaderFlags,
    meta_start: usize,
}

fn parse_legacy_func_header(
    func_id: u32,
    chunk: &[u8; 16],
    bytes: &[u8],
    body_end: usize,
    strict: bool,
    diagnostics: &mut Vec<DecodeDiagnostic>,
) -> Result<Option<ParsedFuncHeader>, Error> {
    let w0 = u32_le(chunk, 0);
    let w1 = u32_le(chunk, 4);
    let w2 = u32_le(chunk, 8);
    let small_off = w0 & ((1 << 25) - 1);
    let small_params = w0 >> 25;
    let small_bc_sz = w1 & ((1 << 15) - 1);
    let small_name = w1 >> 15;
    let small_info = w2 & ((1 << 25) - 1);
    let small_frame = w2 >> 25;
    let small_env = u32::from(chunk[12]);
    let small_rc = chunk[13];
    let small_wc = chunk[14];
    let small_flags = FunctionHeaderFlags::from_u8(chunk[15]);

    if small_flags.overflowed {
        let large_off = (small_info << 16) | small_off;
        let lo = large_off as usize;
        let Some(le) = lo.checked_add(LARGE_FUNC_HEADER_SIZE_LEGACY) else {
            if strict {
                return Err(Error::FunctionHeaderOutOfBounds {
                    func_id,
                    large_offset: large_off,
                    limit: body_end,
                });
            }
            diagnostics.push(DecodeDiagnostic::LargeFunctionHeaderOutOfBounds {
                func_id,
                large_offset: large_off,
            });
            return Ok(None);
        };
        if le > body_end {
            if strict {
                return Err(Error::FunctionHeaderOutOfBounds {
                    func_id,
                    large_offset: large_off,
                    limit: body_end,
                });
            }
            diagnostics.push(DecodeDiagnostic::LargeFunctionHeaderOutOfBounds {
                func_id,
                large_offset: large_off,
            });
            return Ok(None);
        }
        let lh = &bytes[lo..le];
        let l_ioff = u32_le(lh, 16);
        let mut l_flags = FunctionHeaderFlags::from_u8(lh[30]);
        l_flags.overflowed = true;
        let meta_start = (l_ioff as usize).saturating_add(LARGE_FUNC_HEADER_SIZE_LEGACY);
        Ok(Some(ParsedFuncHeader {
            offset: u32_le(lh, 0),
            param_count_incl_this: u32_le(lh, 4),
            bytecode_size_in_bytes: u32_le(lh, 8),
            name_id: u32_le(lh, 12),
            info_offset: l_ioff,
            frame_size: u32_le(lh, 20),
            environment_size: u32_le(lh, 24),
            highest_read_cache_index: lh[28],
            highest_write_cache_index: lh[29],
            loop_depth: 0,
            number_reg_count: 0,
            non_ptr_reg_count: 0,
            private_name_cache_size: 0,
            num_cache_new_object: 0,
            flags: l_flags,
            meta_start,
        }))
    } else {
        Ok(Some(ParsedFuncHeader {
            offset: small_off,
            param_count_incl_this: small_params,
            bytecode_size_in_bytes: small_bc_sz,
            name_id: small_name,
            info_offset: small_info,
            frame_size: small_frame,
            environment_size: small_env,
            highest_read_cache_index: small_rc,
            highest_write_cache_index: small_wc,
            loop_depth: 0,
            number_reg_count: 0,
            non_ptr_reg_count: 0,
            private_name_cache_size: 0,
            num_cache_new_object: 0,
            flags: small_flags,
            meta_start: small_info as usize,
        }))
    }
}

fn parse_v1_flags_checked(
    func_id: u32,
    raw: u8,
    strict: bool,
    diagnostics: &mut Vec<DecodeDiagnostic>,
) -> Result<FunctionHeaderFlags, Error> {
    match FunctionHeaderFlags::from_v1_u8(func_id, raw) {
        Ok(f) => Ok(f),
        Err(e) => {
            if strict {
                Err(e)
            } else {
                diagnostics.push(DecodeDiagnostic::TableEntryOutOfBounds {
                    table: "functionHeaders",
                    index: func_id,
                });
                Ok(FunctionHeaderFlags::from_u8(raw))
            }
        }
    }
}

fn parse_v1_func_header(
    func_id: u32,
    version: HbcVersion,
    chunk: &[u8; 12],
    bytes: &[u8],
    body_end: usize,
    strict: bool,
    diagnostics: &mut Vec<DecodeDiagnostic>,
) -> Result<Option<ParsedFuncHeader>, Error> {
    let w1 = u32_le(chunk, 0);
    let w2 = u32_le(chunk, 4);
    let small_off = w1 & ((1 << 25) - 1);
    let small_params = (w1 >> 25) & 0x1F;
    let small_loop_depth = ((w1 >> 30) & 0x03) as u8;
    let small_bc_sz = w2 & ((1 << 14) - 1);
    let small_name = (w2 >> 14) & 0xFF;
    let small_num_regs = ((w2 >> 22) & 0x1F) as u8;
    let small_non_ptr_regs = ((w2 >> 27) & 0x1F) as u8;
    let small_frame = u32::from(chunk[8]);
    let small_rc = chunk[9];
    let b10 = chunk[10];
    let b11 = chunk[11];

    let (small_wc, small_cno, small_pnc) = if version == HbcVersion::V98 {
        (b10 & 0x3F, (b10 >> 6) & 1, (b10 >> 7) & 1)
    } else {
        (b10 & 0x7F, 0, (b10 >> 7) & 1)
    };

    let mut small_flags = parse_v1_flags_checked(func_id, b11, strict, diagnostics)?;
    if small_flags.overflowed {
        let large_off = (small_name << 24) | (small_off & 0x00FF_FFFF);
        let lo = large_off as usize;
        let large_len = if version == HbcVersion::V98 {
            LARGE_FUNC_HEADER_SIZE_V98
        } else {
            LARGE_FUNC_HEADER_SIZE_V99
        };
        let Some(le) = lo.checked_add(large_len) else {
            if strict {
                return Err(Error::FunctionHeaderOutOfBounds {
                    func_id,
                    large_offset: large_off,
                    limit: body_end,
                });
            }
            diagnostics.push(DecodeDiagnostic::LargeFunctionHeaderOutOfBounds {
                func_id,
                large_offset: large_off,
            });
            return Ok(None);
        };
        if le > body_end {
            if strict {
                return Err(Error::FunctionHeaderOutOfBounds {
                    func_id,
                    large_offset: large_off,
                    limit: body_end,
                });
            }
            diagnostics.push(DecodeDiagnostic::LargeFunctionHeaderOutOfBounds {
                func_id,
                large_offset: large_off,
            });
            return Ok(None);
        }
        let lh = &bytes[lo..le];
        let offset = u32_le(lh, 0);
        let param_count_incl_this = u32_le(lh, 4);
        let loop_depth = u32_le(lh, 8).min(u32::from(u8::MAX)) as u8;
        let bytecode_size_in_bytes = u32_le(lh, 12);
        let name_id = u32_le(lh, 16);
        let number_reg_count = u32_le(lh, 20).min(u32::from(u8::MAX)) as u8;
        let non_ptr_reg_count = u32_le(lh, 24).min(u32::from(u8::MAX)) as u8;
        let frame_size = u32_le(lh, 28);

        let (rc, wc, cno, pnc, raw_lflags) = if version == HbcVersion::V98 {
            (lh[32], lh[33], lh[34], lh[35], lh[36])
        } else {
            (lh[32], lh[33], 0, lh[34], lh[35])
        };
        let mut l_flags = parse_v1_flags_checked(func_id, raw_lflags, strict, diagnostics)?;
        l_flags.overflowed = true;
        Ok(Some(ParsedFuncHeader {
            offset,
            param_count_incl_this,
            bytecode_size_in_bytes,
            name_id,
            info_offset: large_off,
            frame_size,
            environment_size: 0,
            highest_read_cache_index: rc,
            highest_write_cache_index: wc,
            loop_depth,
            number_reg_count,
            non_ptr_reg_count,
            private_name_cache_size: pnc,
            num_cache_new_object: cno,
            flags: l_flags,
            meta_start: le,
        }))
    } else {
        // V1 `SmallFuncHeader` has no `infoOffset`; `has_exception_handler` / `has_debug_info`
        // are invalid without `overflowed == true`.
        if small_flags.has_exception_handler || small_flags.has_debug_info {
            if strict {
                return Err(Error::InvalidFunctionHeaderFlags {
                    func_id,
                    raw_flags: b11,
                });
            }
            diagnostics.push(DecodeDiagnostic::TableEntryOutOfBounds {
                table: "functionHeaders",
                index: func_id,
            });
            small_flags.has_exception_handler = false;
            small_flags.has_debug_info = false;
        }
        Ok(Some(ParsedFuncHeader {
            offset: small_off,
            param_count_incl_this: small_params,
            bytecode_size_in_bytes: small_bc_sz,
            name_id: small_name,
            info_offset: 0,
            frame_size: small_frame,
            environment_size: 0,
            highest_read_cache_index: small_rc,
            highest_write_cache_index: small_wc,
            loop_depth: small_loop_depth,
            number_reg_count: small_num_regs,
            non_ptr_reg_count: small_non_ptr_regs,
            private_name_cache_size: small_pnc,
            num_cache_new_object: small_cno,
            flags: small_flags,
            meta_start: 0,
        }))
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "function decoding threads container slice, header bounds, strict mode, shared budget, and diagnostics without wrapper structs"
)]
pub(crate) fn decode_functions(
    bytes: &[u8],
    body_end: usize,
    version: HbcVersion,
    header: &BytecodeFileHeader,
    raw_func_headers: &[u8],
    strict: bool,
    budget: &mut DecodeBudget,
    diagnostics: &mut Vec<DecodeDiagnostic>,
) -> Result<Vec<HbcFunction>, Error> {
    let fn_count = header.function_count as usize;
    budget.charge(fn_count.saturating_mul(core::mem::size_of::<HbcFunction>()))?;
    let mut functions = Vec::with_capacity(fn_count);
    let dbg_boundary =
        if header.debug_info_offset > 0 && (header.debug_info_offset as usize) <= body_end {
            header.debug_info_offset as usize
        } else {
            body_end
        };

    let is_v1 = version.is_v1();
    let stride = if is_v1 { 12usize } else { 16usize };

    for idx in 0..fn_count {
        let func_id = idx as u32;
        let hdr_pos = idx * stride;
        let parsed_opt = if is_v1 {
            let chunk: &[u8; 12] =
                raw_func_headers[hdr_pos..hdr_pos + 12]
                    .try_into()
                    .map_err(|_| Error::SectionOutOfBounds {
                        section: "functionHeaders",
                        offset: hdr_pos,
                        size: 12,
                        limit: raw_func_headers.len(),
                    })?;
            parse_v1_func_header(
                func_id,
                version,
                chunk,
                bytes,
                body_end,
                strict,
                diagnostics,
            )?
        } else {
            let chunk: &[u8; 16] =
                raw_func_headers[hdr_pos..hdr_pos + 16]
                    .try_into()
                    .map_err(|_| Error::SectionOutOfBounds {
                        section: "functionHeaders",
                        offset: hdr_pos,
                        size: 16,
                        limit: raw_func_headers.len(),
                    })?;
            parse_legacy_func_header(func_id, chunk, bytes, body_end, strict, diagnostics)?
        };

        let Some(mut parsed) = parsed_opt else {
            let raw_f = raw_func_headers[hdr_pos + stride - 1];
            functions.push(empty_forensic_function(
                func_id,
                FunctionHeaderFlags::from_u8(raw_f),
            ));
            continue;
        };

        if parsed.name_id >= header.string_count && strict {
            return Err(Error::FunctionNameOutOfBounds {
                func_id,
                name_id: parsed.name_id,
                string_count: header.string_count,
            });
        }

        // Parse exception handler table & DebugOffsets starting at `parsed.meta_start`.
        let mut meta_cur = parsed.meta_start;
        let mut exception_handlers = Vec::new();
        if parsed.flags.has_exception_handler {
            let aligned = align4(meta_cur).unwrap_or(usize::MAX);
            if let Some(hdr_end) = aligned.checked_add(4)
                && hdr_end <= body_end
            {
                let eh_count = u32_le(bytes, aligned);
                let eh_bytes = (eh_count as usize).checked_mul(12);
                if let Some(eb) = eh_bytes
                    && let Some(eh_end) = hdr_end.checked_add(eb)
                    && eh_end <= body_end
                {
                    meta_cur = eh_end;
                    budget.charge(
                        (eh_count as usize)
                            .saturating_mul(core::mem::size_of::<ExceptionHandlerInfo>()),
                    )?;
                    exception_handlers.reserve(eh_count as usize);
                    for (h_idx, eh_chunk) in bytes[hdr_end..eh_end]
                        .as_chunks::<12>()
                        .0
                        .iter()
                        .enumerate()
                    {
                        let start = u32_le(eh_chunk, 0);
                        let end = u32_le(eh_chunk, 4);
                        let target = u32_le(eh_chunk, 8);
                        if strict
                            && (start > end
                                || end > parsed.bytecode_size_in_bytes
                                || target >= parsed.bytecode_size_in_bytes)
                        {
                            return Err(Error::InvalidExceptionHandler {
                                func_id,
                                handler_idx: h_idx as u32,
                                start,
                                end,
                                target,
                                bytecode_size: parsed.bytecode_size_in_bytes,
                            });
                        }
                        exception_handlers.push(ExceptionHandlerInfo { start, end, target });
                    }
                } else if strict {
                    return Err(Error::FunctionInfoOutOfBounds {
                        func_id,
                        offset: hdr_end,
                        size: eh_bytes.unwrap_or(usize::MAX),
                        limit: body_end,
                    });
                } else {
                    diagnostics.push(DecodeDiagnostic::FunctionInfoOutOfBounds {
                        func_id,
                        offset: hdr_end,
                    });
                    parsed.flags.has_debug_info = false;
                }
            } else if strict {
                return Err(Error::FunctionInfoOutOfBounds {
                    func_id,
                    offset: aligned,
                    size: 4,
                    limit: body_end,
                });
            } else {
                diagnostics.push(DecodeDiagnostic::FunctionInfoOutOfBounds {
                    func_id,
                    offset: aligned,
                });
                parsed.flags.has_debug_info = false;
            }
        }

        let debug_offsets = if parsed.flags.has_debug_info {
            let aligned = align4(meta_cur).unwrap_or(usize::MAX);
            let do_len = if is_v1 {
                4
            } else if version.has_scope_desc_debug() {
                12
            } else {
                8
            };
            if let Some(do_end) = aligned.checked_add(do_len)
                && do_end <= body_end
            {
                let d0 = u32_le(bytes, aligned);
                let d1 = if do_len >= 8 {
                    FunctionDebugOffsets::opt_from_u32(u32_le(bytes, aligned + 4))
                } else {
                    None
                };
                let d2 = if do_len == 12 {
                    FunctionDebugOffsets::opt_from_u32(u32_le(bytes, aligned + 8))
                } else {
                    None
                };
                Some(FunctionDebugOffsets {
                    source_locations: FunctionDebugOffsets::opt_from_u32(d0),
                    lexical_or_scope_data: d1,
                    textified_callees: d2,
                })
            } else if strict {
                return Err(Error::FunctionInfoOutOfBounds {
                    func_id,
                    offset: aligned,
                    size: do_len,
                    limit: body_end,
                });
            } else {
                diagnostics.push(DecodeDiagnostic::FunctionInfoOutOfBounds {
                    func_id,
                    offset: aligned,
                });
                None
            }
        } else {
            None
        };

        // Slice function bytecode + trailing switch-table region and decode instructions.
        let bc_start = parsed.offset as usize;
        let bc_end_opt = bc_start.checked_add(parsed.bytecode_size_in_bytes as usize);
        let Some(bc_end) = bc_end_opt.filter(|&e| e <= body_end) else {
            if strict {
                return Err(Error::FunctionBytecodeOutOfBounds {
                    func_id,
                    offset: parsed.offset,
                    size: parsed.bytecode_size_in_bytes,
                    limit: body_end,
                });
            }
            diagnostics.push(DecodeDiagnostic::FunctionBytecodeOutOfBounds {
                func_id,
                offset: parsed.offset,
                size: parsed.bytecode_size_in_bytes,
            });
            functions.push(HbcFunction {
                id: FunctionId(func_id),
                name_id: StringId(parsed.name_id),
                offset: parsed.offset,
                bytecode_size_in_bytes: parsed.bytecode_size_in_bytes,
                param_count_incl_this: parsed.param_count_incl_this,
                frame_size: parsed.frame_size,
                environment_size: parsed.environment_size,
                highest_read_cache_index: parsed.highest_read_cache_index,
                highest_write_cache_index: parsed.highest_write_cache_index,
                loop_depth: parsed.loop_depth,
                number_reg_count: parsed.number_reg_count,
                non_ptr_reg_count: parsed.non_ptr_reg_count,
                private_name_cache_size: parsed.private_name_cache_size,
                num_cache_new_object: parsed.num_cache_new_object,
                flags: parsed.flags,
                info_offset: parsed.info_offset,
                bytecode: Vec::new(),
                instructions: Vec::new(),
                forensic_unlinked: Some(Vec::new()),
                exception_handlers,
                debug_offsets,
            });
            continue;
        };

        let code_slice_bytes = &bytes[bc_start..bc_end];
        budget.charge(code_slice_bytes.len())?;
        let is_early_v98 =
            version == HbcVersion::V98 && header.v98_variant == Some(V98Variant::Early);
        let (instructions, forensic_unlinked) = if is_early_v98 && parsed.bytecode_size_in_bytes > 0
        {
            if strict {
                return Err(Error::VersionFeatureUnsupported {
                    version: HbcVersion::V98,
                    feature: "pre-release Early v98 function bytecode (use DecodeMode::Forensic for unlinked recovery)",
                });
            }
            let reason =
                "pre-release Early v98 opcode table differs from vendored Release v98".to_owned();
            budget.charge(reason.len())?;
            diagnostics.push(DecodeDiagnostic::InstructionDecodeFallback { func_id, reason });
            let unlinked = decode_unlinked(version, code_slice_bytes).unwrap_or_default();
            budget.charge(
                unlinked
                    .len()
                    .saturating_mul(core::mem::size_of::<UnlinkedInst>()),
            )?;
            (Vec::new(), Some(unlinked))
        } else {
            let tail_limit = if bc_end <= dbg_boundary {
                dbg_boundary
            } else {
                body_end
            };
            let tail_bytes = &bytes[bc_end..tail_limit];
            let base_align_mod4 = (parsed.offset & 3) as u8;

            match decode_isa(
                version,
                CodeSlice::new(code_slice_bytes, tail_bytes, base_align_mod4),
            ) {
                Ok(insns) => {
                    budget.charge(
                        insns
                            .len()
                            .saturating_mul(core::mem::size_of::<DecodedInst>()),
                    )?;
                    for inst in &insns {
                        match &inst.op {
                            HbcOp::SwitchImm { cases, .. } | HbcOp::UIntSwitchImm { cases, .. } => {
                                budget.charge(
                                    cases
                                        .len()
                                        .saturating_mul(core::mem::size_of::<(u32, Label)>()),
                                )?;
                            }
                            HbcOp::StringSwitchImm { cases, .. } => {
                                budget.charge(
                                    cases.len().saturating_mul(core::mem::size_of::<(
                                        StringId,
                                        Label,
                                    )>(
                                    )),
                                )?;
                            }
                            _ => {}
                        }
                    }
                    (insns, None)
                }
                Err(isa_err) => {
                    if strict {
                        return Err(Error::InstructionDecode {
                            func_id,
                            source: isa_err,
                        });
                    }
                    let reason = isa_err.to_string();
                    budget.charge(reason.len())?;
                    diagnostics
                        .push(DecodeDiagnostic::InstructionDecodeFallback { func_id, reason });
                    let unlinked = decode_unlinked(version, code_slice_bytes).unwrap_or_default();
                    budget.charge(
                        unlinked
                            .len()
                            .saturating_mul(core::mem::size_of::<UnlinkedInst>()),
                    )?;
                    (Vec::new(), Some(unlinked))
                }
            }
        };

        functions.push(HbcFunction {
            id: FunctionId(func_id),
            name_id: StringId(parsed.name_id),
            offset: parsed.offset,
            bytecode_size_in_bytes: parsed.bytecode_size_in_bytes,
            param_count_incl_this: parsed.param_count_incl_this,
            frame_size: parsed.frame_size,
            environment_size: parsed.environment_size,
            highest_read_cache_index: parsed.highest_read_cache_index,
            highest_write_cache_index: parsed.highest_write_cache_index,
            loop_depth: parsed.loop_depth,
            number_reg_count: parsed.number_reg_count,
            non_ptr_reg_count: parsed.non_ptr_reg_count,
            private_name_cache_size: parsed.private_name_cache_size,
            num_cache_new_object: parsed.num_cache_new_object,
            flags: parsed.flags,
            info_offset: parsed.info_offset,
            bytecode: code_slice_bytes.to_vec(),
            instructions,
            forensic_unlinked,
            exception_handlers,
            debug_offsets,
        });
    }

    Ok(functions)
}

fn empty_forensic_function(func_id: u32, flags: FunctionHeaderFlags) -> HbcFunction {
    HbcFunction {
        id: FunctionId(func_id),
        name_id: StringId(0),
        offset: 0,
        bytecode_size_in_bytes: 0,
        param_count_incl_this: 0,
        frame_size: 0,
        environment_size: 0,
        highest_read_cache_index: 0,
        highest_write_cache_index: 0,
        loop_depth: 0,
        number_reg_count: 0,
        non_ptr_reg_count: 0,
        private_name_cache_size: 0,
        num_cache_new_object: 0,
        flags,
        info_offset: 0,
        bytecode: Vec::new(),
        instructions: Vec::new(),
        forensic_unlinked: Some(Vec::new()),
        exception_handlers: Vec::new(),
        debug_offsets: None,
    }
}
