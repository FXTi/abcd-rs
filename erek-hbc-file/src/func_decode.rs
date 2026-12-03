//! Per-function header (`SmallFuncHeader` + overflow `31`-byte `FunctionHeader`),
//! `ExceptionHandlerTable`, `DebugOffsets`, and `CodeSlice` bytecode decoding.

use erek_hbc_isa::{
    CodeSlice, DecodedInst, FunctionId, HbcOp, HbcVersion, Label, StringId, UnlinkedInst,
    decode as decode_isa, decode_unlinked,
};

use crate::debug::FunctionDebugOffsets;
use crate::error::{DecodeBudget, DecodeDiagnostic, Error};
use crate::header::{BytecodeFileHeader, align4};
use crate::model::{ExceptionHandlerInfo, FunctionHeaderFlags, HbcFunction};

/// Packed wire byte size of a large `FunctionHeader` (`7 * u32 + 3 * u8 = 31` bytes).
pub(crate) const LARGE_FUNC_HEADER_SIZE: usize = 31;

#[inline]
fn u32_le(bytes: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]])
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

    for (idx, chunk) in raw_func_headers.as_chunks::<16>().0.iter().enumerate() {
        let func_id = idx as u32;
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

        let (
            offset,
            param_count_incl_this,
            bytecode_size_in_bytes,
            name_id,
            info_offset,
            frame_size,
            environment_size,
            highest_read_cache_index,
            highest_write_cache_index,
            mut flags,
            meta_start,
        ) = if small_flags.overflowed {
            let large_off = (small_info << 16) | small_off;
            let lo = large_off as usize;
            let Some(le) = lo.checked_add(LARGE_FUNC_HEADER_SIZE) else {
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
                functions.push(empty_forensic_function(func_id, small_flags));
                continue;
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
                functions.push(empty_forensic_function(func_id, small_flags));
                continue;
            }
            let lh = &bytes[lo..le];
            let l_ioff = u32_le(lh, 16);
            let mut l_flags = FunctionHeaderFlags::from_u8(lh[30]);
            l_flags.overflowed = true;
            let m_start = (l_ioff as usize).saturating_add(LARGE_FUNC_HEADER_SIZE);
            (
                u32_le(lh, 0),
                u32_le(lh, 4),
                u32_le(lh, 8),
                u32_le(lh, 12),
                l_ioff,
                u32_le(lh, 20),
                u32_le(lh, 24),
                lh[28],
                lh[29],
                l_flags,
                m_start,
            )
        } else {
            (
                small_off,
                small_params,
                small_bc_sz,
                small_name,
                small_info,
                small_frame,
                small_env,
                small_rc,
                small_wc,
                small_flags,
                small_info as usize,
            )
        };

        if name_id >= header.string_count && strict {
            return Err(Error::FunctionNameOutOfBounds {
                func_id,
                name_id,
                string_count: header.string_count,
            });
        }

        // Parse exception handler table & DebugOffsets starting at `meta_start`.
        let mut meta_cur = meta_start;
        let mut exception_handlers = Vec::new();
        if flags.has_exception_handler {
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
                                || end > bytecode_size_in_bytes
                                || target >= bytecode_size_in_bytes)
                        {
                            return Err(Error::InvalidExceptionHandler {
                                func_id,
                                handler_idx: h_idx as u32,
                                start,
                                end,
                                target,
                                bytecode_size: bytecode_size_in_bytes,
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
                    flags.has_debug_info = false;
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
                flags.has_debug_info = false;
            }
        }

        let debug_offsets = if flags.has_debug_info {
            let aligned = align4(meta_cur).unwrap_or(usize::MAX);
            let do_len = if version.has_scope_desc_debug() {
                12
            } else {
                8
            };
            if let Some(do_end) = aligned.checked_add(do_len)
                && do_end <= body_end
            {
                let d0 = u32_le(bytes, aligned);
                let d1 = u32_le(bytes, aligned + 4);
                let d2 = if do_len == 12 {
                    FunctionDebugOffsets::opt_from_u32(u32_le(bytes, aligned + 8))
                } else {
                    None
                };
                Some(FunctionDebugOffsets {
                    source_locations: FunctionDebugOffsets::opt_from_u32(d0),
                    lexical_or_scope_data: FunctionDebugOffsets::opt_from_u32(d1),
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

        // Slice function bytecode + trailing jump-table region and decode instructions.
        let bc_start = offset as usize;
        let bc_end_opt = bc_start.checked_add(bytecode_size_in_bytes as usize);
        let Some(bc_end) = bc_end_opt.filter(|&e| e <= body_end) else {
            if strict {
                return Err(Error::FunctionBytecodeOutOfBounds {
                    func_id,
                    offset,
                    size: bytecode_size_in_bytes,
                    limit: body_end,
                });
            }
            diagnostics.push(DecodeDiagnostic::FunctionBytecodeOutOfBounds {
                func_id,
                offset,
                size: bytecode_size_in_bytes,
            });
            functions.push(HbcFunction {
                id: FunctionId(func_id),
                name_id: StringId(name_id),
                offset,
                bytecode_size_in_bytes,
                param_count_incl_this,
                frame_size,
                environment_size,
                highest_read_cache_index,
                highest_write_cache_index,
                flags,
                info_offset,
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
        let tail_limit = if bc_end <= dbg_boundary {
            dbg_boundary
        } else {
            body_end
        };
        let tail_bytes = &bytes[bc_end..tail_limit];
        let base_align_mod4 = (offset & 3) as u8;

        let (instructions, forensic_unlinked) = match decode_isa(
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
                    if let HbcOp::SwitchImm { cases, .. } = &inst.op {
                        budget.charge(
                            cases
                                .len()
                                .saturating_mul(core::mem::size_of::<(u32, Label)>()),
                        )?;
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
                diagnostics.push(DecodeDiagnostic::InstructionDecodeFallback { func_id, reason });
                let unlinked = decode_unlinked(version, code_slice_bytes).unwrap_or_default();
                budget.charge(
                    unlinked
                        .len()
                        .saturating_mul(core::mem::size_of::<UnlinkedInst>()),
                )?;
                (Vec::new(), Some(unlinked))
            }
        };

        functions.push(HbcFunction {
            id: FunctionId(func_id),
            name_id: StringId(name_id),
            offset,
            bytecode_size_in_bytes,
            param_count_incl_this,
            frame_size,
            environment_size,
            highest_read_cache_index,
            highest_write_cache_index,
            flags,
            info_offset,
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
        flags,
        info_offset: 0,
        bytecode: Vec::new(),
        instructions: Vec::new(),
        forensic_unlinked: Some(Vec::new()),
        exception_handlers: Vec::new(),
        debug_offsets: None,
    }
}
