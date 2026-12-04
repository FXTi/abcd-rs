//! Per-function header packing (`16B`/`31B` Legacy & `12B`/`37B`/`36B` V1), inline-cache slot
//! sizing (`PROPERTY_CACHING_DISABLED = 0xFF`), and `StringSwitchImm` table-ID normalization.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use erek_hbc_isa::{HbcOp, HbcVersion};

use crate::builder::FunctionSpec;
use crate::debug::FunctionDebugOffsets;
use crate::error::Error;
use crate::func_decode::{
    LARGE_FUNC_HEADER_SIZE_LEGACY, LARGE_FUNC_HEADER_SIZE_V98, LARGE_FUNC_HEADER_SIZE_V99,
};
use crate::model::{ExceptionHandlerInfo, FunctionHeaderFlags};

/// Hermes V1 sentinel inline-cache index indicating property caching is disabled (`0xFF`).
pub const V1_PROPERTY_CACHING_DISABLED: u8 = u8::MAX;

/// Upper sanity cap on `StringSwitchImm::table_id` in `HbcBuilder` to prevent `4 GiB` runtime
/// hash-table vector allocation on accidental `u32::MAX` sentinels.
const MAX_BUILDER_STRING_SWITCH_IMMS: u32 = 1_048_576;

#[inline]
pub(crate) fn pad_align4(buf: &mut Vec<u8>) {
    while (buf.len() & 3) != 0 {
        buf.push(0);
    }
}

#[inline]
fn bump_v1_cache(cur: &mut u8, cache_idx: u8) {
    if cache_idx < V1_PROPERTY_CACHING_DISABLED {
        let needed = cache_idx + 1;
        if needed > *cur {
            *cur = needed;
        }
    }
}

/// Compute minimum required `(read_cache_size, write_cache_size, private_name_cache_size, num_cache_new_object)`
/// across `ops` under Hermes V1 rules (`cache_idx == 0xFF` means uncached -> `0` slots).
#[must_use]
pub(crate) fn compute_v1_cache_sizes(ops: &[HbcOp]) -> (u8, u8, u8, u8) {
    let mut rc = 0u8;
    let mut wc = 0u8;
    let mut pnc = 0u8;
    let mut cno = 0u8;

    for op in ops {
        match *op {
            HbcOp::GetById { cache_idx, .. }
            | HbcOp::GetByIdWithReceiver { cache_idx, .. }
            | HbcOp::TryGetById { cache_idx, .. }
            | HbcOp::CreateThisForNew { cache_idx, .. }
            | HbcOp::CreateThisForSuper { cache_idx, .. } => bump_v1_cache(&mut rc, cache_idx),

            HbcOp::PutById { cache_idx, .. }
            | HbcOp::PutByIdLoose { cache_idx, .. }
            | HbcOp::PutByIdStrict { cache_idx, .. }
            | HbcOp::TryPutById { cache_idx, .. }
            | HbcOp::TryPutByIdLoose { cache_idx, .. }
            | HbcOp::TryPutByIdStrict { cache_idx, .. }
            | HbcOp::DefineOwnById { cache_idx, .. } => bump_v1_cache(&mut wc, cache_idx),

            HbcOp::PrivateIsIn { cache_idx, .. }
            | HbcOp::GetOwnPrivateBySym { cache_idx, .. }
            | HbcOp::PutOwnPrivateBySym { cache_idx, .. } => bump_v1_cache(&mut pnc, cache_idx),

            HbcOp::CacheNewObject { cache_idx, .. } => bump_v1_cache(&mut cno, cache_idx),

            _ => {}
        }
    }

    (rc, wc, pnc, cno)
}

/// Per-function prepared instruction slices after `StringSwitchImm` table-ID normalization.
pub(crate) type PreparedOps<'a> = Vec<Cow<'a, [HbcOp]>>;

/// Assembled per-function bytecode span and metadata inputs for header emission.
pub(crate) struct EncodedFnSpan<'a> {
    pub fn_idx: u32,
    pub spec: &'a FunctionSpec,
    pub effective_ops: &'a [HbcOp],
    pub func_offset: u32,
    pub bc_size: u32,
    pub handlers: &'a [ExceptionHandlerInfo],
}

/// Validate or normalize `HbcOp::StringSwitchImm::table_id`s across all functions in `specs`,
/// returning `(per_func_ops, num_string_switch_imms)`.
pub(crate) fn prepare_v1_function_ops(
    specs: &[FunctionSpec],
) -> Result<(PreparedOps<'_>, u32), Error> {
    let mut seen_ids = BTreeSet::new();
    let mut has_duplicate = false;
    let mut total_count = 0u32;
    let mut max_plus_one = 0u32;

    for spec in specs {
        for op in &spec.ops {
            if let HbcOp::StringSwitchImm { table_id, .. } = *op {
                if table_id >= MAX_BUILDER_STRING_SWITCH_IMMS {
                    return Err(Error::BuilderOverflow {
                        context: "StringSwitchImm table_id",
                    });
                }
                total_count = total_count.checked_add(1).ok_or(Error::BuilderOverflow {
                    context: "numStringSwitchImms",
                })?;
                if !seen_ids.insert(table_id) {
                    has_duplicate = true;
                }
                let next = table_id + 1;
                if next > max_plus_one {
                    max_plus_one = next;
                }
            }
        }
    }

    if !has_duplicate {
        let borrowed = specs
            .iter()
            .map(|s| Cow::Borrowed(s.ops.as_slice()))
            .collect();
        return Ok((borrowed, max_plus_one));
    }

    // Duplicate `table_id`s (e.g. multiple `StringSwitchImm` ops constructed with `table_id: 0`):
    // assign dense deterministic IDs `0..total_count` in `(fn_idx, inst_idx)` order (`N20`).
    let mut next_id = 0u32;
    let mut out = Vec::with_capacity(specs.len());
    for spec in specs {
        let has_ss = spec
            .ops
            .iter()
            .any(|op| matches!(op, HbcOp::StringSwitchImm { .. }));
        if !has_ss {
            out.push(Cow::Borrowed(spec.ops.as_slice()));
            continue;
        }
        let mut cloned = spec.ops.clone();
        for op in &mut cloned {
            if let HbcOp::StringSwitchImm { table_id, .. } = op {
                *table_id = next_id;
                next_id += 1;
            }
        }
        out.push(Cow::Owned(cloned));
    }
    Ok((out, next_id))
}

fn resolve_func_debug_offsets(
    fn_idx: u32,
    raw_doff: Option<FunctionDebugOffsets>,
    func_src_offsets: &BTreeMap<u32, (u32, u32)>,
) -> Option<FunctionDebugOffsets> {
    let mut doff = raw_doff?;
    if let Some(decl_src) = doff.source_locations
        && let Some(&(blk_decl, blk_actual)) = func_src_offsets.get(&fn_idx)
        && decl_src == blk_decl
    {
        doff.source_locations = Some(blk_actual);
    }
    Some(doff)
}

/// Emit Legacy (`v84`–`v96`) per-function metadata into `buf` and return the `16B` `SmallFuncHeader`.
pub(crate) fn emit_legacy_function_header_and_info(
    version: HbcVersion,
    span: &EncodedFnSpan<'_>,
    func_src_offsets: &BTreeMap<u32, (u32, u32)>,
    buf: &mut Vec<u8>,
) -> Result<[u8; 16], Error> {
    let EncodedFnSpan {
        fn_idx,
        spec,
        func_offset,
        bc_size,
        handlers,
        ..
    } = *span;
    let resolved_dbg = resolve_func_debug_offsets(fn_idx, spec.debug_offsets, func_src_offsets);
    let has_eh = !handlers.is_empty();
    let has_dbg = resolved_dbg.is_some();
    let base_flags = FunctionHeaderFlags {
        prohibit_invoke: spec.prohibit_invoke,
        strict_mode: spec.strict_mode,
        has_exception_handler: has_eh,
        has_debug_info: has_dbg,
        overflowed: false,
        kind: crate::model::FuncKind::Normal,
    };

    pad_align4(buf);
    let candidate_info_off = u32::try_from(buf.len()).map_err(|_| Error::BuilderOverflow {
        context: "infoOffset",
    })?;

    let overflows = func_offset >= (1 << 25)
        || spec.param_count_incl_this >= (1 << 7)
        || bc_size >= (1 << 15)
        || spec.name_id.0 >= (1 << 17)
        || candidate_info_off >= (1 << 25)
        || spec.frame_size >= (1 << 7)
        || spec.environment_size >= (1 << 8);

    let small_bytes = if overflows {
        let large_off = u32::try_from(buf.len()).map_err(|_| Error::BuilderOverflow {
            context: "large FunctionHeader offset",
        })?;
        buf.extend_from_slice(&func_offset.to_le_bytes());
        buf.extend_from_slice(&spec.param_count_incl_this.to_le_bytes());
        buf.extend_from_slice(&bc_size.to_le_bytes());
        buf.extend_from_slice(&spec.name_id.0.to_le_bytes());
        buf.extend_from_slice(&large_off.to_le_bytes());
        buf.extend_from_slice(&spec.frame_size.to_le_bytes());
        buf.extend_from_slice(&spec.environment_size.to_le_bytes());
        buf.push(spec.highest_read_cache_index);
        buf.push(spec.highest_write_cache_index);
        buf.push(base_flags.to_u8());
        debug_assert_eq!(
            buf.len() - (large_off as usize),
            LARGE_FUNC_HEADER_SIZE_LEGACY
        );

        let mut s_flags = base_flags;
        s_flags.overflowed = true;
        pack_legacy_small_func_header(
            large_off & 0xFFFF,
            0,
            0,
            0,
            large_off >> 16,
            0,
            0,
            0,
            0,
            s_flags,
        )
    } else {
        pack_legacy_small_func_header(
            func_offset,
            spec.param_count_incl_this,
            bc_size,
            spec.name_id.0,
            candidate_info_off,
            spec.frame_size,
            spec.environment_size as u8,
            spec.highest_read_cache_index,
            spec.highest_write_cache_index,
            base_flags,
        )
    };

    emit_exception_handlers(handlers, buf)?;
    if let Some(dbg_off) = resolved_dbg {
        pad_align4(buf);
        buf.extend_from_slice(
            &FunctionDebugOffsets::opt_to_u32(dbg_off.source_locations).to_le_bytes(),
        );
        buf.extend_from_slice(
            &FunctionDebugOffsets::opt_to_u32(dbg_off.lexical_or_scope_data).to_le_bytes(),
        );
        if version.has_scope_desc_debug() {
            buf.extend_from_slice(
                &FunctionDebugOffsets::opt_to_u32(dbg_off.textified_callees).to_le_bytes(),
            );
        }
    }

    Ok(small_bytes)
}

/// Emit Hermes V1 (`v98`–`v99`) per-function metadata into `buf` and return the `12B` `SmallFuncHeader`.
pub(crate) fn emit_v1_function_header_and_info(
    version: HbcVersion,
    span: &EncodedFnSpan<'_>,
    func_src_offsets: &BTreeMap<u32, (u32, u32)>,
    buf: &mut Vec<u8>,
) -> Result<[u8; 12], Error> {
    let EncodedFnSpan {
        fn_idx,
        spec,
        effective_ops,
        func_offset,
        bc_size,
        handlers,
    } = *span;
    let resolved_dbg = resolve_func_debug_offsets(fn_idx, spec.debug_offsets, func_src_offsets);
    let has_eh = !handlers.is_empty();
    let has_dbg = resolved_dbg.is_some();

    let (auto_rc, auto_wc, auto_pnc, auto_cno) = compute_v1_cache_sizes(effective_ops);
    let rc = spec.highest_read_cache_index.max(auto_rc);
    let wc = spec.highest_write_cache_index.max(auto_wc);
    let pnc = spec.private_name_cache_size.max(auto_pnc);
    let cno = spec.num_cache_new_object.max(auto_cno);

    let base_flags = FunctionHeaderFlags {
        prohibit_invoke: spec.prohibit_invoke,
        strict_mode: spec.strict_mode,
        has_exception_handler: has_eh,
        has_debug_info: has_dbg,
        overflowed: false,
        kind: spec.kind,
    };

    let fits_b10 = if version == HbcVersion::V98 {
        wc < (1 << 6) && cno < (1 << 1)
    } else {
        wc < (1 << 7)
    };
    let fits_small = !has_eh
        && !has_dbg
        && func_offset < (1 << 25)
        && spec.param_count_incl_this < (1 << 5)
        && spec.loop_depth < (1 << 2)
        && bc_size < (1 << 14)
        && spec.name_id.0 < (1 << 8)
        && spec.number_reg_count < (1 << 5)
        && spec.non_ptr_reg_count < (1 << 5)
        && spec.frame_size < (1 << 8)
        && pnc < (1 << 1)
        && fits_b10;

    if fits_small {
        let b10 = if version == HbcVersion::V98 {
            (wc & 0x3F) | ((cno & 1) << 6) | ((pnc & 1) << 7)
        } else {
            (wc & 0x7F) | ((pnc & 1) << 7)
        };
        return Ok(pack_v1_small_func_header(
            func_offset,
            spec.param_count_incl_this,
            spec.loop_depth,
            bc_size,
            spec.name_id.0,
            spec.number_reg_count,
            spec.non_ptr_reg_count,
            spec.frame_size as u8,
            rc,
            b10,
            base_flags.to_u8(),
        ));
    }

    pad_align4(buf);
    let large_off = u32::try_from(buf.len()).map_err(|_| Error::BuilderOverflow {
        context: "V1 large FunctionHeader offset",
    })?;

    buf.extend_from_slice(&func_offset.to_le_bytes());
    buf.extend_from_slice(&spec.param_count_incl_this.to_le_bytes());
    buf.extend_from_slice(&u32::from(spec.loop_depth).to_le_bytes());
    buf.extend_from_slice(&bc_size.to_le_bytes());
    buf.extend_from_slice(&spec.name_id.0.to_le_bytes());
    buf.extend_from_slice(&u32::from(spec.number_reg_count).to_le_bytes());
    buf.extend_from_slice(&u32::from(spec.non_ptr_reg_count).to_le_bytes());
    buf.extend_from_slice(&spec.frame_size.to_le_bytes());
    buf.push(rc);
    buf.push(wc);
    if version == HbcVersion::V98 {
        buf.push(cno);
        buf.push(pnc);
        buf.push(base_flags.to_u8());
        debug_assert_eq!(buf.len() - (large_off as usize), LARGE_FUNC_HEADER_SIZE_V98);
    } else {
        buf.push(pnc);
        buf.push(base_flags.to_u8());
        debug_assert_eq!(buf.len() - (large_off as usize), LARGE_FUNC_HEADER_SIZE_V99);
    }

    emit_exception_handlers(handlers, buf)?;
    if let Some(dbg_off) = resolved_dbg {
        pad_align4(buf);
        buf.extend_from_slice(
            &FunctionDebugOffsets::opt_to_u32(dbg_off.source_locations).to_le_bytes(),
        );
    }

    // Matches `SmallFuncHeader(uint32_t largeHeaderOffset)` in `BytecodeFileFormat.h`:
    // `offset = large_off & 0x00ff_ffff`, `functionName = (large_off >> 24) & 0xff`, `overflowed = true`.
    Ok(pack_v1_small_func_header(
        large_off & 0x00FF_FFFF,
        0,
        0,
        0,
        (large_off >> 24) & 0xFF,
        0,
        0,
        0,
        0,
        0,
        1u8 << 5,
    ))
}

fn emit_exception_handlers(
    handlers: &[ExceptionHandlerInfo],
    buf: &mut Vec<u8>,
) -> Result<(), Error> {
    if handlers.is_empty() {
        return Ok(());
    }
    pad_align4(buf);
    let eh_cnt = u32::try_from(handlers.len()).map_err(|_| Error::BuilderOverflow {
        context: "exception handler count",
    })?;
    buf.extend_from_slice(&eh_cnt.to_le_bytes());
    for eh in handlers {
        buf.extend_from_slice(&eh.start.to_le_bytes());
        buf.extend_from_slice(&eh.end.to_le_bytes());
        buf.extend_from_slice(&eh.target.to_le_bytes());
    }
    Ok(())
}

#[allow(
    clippy::too_many_arguments,
    reason = "mirrors the 10-field Legacy SmallFuncHeader wire layout 1-to-1"
)]
fn pack_legacy_small_func_header(
    offset: u32,
    param_count: u32,
    bc_size: u32,
    name_id: u32,
    info_offset: u32,
    frame_size: u32,
    env_size: u8,
    rc: u8,
    wc: u8,
    flags: FunctionHeaderFlags,
) -> [u8; 16] {
    let mut out = [0u8; 16];
    let w0 = (offset & ((1 << 25) - 1)) | (param_count << 25);
    let w1 = (bc_size & ((1 << 15) - 1)) | (name_id << 15);
    let w2 = (info_offset & ((1 << 25) - 1)) | (frame_size << 25);
    out[0..4].copy_from_slice(&w0.to_le_bytes());
    out[4..8].copy_from_slice(&w1.to_le_bytes());
    out[8..12].copy_from_slice(&w2.to_le_bytes());
    out[12] = env_size;
    out[13] = rc;
    out[14] = wc;
    out[15] = flags.to_u8();
    out
}

#[allow(
    clippy::too_many_arguments,
    reason = "mirrors the 11-field V1 12B SmallFuncHeader wire layout 1-to-1"
)]
fn pack_v1_small_func_header(
    offset: u32,
    param_count: u32,
    loop_depth: u8,
    bc_size: u32,
    name_id: u32,
    number_reg_count: u8,
    non_ptr_reg_count: u8,
    frame_size: u8,
    rc: u8,
    b10: u8,
    flags_byte: u8,
) -> [u8; 12] {
    let mut out = [0u8; 12];
    let w1 = (offset & ((1 << 25) - 1))
        | ((param_count & 0x1F) << 25)
        | (u32::from(loop_depth & 0x03) << 30);
    let w2 = (bc_size & ((1 << 14) - 1))
        | ((name_id & 0xFF) << 14)
        | (u32::from(number_reg_count & 0x1F) << 22)
        | (u32::from(non_ptr_reg_count & 0x1F) << 27);
    out[0..4].copy_from_slice(&w1.to_le_bytes());
    out[4..8].copy_from_slice(&w2.to_le_bytes());
    out[8] = frame_size;
    out[9] = rc;
    out[10] = b10;
    out[11] = flags_byte;
    out
}
