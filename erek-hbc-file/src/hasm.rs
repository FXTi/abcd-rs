//! Deterministic (`N20`) `hbcdump`-style `.hasm` container & section disassembler.

use std::io::Write;

use erek_hbc_isa::{FunctionId, HbcOp, RegExpId, StringId};

use crate::debug::HbcDebugInfo;
use crate::error::Error;
use crate::hasm_inst::{
    emit_decoded_inst, emit_forensic_unlinked, func_tag_prefix_for, write_escaped_hbc_string,
};
use crate::model::{CjsModuleEntry, FuncKind, HbcFile, HbcFunction};
use crate::regex::RegexOp;
use crate::sld::write_sld_buffer_hasm;

/// Stream deterministic (`N20`), `hbcdump`-style `.hasm` disassembly of `file` directly to `out`
/// without materializing a whole-file intermediate `String`.
pub fn disassemble_hbc_to_writer<W: Write>(file: &HbcFile, out: &mut W) -> std::io::Result<()> {
    emit_file_header(out, file)?;
    emit_string_table(out, file)?;
    emit_sld_buffers(out, file)?;
    emit_bigint_table(out, file)?;
    emit_cjs_and_sources(out, file)?;

    let mut ops_buf = String::with_capacity(128);
    for idx in 0..file.functions.len() {
        out.write_all(b"\n")?;
        emit_function_into(out, file, &file.functions[idx], &mut ops_buf)?;
    }

    if !file.regexps.is_empty() {
        emit_regexps(out, file)?;
    }
    if let Some(dbg) = &file.debug_info {
        emit_debug_info(out, file, dbg)?;
    }
    Ok(())
}

/// Disassemble an entire [`HbcFile`] into deterministic (`N20`), human-readable `.hasm` text.
#[must_use]
pub fn disassemble_hbc(file: &HbcFile) -> String {
    let mut out = Vec::with_capacity(1024 + file.functions.len().saturating_mul(256));
    let _ = disassemble_hbc_to_writer(file, &mut out);
    String::from_utf8(out).unwrap_or_else(|e| String::from_utf8_lossy(&e.into_bytes()).into_owned())
}

/// Disassemble a single function `func_id` from `file` into deterministic `.hasm` text.
pub fn disassemble_function(file: &HbcFile, func_id: FunctionId) -> Result<String, Error> {
    let func = file.function(func_id).ok_or(Error::FunctionIdOutOfBounds {
        func_id: func_id.0,
        function_count: file.functions.len() as u32,
    })?;
    let mut out = Vec::with_capacity(256 + func.instructions.len().saturating_mul(40));
    let mut ops_buf = String::with_capacity(128);
    let _ = emit_function_into(&mut out, file, func, &mut ops_buf);
    Ok(String::from_utf8(out)
        .unwrap_or_else(|e| String::from_utf8_lossy(&e.into_bytes()).into_owned()))
}

fn emit_file_header<W: Write>(out: &mut W, file: &HbcFile) -> std::io::Result<()> {
    let h = &file.header;
    writeln!(out, "Bytecode File Information:")?;
    writeln!(out, "  Bytecode version number: {}", h.version.as_u32())?;
    write!(out, "  Source hash: ")?;
    for b in h.source_hash {
        write!(out, "{b:02x}")?;
    }
    out.write_all(b"\n")?;
    writeln!(out, "  Function count: {}", h.function_count)?;
    writeln!(out, "  String count: {}", h.string_count)?;
    if h.version.has_bigint_table() {
        writeln!(out, "  BigInt count: {}", h.bigint_count)?;
    }
    writeln!(out, "  String Kind Entry count: {}", h.string_kind_count)?;
    writeln!(out, "  RegExp count: {}", h.regexp_count)?;
    if h.version.is_v1() {
        writeln!(out, "  StringSwitchImm count: {}", h.num_string_switch_imms)?;
        writeln!(out, "  Key buffer size (bytes): {}", h.obj_key_buffer_size)?;
        writeln!(
            out,
            "  Value buffer size (bytes): {}",
            h.literal_value_buffer_size
        )?;
        writeln!(out, "  Shape table count: {}", h.obj_shape_table_count)?;
    }
    writeln!(out, "  Segment ID: {}", h.segment_id)?;
    let (dyn_cjs, stat_cjs) = if h.options.cjs_modules_statically_resolved {
        (0, h.cjs_module_count)
    } else {
        (h.cjs_module_count, 0)
    };
    writeln!(out, "  CommonJS module count: {dyn_cjs}")?;
    writeln!(out, "  CommonJS module count (static): {stat_cjs}")?;
    writeln!(out, "  Function source count: {}", h.function_source_count)?;
    writeln!(out, "  Bytecode options:")?;
    writeln!(
        out,
        "    staticBuiltins: {}",
        u8::from(h.options.static_builtins)
    )?;
    writeln!(
        out,
        "    cjsModulesStaticallyResolved: {}",
        u8::from(h.options.cjs_modules_statically_resolved)
    )?;
    if !h.version.is_v1() {
        writeln!(out, "    hasAsync: {}", u8::from(h.options.has_async))?;
    }
    if !file.epilogue.is_empty() {
        writeln!(out, "  Epilogue size: {}", file.epilogue.len())?;
    }
    Ok(())
}

fn emit_string_table<W: Write>(out: &mut W, file: &HbcFile) -> std::io::Result<()> {
    if file.strings.is_empty() {
        return Ok(());
    }
    writeln!(out, "\nGlobal String Table:")?;
    for (idx, s) in file.strings.iter().enumerate() {
        let prefix = if s.is_identifier { 'i' } else { 's' };
        let enc = if s.is_utf16 { "UTF-16" } else { "ASCII" };
        write!(out, "{prefix}{idx}[{enc}]")?;
        if let Some(hash) = s.identifier_hash {
            write!(out, " #{hash:08X}")?;
        }
        out.write_all(b": ")?;
        write_escaped_hbc_string(out, s, None)?;
        out.write_all(b"\n")?;
    }
    Ok(())
}

fn emit_sld_buffers<W: Write>(out: &mut W, file: &HbcFile) -> std::io::Result<()> {
    let sc = file.strings.len() as u32;
    if file.version.is_v1() {
        if !file.array_buffer.is_empty() {
            writeln!(out, "\nLiteral Value Buffer:")?;
            write_sld_buffer_hasm(
                out,
                &file.array_buffer,
                "literal value",
                sc,
                file.version,
                false,
            )?;
        }
        if !file.obj_key_buffer.is_empty() {
            writeln!(out, "\nObject Key Buffer:")?;
            write_sld_buffer_hasm(
                out,
                &file.obj_key_buffer,
                "object key",
                sc,
                file.version,
                true,
            )?;
        }
        if !file.obj_shape_table.is_empty() {
            writeln!(out, "\nObject Shape Table:")?;
            for (idx, sh) in file.obj_shape_table.iter().enumerate() {
                writeln!(out, "{idx}[{}, {}]", sh.key_buffer_offset, sh.num_props)?;
            }
        }
        return Ok(());
    }
    for (label, kind, buf, is_key) in [
        ("Array Buffer:", "array", &file.array_buffer, false),
        (
            "Object Key Buffer:",
            "object key",
            &file.obj_key_buffer,
            true,
        ),
        (
            "Object Value Buffer:",
            "object value",
            &file.obj_value_buffer,
            false,
        ),
    ] {
        if buf.is_empty() {
            continue;
        }
        writeln!(out, "\n{label}")?;
        write_sld_buffer_hasm(out, buf, kind, sc, file.version, is_key)?;
    }
    Ok(())
}

fn emit_bigint_table<W: Write>(out: &mut W, file: &HbcFile) -> std::io::Result<()> {
    if file.bigints.is_empty() {
        return Ok(());
    }
    writeln!(out, "\nGlobal BigInt Table:")?;
    for (idx, bi) in file.bigints.iter().enumerate() {
        writeln!(
            out,
            "  bi{idx}[{} bytes]: {}",
            bi.raw_bytes.len(),
            bi.to_decimal_string()
        )?;
    }
    Ok(())
}

fn emit_cjs_and_sources<W: Write>(out: &mut W, file: &HbcFile) -> std::io::Result<()> {
    if !file.cjs_modules.is_empty() {
        writeln!(out, "\nCommonJS Modules:")?;
        for m in &file.cjs_modules {
            match *m {
                CjsModuleEntry::Dynamic {
                    filename_id,
                    function_id,
                } => {
                    writeln!(
                        out,
                        "  File ID {} -> function ID {}",
                        filename_id.0, function_id.0
                    )?;
                }
                CjsModuleEntry::Static {
                    module_id,
                    function_id,
                } => {
                    writeln!(
                        out,
                        "  Module ID {module_id} -> function ID {}",
                        function_id.0
                    )?;
                }
            }
        }
    }
    if !file.function_sources.is_empty() {
        writeln!(out, "\nFunction Source Table:")?;
        for fs in &file.function_sources {
            writeln!(
                out,
                "  Function ID {} -> s{}",
                fs.function_id.0, fs.string_id.0
            )?;
        }
    }
    Ok(())
}

fn emit_function_into<W: Write>(
    out: &mut W,
    file: &HbcFile,
    func: &HbcFunction,
    ops_buf: &mut String,
) -> std::io::Result<()> {
    let prefix = func_tag_prefix_for(file.version, func.flags.prohibit_invoke);
    let name = file
        .string_lossy(func.name_id)
        .unwrap_or_else(|| "?".into());

    if file.version.is_v1() {
        let kind_suffix = match func.flags.kind {
            FuncKind::Normal => "",
            FuncKind::Generator => ", Generator",
            FuncKind::Async => ", Async",
        };
        writeln!(
            out,
            "{prefix}<{name}>{}({} params, {} registers, {} numbers, {} non-pointers{kind_suffix}):",
            func.id.0,
            func.param_count_incl_this,
            func.frame_size,
            func.number_reg_count,
            func.non_ptr_reg_count,
        )?;
        if let Some(doff) = func.debug_offsets {
            writeln!(
                out,
                "Offset in debug table: source {}",
                fmt_opt_hex(doff.source_locations),
            )?;
        }
    } else {
        let symbols = file
            .debug_info
            .as_ref()
            .map_or(func.environment_size as usize, |d| {
                let c = d.symbol_count_for(func.debug_offsets);
                if c > 0 {
                    c
                } else {
                    func.environment_size as usize
                }
            });

        writeln!(
            out,
            "{prefix}<{name}>{}(params: {}, registers: {}, symbols: {}):",
            func.id.0, func.param_count_incl_this, func.frame_size, symbols
        )?;

        if let Some(doff) = func.debug_offsets {
            if file.version.has_scope_desc_debug() {
                writeln!(
                    out,
                    "Offset in debug table: source {}, scope {}, textified callees {}",
                    fmt_opt_hex(doff.source_locations),
                    fmt_opt_hex(doff.lexical_or_scope_data),
                    fmt_opt_hex(doff.textified_callees),
                )?;
            } else {
                writeln!(
                    out,
                    "Offset in debug table: source {}, lexical {}",
                    fmt_opt_hex(doff.source_locations),
                    fmt_opt_hex(doff.lexical_or_scope_data),
                )?;
            }
        }
    }

    if let Some(unlinked) = &func.forensic_unlinked
        && func.instructions.is_empty()
    {
        return emit_forensic_unlinked(out, unlinked);
    }

    let n = func.instructions.len();
    let mut labels = vec![0u32; n + 1];
    let mut next_label = 1u32;
    let mut ensure_label = |idx: usize, tbl: &mut [u32]| {
        if idx < tbl.len() && tbl[idx] == 0 {
            tbl[idx] = next_label;
            next_label += 1;
        }
    };

    for inst in &func.instructions {
        inst.op.for_each_label(|lbl| {
            ensure_label(lbl.0 as usize, &mut labels);
        });
    }
    for eh in &func.exception_handlers {
        for off in [eh.start, eh.end, eh.target] {
            if let Some(idx) = func.instruction_index_at_offset(off) {
                ensure_label(idx, &mut labels);
            }
        }
    }

    let src_off = func.debug_offsets.and_then(|d| d.source_locations);
    for (idx, inst) in func.instructions.iter().enumerate() {
        if labels[idx] != 0 {
            writeln!(out, "L{}:", labels[idx])?;
        }
        if let (Some(dbg), Some(so)) = (&file.debug_info, src_off)
            && let Some(loc) = dbg.location_for_bytecode(so, inst.byte_offset)
            && !(loc.line == 0 && loc.column == 0)
        {
            let fname = dbg
                .filename(loc.filename_id)
                .map(|s| s.to_lossy_str())
                .unwrap_or_else(|| "<unknown>".into());
            writeln!(out, "; {fname}:{}:{}", loc.line, loc.column)?;
        }
        emit_decoded_inst(out, file, inst, &labels, ops_buf)?;
    }
    if labels[n] != 0 {
        writeln!(out, "L{}:", labels[n])?;
    }

    if !func.exception_handlers.is_empty() {
        writeln!(out, "\nException Handlers:")?;
        for (i, eh) in func.exception_handlers.iter().enumerate() {
            let fmt_ep = |off: u32| -> String {
                if let Some(idx) = func.instruction_index_at_offset(off)
                    && labels[idx] != 0
                {
                    return format!("L{}", labels[idx]);
                }
                format!("{off:#x}")
            };
            writeln!(
                out,
                "{i}: start = {}, end = {}, target = {}",
                fmt_ep(eh.start),
                fmt_ep(eh.end),
                fmt_ep(eh.target),
            )?;
        }
    }
    Ok(())
}

fn fmt_opt_hex(v: Option<u32>) -> String {
    match v {
        Some(x) => format!("{x:#06x}"),
        None => "none".to_owned(),
    }
}

fn emit_regexps<W: Write>(out: &mut W, file: &HbcFile) -> std::io::Result<()> {
    let mut pat_flags: Vec<Option<(StringId, StringId)>> = vec![None; file.regexps.len()];
    for f in &file.functions {
        for inst in &f.instructions {
            if let HbcOp::CreateRegExp {
                pattern_id,
                flags_id,
                regexp_id: RegExpId(rid),
                ..
            } = inst.op
                && let Some(slot) = pat_flags.get_mut(rid as usize)
                && slot.is_none()
            {
                *slot = Some((pattern_id, flags_id));
            }
        }
    }

    writeln!(out, "\nRegExp Bytecodes:")?;
    for (idx, re) in file.regexps.iter().enumerate() {
        if let Some((pid, fid)) = pat_flags[idx] {
            let p = file.string_lossy(pid).unwrap_or_default();
            let fl = file.string_lossy(fid).unwrap_or_default();
            writeln!(out, "{idx}: /{p}/{fl}")?;
        } else {
            writeln!(out, "{idx}:")?;
        }
        if let Some(comp) = &re.compiled {
            let h = comp.header;
            writeln!(
                out,
                "  Header: marked: {} loops: {} flags: {} constraints: {}",
                h.marked_count, h.loop_count, h.syntax_flags, h.constraints
            )?;
            for insn in &comp.insns {
                write!(out, "  {:04x}  {}", insn.byte_offset, insn.opcode.name())?;
                match &insn.op {
                    RegexOp::MatchChar8 { ch, .. } => {
                        write!(out, ": {ch:#04x}")?;
                    }
                    RegexOp::MatchChar16 { ch, .. } => {
                        write!(out, ": {ch:#06x}")?;
                    }
                    RegexOp::U16MatchChar32 { ch, .. } => {
                        write!(out, ": {ch:#08x}")?;
                    }
                    RegexOp::MatchNChar8 { bytes, .. } => {
                        write!(out, ": ({} chars)", bytes.len())?;
                    }
                    RegexOp::Alternation {
                        secondary_branch,
                        primary_constraints,
                        secondary_constraints,
                    } => {
                        write!(
                            out,
                            ": Target {secondary_branch:#x}, constraints {primary_constraints},{secondary_constraints}"
                        )?;
                    }
                    RegexOp::Jump32 { target }
                    | RegexOp::EndLoop { target }
                    | RegexOp::EndSimpleLoop { target } => {
                        write!(out, ": {target:#x}")?;
                    }
                    RegexOp::Bracket { negate, ranges, .. } => {
                        write!(
                            out,
                            ": {}({} ranges)",
                            if *negate { "^" } else { "" },
                            ranges.len()
                        )?;
                    }
                    RegexOp::BeginMarkedSubexpression { mexp }
                    | RegexOp::EndMarkedSubexpression { mexp }
                    | RegexOp::BackRef { mexp } => {
                        write!(out, ": {mexp}")?;
                    }
                    RegexOp::WordBoundary { invert } => {
                        write!(out, ": invert={}", u8::from(*invert))?;
                    }
                    RegexOp::Lookaround { continuation, .. } => {
                        write!(out, ": cont={continuation:#x}")?;
                    }
                    RegexOp::BeginLoop {
                        loop_id,
                        min,
                        max,
                        greedy,
                        not_taken_target,
                        ..
                    }
                    | RegexOp::Width1Loop {
                        loop_id,
                        min,
                        max,
                        greedy,
                        not_taken_target,
                    } => {
                        let g = if *greedy { "greedy" } else { "nongreedy" };
                        write!(
                            out,
                            ": {loop_id} {g} {{{min}, {max}}} -> {not_taken_target:#x}"
                        )?;
                    }
                    RegexOp::BeginSimpleLoop {
                        not_taken_target, ..
                    } => {
                        write!(out, ": -> {not_taken_target:#x}")?;
                    }
                    _ => {}
                }
                out.write_all(b"\n")?;
            }
        }
    }
    Ok(())
}

fn emit_debug_info<W: Write>(
    out: &mut W,
    file: &HbcFile,
    dbg: &HbcDebugInfo,
) -> std::io::Result<()> {
    if !dbg.filenames.is_empty() {
        writeln!(out, "\nDebug filename table:")?;
        for (idx, f) in dbg.filenames.iter().enumerate() {
            writeln!(out, "  {idx}: {}", f.to_lossy_str())?;
        }
    }
    if !dbg.file_regions.is_empty() {
        writeln!(out, "\nDebug file table:")?;
        for reg in &dbg.file_regions {
            writeln!(
                out,
                "  source table offset {:#06x}: filename id {}",
                reg.from_address, reg.filename_id
            )?;
        }
    }
    if !dbg.function_locations.is_empty() {
        writeln!(out, "\nDebug source table:")?;
        for blk in &dbg.function_locations {
            if file.version.is_v1() && blk.start_env_idx != 0 {
                writeln!(
                    out,
                    "  {:#06x}  function idx {}, starts at line {} col {} env_idx {}",
                    blk.offset,
                    blk.function_id,
                    blk.start_line,
                    blk.start_column,
                    blk.start_env_idx
                )?;
            } else {
                writeln!(
                    out,
                    "  {:#06x}  function idx {}, starts at line {} col {}",
                    blk.offset, blk.function_id, blk.start_line, blk.start_column
                )?;
            }
            for loc in &blk.locations {
                if file.version.is_v1() {
                    if loc.line == 0 && loc.column == 0 {
                        writeln!(out, "    bc {}: none", loc.address)?;
                    } else if loc.env_idx != 0 {
                        writeln!(
                            out,
                            "    bc {}: line {} col {} env_idx {}",
                            loc.address, loc.line, loc.column, loc.env_idx
                        )?;
                    } else {
                        writeln!(
                            out,
                            "    bc {}: line {} col {}",
                            loc.address, loc.line, loc.column
                        )?;
                    }
                } else if file.version.has_scope_desc_debug() {
                    let env_s = loc
                        .env_reg
                        .map_or_else(|| "none".to_owned(), |r| format!("r{r}"));
                    writeln!(
                        out,
                        "    bc {}: line {} col {} scope offset {} env {env_s}",
                        loc.address,
                        loc.line,
                        loc.column,
                        fmt_opt_hex(loc.scope_address),
                    )?;
                } else {
                    writeln!(
                        out,
                        "    bc {}: line {} col {}",
                        loc.address, loc.line, loc.column
                    )?;
                }
            }
        }
    }
    if !dbg.lexical_entries.is_empty() {
        writeln!(out, "\nDebug lexical table:")?;
        for le in &dbg.lexical_entries {
            let p = le
                .parent_function_id
                .map_or_else(|| "none".to_owned(), |id| id.to_string());
            writeln!(
                out,
                "  {:#06x}  lexical parent: {p}, variable count: {}",
                le.offset,
                le.variable_names.len()
            )?;
            for v in &le.variable_names {
                writeln!(out, "    \"{v}\"")?;
            }
        }
    }
    if !dbg.scope_descriptors.is_empty() {
        writeln!(out, "\nDebug scope descriptor table:")?;
        for sd in &dbg.scope_descriptors {
            writeln!(
                out,
                "  {:#06x}  lexical parent: {}, variable count: {}",
                sd.offset,
                fmt_opt_hex(sd.parent_scope_offset),
                sd.variable_names.len()
            )?;
            for v in &sd.variable_names {
                writeln!(out, "    \"{v}\"")?;
            }
        }
    }
    Ok(())
}
