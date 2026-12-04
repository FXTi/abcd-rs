//! Shared Meta Hermes (`.hbc` `v84`–`v99`) decode, forensic stubbing, SSA lifting,
//! and React Native Metro `--split-modules` policy helpers (`#110`, `#111`, `ADR-26` §3).

use std::sync::Arc;
use std::time::Instant;

use erek_decompile::SplitPathPolicy;
use erek_hbc_isa::{DecodedInst, HbcOp, RawMnemonic, Reg};

use crate::input::InputModule;
use crate::{CliError, ExecContext};

/// Format a 20-byte SHA-1 digest as a 40-character lowercase hexadecimal string.
pub(crate) fn hex_lower_20(digest: &[u8; 20]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(40);
    for &b in digest {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Emit deterministic forensic `.hbc` decode warnings strictly to `stderr` in
/// the same format as [`crate::emit_forensic_diagnostics`].
pub(crate) fn emit_hbc_forensic_diagnostics(
    name: &str,
    provenance: &str,
    diagnostics: &[erek_hbc_file::DecodeDiagnostic],
) {
    use erek_hbc_file::DecodeDiagnostic as D;

    for d in diagnostics {
        let (kind, offset, msg): (&str, Option<usize>, String) = match d {
            D::FooterHashMismatch { expected, actual } => (
                "footer_hash",
                None,
                format!(
                    "SHA-1 footer mismatch (expected {}, computed {})",
                    hex_lower_20(expected),
                    hex_lower_20(actual)
                ),
            ),
            D::StringKindCountMismatch { sum, string_count } => (
                "string_kinds",
                None,
                format!("stringKinds RLE count sum ({sum}) != stringCount ({string_count})"),
            ),
            D::IdentifierCountMismatch {
                kind_identifiers,
                header_identifier_count,
            } => (
                "identifier_count",
                None,
                format!(
                    "Identifier run sum ({kind_identifiers}) != identifierCount ({header_identifier_count})"
                ),
            ),
            D::IdentifierHashMismatch {
                identifier_idx,
                string_id,
                expected,
                actual,
            } => (
                "identifier_hash",
                None,
                format!(
                    "identifier #{identifier_idx} (s{string_id}) hash {expected:#010x} != {actual:#010x}"
                ),
            ),
            D::StringOutOfBounds { string_id } => (
                "string_table",
                None,
                format!("string s{string_id} slice out of bounds"),
            ),
            D::LargeFunctionHeaderOutOfBounds {
                func_id,
                large_offset,
            } => (
                "function_header",
                Some(*large_offset as usize),
                format!("fn{func_id} overflow FunctionHeader out of bounds"),
            ),
            D::FunctionBytecodeOutOfBounds {
                func_id,
                offset,
                size,
            } => (
                "function_bytecode",
                Some(*offset as usize),
                format!("fn{func_id} bytecode [+{size}) out of bounds"),
            ),
            D::FunctionInfoOutOfBounds { func_id, offset } => (
                "function_info",
                Some(*offset),
                format!("fn{func_id} metadata out of bounds"),
            ),
            D::InstructionDecodeFallback { func_id, reason } => (
                "instruction_decode",
                None,
                format!("fn{func_id} fell back from linked decode: {reason}"),
            ),
            D::RegExpMalformed { regexp_id, reason } => {
                ("regexp", None, format!("re{regexp_id}: {reason}"))
            }
            D::TableEntryOutOfBounds { table, index } => (
                "table_bounds",
                None,
                format!("{table}[{index}] out of bounds"),
            ),
            D::DebugInfoMalformed { reason } => ("debug_info", None, reason.clone()),
        };

        match offset {
            Some(off) => crate::write_stderr_fmt_line(format_args!(
                "warning: {name} ({provenance}): forensic decode [{kind} @ {off:#x}]: {msg}"
            )),
            None => crate::write_stderr_fmt_line(format_args!(
                "warning: {name} ({provenance}): forensic decode [{kind}]: {msg}"
            )),
        }
    }
}

/// Decode `bytes` into an owned [`erek_hbc_file::HbcFile`] in `Strict` or `Forensic`
/// mode, dropping `bytes: Arc<[u8]>` immediately after decoding and logging optional
/// `decode` timing strictly to `stderr`.
pub fn decode_hbc_arc(
    bytes: Arc<[u8]>,
    name: &str,
    provenance: &str,
    ctx: ExecContext,
) -> Result<erek_hbc_file::HbcFile, CliError> {
    if erek_pkg::detect_bytecode_kind(&bytes) == Some(erek_pkg::BytecodeKind::HbcDelta) {
        return Err(CliError::Tool(format!(
            "failed to decode {name} ({provenance}): delta-form Hermes bytecode (~HBC_MAGIC) requires base bundle reconstruction"
        )));
    }
    let t0 = ctx.timings.then(Instant::now);
    let file = if ctx.forensic {
        let opts = erek_hbc_file::DecodeOptions {
            mode: erek_hbc_file::DecodeMode::Forensic,
            ..erek_hbc_file::DecodeOptions::default()
        };
        let file = erek_hbc_file::HbcFile::decode_with_options(&bytes, opts)
            .map_err(|e| CliError::Tool(format!("failed to decode {name} ({provenance}): {e}")))?;
        emit_hbc_forensic_diagnostics(name, provenance, &file.diagnostics);
        file
    } else {
        erek_hbc_file::HbcFile::decode(&bytes)
            .map_err(|e| CliError::Tool(format!("failed to decode {name} ({provenance}): {e}")))?
    };
    drop(bytes);
    if let Some(start) = t0 {
        crate::log_timing(true, name, "decode", start.elapsed());
    }
    Ok(file)
}

/// Decode `bytes`, lift to SSA IR with `lift_opts`, and immediately drop both
/// `bytes: Arc<[u8]>` and the intermediate [`erek_hbc_file::HbcFile`] before
/// returning [`erek_ir::Module`].
pub fn lift_hbc_arc(
    bytes: Arc<[u8]>,
    name: &str,
    provenance: &str,
    lift_opts: erek_hbc_lift::LiftOptions,
    ctx: ExecContext,
) -> Result<erek_ir::Module, CliError> {
    let mut file = decode_hbc_arc(bytes, name, provenance, ctx)?;
    if ctx.forensic {
        for func in &mut file.functions {
            if func.instructions.is_empty() {
                crate::write_stderr_fmt_line(format_args!(
                    "warning: {name} ({provenance}): forensic decode [function_body @ {:#x}]: empty or unlinked bytecode body in fn{} degraded to return-undefined stub",
                    func.offset, func.id.0,
                ));
                func.instructions = vec![
                    DecodedInst {
                        byte_offset: 0,
                        byte_len: 2,
                        raw_opcode: 0,
                        raw_mnemonic: RawMnemonic::LoadConstUndefined,
                        op: HbcOp::LoadConstUndefined { dst: Reg(0) },
                    },
                    DecodedInst {
                        byte_offset: 2,
                        byte_len: 2,
                        raw_opcode: 0,
                        raw_mnemonic: RawMnemonic::Ret,
                        op: HbcOp::Ret { value: Reg(0) },
                    },
                ];
                func.bytecode_size_in_bytes = 4;
                func.frame_size = func.frame_size.max(1);
                func.forensic_unlinked = None;
                func.exception_handlers.clear();
                func.debug_offsets = None;
            } else if !func.exception_handlers.is_empty() {
                let bc_sz = func.bytecode_size_in_bytes;
                let insns = &func.instructions;
                let idx_ok = |off: u32| -> bool {
                    off == bc_sz || insns.binary_search_by_key(&off, |i| i.byte_offset).is_ok()
                };
                func.exception_handlers.retain(|eh| {
                    eh.start <= eh.end
                        && eh.end <= bc_sz
                        && eh.target < bc_sz
                        && idx_ok(eh.start)
                        && idx_ok(eh.end)
                        && idx_ok(eh.target)
                });
            }
        }
    }
    let t_lift = ctx.timings.then(Instant::now);
    let ir = erek_hbc_lift::lift_hbc_with_options(&file, lift_opts)
        .map_err(|e| CliError::Tool(format!("failed to lift {name} ({provenance}): {e}")))?;
    if let Some(start) = t_lift {
        crate::log_timing(true, name, "lift", start.elapsed());
    }
    drop(file);
    Ok(ir)
}

/// Unified `.abc` / `.hbc` decode + SSA lift helper over raw module parts,
/// optionally running [`erek_model_rn::recover_metro_modules`] on `.hbc` inputs.
pub(crate) fn lift_module_parts(
    kind: erek_pkg::BytecodeKind,
    bytes: Arc<[u8]>,
    name: &str,
    provenance: &str,
    retain_tail_capacity: bool,
    recover_metro: bool,
    ctx: ExecContext,
) -> Result<erek_ir::Module, CliError> {
    match kind {
        erek_pkg::BytecodeKind::Abc => {
            let opts = erek_abc_lift::LiftOptions {
                retain_tail_capacity,
                parallel: true,
            };
            crate::lift_abc_arc(bytes, name, provenance, &opts, ctx)
        }
        erek_pkg::BytecodeKind::Hbc | erek_pkg::BytecodeKind::HbcDelta => {
            let opts = erek_hbc_lift::LiftOptions {
                retain_tail_capacity: retain_tail_capacity || recover_metro,
                parallel: true,
                ..erek_hbc_lift::LiftOptions::default()
            };
            let mut ir = lift_hbc_arc(bytes, name, provenance, opts, ctx)?;
            if recover_metro {
                erek_model_rn::recover_metro_modules(&mut ir);
            }
            Ok(ir)
        }
    }
}

/// Unified owned [`InputModule`] -> [`erek_ir::Module`] lift helper.
pub fn lift_module_owned(
    module: InputModule,
    retain_tail_capacity: bool,
    recover_metro: bool,
    ctx: ExecContext,
) -> Result<erek_ir::Module, CliError> {
    let InputModule {
        name,
        kind,
        abc,
        provenance,
        ..
    } = module;
    lift_module_parts(
        kind,
        abc,
        &name,
        &provenance,
        retain_tail_capacity,
        recover_metro,
        ctx,
    )
}

fn rn_extra_record_keys(record_name: &str, out: &mut Vec<String>) {
    let peeled = erek_model_rn::peel_rn_logical_path(record_name);
    if let Some(sub) = erek_model_rn::extract_rn_package_subpath(peeled) {
        out.push(sub.to_string());
        let stripped = erek_decompile::sugar::strip_known_ext(sub);
        if stripped != sub {
            out.push(stripped.to_string());
        }
        if let Some(idx_stem) = stripped.strip_suffix("/index") {
            out.push(idx_stem.to_string());
        }
        if let Some(collapsed) = erek_model_rn::collapse_rn_package_subpath(sub) {
            let col_stripped = erek_decompile::sugar::strip_known_ext(&collapsed).to_string();
            if let Some(idx_stem) = col_stripped.strip_suffix("/index") {
                out.push(idx_stem.to_string());
            }
            out.push(col_stripped);
            out.push(collapsed);
        }
    }
}

fn rn_internal_bundle_lookup_keys(raw_spec: &str) -> Option<Vec<String>> {
    if erek_model_rn::is_rn_external_sdk(raw_spec) {
        return None;
    }
    let peeled = erek_model_rn::peel_rn_logical_path(raw_spec);
    if peeled.is_empty() {
        return None;
    }
    let stripped = erek_decompile::sugar::strip_known_ext(peeled);
    let mut out = vec![peeled.to_string()];
    if stripped != peeled {
        out.push(stripped.to_string());
    }
    out.push(format!("{stripped}/index"));
    Some(out)
}

/// React Native / Metro [`SplitPathPolicy`] for `erek decompile --split-modules`.
pub const RN_SPLIT_POLICY: SplitPathPolicy = SplitPathPolicy {
    strip_descriptor: erek_model_rn::strip_rn_descriptor,
    is_external_sdk: erek_model_rn::is_rn_external_sdk,
    peel_logical_path: erek_model_rn::peel_rn_logical_path,
    extra_record_keys: rn_extra_record_keys,
    internal_bundle_lookup_keys: rn_internal_bundle_lookup_keys,
};
