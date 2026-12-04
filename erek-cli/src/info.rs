//! `erek info` — readelf-style summary of an `.abc` or `.hbc` file.
//!
//! The report shows header metadata and entity counts matching the decoded
//! [`erek_abc_file::File`] or [`erek_hbc_file::HbcFile`] model via
//! [`erek_abc_file::inspect_summary`] / [`erek_hbc_file::inspect_summary`] —
//! nothing is invented. `--verify` verifies checksums/SHA-1 footers, debug
//! metadata, and every method/function body's instruction and try-block
//! stream, binding the verdict to the process exit code (0 pass, 2 fail).

use erek_abc_file::{FileSummary, FileType, VerifySummary};
use serde::Serialize;

use crate::CliError;
use crate::input::InputModule;

/// Machine-readable per-module report (serialized by `--json`).
#[derive(Clone, Debug, Serialize)]
pub struct InfoReport {
    /// Module name (container provenance or file stem).
    pub module: String,
    /// Where the bytes came from.
    pub provenance: String,
    /// Input bytecode payload size in bytes.
    pub input_bytes: usize,
    /// File-format version (`major.minor.patch.build` for `.abc`, `hbc-v<N>` for `.hbc`).
    pub format_version: String,
    /// `static` / `dynamic` / `invalid` (`.abc` header) or `hermes` (`.hbc`).
    pub file_type: String,
    /// `.abc` header checksum field (`0` on `.hbc`; see [`HbcCounts::footer_sha1`]).
    pub checksum: u32,
    /// Header-declared `.abc` file size, or fixed `BytecodeFileHeader` size (`128`) on `.hbc`.
    pub header_size: u32,
    /// Counts over the decoded model.
    pub counts: Counts,
    /// Present only under `--verify`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub verify: Option<VerifyReport>,
}

/// Entity counts of the decoded file.
#[derive(Clone, Debug, Serialize)]
pub struct Counts {
    /// Interned strings.
    pub strings: usize,
    /// Class records (including external references).
    pub classes: usize,
    /// Classes external to this file (descriptors only).
    pub external_classes: usize,
    /// Methods across all classes.
    pub methods: usize,
    /// Methods carrying a bytecode body.
    pub methods_with_body: usize,
    /// Fields across all classes.
    pub fields: usize,
    /// `.abc` literal arrays, including nested ones recovered at decode (`0` on `.hbc`).
    pub literal_arrays: usize,
    /// `.abc` entity-index entries (`0` on `.hbc`).
    pub entity_index_entries: usize,
    /// Methods with debug info (or `1` when an `.hbc` container carries `DebugInfo`).
    pub debug_infos: usize,
    /// Strings with lossy MUTF-8 forms preserved verbatim (lone surrogates).
    pub lossy_strings: usize,
    /// Hermes-specific table counts and SHA-1 footer digest (present on `.hbc` inputs).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub hbc: Option<HbcCounts>,
}

/// Hermes-specific container counts and SHA-1 footer digest (`erek info` on `.hbc`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HbcCounts {
    /// Compiled `RegExp` table entries (`regExpCount`).
    pub reg_exps: usize,
    /// `BigInt` table entries (`bigIntCount`, `0` in `v84`/`v85`).
    pub bigints: usize,
    /// CommonJS module table entries (`cjsModuleCount`).
    pub cjs_modules: usize,
    /// Function source table entries (`functionSourceCount`).
    pub function_sources: usize,
    /// Sniffed Hermes `v98` sub-variant (`"early"` or `"release"`), omitted on other versions.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub v98_variant: Option<&'static str>,
    /// Hermes V1 (`v98`–`v99`) object shape table entries (`objShapeTableCount`; `0` in `v84`–`v96`).
    pub obj_shape_tables: usize,
    /// Hermes V1 (`v98` Release / `v99`) `StringSwitchImm` table count (`numStringSwitchImms`; `0` otherwise).
    pub string_switch_imms: usize,
    /// 20-byte `BytecodeFileFooter` SHA-1 digest as 40 lowercase hex characters.
    pub footer_sha1: String,
}

/// Explicit verification verdict (`--verify`).
#[derive(Clone, Debug, Serialize)]
pub struct VerifyReport {
    /// Methods whose bytecode stream was fully decoded.
    pub methods_checked: usize,
    /// Total instructions decoded across all method bodies.
    pub instructions_decoded: usize,
    /// Always `"ok"` — a failed verification never produces a report,
    /// it is the command's error exit (code 2).
    pub verdict: &'static str,
}

/// Inspect one module and build its report. With `verify`, full streaming
/// bytecode and debug-info verification runs and any failure is reported as a
/// tool error (exit code 2 either way).
pub fn report(module: &InputModule, verify: bool) -> Result<InfoReport, CliError> {
    match module.kind {
        erek_pkg::BytecodeKind::Abc => {
            let summary: FileSummary = erek_abc_file::inspect_summary(&module.abc, verify)
                .map_err(|e| {
                    CliError::Tool(format!(
                        "failed to decode {} ({}): {e}",
                        module.name, module.provenance
                    ))
                })?;
            Ok(build_report(
                &module.name,
                &module.provenance,
                module.abc.len(),
                summary,
            ))
        }
        erek_pkg::BytecodeKind::Hbc | erek_pkg::BytecodeKind::HbcDelta => {
            report_hbc(&module.name, &module.provenance, &module.abc, verify)
        }
    }
}

/// Inspect a Meta Hermes `.hbc` byte buffer (`v84`–`v99`) and build its [`InfoReport`].
pub fn report_hbc(
    name: &str,
    provenance: &str,
    bytes: &[u8],
    verify: bool,
) -> Result<InfoReport, CliError> {
    if erek_pkg::detect_bytecode_kind(bytes) == Some(erek_pkg::BytecodeKind::HbcDelta) {
        return Err(CliError::Tool(format!(
            "failed to decode {name} ({provenance}): delta-form Hermes bytecode (~HBC_MAGIC) requires base bundle reconstruction"
        )));
    }
    let summary = erek_hbc_file::inspect_summary(bytes)
        .map_err(|e| CliError::Tool(format!("failed to decode {name} ({provenance}): {e}")))?;
    let verify_report = if verify {
        let file = erek_hbc_file::HbcFile::decode(bytes)
            .map_err(|e| CliError::Tool(format!("failed to decode {name} ({provenance}): {e}")))?;
        let methods_checked = file.functions.len();
        let instructions_decoded = file.functions.iter().map(|f| f.instructions.len()).sum();
        Some(VerifyReport {
            methods_checked,
            instructions_decoded,
            verdict: "ok",
        })
    } else {
        None
    };

    let hdr = &summary.header;

    Ok(InfoReport {
        module: name.to_string(),
        provenance: provenance.to_string(),
        input_bytes: bytes.len(),
        format_version: format!("hbc-v{}", hdr.version.as_u32()),
        file_type: "hermes".to_string(),
        checksum: 0,
        header_size: erek_hbc_file::HEADER_SIZE as u32,
        counts: Counts {
            strings: hdr.string_count as usize,
            classes: 1 + hdr.cjs_module_count as usize,
            external_classes: 0,
            methods: hdr.function_count as usize,
            methods_with_body: hdr.function_count as usize,
            fields: 0,
            literal_arrays: 0,
            entity_index_entries: 0,
            debug_infos: usize::from(hdr.debug_info_offset != 0),
            lossy_strings: 0,
            hbc: Some(HbcCounts {
                reg_exps: hdr.regexp_count as usize,
                bigints: hdr.bigint_count as usize,
                cjs_modules: hdr.cjs_module_count as usize,
                function_sources: hdr.function_source_count as usize,
                v98_variant: hdr.v98_variant.map(|v| match v {
                    erek_hbc_file::V98Variant::Early => "early",
                    erek_hbc_file::V98Variant::Release => "release",
                }),
                obj_shape_tables: hdr.obj_shape_table_count as usize,
                string_switch_imms: hdr.num_string_switch_imms as usize,
                footer_sha1: crate::hbc_bridge::hex_lower_20(&summary.footer_hash),
            }),
        },
        verify: verify_report,
    })
}

/// Zero-copy twin of [`report`] over an `.abc` buffer whose trailing 16 bytes
/// are `[0u8; 16]` (`logical_len = padded_abc.len() - 16`), delegating to
/// [`erek_abc_file::inspect_summary_zeropadded`].
pub fn report_zeropadded(
    name: &str,
    provenance: &str,
    padded_abc: &[u8],
    verify: bool,
) -> Result<InfoReport, CliError> {
    let summary: FileSummary = erek_abc_file::inspect_summary_zeropadded(padded_abc, verify)
        .map_err(|e| CliError::Tool(format!("failed to decode {name} ({provenance}): {e}")))?;
    Ok(build_report(
        name,
        provenance,
        padded_abc.len().saturating_sub(16),
        summary,
    ))
}

fn build_report(
    name: &str,
    provenance: &str,
    input_bytes: usize,
    summary: FileSummary,
) -> InfoReport {
    let verify_report = summary.verify.map(
        |VerifySummary {
             methods_checked,
             instructions_decoded,
         }| VerifyReport {
            methods_checked,
            instructions_decoded,
            verdict: "ok",
        },
    );

    let file_type = match summary.file_type {
        FileType::Static => "static",
        FileType::Dynamic => "dynamic",
        FileType::Invalid => "invalid",
    };

    InfoReport {
        module: name.to_string(),
        provenance: provenance.to_string(),
        input_bytes,
        format_version: summary.version.to_string(),
        file_type: file_type.to_string(),
        checksum: summary.checksum,
        header_size: summary.size,
        counts: Counts {
            strings: summary.strings,
            classes: summary.classes,
            external_classes: summary.external_classes,
            methods: summary.methods,
            methods_with_body: summary.methods_with_body,
            fields: summary.fields,
            literal_arrays: summary.literal_arrays,
            entity_index_entries: summary.entity_index_entries,
            debug_infos: summary.debug_infos,
            lossy_strings: summary.lossy_strings,
            hbc: None,
        },
        verify: verify_report,
    }
}

/// Human-readable rendering of one report (goes to stdout).
pub fn render_text(report: &InfoReport) -> String {
    let c = &report.counts;
    let mut out = if let Some(hbc) = &c.hbc {
        let mut s = format!(
            "module:          {} ({})\n\
             input bytes:     {}\n\
             format version:  {}\n\
             file type:       {}\n\
             header size:     {}\n\
             strings:         {}\n\
             classes:         {} ({} external)\n\
             methods:         {} ({} with body)\n\
             fields:          {}\n\
             debug infos:     {}\n\
             lossy strings:   {}\n\
             hbc regexps:     {}\n\
             hbc bigints:     {}\n\
             hbc cjs modules: {}\n\
             hbc fn sources:  {}\n",
            report.module,
            report.provenance,
            report.input_bytes,
            report.format_version,
            report.file_type,
            report.header_size,
            c.strings,
            c.classes,
            c.external_classes,
            c.methods,
            c.methods_with_body,
            c.fields,
            c.debug_infos,
            c.lossy_strings,
            hbc.reg_exps,
            hbc.bigints,
            hbc.cjs_modules,
            hbc.function_sources,
        );
        if let Some(variant) = hbc.v98_variant {
            s.push_str(&format!("hbc v98 variant: {variant}\n"));
        }
        if hbc.obj_shape_tables > 0 {
            s.push_str(&format!("hbc shapes:      {}\n", hbc.obj_shape_tables));
        }
        if hbc.string_switch_imms > 0 {
            s.push_str(&format!("hbc str switch:  {}\n", hbc.string_switch_imms));
        }
        s.push_str(&format!("footer sha1:     {}\n", hbc.footer_sha1));
        s
    } else {
        format!(
            "module:          {} ({})\n\
             input bytes:     {}\n\
             format version:  {}\n\
             file type:       {}\n\
             checksum:        {:#010x}\n\
             header size:     {}\n\
             strings:         {}\n\
             classes:         {} ({} external)\n\
             methods:         {} ({} with body)\n\
             fields:          {}\n\
             literal arrays:  {}\n\
             entity index:    {} entries\n\
             debug infos:     {}\n\
             lossy strings:   {}\n",
            report.module,
            report.provenance,
            report.input_bytes,
            report.format_version,
            report.file_type,
            report.checksum,
            report.header_size,
            c.strings,
            c.classes,
            c.external_classes,
            c.methods,
            c.methods_with_body,
            c.fields,
            c.literal_arrays,
            c.entity_index_entries,
            c.debug_infos,
            c.lossy_strings,
        )
    };
    if let Some(v) = &report.verify {
        out.push_str(&format!(
            "verify:          {} ({} methods, {} instructions decoded)\n",
            v.verdict, v.methods_checked, v.instructions_decoded
        ));
    }
    out
}

/// Render reports per `--json`: a single module yields one object,
/// several modules yield an array.
pub fn render(reports: &[InfoReport], json: bool) -> Result<String, CliError> {
    if json {
        let value = if reports.len() == 1 {
            serde_json::to_value(&reports[0])
        } else {
            serde_json::to_value(reports)
        }
        .map_err(|e| CliError::Tool(format!("failed to serialize report: {e}")))?;
        serde_json::to_string_pretty(&value)
            .map_err(|e| CliError::Tool(format!("failed to serialize report: {e}")))
    } else {
        Ok(reports
            .iter()
            .map(render_text)
            .collect::<Vec<_>>()
            .join("\n"))
    }
}
