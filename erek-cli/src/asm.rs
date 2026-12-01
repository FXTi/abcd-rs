//! `erek asm` — assemble pandasm `.pa` text into an `.abc` file
//! (the round-trip direction of `erek dis`; design/cli.md §2, design/decisions.md ADR-11).
//!
//! Input is a pandasm TEXT file (the container/abc input layer does not
//! apply). The parser (`erek_abc_file::pandasm::parse_file*`) is the one the
//! corpus round-trip gates exercise; a `.pa` carries no format version, so
//! `--version` overrides the default (`parse_file`'s
//! [`erek_abc_file::pandasm::DEFAULT_VERSION`], matching upstream ark_asm
//! always writing the current version).
//!
//! A writer command: `--check` re-decodes the emitted bytes (full
//! structural + per-method instruction decode) before they leave the
//! process, so a parser/encoder bug surfaces as a tool error (exit 2)
//! instead of a corrupt file on disk.

use std::path::{Path, PathBuf};

use crate::CliError;

/// Assemble one pandasm text into `.abc` bytes.
pub fn assemble(
    pa: &[u8],
    source_name: &str,
    version: Option<erek_abc_file::Version>,
    check: bool,
) -> Result<Vec<u8>, CliError> {
    let file = match version {
        Some(v) => erek_abc_file::pandasm::parse_file_with_version(pa, v),
        None => erek_abc_file::pandasm::parse_file(pa),
    }
    .map_err(|e| CliError::User(format!("{source_name}: parse failed: {e}")))?;
    let abc = erek_abc_file::encode(&file).map_err(|e| match e {
        erek_abc_file::Error::UnsupportedOutputVersion(_) => {
            CliError::User(format!("{source_name}: encode failed: {e}"))
        }
        other => CliError::Tool(format!("{source_name}: encode failed: {other}")),
    })?;
    if check {
        erek_abc_file::decode(&abc).map_err(|e| {
            CliError::Tool(format!(
                "{source_name}: --check failed: emitted bytes do not re-decode: {e}"
            ))
        })?;
    }
    Ok(abc)
}

/// Run the command: read `input`, write the assembled bytes.
pub fn run_asm(
    input: &Path,
    output: Option<&PathBuf>,
    version: Option<erek_abc_file::Version>,
    check: bool,
) -> Result<(), CliError> {
    let pa = std::fs::read(input)
        .map_err(|e| CliError::User(format!("cannot read {}: {e}", input.display())))?;
    let abc = assemble(&pa, &input.display().to_string(), version, check)?;
    match output {
        Some(path) => {
            std::fs::write(path, &abc)
                .map_err(|e| CliError::Tool(format!("cannot write {}: {e}", path.display())))?;
            crate::write_stdout_fmt_line(format_args!(
                "{} bytes -> {}",
                abc.len(),
                path.display()
            ))?;
        }
        None => {
            crate::write_stdout_bytes(&abc)?;
        }
    }
    Ok(())
}
