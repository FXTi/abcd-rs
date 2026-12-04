//! Python (`PyO3` `abi3-py39`) bindings for **EREK** (**E**CMAScript **R**everse
//! **E**ngineering **K**it).

use ::erek::{PayloadFormat, abc_isa, classify_payload as rust_classify, hbc_isa, pkg};
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use pyo3::types::{PyBytes, PyDict, PyList};

/// Classify a raw byte buffer by its leading wire magic bytes (`abc`, `hbc`,
/// `hbc_delta`, `zip`, or `unknown`).
#[pyfunction]
fn classify_payload<'py>(py: Python<'py>, data: &[u8]) -> PyResult<Bound<'py, PyDict>> {
    let out = PyDict::new(py);
    match rust_classify(data) {
        PayloadFormat::Abc { version } => {
            out.set_item("kind", "abc")?;
            let ver = version.map(|v| format!("{}.{}.{}.{}", v[0], v[1], v[2], v[3]));
            out.set_item("version", ver)?;
        }
        PayloadFormat::Hbc { version } => {
            out.set_item("kind", "hbc")?;
            out.set_item("version", version)?;
        }
        PayloadFormat::HbcDelta { version } => {
            out.set_item("kind", "hbc_delta")?;
            out.set_item("version", version)?;
        }
        PayloadFormat::ZipArchive => {
            out.set_item("kind", "zip")?;
            out.set_item("version", py.None())?;
        }
        PayloadFormat::Unknown => {
            out.set_item("kind", "unknown")?;
            out.set_item("version", py.None())?;
        }
    }
    Ok(out)
}

/// Inspect a PKZIP-based container (`.hap`, `.hsp`, `.app`, `.hqf`, `.apk`, `.ipa`)
/// and return central-directory entry metadata without writing to disk.
#[pyfunction]
fn inspect_zip_entries<'py>(py: Python<'py>, data: &[u8]) -> PyResult<Bound<'py, PyList>> {
    let archive = pkg::ZipArchive::open(data).map_err(|e| PyValueError::new_err(e.to_string()))?;
    let list = PyList::empty(py);
    for entry in archive.entries() {
        let name: &str = &entry.name;
        let row = PyDict::new(py);
        row.set_item("name", name)?;
        row.set_item("compressed_size", entry.compressed_size)?;
        row.set_item("uncompressed_size", entry.uncompressed_size)?;
        row.set_item("crc32", entry.crc32)?;
        list.append(row)?;
    }
    Ok(list)
}

/// Extract `.abc` bytecode modules and manifest metadata from an OpenHarmony
/// `.hap`, `.hsp`, `.app`, or `.hqf` archive in memory (enforcing IEEE CRC-32
/// and decompression-bomb limits).
#[pyfunction]
fn extract_abc_modules<'py>(py: Python<'py>, data: &[u8]) -> PyResult<Bound<'py, PyList>> {
    let modules = pkg::abc_modules(data).map_err(|e| PyValueError::new_err(e.to_string()))?;
    let list = PyList::empty(py);
    for m in &modules {
        let entry_name: &str = &m.entry_name;
        let row = PyDict::new(py);
        row.set_item("container_path", &m.container_path)?;
        row.set_item("entry_name", entry_name)?;
        row.set_item("data", PyBytes::new(py, m.data.as_slice()))?;
        list.append(row)?;
    }
    Ok(list)
}

/// Decode an ArkCompiler (`.abc`) method bytecode stream into a list of
/// `{"offset": int, "mnemonic": str, "text": str}` dictionaries.
#[pyfunction]
#[pyo3(signature = (code, legacy = false))]
fn decode_abc_bytecode<'py>(
    py: Python<'py>,
    code: &[u8],
    legacy: bool,
) -> PyResult<Bound<'py, PyList>> {
    let decoded = if legacy {
        abc_isa::decode_legacy(code)
    } else {
        abc_isa::decode(code)
    }
    .map_err(|e| PyValueError::new_err(e.to_string()))?;

    let list = PyList::empty(py);
    for (op, offset) in &decoded {
        let text = op.to_string();
        let mnemonic = text.split_whitespace().next().unwrap_or("");
        let row = PyDict::new(py);
        row.set_item("offset", *offset)?;
        row.set_item("mnemonic", mnemonic)?;
        row.set_item("text", &text)?;
        list.append(row)?;
    }
    Ok(list)
}

/// Extract magic-verified `.abc` and `.hbc` bytecode modules from any supported
/// mobile archive (`.hap`, `.hsp`, `.app`, `.hqf`, `.apk`, `.aab`, `.ipa`, `.zip`,
/// including RNOH hybrid packages) in memory.
#[pyfunction]
fn extract_pkg_modules<'py>(py: Python<'py>, data: &[u8]) -> PyResult<Bound<'py, PyList>> {
    let modules = pkg::pkg_modules(data).map_err(|e| PyValueError::new_err(e.to_string()))?;
    let list = PyList::empty(py);
    for m in &modules {
        let bytecode_kind = match m.kind {
            pkg::BytecodeKind::Abc => "abc",
            pkg::BytecodeKind::Hbc => "hbc",
            pkg::BytecodeKind::HbcDelta => "hbc_delta",
        };
        let container_kind = match m.container_kind {
            pkg::ContainerKind::HarmonyModule => "harmony_module",
            pkg::ContainerKind::HarmonyApp => "harmony_app",
            pkg::ContainerKind::AndroidApk => "android_apk",
            pkg::ContainerKind::AndroidAab => "android_aab",
            pkg::ContainerKind::IosIpa => "ios_ipa",
            pkg::ContainerKind::GenericZip => "generic_zip",
        };
        let row = PyDict::new(py);
        row.set_item("container_path", &m.container_path)?;
        row.set_item("entry_name", &m.entry_name)?;
        row.set_item("bytecode_kind", bytecode_kind)?;
        row.set_item("container_kind", container_kind)?;
        row.set_item("data", PyBytes::new(py, m.data.as_slice()))?;
        list.append(row)?;
    }
    Ok(list)
}

/// Decode a Meta Hermes (`.hbc` `v84`–`v99`) function bytecode stream into a list
/// of `{"offset": int, "byte_len": int, "mnemonic": str, "op": str}` dictionaries.
#[pyfunction]
#[pyo3(signature = (code, jump_tables = None, base_align_mod4 = 0, version = 96))]
fn decode_hbc_bytecode<'py>(
    py: Python<'py>,
    code: &[u8],
    jump_tables: Option<&[u8]>,
    base_align_mod4: u8,
    version: u32,
) -> PyResult<Bound<'py, PyList>> {
    let ver = hbc_isa::HbcVersion::from_u32(version).ok_or_else(|| {
        PyValueError::new_err(format!(
            "unsupported Hermes bytecode version {version} (expected 84, 85, 89, 90, 94, 96, 98, or 99)"
        ))
    })?;
    let slice = hbc_isa::CodeSlice::new(code, jump_tables.unwrap_or(&[]), base_align_mod4);
    let decoded = hbc_isa::decode(ver, slice).map_err(|e| PyValueError::new_err(e.to_string()))?;

    let list = PyList::empty(py);
    for inst in &decoded {
        let row = PyDict::new(py);
        row.set_item("offset", inst.byte_offset)?;
        row.set_item("byte_len", inst.byte_len)?;
        row.set_item("mnemonic", inst.raw_mnemonic.name())?;
        row.set_item("op", format!("{:?}", inst.op))?;
        list.append(row)?;
    }
    Ok(list)
}

/// Native Rust extension module for `erek`.
#[pymodule]
fn erek(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add("__version__", "0.1.0a1")?;
    m.add_function(wrap_pyfunction!(classify_payload, m)?)?;
    m.add_function(wrap_pyfunction!(inspect_zip_entries, m)?)?;
    m.add_function(wrap_pyfunction!(extract_abc_modules, m)?)?;
    m.add_function(wrap_pyfunction!(extract_pkg_modules, m)?)?;
    m.add_function(wrap_pyfunction!(decode_abc_bytecode, m)?)?;
    m.add_function(wrap_pyfunction!(decode_hbc_bytecode, m)?)?;
    Ok(())
}
