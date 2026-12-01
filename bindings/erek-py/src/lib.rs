//! Python (`PyO3` `abi3-py39`) bindings for **EREK** (**E**CMAScript **R**everse
//! **E**ngineering **K**it).

use ::erek::{PayloadFormat, abc_isa, classify_payload as rust_classify, pkg};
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
    let archive =
        pkg::ZipArchive::open(data).map_err(|e| PyValueError::new_err(e.to_string()))?;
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
    let modules =
        pkg::abc_modules(data).map_err(|e| PyValueError::new_err(e.to_string()))?;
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

/// Native Rust extension module for `erek`.
#[pymodule]
fn erek(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add("__version__", "0.1.0a1")?;
    m.add_function(wrap_pyfunction!(classify_payload, m)?)?;
    m.add_function(wrap_pyfunction!(inspect_zip_entries, m)?)?;
    m.add_function(wrap_pyfunction!(extract_abc_modules, m)?)?;
    m.add_function(wrap_pyfunction!(decode_abc_bytecode, m)?)?;
    Ok(())
}
