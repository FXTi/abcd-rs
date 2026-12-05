//! **EREK** (**E**CMAScript **R**everse **E**ngineering **K**it) — unified
//! pure-Rust foundation for mobile ECMAScript / TypeScript / ArkTS bytecode
//! inspection, SSA intermediate representation, static taint analysis, and
//! decompilation.
//!
//! This top-level facade crate re-exports the 100% Safe Rust foundational
//! layers of the EREK workspace alongside zero-copy magic-byte payload
//! classification:
//!
//! - [`pkg`] (`erek-pkg`) — hardened in-memory PKZIP / `.hap` / `.hsp` / `.app` /
//!   `.apk` / `.aab` / `.ipa` container unpacker, stored ZIP builder, and module partitioner.
//! - [`abc`] / [`abc_isa`] (`erek-abc`) — pure Safe Rust ArkCompiler (`.abc`) container
//!   reader/writer, `.pa` `pandasm` layer, and `isa` (`0.0.0.2` and `9.0.0.0`–`24.0.0.0`)
//!   bytecode decoder, Fenwick branch-relaxing encoder, and entity relocator.
//! - [`hbc`] / [`hbc_isa`] (`erek-hbc`) — pure Safe Rust Meta Hermes (`.hbc` `v84`–`v99`)
//!   container reader, `v99` `HbcBuilder`, `.hasm` disassembler, and `isa` bytecode/switch codec.
//! - [`ir`] (`erek-ir`) — self-contained SSA intermediate representation, Semi-NCA
//!   dominators, `ssa_build`, `regalloc`, two-tier JS `Effects`, and SSA verifier.

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![cfg_attr(not(test), deny(clippy::unwrap_used))]

pub use erek_abc as abc;
pub use erek_abc::isa as abc_isa;
pub use erek_hbc as hbc;
pub use erek_hbc::isa as hbc_isa;
pub use erek_ir as ir;
pub use erek_pkg as pkg;

/// Magic header bytes of an OpenHarmony / Panda `.abc` container (`"PANDA\0\0\0"`).
pub const ABC_MAGIC: [u8; 8] = pkg::PANDA_MAGIC;

/// Little-endian 64-bit magic value of an execution-form Meta Hermes `.hbc` bundle.
pub const HBC_MAGIC: u64 = pkg::HBC_MAGIC_U64;

/// Little-endian 64-bit magic value of a delta-form Meta Hermes `.hbc` bundle (`!HBC_MAGIC`).
pub const HBC_DELTA_MAGIC: u64 = pkg::HBC_DELTA_MAGIC_U64;

/// Detected binary payload or archive format from leading wire magic bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PayloadFormat {
    /// OpenHarmony ArkCompiler `.abc` bytecode container with its 4-byte format version
    /// (when at least 16 header bytes are present: `[8B magic][4B checksum][4B version]`).
    Abc {
        /// Parsed 4-byte `.abc` container format version, if the slice has `>= 16` bytes.
        version: Option<[u8; 4]>,
    },
    /// Execution-form Meta Hermes `.hbc` bytecode bundle with its `u32` `BYTECODE_VERSION`
    /// (when at least 12 header bytes are present: `[8B magic][4B version]`).
    Hbc {
        /// Parsed 32-bit Hermes `BYTECODE_VERSION`, if the slice has `>= 12` bytes.
        version: Option<u32>,
    },
    /// Delta-prepped Meta Hermes `.hbc` bytecode bundle (`~HBC_MAGIC`).
    HbcDelta {
        /// Parsed 32-bit Hermes `BYTECODE_VERSION`, if the slice has `>= 12` bytes.
        version: Option<u32>,
    },
    /// PKZIP application archive (`.hap`, `.hsp`, `.app`, `.hqf`, `.apk`, `.ipa`).
    ZipArchive,
    /// Unrecognized or truncated byte slice.
    Unknown,
}

/// Classify a raw byte slice by its wire magic header without trusting file extensions.
///
/// Real-world mobile bundles frequently ship bytecode under `.bundle` or `.js` filenames
/// (such as `index.android.bundle`, `main.jsbundle`, or `resources/rawfile/bundle.harmony.js`).
/// This function delegates to [`erek_pkg::classify_payload`] and peeks header versions in
/// `O(1)` time with zero heap allocation.
#[must_use]
pub fn classify_payload(bytes: &[u8]) -> PayloadFormat {
    match pkg::classify_payload(bytes) {
        pkg::PayloadKind::Bytecode(pkg::BytecodeKind::Abc) => PayloadFormat::Abc {
            version: pkg::peek_abc_version(bytes),
        },
        pkg::PayloadKind::Bytecode(pkg::BytecodeKind::Hbc) => PayloadFormat::Hbc {
            version: pkg::peek_hbc_version(bytes),
        },
        pkg::PayloadKind::Bytecode(pkg::BytecodeKind::HbcDelta) => PayloadFormat::HbcDelta {
            version: pkg::peek_hbc_version(bytes),
        },
        pkg::PayloadKind::Zip => PayloadFormat::ZipArchive,
        pkg::PayloadKind::Unknown => PayloadFormat::Unknown,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn classifies_abc_header_with_and_without_version() {
        let mut buf = Vec::from(ABC_MAGIC);
        assert_eq!(classify_payload(&buf), PayloadFormat::Abc { version: None });
        buf.extend_from_slice(&[0x11, 0x22, 0x33, 0x44]); // checksum
        buf.extend_from_slice(&[12, 0, 6, 0]); // version 12.0.6.0
        assert_eq!(
            classify_payload(&buf),
            PayloadFormat::Abc {
                version: Some([12, 0, 6, 0])
            }
        );
    }

    #[test]
    fn classifies_hbc_execution_and_delta_headers() {
        let mut hbc = Vec::from(HBC_MAGIC.to_le_bytes());
        assert_eq!(classify_payload(&hbc), PayloadFormat::Hbc { version: None });
        hbc.extend_from_slice(&99u32.to_le_bytes());
        assert_eq!(
            classify_payload(&hbc),
            PayloadFormat::Hbc { version: Some(99) }
        );

        let mut delta = Vec::from(HBC_DELTA_MAGIC.to_le_bytes());
        delta.extend_from_slice(&96u32.to_le_bytes());
        assert_eq!(
            classify_payload(&delta),
            PayloadFormat::HbcDelta { version: Some(96) }
        );
    }

    #[test]
    fn classifies_zip_and_unknown_inputs() {
        assert_eq!(
            classify_payload(b"PK\x03\x04\x14\x00"),
            PayloadFormat::ZipArchive
        );
        assert_eq!(
            classify_payload(b"PK\x05\x06\x00\x00"),
            PayloadFormat::ZipArchive
        );
        assert_eq!(classify_payload(b""), PayloadFormat::Unknown);
        assert_eq!(classify_payload(b"console.log(1);"), PayloadFormat::Unknown);
    }
}
