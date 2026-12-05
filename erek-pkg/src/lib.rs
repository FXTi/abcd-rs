//! Pure-Rust, in-memory unpacker and magic-byte payload sniffer for
//! multi-platform application containers:
//!
//! - **OpenHarmony / HarmonyOS** (`.hap`, `.hsp`, `.hqf`, `.app`, including
//!   RNOH hybrid packages carrying `ets/modules.abc` + `resources/rawfile/*`)
//! - **Android** (`.apk`, `.aab`)
//! - **iOS** (`.ipa`)
//! - **Generic ZIP archives** (`.zip`)
//!
//! # Design rules
//!
//! - **Total on arbitrary bytes.** Every index computation goes through
//!   checked slice access and bounded iterative walks; archive opening,
//!   manifest scanning, and payload classification never panic or recurse on
//!   hostile input.
//! - **Magic-byte truth (`ADR-26` §3).** [`pkg_modules`],
//!   [`detect_bytecode_kind`], and [`classify_payload`] classify `.abc`
//!   ([`PANDA_MAGIC`]) vs. `.hbc` ([`HBC_MAGIC_U64`] / [`HBC_DELTA_MAGIC_U64`])
//!   strictly from header magic bytes rather than trusting `.bundle`, `.js`,
//!   `.jsbundle`, `.hbc`, or `.abc` extensions.
//! - **In-memory only.** Entry names are lookup keys, never filesystem paths,
//!   so no Zip Slip machinery is needed inside the unpacker.
//! - **Zero-copy where possible, shared `Arc<[u8]>` when owned.** Valid UTF-8
//!   central-directory names borrow directly into the input buffer
//!   (`Cow::Borrowed`), top-level `STORED` entries are returned as borrowed
//!   slices (`EntryData::Borrowed`), and inflated or nested payloads use
//!   `EntryData::Owned(Arc<[u8]>)` so container-level manifests are shared in
//!   `O(1)` across multi-module containers.
//! - **Mandatory IEEE CRC-32 & decompression-bomb guards.** Every entry read
//!   verifies its IEEE 802.3 CRC-32 checksum against the central directory and
//!   enforces configurable [`Limits`] alongside the RFC 1951 `1032×` DEFLATE
//!   compression-ratio ceiling before allocation.
//!
//! # Quick start
//!
//! ```no_run
//! let bytes: Vec<u8> = std::fs::read("app-release.apk").unwrap();
//! for module in erek_pkg::pkg_modules(&bytes).unwrap() {
//!     println!(
//!         "{} ({:?} in {:?}): {} bytes",
//!         module.entry_name,
//!         module.kind,
//!         module.container_kind,
//!         module.data.as_slice().len(),
//!     );
//! }
//! ```

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![cfg_attr(not(test), deny(clippy::unwrap_used))]

mod container;
mod error;
mod magic;
mod manifest;
mod pkg;
mod writer;
mod zip;

pub use container::{
    AbcModule, CONFIG_JSON, Container, MAX_CONTAINER_DEPTH, MODULE_ABC, MODULE_JSON,
    ModulePartition, PATCH_JSON, abc_modules, abc_modules_with_limits, partition_modules,
    unpack_and_partition,
};
pub use error::Error;
pub use magic::{
    BytecodeKind, HBC_DELTA_MAGIC_U64, HBC_MAGIC_U64, PANDA_MAGIC, PayloadKind,
    ZIP_EMPTY_EOCD_MAGIC, ZIP_LOCAL_MAGIC, ZIP_SPANNED_MAGIC, classify_payload,
    detect_bytecode_kind, peek_abc_version, peek_hbc_version,
};
pub use manifest::{ManifestSummary, parse_manifest_summary};
pub use pkg::{ContainerKind, PkgModule, pkg_modules, pkg_modules_with_limits};
pub use writer::StoredZipBuilder;
pub use zip::{
    Compression, EntryData, EntryMeta, Limits, METHOD_DEFLATE, METHOD_STORED, ZipArchive,
    crc32_ieee,
};
