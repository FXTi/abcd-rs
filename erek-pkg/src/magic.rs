//! Magic-byte payload classification and header version peeking for ArkCompiler
//! (`.abc`), Meta Hermes (`.hbc` / delta `.hbc`), and PKZIP containers.
//!
//! Mobile and hybrid application bundlers routinely store compiled bytecode
//! under misleading source-like extensions (`index.android.bundle`,
//! `main.jsbundle`, `resources/rawfile/bundle.harmony.js`) or pack plain UTF-8
//! JavaScript source under `.bundle` / `.jsbundle` names in debug builds.
//! Classification in `erek-pkg` is therefore driven strictly by header magic
//! bytes, never by filename suffix alone (`ADR-26` §3).

/// 8-byte ArkCompiler Panda `.abc` file header magic (`"PANDA\0\0\0"`).
pub const PANDA_MAGIC: [u8; 8] = *b"PANDA\x00\x00\x00";

/// 64-bit little-endian Meta Hermes `.hbc` header magic
/// (`[0xC6, 0x1F, 0xBC, 0x03, 0xC1, 0x03, 0x19, 0x1F]`).
pub const HBC_MAGIC_U64: u64 = 0x1F19_03C1_03BC_1FC6;

/// 64-bit little-endian Meta Hermes delta-optimizing `.hbc` header magic
/// (`!HBC_MAGIC_U64 == 0xE0E6_FC3E_FC43_E039`, bytes
/// `[0x39, 0xE0, 0x43, 0xFC, 0x3E, 0xFC, 0xE6, 0xE0]`, upstream `DELTA_MAGIC`).
pub const HBC_DELTA_MAGIC_U64: u64 = !HBC_MAGIC_U64;

/// 4-byte PKZIP local file header signature (`"PK\x03\x04"`).
pub const ZIP_LOCAL_MAGIC: [u8; 4] = *b"PK\x03\x04";

/// 4-byte PKZIP empty-archive end-of-central-directory signature (`"PK\x05\x06"`).
pub const ZIP_EMPTY_EOCD_MAGIC: [u8; 4] = *b"PK\x05\x06";

/// 4-byte PKZIP spanned/split archive signature (`"PK\x07\x08"`).
pub const ZIP_SPANNED_MAGIC: [u8; 4] = *b"PK\x07\x08";

/// Magic-verified VM bytecode format carried by a payload or archive entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BytecodeKind {
    /// OpenHarmony / HarmonyOS ArkCompiler Panda `.abc` bytecode (`PANDA\0\0\0`).
    Abc,
    /// Meta Hermes `.hbc` bytecode (`HBC_MAGIC_U64`).
    Hbc,
    /// Meta Hermes delta-optimizing `.hbc` bytecode (`HBC_DELTA_MAGIC_U64`).
    HbcDelta,
}

impl BytecodeKind {
    /// Returns `true` when this payload is ArkCompiler `.abc` bytecode.
    #[must_use]
    pub const fn is_abc(self) -> bool {
        matches!(self, Self::Abc)
    }

    /// Returns `true` when this payload is Hermes `.hbc` bytecode (standard or
    /// delta-optimizing).
    #[must_use]
    pub const fn is_hbc(self) -> bool {
        matches!(self, Self::Hbc | Self::HbcDelta)
    }
}

/// Top-level binary format sniffed from leading magic bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PayloadKind {
    /// Standalone `.abc` or `.hbc` bytecode image.
    Bytecode(BytecodeKind),
    /// PKZIP container archive (`.hap`, `.hsp`, `.hqf`, `.app`, `.apk`, `.aab`,
    /// `.ipa`, or `.zip`).
    Zip,
    /// Any non-bytecode, non-ZIP byte stream (such as plain UTF-8 JavaScript
    /// source bundles, JSON manifests, or short/unrecognized inputs).
    Unknown,
}

/// Sniff the VM bytecode format of `bytes` strictly from its 8-byte header
/// magic.
///
/// Plain UTF-8 JavaScript bundles (`index.android.bundle`, `main.jsbundle`,
/// `bundle.harmony.js`) and slices shorter than 8 bytes return `None`.
#[must_use]
pub fn detect_bytecode_kind(bytes: &[u8]) -> Option<BytecodeKind> {
    let head: [u8; 8] = bytes.get(..8)?.try_into().ok()?;
    if head == PANDA_MAGIC {
        return Some(BytecodeKind::Abc);
    }
    let magic = u64::from_le_bytes(head);
    if magic == HBC_MAGIC_U64 {
        return Some(BytecodeKind::Hbc);
    }
    if magic == HBC_DELTA_MAGIC_U64 {
        return Some(BytecodeKind::HbcDelta);
    }
    None
}

/// Classify raw input `bytes` into a standalone bytecode payload, a PKZIP
/// container, or [`PayloadKind::Unknown`].
#[must_use]
pub fn classify_payload(bytes: &[u8]) -> PayloadKind {
    if let Some(kind) = detect_bytecode_kind(bytes) {
        return PayloadKind::Bytecode(kind);
    }
    if let Some(prefix) = bytes.get(..4)
        && (prefix == ZIP_LOCAL_MAGIC
            || prefix == ZIP_EMPTY_EOCD_MAGIC
            || prefix == ZIP_SPANNED_MAGIC)
    {
        return PayloadKind::Zip;
    }
    PayloadKind::Unknown
}

/// Peek the 32-bit little-endian Hermes bytecode format version at byte offset
/// `8..12` when `bytes` begins with [`HBC_MAGIC_U64`] or
/// [`HBC_DELTA_MAGIC_U64`].
#[must_use]
pub fn peek_hbc_version(bytes: &[u8]) -> Option<u32> {
    if !detect_bytecode_kind(bytes)?.is_hbc() {
        return None;
    }
    let raw: [u8; 4] = bytes.get(8..12)?.try_into().ok()?;
    Some(u32::from_le_bytes(raw))
}

/// Peek the 4-byte Panda `.abc` format version tuple at byte offset `12..16`
/// (immediately following the 8-byte magic and 4-byte Adler-32 checksum) when
/// `bytes` begins with [`PANDA_MAGIC`].
#[must_use]
pub fn peek_abc_version(bytes: &[u8]) -> Option<[u8; 4]> {
    if !detect_bytecode_kind(bytes)?.is_abc() {
        return None;
    }
    bytes.get(12..16)?.try_into().ok()
}

#[cfg(test)]
mod tests {
    use super::{
        BytecodeKind, HBC_DELTA_MAGIC_U64, HBC_MAGIC_U64, PANDA_MAGIC, PayloadKind,
        ZIP_EMPTY_EOCD_MAGIC, ZIP_LOCAL_MAGIC, ZIP_SPANNED_MAGIC, classify_payload,
        detect_bytecode_kind, peek_abc_version, peek_hbc_version,
    };

    #[test]
    fn hbc_magic_constants_match_wire_little_endian_bytes() {
        assert_eq!(
            HBC_MAGIC_U64.to_le_bytes(),
            [0xC6, 0x1F, 0xBC, 0x03, 0xC1, 0x03, 0x19, 0x1F]
        );
        assert_eq!(HBC_DELTA_MAGIC_U64, 0xE0E6_FC3E_FC43_E039);
        assert_eq!(
            HBC_DELTA_MAGIC_U64.to_le_bytes(),
            [0x39, 0xE0, 0x43, 0xFC, 0x3E, 0xFC, 0xE6, 0xE0]
        );
    }

    #[test]
    fn detect_and_peek_roundtrip_minimal_headers() {
        let mut abc = Vec::from(PANDA_MAGIC);
        abc.extend_from_slice(&0x1122_3344u32.to_le_bytes());
        abc.extend_from_slice(&[12, 0, 6, 0]);
        assert_eq!(detect_bytecode_kind(&abc), Some(BytecodeKind::Abc));
        assert!(BytecodeKind::Abc.is_abc());
        assert!(!BytecodeKind::Abc.is_hbc());
        assert_eq!(peek_abc_version(&abc), Some([12, 0, 6, 0]));
        assert_eq!(peek_hbc_version(&abc), None);

        let mut hbc = Vec::from(HBC_MAGIC_U64.to_le_bytes());
        hbc.extend_from_slice(&96u32.to_le_bytes());
        assert_eq!(detect_bytecode_kind(&hbc), Some(BytecodeKind::Hbc));
        assert!(BytecodeKind::Hbc.is_hbc());
        assert!(!BytecodeKind::Hbc.is_abc());
        assert_eq!(peek_hbc_version(&hbc), Some(96));
        assert_eq!(peek_abc_version(&hbc), None);

        assert_eq!(classify_payload(&ZIP_LOCAL_MAGIC), PayloadKind::Zip);
        assert_eq!(classify_payload(&ZIP_EMPTY_EOCD_MAGIC), PayloadKind::Zip);
        assert_eq!(classify_payload(&ZIP_SPANNED_MAGIC), PayloadKind::Zip);
        assert_eq!(
            classify_payload(b"var __BUNDLE_START_TIME__=Date.now();"),
            PayloadKind::Unknown
        );
    }
}
