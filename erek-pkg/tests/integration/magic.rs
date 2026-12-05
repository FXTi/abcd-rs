//! Integration tests for magic-byte payload sniffing (`BytecodeKind`,
//! `PayloadKind`, `detect_bytecode_kind`, `classify_payload`,
//! `peek_hbc_version`, and `peek_abc_version`).

use crate::common::{ZipEntry, build_zip, hermes_hbc_payload, panda_abc_payload};
use erek_pkg::{
    BytecodeKind, HBC_DELTA_MAGIC_U64, HBC_MAGIC_U64, PANDA_MAGIC, PayloadKind,
    ZIP_EMPTY_EOCD_MAGIC, ZIP_LOCAL_MAGIC, ZIP_SPANNED_MAGIC, classify_payload,
    detect_bytecode_kind, peek_abc_version, peek_hbc_version,
};

#[test]
fn magic_constants_and_bytecode_kind_predicates() {
    assert_eq!(&PANDA_MAGIC, b"PANDA\x00\x00\x00");
    assert_eq!(
        HBC_MAGIC_U64.to_le_bytes(),
        [0xC6, 0x1F, 0xBC, 0x03, 0xC1, 0x03, 0x19, 0x1F]
    );
    assert_eq!(HBC_DELTA_MAGIC_U64, !HBC_MAGIC_U64);
    assert_eq!(HBC_DELTA_MAGIC_U64, 0xE0E6_FC3E_FC43_E039);
    assert_eq!(
        HBC_DELTA_MAGIC_U64.to_le_bytes(),
        [0x39, 0xE0, 0x43, 0xFC, 0x3E, 0xFC, 0xE6, 0xE0]
    );
    assert_eq!(&ZIP_LOCAL_MAGIC, b"PK\x03\x04");
    assert_eq!(&ZIP_EMPTY_EOCD_MAGIC, b"PK\x05\x06");
    assert_eq!(&ZIP_SPANNED_MAGIC, b"PK\x07\x08");

    assert!(BytecodeKind::Abc.is_abc());
    assert!(!BytecodeKind::Abc.is_hbc());

    assert!(BytecodeKind::Hbc.is_hbc());
    assert!(!BytecodeKind::Hbc.is_abc());

    assert!(BytecodeKind::HbcDelta.is_hbc());
    assert!(!BytecodeKind::HbcDelta.is_abc());
}

#[test]
fn detect_and_peek_panda_abc_versions_and_truncations() {
    let abc_v12 = panda_abc_payload([12, 0, 6, 0], 0xAA, 44);
    assert_eq!(detect_bytecode_kind(&abc_v12), Some(BytecodeKind::Abc));
    assert_eq!(
        classify_payload(&abc_v12),
        PayloadKind::Bytecode(BytecodeKind::Abc)
    );
    assert_eq!(peek_abc_version(&abc_v12), Some([12, 0, 6, 0]));
    assert_eq!(peek_hbc_version(&abc_v12), None);

    let abc_legacy = panda_abc_payload([0, 0, 0, 2], 0x55, 44);
    assert_eq!(peek_abc_version(&abc_legacy), Some([0, 0, 0, 2]));

    // Slices shorter than 8 bytes never match PANDA_MAGIC.
    for cut in 0..8 {
        assert_eq!(detect_bytecode_kind(&abc_v12[..cut]), None);
        assert_eq!(classify_payload(&abc_v12[..cut]), PayloadKind::Unknown);
        assert_eq!(peek_abc_version(&abc_v12[..cut]), None);
    }

    // 8..16 bytes: magic is recognized as Abc, but version requires >= 16 bytes.
    for cut in 8..16 {
        assert_eq!(
            detect_bytecode_kind(&abc_v12[..cut]),
            Some(BytecodeKind::Abc)
        );
        assert_eq!(peek_abc_version(&abc_v12[..cut]), None);
    }
    assert_eq!(peek_abc_version(&abc_v12[..16]), Some([12, 0, 6, 0]));

    // Near-miss `"PANDA\0fa"` (missing trailing two NULs) is rejected.
    assert_eq!(detect_bytecode_kind(b"PANDA\x00fake-abc"), None);
}

#[test]
fn detect_and_peek_hermes_hbc_and_delta_versions() {
    for version in [84u32, 90, 96, 99] {
        let hbc = hermes_hbc_payload(version, false, 0x11, 116);
        assert_eq!(detect_bytecode_kind(&hbc), Some(BytecodeKind::Hbc));
        assert_eq!(
            classify_payload(&hbc),
            PayloadKind::Bytecode(BytecodeKind::Hbc)
        );
        assert_eq!(peek_hbc_version(&hbc), Some(version));
        assert_eq!(peek_abc_version(&hbc), None);

        let delta = hermes_hbc_payload(version, true, 0x22, 116);
        assert_eq!(detect_bytecode_kind(&delta), Some(BytecodeKind::HbcDelta));
        assert_eq!(
            classify_payload(&delta),
            PayloadKind::Bytecode(BytecodeKind::HbcDelta)
        );
        assert_eq!(peek_hbc_version(&delta), Some(version));
        assert_eq!(peek_abc_version(&delta), None);
    }

    let hbc_96 = hermes_hbc_payload(96, false, 0, 32);
    for cut in 0..8 {
        assert_eq!(detect_bytecode_kind(&hbc_96[..cut]), None);
        assert_eq!(peek_hbc_version(&hbc_96[..cut]), None);
    }
    for cut in 8..12 {
        assert_eq!(
            detect_bytecode_kind(&hbc_96[..cut]),
            Some(BytecodeKind::Hbc)
        );
        assert_eq!(peek_hbc_version(&hbc_96[..cut]), None);
    }
    assert_eq!(peek_hbc_version(&hbc_96[..12]), Some(96));
}

#[test]
fn classify_payload_distinguishes_zip_plain_js_and_short_slices() {
    let non_empty_zip = build_zip(&[ZipEntry::stored("a.txt", b"hello")]).bytes;
    let empty_zip = build_zip(&[]).bytes;
    assert_eq!(classify_payload(&non_empty_zip), PayloadKind::Zip);
    assert_eq!(classify_payload(&empty_zip), PayloadKind::Zip);
    assert_eq!(classify_payload(&ZIP_SPANNED_MAGIC), PayloadKind::Zip);
    assert_eq!(
        classify_payload(b"PK\x07\x08spanned-archive-prefix"),
        PayloadKind::Zip
    );
    assert_eq!(detect_bytecode_kind(&non_empty_zip), None);
    assert_eq!(detect_bytecode_kind(&empty_zip), None);
    assert_eq!(detect_bytecode_kind(&ZIP_SPANNED_MAGIC), None);

    let plain_inputs: &[&[u8]] = &[
        b"",
        b"P",
        b"PK",
        b"PK\x03",
        b"PK\x07",
        b"PANDA\x00\x00",
        b"var __BUNDLE_START_TIME__=this.nativePerformanceNow?nativePerformanceNow():Date.now();",
        b"(function(global){'use strict'; __d(function(g,r,i,a,m,e,d){});})(this);",
        b"\xEF\xBB\xBF\"use strict\"; console.log('metro debug bundle');",
        br#"{"module":{"name":"entry","type":"entry"}}"#,
        b"\x7fELF\x02\x01\x01\x00\x00\x00\x00\x00\x00\x00\x00\x00",
        b"\xCF\xFA\xED\xFE\x0C\x00\x00\x01\x00\x00\x00\x00\x02\x00\x00\x00",
    ];
    for &raw in plain_inputs {
        assert_eq!(detect_bytecode_kind(raw), None);
        assert_eq!(classify_payload(raw), PayloadKind::Unknown);
        assert_eq!(peek_hbc_version(raw), None);
        assert_eq!(peek_abc_version(raw), None);
    }
}
