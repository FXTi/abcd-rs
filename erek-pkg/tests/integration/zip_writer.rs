//! Integration tests for public `crc32_ieee`, `StoredZipBuilder`, and generic
//! multi-VM bytecode container partitioning (`ModulePartition`,
//! `partition_modules`, `unpack_and_partition`).

use std::borrow::Cow;

use crate::common::{
    ZipEntry, build_zip, crc32 as oracle_crc32, hermes_hbc_payload, panda_abc_payload,
};
use erek_pkg::{
    BytecodeKind, Compression, ContainerKind, EntryData, Error, METHOD_DEFLATE, METHOD_STORED,
    MODULE_ABC, ModulePartition, PayloadKind, StoredZipBuilder, ZIP_EMPTY_EOCD_MAGIC, ZipArchive,
    classify_payload, crc32_ieee, partition_modules, pkg_modules, unpack_and_partition,
};

#[test]
fn public_crc32_ieee_matches_standard_iso3309_vectors_and_independent_oracle() {
    assert_eq!(crc32_ieee(b""), 0x0000_0000);
    assert_eq!(crc32_ieee(b"a"), 0xE8B7_BE43);
    assert_eq!(crc32_ieee(b"abc"), 0x3524_41C2);
    assert_eq!(crc32_ieee(b"123456789"), 0xCBF4_3926);

    for len in [0usize, 1, 7, 16, 63, 256, 4099] {
        let sample: Vec<u8> = (0..len).map(|i| ((i * 37 + 11) & 0xFF) as u8).collect();
        assert_eq!(crc32_ieee(&sample), oracle_crc32(&sample));
    }
}

#[test]
fn stored_zip_builder_empty_archive_emits_minimal_eocd_and_opens_cleanly() {
    let builder = StoredZipBuilder::new();
    assert!(builder.is_empty());
    assert_eq!(builder.len(), 0);
    assert_eq!(builder, StoredZipBuilder::default());

    let bytes = builder.finish().expect("finish empty");
    assert_eq!(bytes.len(), 22);
    assert_eq!(&bytes[..4], &ZIP_EMPTY_EOCD_MAGIC);
    assert_eq!(&bytes[4..], &[0u8; 18]);
    assert_eq!(bytes, build_zip(&[]).bytes);
    assert_eq!(
        bytes,
        StoredZipBuilder::with_capacity(0)
            .into_bytes()
            .expect("into_bytes empty")
    );
    assert_eq!(classify_payload(&bytes), PayloadKind::Zip);

    let archive = ZipArchive::open(&bytes).expect("open empty StoredZipBuilder output");
    assert!(archive.is_empty());
    assert_eq!(archive.len(), 0);
    assert_eq!(pkg_modules(&bytes).unwrap_err(), Error::NoBytecodeEntry);
    assert_eq!(
        unpack_and_partition(&bytes).unwrap_err(),
        Error::NoBytecodeEntry
    );
}

#[test]
fn stored_zip_builder_matches_independent_oracle_and_roundtrips_zero_copy_entries() {
    let abc = panda_abc_payload([12, 0, 6, 0], 0x41, 256);
    let hbc = hermes_hbc_payload(99, false, 0x42, 256);
    let manifest = br#"{"module":{"name":"entry","type":"entry"}}"#;

    let mut b1 = StoredZipBuilder::with_capacity(4);
    b1.add_file("module.json", manifest)
        .expect("add module.json")
        .add_file("resources/rawfile/bundle.harmony.js", &hbc)
        .expect("add hbc")
        .add_file(MODULE_ABC, &abc)
        .expect("add abc")
        .add_file("empty.txt", b"")
        .expect("add empty.txt");

    let mut b2 = StoredZipBuilder::new();
    b2.add_file("module.json", manifest).expect("add");
    b2.add_file("resources/rawfile/bundle.harmony.js", &hbc)
        .expect("add");
    b2.add_file(MODULE_ABC, &abc).expect("add");
    b2.add_file("empty.txt", b"").expect("add");

    assert_eq!(b1.len(), 4);
    assert!(!b1.is_empty());
    let zip1 = b1.finish().expect("finish b1");
    let zip2 = b2.into_bytes().expect("into_bytes b2");
    assert_eq!(zip1, zip2, "N20 bit-exact determinism");

    // Cross-verify byte-for-byte against the independent `common::build_zip` oracle.
    let oracle = build_zip(&[
        ZipEntry::stored("module.json", manifest),
        ZipEntry::stored("resources/rawfile/bundle.harmony.js", &hbc),
        ZipEntry::stored(MODULE_ABC, &abc),
        ZipEntry::stored("empty.txt", b""),
    ]);
    assert_eq!(zip1, oracle.bytes);

    let archive = ZipArchive::open(&zip1).expect("open built archive");
    assert_eq!(archive.len(), 4);

    let abc_meta = archive.entry(MODULE_ABC).expect("abc entry");
    assert_eq!(abc_meta.method, METHOD_STORED);
    assert_eq!(abc_meta.crc32, crc32_ieee(&abc));
    let EntryData::Borrowed(borrowed_abc) = archive.read_entry(abc_meta).expect("read abc") else {
        panic!("STORED entry must be zero-copy EntryData::Borrowed");
    };
    assert_eq!(borrowed_abc, abc.as_slice());
    let Compression::Stored { data_offset } = archive.entry_compression(abc_meta).expect("comp")
    else {
        panic!("expected Stored compression");
    };
    assert_eq!(
        &zip1[data_offset as usize..data_offset as usize + abc.len()],
        abc.as_slice()
    );

    assert_eq!(archive.read("empty.txt").expect("empty").as_slice(), b"");
}

#[test]
fn stored_zip_builder_rejects_unsafe_paths_overlong_names_and_zip64_entry_counts() {
    let mut builder = StoredZipBuilder::new();

    for bad_path in [
        "",
        "/abs/path.abc",
        "/",
        "../evil.abc",
        "ets/../evil.abc",
        "ets/..",
        ".",
        "./ets/modules.abc",
        "ets/./modules.abc",
        "ets/.",
        "ets\\modules.abc",
        "a\\b",
        "ets/\0modules.abc",
    ] {
        let err = builder
            .add_file(bad_path, b"payload")
            .expect_err("unsafe archive path must fail");
        assert!(
            matches!(&err, Error::InvalidEntryPath { name, .. } if name == bad_path),
            "unexpected error for {bad_path:?}: {err:?}"
        );
    }
    assert!(
        builder.is_empty(),
        "failed add_file calls must not mutate builder"
    );

    // Valid tricky names (embedded `..` inside non-traversal segments, UTF-8, and exact 65535B boundary).
    let max_valid_name = "x".repeat(usize::from(u16::MAX));
    builder
        .add_file("ets/..not_traversal/file..abc", b"ok1")
        .expect("double-dot inside filename segment is valid")
        .add_file("ets/模块/modules.abc", b"ok2")
        .expect("UTF-8 relative path is valid")
        .add_file(&max_valid_name, b"ok3")
        .expect("65535-byte path fits u16");
    let valid_bytes = builder
        .into_bytes()
        .expect("serialize valid boundary names");
    let valid_archive = ZipArchive::open(&valid_bytes).expect("open 65535-byte name archive");
    assert_eq!(valid_archive.len(), 3);
    assert_eq!(
        valid_archive
            .read(&max_valid_name)
            .expect("read 65535-byte entry")
            .as_slice(),
        b"ok3"
    );

    // > 65535-byte name rejected by both `add_file` and `finish` (via `add_raw_entry`), never truncated.
    let overlong_name = "y".repeat(usize::from(u16::MAX) + 1);
    let mut overlong_builder = StoredZipBuilder::new();
    assert_eq!(
        overlong_builder.add_file(&overlong_name, b"x").unwrap_err(),
        Error::EntryTooLarge {
            name: overlong_name.clone(),
        }
    );
    overlong_builder.add_raw_entry(overlong_name.as_bytes(), METHOD_STORED, 0, 0, b"");
    assert_eq!(
        overlong_builder.finish().unwrap_err(),
        Error::EntryTooLarge {
            name: overlong_name,
        }
    );

    // Entry count boundary: 65,534 (`0xFFFE`) succeeds; >= 65,535 (`0xFFFF` ZIP64 sentinel) returns `Error::Zip64`.
    let mut max_entries = StoredZipBuilder::with_capacity(usize::from(u16::MAX));
    for _ in 0..usize::from(u16::MAX - 1) {
        max_entries.add_raw_entry(b"a", METHOD_STORED, 0, 0, b"");
    }
    let max_ok_bytes = max_entries
        .finish()
        .expect("65,534 entries fits 16-bit PKZIP");
    assert_eq!(
        ZipArchive::open(&max_ok_bytes)
            .expect("open 65,534-entry archive")
            .len(),
        usize::from(u16::MAX - 1)
    );

    max_entries.add_raw_entry(b"a", METHOD_STORED, 0, 0, b"");
    assert_eq!(max_entries.len(), usize::from(u16::MAX));
    assert_eq!(max_entries.finish().unwrap_err(), Error::Zip64);
    assert_eq!(max_entries.into_bytes().unwrap_err(), Error::Zip64);
}

#[test]
fn stored_zip_builder_add_raw_entry_supports_deflate_and_adversarial_negative_cases() {
    let raw_payload = b"PANDA\x00\x00\x00\x11\x22\x33\x44\x0c\x00\x06\x00";
    let deflated = miniz_oxide::deflate::compress_to_vec(raw_payload, 6);

    let mut builder = StoredZipBuilder::new();
    builder
        // Valid DEFLATE entry via raw wire payload.
        .add_raw_entry(
            b"ets/modules.abc",
            METHOD_DEFLATE,
            crc32_ieee(raw_payload),
            raw_payload.len() as u32,
            &deflated,
        )
        // Deliberate CRC-32 mismatch.
        .add_raw_entry(
            b"bad_crc.bin",
            METHOD_STORED,
            0xCAFE_BABE,
            raw_payload.len() as u32,
            raw_payload,
        )
        // Unsupported compression method (BZIP2 = 12).
        .add_raw_entry(
            b"bzip2.bin",
            12,
            crc32_ieee(raw_payload),
            raw_payload.len() as u32,
            raw_payload,
        )
        // STORED size mismatch (`uncompressed_size != payload.len()`).
        .add_raw_entry(
            b"size_mismatch.bin",
            METHOD_STORED,
            crc32_ieee(raw_payload),
            (raw_payload.len() + 8) as u32,
            raw_payload,
        )
        // Non-UTF-8 raw entry name bytes.
        .add_raw_entry(b"non_utf8_\xFF.bin", METHOD_STORED, 0, 0, b"");

    let archive_bytes = builder.into_bytes().expect("serialize raw entries");
    let archive = ZipArchive::open(&archive_bytes).expect("open archive with raw entries");
    assert_eq!(archive.len(), 5);

    assert_eq!(
        archive
            .read("ets/modules.abc")
            .expect("inflate valid raw entry")
            .as_slice(),
        raw_payload
    );
    assert_eq!(
        archive.read("bad_crc.bin"),
        Err(Error::CrcMismatch {
            name: "bad_crc.bin".to_string(),
            expected: 0xCAFE_BABE,
            actual: crc32_ieee(raw_payload),
        })
    );
    assert_eq!(
        archive.read("bzip2.bin"),
        Err(Error::UnsupportedMethod {
            name: "bzip2.bin".to_string(),
            method: 12,
        })
    );
    assert!(matches!(
        archive.read("size_mismatch.bin"),
        Err(Error::BadCentralDirectory(_))
    ));
    let non_utf8_meta = archive.entry_at(4).expect("5th entry");
    assert!(matches!(non_utf8_meta.name, Cow::Owned(_)));
}

#[test]
fn partition_modules_and_unpack_and_partition_classify_single_vm_hybrid_and_delta_containers() {
    // 0. Empty slice -> default partition, not hybrid.
    let empty_part = partition_modules(&[]);
    assert_eq!(empty_part, ModulePartition::default());
    assert!(!empty_part.is_hybrid_abc_hbc());

    let abc0 = panda_abc_payload([12, 0, 6, 0], 0x10, 128);
    let abc1 = panda_abc_payload([12, 0, 6, 0], 0x11, 128);
    let hbc0 = hermes_hbc_payload(96, false, 0x20, 128);
    let delta0 = hermes_hbc_payload(96, true, 0x30, 128);

    // 1. Pure `.abc` `.hap`: `is_hybrid_abc_hbc() == false`.
    let mut pure_abc_hap = StoredZipBuilder::new();
    pure_abc_hap
        .add_file("module.json", br#"{"module":{"name":"entry"}}"#)
        .expect("add")
        .add_file(MODULE_ABC, &abc0)
        .expect("add")
        .add_file("ets/FeatureAbility.abc", &abc1)
        .expect("add");
    let pure_abc_bytes = pure_abc_hap.into_bytes().expect("into_bytes");
    let (abc_mods, abc_part) = unpack_and_partition(&pure_abc_bytes).expect("pure abc hap");
    assert_eq!(abc_mods.len(), 2);
    assert_eq!(
        abc_part,
        ModulePartition {
            abc_indices: vec![0, 1],
            hbc_indices: Vec::new(),
            hbc_delta_indices: Vec::new(),
        }
    );
    assert!(!abc_part.is_hybrid_abc_hbc());

    // 2. Pure `.hbc` `.apk`: `is_hybrid_abc_hbc() == false`.
    let mut pure_hbc_apk = StoredZipBuilder::new();
    pure_hbc_apk
        .add_file("AndroidManifest.xml", b"\x03\x00\x08\x00axml")
        .expect("add")
        .add_file("assets/index.android.bundle", &hbc0)
        .expect("add");
    let pure_hbc_bytes = pure_hbc_apk.into_bytes().expect("into_bytes");
    let (hbc_mods, hbc_part) = unpack_and_partition(&pure_hbc_bytes).expect("pure hbc apk");
    assert_eq!(hbc_mods.len(), 1);
    assert_eq!(hbc_mods[0].container_kind, ContainerKind::AndroidApk);
    assert_eq!(
        hbc_part,
        ModulePartition {
            abc_indices: Vec::new(),
            hbc_indices: vec![0],
            hbc_delta_indices: Vec::new(),
        }
    );
    assert!(!hbc_part.is_hybrid_abc_hbc());

    // 3. `.abc` + `HbcDelta` ONLY: `HbcDelta` is excluded from `is_hybrid_abc_hbc()`.
    let mut abc_plus_delta = StoredZipBuilder::new();
    abc_plus_delta
        .add_file("module.json", br#"{"module":{"name":"entry"}}"#)
        .expect("add")
        .add_file(MODULE_ABC, &abc0)
        .expect("add")
        .add_file("resources/rawfile/patch.delta.hbc", &delta0)
        .expect("add");
    let abc_plus_delta_bytes = abc_plus_delta.into_bytes().expect("into_bytes");
    let (_, delta_only_part) = unpack_and_partition(&abc_plus_delta_bytes).expect("abc + delta");
    assert_eq!(
        delta_only_part,
        ModulePartition {
            abc_indices: vec![0],
            hbc_indices: Vec::new(),
            hbc_delta_indices: vec![1],
        }
    );
    assert!(!delta_only_part.is_hybrid_abc_hbc());

    // 4. Hybrid RNOH `.app` containing nested `entry.hap` (`Abc` + `Hbc` + `HbcDelta`)
    //    and `feature.hsp` (`Abc`), synthesized end-to-end via `StoredZipBuilder`.
    let mut inner_entry_hap = StoredZipBuilder::new();
    inner_entry_hap
        .add_file(
            "module.json",
            br#"{"module":{"name":"rnoh_entry","type":"entry"}}"#,
        )
        .expect("add")
        // Put `.hbc` before `ets/modules.abc` in CD to verify primary-first ordering (`N20`).
        .add_file("resources/rawfile/bundle.harmony.js", &hbc0)
        .expect("add")
        .add_file("resources/rawfile/ota.delta", &delta0)
        .expect("add")
        .add_file(
            "resources/rawfile/plain_source.js",
            b"console.log('ignored plain JS');",
        )
        .expect("add")
        .add_file(MODULE_ABC, &abc0)
        .expect("add");

    let mut inner_feature_hsp = StoredZipBuilder::new();
    inner_feature_hsp
        .add_file(
            "module.json",
            br#"{"module":{"name":"shared_hsp","type":"shared"}}"#,
        )
        .expect("add")
        .add_file(MODULE_ABC, &abc1)
        .expect("add");

    let inner_entry_bytes = inner_entry_hap.into_bytes().expect("entry.hap bytes");
    let inner_hsp_bytes = inner_feature_hsp.into_bytes().expect("shared.hsp bytes");

    let mut outer_app = StoredZipBuilder::new();
    outer_app
        .add_file("pack.info", br#"{"summary":{"modules":[]}}"#)
        .expect("add")
        .add_file("entry.hap", &inner_entry_bytes)
        .expect("add")
        .add_file("shared.hsp", &inner_hsp_bytes)
        .expect("add");

    let app_bytes = outer_app.into_bytes().expect("app bytes");
    let (hybrid_mods, hybrid_part) =
        unpack_and_partition(&app_bytes).expect("unpack hybrid RNOH .app");
    assert_eq!(hybrid_mods.len(), 4);
    assert_eq!(hybrid_mods[0].kind, BytecodeKind::Abc);
    assert_eq!(hybrid_mods[0].entry_name, MODULE_ABC);
    assert_eq!(hybrid_mods[0].container_path, ["entry.hap".to_string()]);
    assert_eq!(hybrid_mods[1].kind, BytecodeKind::Hbc);
    assert_eq!(
        hybrid_mods[1].entry_name,
        "resources/rawfile/bundle.harmony.js"
    );
    assert_eq!(hybrid_mods[2].kind, BytecodeKind::HbcDelta);
    assert_eq!(hybrid_mods[2].entry_name, "resources/rawfile/ota.delta");
    assert_eq!(hybrid_mods[3].kind, BytecodeKind::Abc);
    assert_eq!(hybrid_mods[3].container_path, ["shared.hsp".to_string()]);

    assert!(hybrid_part.is_hybrid_abc_hbc());
    assert_eq!(
        hybrid_part,
        ModulePartition {
            abc_indices: vec![0, 3],
            hbc_indices: vec![1],
            hbc_delta_indices: vec![2],
        }
    );

    // 5. Corrupt non-ZIP input propagates `Error::NotZip`.
    assert_eq!(
        unpack_and_partition(b"not a zip archive").unwrap_err(),
        Error::NotZip
    );
}
