//! Multi-platform archive extraction tests (`PkgModule`, `ContainerKind`,
//! `pkg_modules`, and `pkg_modules_with_limits`) across OpenHarmony (`.hap`,
//! `.hsp`, `.hqf`, `.app` + RNOH hybrid bundles), Android (`.apk`, `.aab`),
//! iOS (`.ipa`), and generic ZIP containers.

use std::sync::Arc;

use crate::common::{ZipEntry, build_zip, crc32, hermes_hbc_payload, panda_abc_payload};
use erek_pkg::{
    BytecodeKind, Compression, ContainerKind, EntryData, Error, Limits, MODULE_ABC,
    ManifestSummary, ZipArchive, abc_modules, peek_abc_version, peek_hbc_version, pkg_modules,
    pkg_modules_with_limits,
};

const STAGE_MODULE_JSON: &[u8] = br#"{"module":{"name":"rnoh_entry","type":"entry"}}"#;
const PACK_INFO: &[u8] = br#"{"summary":{"modules":[{"name":"rnoh_entry"}]}}"#;

#[test]
fn android_apk_extracts_deflated_hbc_and_skips_oversized_non_bytecode_binaries() {
    let hbc_v96 = hermes_hbc_payload(96, false, 0x42, 2048);
    // Large non-bytecode binaries that exceed the tight per-entry cap below,
    // proving they are skipped prior to reading/inflating.
    let big_dex = vec![0xDEu8; 32 * 1024];
    let big_so = vec![0x7Fu8; 32 * 1024];
    let big_png = vec![0x89u8; 32 * 1024];
    let big_arsc = vec![0x02u8; 32 * 1024];

    let apk = build_zip(&[
        ZipEntry::deflated("AndroidManifest.xml", b"\x03\x00\x08\x00binary-axml-header"),
        ZipEntry::stored("resources.arsc", &big_arsc),
        ZipEntry::deflated("classes.dex", &big_dex),
        ZipEntry::deflated("classes2.dex", &big_dex),
        ZipEntry::deflated("lib/arm64-v8a/libhermes.so", &big_so),
        ZipEntry::stored("res/drawable-xxxhdpi/splash.png", &big_png),
        ZipEntry::stored(
            "assets/fonts/Roboto.ttf",
            &[0x00, 0x01, 0x00, 0x00, 0, 0, 0, 0, 0, 0, 0, 0],
        ),
        ZipEntry::stored("META-INF/MANIFEST.MF", b"Manifest-Version: 1.0\r\n"),
        ZipEntry::stored("META-INF/CERT.RSA", &[0x30u8; 64]),
        ZipEntry::deflated("assets/index.android.bundle", &hbc_v96),
    ])
    .bytes;

    let archive = ZipArchive::open(&apk).expect("open apk");
    assert_eq!(
        ContainerKind::from_archive(&archive),
        ContainerKind::AndroidApk
    );

    let tight_limits = Limits {
        max_entry_bytes: 8 * 1024,
        max_total_bytes: 8 * 1024,
    };
    let modules = pkg_modules_with_limits(&apk, tight_limits)
        .expect("non-bytecode .dex/.so/.png/.arsc must be skipped before Limits check");
    assert_eq!(modules.len(), 1);

    let m = &modules[0];
    assert_eq!(m.kind, BytecodeKind::Hbc);
    assert_eq!(m.container_kind, ContainerKind::AndroidApk);
    assert_eq!(m.entry_name, "assets/index.android.bundle");
    assert_eq!(m.compression, Compression::Deflated);
    assert!(matches!(m.data, EntryData::Owned(_)));
    assert_eq!(m.data.as_slice(), hbc_v96.as_slice());
    assert_eq!(peek_hbc_version(m.data.as_slice()), Some(96));
    assert!(m.module_json.is_none());
    assert!(m.patch_json.is_none());
    assert!(m.container_path.is_empty());
    assert_eq!(m.manifest_summary(), None);
}

#[test]
fn android_apk_with_plain_utf8_js_bundle_returns_no_bytecode_entry() {
    let plain_metro_js = b"var __BUNDLE_START_TIME__=this.nativePerformanceNow?nativePerformanceNow():Date.now(),__DEV__=true,process=this.process||{};";
    let apk = build_zip(&[
        ZipEntry::stored("AndroidManifest.xml", b"\x03\x00\x08\x00axml"),
        ZipEntry::stored("classes.dex", b"dex\n039\x00fake-dex-header"),
        ZipEntry::deflated("assets/index.android.bundle", plain_metro_js),
        ZipEntry::stored("assets/app.json", br#"{"name":"DemoRN"}"#),
    ])
    .bytes;

    assert_eq!(pkg_modules(&apk).unwrap_err(), Error::NoBytecodeEntry);
}

#[test]
fn android_apk_orders_index_android_bundle_first_and_detects_res_raw_and_delta_hbc() {
    let secondary_v84 = hermes_hbc_payload(84, false, 0x10, 256);
    let raw_delta_v96 = hermes_hbc_payload(96, true, 0x20, 256);
    let primary_v96 = hermes_hbc_payload(96, false, 0x30, 256);

    let apk = build_zip(&[
        ZipEntry::stored("classes.dex", b"dex\n035\x00header-bytes"),
        ZipEntry::deflated("assets/secondary.bundle", &secondary_v84),
        ZipEntry::stored(
            "assets/plain_chunk.bundle",
            b"(function(){console.log('plain');})();",
        ),
        ZipEntry::deflated("res/raw/codepush_update", &raw_delta_v96),
        ZipEntry::deflated("assets/index.android.bundle", &primary_v96),
    ])
    .bytes;

    let modules = pkg_modules(&apk).expect("extract multi-bundle apk");
    assert_eq!(modules.len(), 3);
    assert_eq!(modules[0].entry_name, "assets/index.android.bundle");
    assert_eq!(modules[0].kind, BytecodeKind::Hbc);
    assert_eq!(peek_hbc_version(modules[0].data.as_slice()), Some(96));

    assert_eq!(modules[1].entry_name, "assets/secondary.bundle");
    assert_eq!(modules[1].kind, BytecodeKind::Hbc);
    assert_eq!(peek_hbc_version(modules[1].data.as_slice()), Some(84));

    assert_eq!(modules[2].entry_name, "res/raw/codepush_update");
    assert_eq!(modules[2].kind, BytecodeKind::HbcDelta);
    assert_eq!(peek_hbc_version(modules[2].data.as_slice()), Some(96));
}

#[test]
fn android_aab_orders_base_index_bundle_first_across_dynamic_feature_modules() {
    let chat_hbc = hermes_hbc_payload(96, false, 0x51, 512);
    let base_hbc = hermes_hbc_payload(96, false, 0x52, 512);
    let raw_hbc = hermes_hbc_payload(99, false, 0x53, 512);

    // Place `feature_chat` BEFORE `base` in central directory to verify N20 primary sort.
    let aab = build_zip(&[
        ZipEntry::stored("BundleConfig.pb", b"\x08\x01\x12\x08bundletool"),
        ZipEntry::deflated("feature_chat/assets/chat.bundle", &chat_hbc),
        ZipEntry::deflated("base/dex/classes.dex", &[0x64u8; 4096]),
        ZipEntry::deflated("base/lib/arm64-v8a/libhermes.so", &[0x7Fu8; 4096]),
        ZipEntry::deflated("base/assets/index.android.bundle", &base_hbc),
        ZipEntry::deflated("feature_pay/res/raw/pay_bundle", &raw_hbc),
    ])
    .bytes;

    let modules = pkg_modules(&aab).expect("extract aab");
    assert_eq!(modules.len(), 3);
    for m in &modules {
        assert_eq!(m.container_kind, ContainerKind::AndroidAab);
        assert!(m.container_path.is_empty());
        assert!(m.module_json.is_none());
    }
    assert_eq!(modules[0].entry_name, "base/assets/index.android.bundle");
    assert_eq!(modules[0].data.as_slice(), base_hbc.as_slice());
    assert_eq!(modules[1].entry_name, "feature_chat/assets/chat.bundle");
    assert_eq!(modules[1].data.as_slice(), chat_hbc.as_slice());
    assert_eq!(modules[2].entry_name, "feature_pay/res/raw/pay_bundle");
    assert_eq!(modules[2].data.as_slice(), raw_hbc.as_slice());

    // AAB without BundleConfig.pb (identified via base/manifest/AndroidManifest.xml) also works.
    let manifest_only_aab = build_zip(&[
        ZipEntry::stored("base/manifest/AndroidManifest.xml", b"<manifest/>-proto"),
        ZipEntry::stored("base/assets/index.android.bundle", &base_hbc),
    ])
    .bytes;
    let m2 = pkg_modules(&manifest_only_aab).expect("manifest-only aab");
    assert_eq!(m2.len(), 1);
    assert_eq!(m2[0].container_kind, ContainerKind::AndroidAab);
}

#[test]
fn ios_ipa_stored_main_jsbundle_is_zero_copy_borrowed_and_skips_macho_binaries() {
    let main_hbc = hermes_hbc_payload(96, false, 0x77, 1024);
    let widget_hbc = hermes_hbc_payload(96, false, 0x78, 512);
    let expo_hash_hbc = hermes_hbc_payload(96, false, 0x79, 512);
    // Extensionless Mach-O app and framework binaries larger than `max_entry_bytes`
    // below, proving Mach-O binaries are never inflated.
    let big_macho = vec![0xCFu8; 32 * 1024];

    let ipa = build_zip(&[
        ZipEntry::stored("Payload/", b""),
        ZipEntry::stored("Payload/DemoApp.app/", b""),
        ZipEntry::stored(
            "Payload/DemoApp.app/Info.plist",
            b"bplist00-fake-info-plist",
        ),
        ZipEntry::deflated("Payload/DemoApp.app/DemoApp", &big_macho),
        ZipEntry::deflated(
            "Payload/DemoApp.app/Frameworks/hermes.framework/hermes",
            &big_macho,
        ),
        ZipEntry::stored(
            "Payload/DemoApp.app/_CodeSignature/CodeResources",
            b"<plist>codesig</plist>",
        ),
        ZipEntry::stored("Payload/DemoApp.app/Assets.car", &[0xCAu8; 1024]),
        // Secondary framework & Expo extensionless asset placed BEFORE main.jsbundle in CD:
        ZipEntry::deflated(
            "Payload/DemoApp.app/Frameworks/RNWidget.framework/widget.jsbundle",
            &widget_hbc,
        ),
        ZipEntry::deflated(
            "Payload/DemoApp.app/assets/4f3a8b9c1d2e3f4a5b6c7d8e9f001122",
            &expo_hash_hbc,
        ),
        ZipEntry::stored("Payload/DemoApp.app/main.jsbundle", &main_hbc),
    ])
    .bytes;

    let limits = Limits {
        max_entry_bytes: 8 * 1024,
        max_total_bytes: 16 * 1024,
    };
    let modules = pkg_modules_with_limits(&ipa, limits).expect("extract ipa");
    assert_eq!(modules.len(), 3);

    // Primary Payload/DemoApp.app/main.jsbundle ordered first and zero-copy borrowed!
    let primary = &modules[0];
    assert_eq!(primary.container_kind, ContainerKind::IosIpa);
    assert_eq!(primary.kind, BytecodeKind::Hbc);
    assert_eq!(primary.entry_name, "Payload/DemoApp.app/main.jsbundle");
    let EntryData::Borrowed(slice) = primary.data else {
        panic!("top-level STORED IPA main.jsbundle must be EntryData::Borrowed");
    };
    let base_addr = ipa.as_ptr() as usize;
    let slice_addr = slice.as_ptr() as usize;
    assert!(
        slice_addr >= base_addr && slice_addr + slice.len() <= base_addr + ipa.len(),
        "borrowed slice must point directly inside caller IPA buffer"
    );
    match primary.compression {
        Compression::Stored { data_offset } => {
            assert_eq!(
                &ipa[data_offset as usize..data_offset as usize + main_hbc.len()],
                main_hbc.as_slice()
            );
        }
        Compression::Deflated => panic!("expected Stored compression"),
    }

    assert_eq!(
        modules[1].entry_name,
        "Payload/DemoApp.app/Frameworks/RNWidget.framework/widget.jsbundle"
    );
    assert_eq!(modules[1].data.as_slice(), widget_hbc.as_slice());
    assert_eq!(
        modules[2].entry_name,
        "Payload/DemoApp.app/assets/4f3a8b9c1d2e3f4a5b6c7d8e9f001122"
    );
    assert_eq!(modules[2].data.as_slice(), expo_hash_hbc.as_slice());
}

#[test]
fn rnoh_hybrid_hap_and_app_extract_both_abc_and_hbc_while_abc_modules_keeps_only_abc() {
    let ark_abc = panda_abc_payload([12, 0, 6, 0], 0xA1, 1024);
    let rnoh_hbc = hermes_hbc_payload(96, false, 0xB2, 1024);

    // Place `resources/rawfile/bundle.harmony.js` BEFORE `ets/modules.abc` in CD
    // to verify `ets/modules.abc` is still ordered first (`N20`).
    let entry_hap = build_zip(&[
        ZipEntry::deflated("module.json", STAGE_MODULE_JSON),
        ZipEntry::deflated("resources/rawfile/bundle.harmony.js", &rnoh_hbc),
        ZipEntry::stored(
            "resources/rawfile/plain_bridge_init.js",
            b"(function(){global.__RNOH__=true;})();",
        ),
        ZipEntry::stored("libs/arm64-v8a/librnoh_app.so", b"\x7fELF-rnoh-native"),
        ZipEntry::deflated(MODULE_ABC, &ark_abc),
    ])
    .bytes;

    // 1. Flat RNOH `.hap`:
    let hap_pkg = pkg_modules(&entry_hap).expect("pkg_modules on RNOH .hap");
    assert_eq!(hap_pkg.len(), 2);

    assert_eq!(hap_pkg[0].entry_name, MODULE_ABC);
    assert_eq!(hap_pkg[0].kind, BytecodeKind::Abc);
    assert_eq!(hap_pkg[0].container_kind, ContainerKind::HarmonyModule);
    assert!(hap_pkg[0].container_path.is_empty());
    assert_eq!(
        peek_abc_version(hap_pkg[0].data.as_slice()),
        Some([12, 0, 6, 0])
    );

    assert_eq!(hap_pkg[1].entry_name, "resources/rawfile/bundle.harmony.js");
    assert_eq!(hap_pkg[1].kind, BytecodeKind::Hbc);
    assert_eq!(hap_pkg[1].container_kind, ContainerKind::HarmonyModule);
    assert!(hap_pkg[1].container_path.is_empty());
    assert_eq!(peek_hbc_version(hap_pkg[1].data.as_slice()), Some(96));

    // Shared Arc<[u8]> `module_json` across both Abc and Hbc modules!
    let (Some(EntryData::Owned(m0_json)), Some(EntryData::Owned(m1_json))) =
        (&hap_pkg[0].module_json, &hap_pkg[1].module_json)
    else {
        panic!("deflated module.json must be shared EntryData::Owned(Arc)");
    };
    assert!(Arc::ptr_eq(m0_json, m1_json));
    let expected_summary = Some(ManifestSummary {
        module_name: Some("rnoh_entry".to_string()),
        module_type: Some("entry".to_string()),
        is_stage_model: true,
    });
    assert_eq!(hap_pkg[0].manifest_summary(), expected_summary);
    assert_eq!(hap_pkg[1].manifest_summary(), expected_summary);

    // Legacy `abc_modules` returns ONLY `ets/modules.abc`.
    let legacy_hap = abc_modules(&entry_hap).expect("abc_modules on RNOH .hap");
    assert_eq!(legacy_hap.len(), 1);
    assert_eq!(legacy_hap[0].entry_name, MODULE_ABC);

    // 2. Nested RNOH `.app` bundle (with a resource-only sibling `.hsp`):
    let skin_hsp = build_zip(&[
        ZipEntry::stored(
            "module.json",
            br#"{"module":{"name":"skin","type":"shared"}}"#,
        ),
        ZipEntry::stored(
            "resources/base/media/logo.png",
            b"\x89PNG\r\n\x1a\nfake-image",
        ),
    ])
    .bytes;
    let app = build_zip(&[
        ZipEntry::stored("pack.info", PACK_INFO),
        ZipEntry::deflated("skin.hsp", &skin_hsp),
        ZipEntry::deflated("entry.hap", &entry_hap),
    ])
    .bytes;

    // Verify iterative unpacking inside a 256 KiB stack thread (Engineering Invariant #1).
    let app_clone = app.clone();
    let handle = std::thread::Builder::new()
        .name("rnoh-256k-stack".to_string())
        .stack_size(256 * 1024)
        .spawn(move || {
            let app_pkg = pkg_modules(&app_clone).expect("pkg_modules on RNOH .app");
            assert_eq!(app_pkg.len(), 2);
            assert_eq!(app_pkg[0].kind, BytecodeKind::Abc);
            assert_eq!(app_pkg[0].entry_name, MODULE_ABC);
            assert_eq!(app_pkg[1].kind, BytecodeKind::Hbc);
            assert_eq!(app_pkg[1].entry_name, "resources/rawfile/bundle.harmony.js");

            for m in &app_pkg {
                assert_eq!(m.container_kind, ContainerKind::HarmonyApp);
                assert_eq!(m.container_path, ["entry.hap".to_string()]);
                assert_eq!(m.manifest_summary(), expected_summary);
            }
            let (Some(EntryData::Owned(a0)), Some(EntryData::Owned(a1))) =
                (&app_pkg[0].module_json, &app_pkg[1].module_json)
            else {
                panic!("nested RNOH .app module.json must be Owned(Arc)");
            };
            assert!(Arc::ptr_eq(a0, a1));
        })
        .expect("spawn 256k stack thread");
    handle.join().expect("256k stack thread panicked");

    let legacy_app = abc_modules(&app).expect("abc_modules on RNOH .app");
    assert_eq!(legacy_app.len(), 1);
    assert_eq!(legacy_app[0].entry_name, MODULE_ABC);
    assert_eq!(legacy_app[0].container_path, ["entry.hap".to_string()]);
}

#[test]
fn fake_abc_text_rejected_by_pkg_modules_and_generic_zip_extracts_magic_verified_entries() {
    let fake_abc_hap = build_zip(&[
        ZipEntry::stored("module.json", STAGE_MODULE_JSON),
        ZipEntry::stored(
            "docs/notes.abc",
            b"this file has .abc extension but is plain text",
        ),
    ])
    .bytes;
    assert_eq!(
        pkg_modules(&fake_abc_hap).unwrap_err(),
        Error::NoBytecodeEntry
    );
    // Legacy `abc_modules` behavior remains 100% untouched.
    assert_eq!(
        abc_modules(&fake_abc_hap)
            .expect("legacy abc_modules")
            .len(),
        1
    );

    // Generic ZIP with diverse bytecode extensions and extensionless paths.
    let hbc_a = hermes_hbc_payload(96, false, 0x01, 128);
    let abc_b = panda_abc_payload([12, 0, 2, 0], 0x02, 128);
    let hbc_c = hermes_hbc_payload(84, false, 0x03, 128);
    let delta_d = hermes_hbc_payload(99, true, 0x04, 128);

    let generic = build_zip(&[
        ZipEntry::deflated("app.hbc.bundle", &hbc_a),
        ZipEntry::stored("sub/worker.abc", &abc_b),
        ZipEntry::deflated("rawfile/hermes_extless", &hbc_c),
        ZipEntry::stored("Payload/delta_extless", &delta_d),
        ZipEntry::stored("README.md", b"ignored documentation"),
    ])
    .bytes;

    let extracted = pkg_modules(&generic).expect("generic zip");
    assert_eq!(extracted.len(), 4);
    for m in &extracted {
        assert_eq!(m.container_kind, ContainerKind::GenericZip);
    }
    assert_eq!(extracted[0].entry_name, "app.hbc.bundle");
    assert_eq!(extracted[0].kind, BytecodeKind::Hbc);
    assert_eq!(extracted[1].entry_name, "sub/worker.abc");
    assert_eq!(extracted[1].kind, BytecodeKind::Abc);
    assert_eq!(extracted[2].entry_name, "rawfile/hermes_extless");
    assert_eq!(extracted[2].kind, BytecodeKind::Hbc);
    assert_eq!(extracted[3].entry_name, "Payload/delta_extless");
    assert_eq!(extracted[3].kind, BytecodeKind::HbcDelta);
}

#[test]
fn crc32_mismatch_and_limits_enforced_on_apk_and_ipa_entries() {
    let hbc = hermes_hbc_payload(96, false, 0xCC, 4096);

    // 1. Corrupt CRC-32 on DEFLATE APK bundle -> Error::CrcMismatch.
    let bad_crc_apk = build_zip(&[
        ZipEntry::stored("AndroidManifest.xml", b"\x03\x00\x08\x00axml"),
        ZipEntry::deflated("assets/index.android.bundle", &hbc).with_crc(0xDEAD_C0DE),
    ])
    .bytes;
    assert_eq!(
        pkg_modules(&bad_crc_apk).unwrap_err(),
        Error::CrcMismatch {
            name: "assets/index.android.bundle".to_string(),
            expected: 0xDEAD_C0DE,
            actual: crc32(&hbc),
        }
    );

    // 2. Corrupt CRC-32 on STORED IPA main.jsbundle -> Error::CrcMismatch.
    let bad_crc_ipa = build_zip(&[
        ZipEntry::stored("Payload/DemoApp.app/Info.plist", b"bplist00-info"),
        ZipEntry::stored("Payload/DemoApp.app/main.jsbundle", &hbc).with_crc(0x1234_5678),
    ])
    .bytes;
    assert_eq!(
        pkg_modules(&bad_crc_ipa).unwrap_err(),
        Error::CrcMismatch {
            name: "Payload/DemoApp.app/main.jsbundle".to_string(),
            expected: 0x1234_5678,
            actual: crc32(&hbc),
        }
    );

    // 3. Per-entry and cumulative Limits on multi-bundle APK and IPA.
    let multi_apk = build_zip(&[
        ZipEntry::stored("AndroidManifest.xml", b"\x03\x00\x08\x00axml"),
        ZipEntry::deflated("assets/index.android.bundle", &hbc),
        ZipEntry::deflated("assets/feature.bundle", &hbc),
    ])
    .bytes;

    let per_entry_too_small = Limits {
        max_entry_bytes: 2048,
        max_total_bytes: 1024 * 1024,
    };
    assert_eq!(
        pkg_modules_with_limits(&multi_apk, per_entry_too_small).unwrap_err(),
        Error::EntryTooLarge {
            name: "assets/index.android.bundle".to_string(),
        }
    );

    // Fits first ~4.1 KiB bundle, exceeded on second ~4.1 KiB bundle.
    let cumulative_too_small = Limits {
        max_entry_bytes: 16 * 1024,
        max_total_bytes: 6 * 1024,
    };
    assert_eq!(
        pkg_modules_with_limits(&multi_apk, cumulative_too_small).unwrap_err(),
        Error::EntryTooLarge {
            name: "assets/feature.bundle".to_string(),
        }
    );
}

#[test]
fn h3_apk_aab_ipa_ignore_decoy_hsp_entries_without_hiding_top_level_bytecode() {
    let real_hbc = hermes_hbc_payload(96, false, 0x3A, 256);
    let decoy_abc = panda_abc_payload([12, 0, 6, 0], 0x9F, 256);
    let nested_decoy_hsp = build_zip(&[
        ZipEntry::stored(
            "module.json",
            br#"{"module":{"name":"decoy","type":"shared"}}"#,
        ),
        ZipEntry::deflated(MODULE_ABC, &decoy_abc),
    ])
    .bytes;

    // APK containing valid `assets/index.android.bundle` plus both a valid
    // nested `assets/decoy.hsp` (carrying decoy .abc) and a corrupt/garbage
    // `assets/corrupt_decoy.hsp` + root `root_decoy.hsp`.
    let apk = build_zip(&[
        ZipEntry::stored("AndroidManifest.xml", b"\x03\x00\x08\x00axml"),
        ZipEntry::deflated("assets/decoy.hsp", &nested_decoy_hsp),
        ZipEntry::stored(
            "assets/corrupt_decoy.hsp",
            b"not a valid zip archive at all!",
        )
        .with_crc(0xBAD0_C0DE),
        ZipEntry::stored("root_decoy.hsp", b"root decoy non-zip bytes"),
        ZipEntry::deflated("assets/index.android.bundle", &real_hbc),
    ])
    .bytes;

    let apk_archive = ZipArchive::open(&apk).expect("open apk");
    assert_eq!(
        ContainerKind::from_archive(&apk_archive),
        ContainerKind::AndroidApk
    );

    let apk_mods = pkg_modules(&apk).expect("decoy .hsp must not hide APK bytecode or error");
    assert_eq!(apk_mods.len(), 1);
    assert_eq!(apk_mods[0].container_kind, ContainerKind::AndroidApk);
    assert_eq!(apk_mods[0].kind, BytecodeKind::Hbc);
    assert_eq!(apk_mods[0].entry_name, "assets/index.android.bundle");
    assert_eq!(apk_mods[0].data.as_slice(), real_hbc.as_slice());

    // IPA with embedded `Payload/DemoApp.app/decoy.hap` also stays `IosIpa`.
    let ipa = build_zip(&[
        ZipEntry::stored("Payload/DemoApp.app/Info.plist", b"bplist00-info"),
        ZipEntry::deflated("Payload/DemoApp.app/decoy.hap", &nested_decoy_hsp),
        ZipEntry::stored("Payload/DemoApp.app/main.jsbundle", &real_hbc),
    ])
    .bytes;
    let ipa_mods = pkg_modules(&ipa).expect("ipa with decoy.hap");
    assert_eq!(ipa_mods.len(), 1);
    assert_eq!(ipa_mods[0].container_kind, ContainerKind::IosIpa);
    assert_eq!(ipa_mods[0].entry_name, "Payload/DemoApp.app/main.jsbundle");
}

#[test]
fn h3_hap_with_nested_hsp_and_app_with_both_root_bytecode_and_root_hap() {
    let main_abc = panda_abc_payload([12, 0, 6, 0], 0x41, 256);
    let sub_abc = panda_abc_payload([12, 0, 6, 0], 0x42, 256);
    let sub_hsp = build_zip(&[
        ZipEntry::stored(
            "module.json",
            br#"{"module":{"name":"sub_feat","type":"shared"}}"#,
        ),
        ZipEntry::stored(MODULE_ABC, &sub_abc),
    ])
    .bytes;

    // 1. `.hap` with `ets/modules.abc` + `sub/feature.hsp` stays `HarmonyModule`
    //    and extracts `ets/modules.abc`.
    let hap = build_zip(&[
        ZipEntry::stored("module.json", STAGE_MODULE_JSON),
        ZipEntry::deflated("sub/feature.hsp", &sub_hsp),
        ZipEntry::stored("sub/broken.hsp", b"non-zip embedded asset"),
        ZipEntry::deflated(MODULE_ABC, &main_abc),
    ])
    .bytes;

    let hap_mods = pkg_modules(&hap).expect("hap with sub/feature.hsp");
    assert_eq!(hap_mods.len(), 1);
    assert_eq!(hap_mods[0].container_kind, ContainerKind::HarmonyModule);
    assert_eq!(hap_mods[0].entry_name, MODULE_ABC);
    assert_eq!(hap_mods[0].data.as_slice(), main_abc.as_slice());

    // 2. `.app` carrying BOTH a root bytecode entry AND root `entry.hap` extracts both.
    let root_hbc = hermes_hbc_payload(96, false, 0x43, 256);
    let inner_hap = build_zip(&[
        ZipEntry::stored("module.json", STAGE_MODULE_JSON),
        ZipEntry::deflated(MODULE_ABC, &main_abc),
    ])
    .bytes;
    let hybrid_app = build_zip(&[
        ZipEntry::stored("pack.info", PACK_INFO),
        ZipEntry::deflated("root_preload.hbc", &root_hbc),
        ZipEntry::deflated("entry.hap", &inner_hap),
    ])
    .bytes;

    let app_mods = pkg_modules(&hybrid_app).expect("app with root bytecode + root entry.hap");
    assert_eq!(app_mods.len(), 2);
    assert_eq!(app_mods[0].container_kind, ContainerKind::HarmonyApp);
    assert_eq!(app_mods[0].kind, BytecodeKind::Hbc);
    assert_eq!(app_mods[0].entry_name, "root_preload.hbc");
    assert!(app_mods[0].container_path.is_empty());

    assert_eq!(app_mods[1].container_kind, ContainerKind::HarmonyApp);
    assert_eq!(app_mods[1].kind, BytecodeKind::Abc);
    assert_eq!(app_mods[1].entry_name, MODULE_ABC);
    assert_eq!(app_mods[1].container_path, ["entry.hap".to_string()]);

    // Corrupt root-level `.hap` inside a genuine `HarmonyApp` still errors strictly.
    let corrupt_app = build_zip(&[
        ZipEntry::stored("pack.info", PACK_INFO),
        ZipEntry::deflated("broken.hap", b"not a zip archive"),
    ])
    .bytes;
    assert_eq!(pkg_modules(&corrupt_app).unwrap_err(), Error::NotZip);
}

#[test]
fn m1_streaming_prefix_peek_skips_oversized_assets_and_extracts_disguised_extensions() {
    // 4096-byte non-bytecode assets that exceed BOTH `max_entry_bytes = 1024`
    // and `max_total_bytes = 2048`.
    let big_mp4: Vec<u8> = b"\x00\x00\x00\x18ftypmp42"
        .iter()
        .copied()
        .chain((0..4084).map(|i| (i * 13 % 251) as u8))
        .collect();
    assert_eq!(big_mp4.len(), 4096);
    let big_unity_asset: Vec<u8> = (0..4096).map(|i| ((i * 7 + 3) % 253) as u8).collect();

    // Small valid `.hbc` disguised as `assets/logo.png` and small `.abc`
    // disguised at archive root as `bundle.dat` (plus minimal 8-byte HBC header).
    let disguised_png_hbc = hermes_hbc_payload(96, false, 0x5A, 200);
    let disguised_root_abc = panda_abc_payload([12, 0, 6, 0], 0x5B, 200);
    let minimal_8b_hbc = erek_pkg::HBC_MAGIC_U64.to_le_bytes().to_vec();

    let apk = build_zip(&[
        ZipEntry::stored("AndroidManifest.xml", b"\x03\x00\x08\x00axml"),
        ZipEntry::deflated("assets/video.mp4", &big_mp4),
        ZipEntry::stored("assets/unity_data.bin", &big_unity_asset),
        ZipEntry::deflated("assets/logo.png", &disguised_png_hbc),
        ZipEntry::stored("bundle.dat", &disguised_root_abc),
        ZipEntry::deflated("tiny_header.bin", &minimal_8b_hbc),
    ])
    .bytes;

    let tight_limits = Limits {
        max_entry_bytes: 1024,
        max_total_bytes: 2048,
    };
    let modules = pkg_modules_with_limits(&apk, tight_limits)
        .expect("oversized non-bytecode entries must be skipped via 12B prefix peek");
    assert_eq!(modules.len(), 3);

    assert_eq!(modules[0].entry_name, "assets/logo.png");
    assert_eq!(modules[0].kind, BytecodeKind::Hbc);
    assert_eq!(modules[0].container_kind, ContainerKind::AndroidApk);
    assert_eq!(modules[0].data.as_slice(), disguised_png_hbc.as_slice());

    assert_eq!(modules[1].entry_name, "bundle.dat");
    assert_eq!(modules[1].kind, BytecodeKind::Abc);
    assert_eq!(modules[1].data.as_slice(), disguised_root_abc.as_slice());

    assert_eq!(modules[2].entry_name, "tiny_header.bin");
    assert_eq!(modules[2].kind, BytecodeKind::Hbc);
    assert_eq!(modules[2].data.as_slice(), minimal_8b_hbc.as_slice());
}
