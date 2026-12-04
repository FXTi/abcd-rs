//! End-to-end Stage-2 Hermes `.hbc` (`v84`–`v96`), `.apk`/`.aab`/`.ipa`/RNOH `.hap`
//! container unpacking, Metro `--split-modules`, and `--preset rn` CLI integration tests (`#110`).
//!
//! 100% synthetic in-memory fixtures (`erek_hbc_file::HbcBuilder`, `erek_abc_file::Builder`,
//! and pure-Rust ZIP `STORED` construction) — zero binary blobs, zero recursion.

use std::path::PathBuf;
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use erek_abc_file::{AccessFlags, Builder as AbcBuilder, Type};
use erek_abc_isa::Bytecode;
use erek_cli::ExecContext;
use erek_cli::hbc_bridge::lift_hbc_arc;
use erek_cli::input::{self, ModuleSelection};
use erek_hbc_file::{FunctionSpec, HbcBuilder};
use erek_hbc_isa::{FunctionId, HbcOp, HbcVersion, Label, Reg, StringId, call_arg_reg};
use erek_pkg::{BytecodeKind, HBC_DELTA_MAGIC_U64};

fn tempdir(tag: &str) -> PathBuf {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("erek-hbc-cli-{}-{tag}-{id}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create tempdir");
    dir
}

fn crc32_ieee(data: &[u8]) -> u32 {
    let mut crc = 0xFFFF_FFFFu32;
    for &b in data {
        crc ^= u32::from(b);
        for _ in 0..8 {
            crc = (crc >> 1) ^ (0xEDB8_8320 & (crc & 1).wrapping_neg());
        }
    }
    !crc
}

fn zip_stored(entries: &[(&str, &[u8])]) -> Vec<u8> {
    let mut buf = Vec::new();
    let mut offsets = Vec::with_capacity(entries.len());
    for &(name, data) in entries {
        offsets.push(buf.len() as u32);
        let crc = crc32_ieee(data);
        let len = data.len() as u32;
        buf.extend_from_slice(&0x0403_4b50u32.to_le_bytes());
        buf.extend_from_slice(&20u16.to_le_bytes());
        buf.extend_from_slice(&[0; 8]); // flags=0, method=STORED, time=0, date=0
        buf.extend_from_slice(&crc.to_le_bytes());
        buf.extend_from_slice(&len.to_le_bytes());
        buf.extend_from_slice(&len.to_le_bytes());
        buf.extend_from_slice(&(name.len() as u16).to_le_bytes());
        buf.extend_from_slice(&0u16.to_le_bytes());
        buf.extend_from_slice(name.as_bytes());
        buf.extend_from_slice(data);
    }
    let cd_offset = buf.len() as u32;
    for (&(name, data), &local_off) in entries.iter().zip(&offsets) {
        let crc = crc32_ieee(data);
        let len = data.len() as u32;
        buf.extend_from_slice(&0x0201_4b50u32.to_le_bytes());
        buf.extend_from_slice(&20u16.to_le_bytes());
        buf.extend_from_slice(&20u16.to_le_bytes());
        buf.extend_from_slice(&[0; 8]); // flags=0, method=STORED, time=0, date=0
        buf.extend_from_slice(&crc.to_le_bytes());
        buf.extend_from_slice(&len.to_le_bytes());
        buf.extend_from_slice(&len.to_le_bytes());
        buf.extend_from_slice(&(name.len() as u16).to_le_bytes());
        buf.extend_from_slice(&[0; 12]); // extra=2, comment=2, disk=2, attr_int=2, attr_ext=4
        buf.extend_from_slice(&local_off.to_le_bytes());
        buf.extend_from_slice(name.as_bytes());
    }
    let cd_size = buf.len() as u32 - cd_offset;
    let count = entries.len() as u16;
    buf.extend_from_slice(&0x0605_4b50u32.to_le_bytes());
    buf.extend_from_slice(&[0; 4]);
    buf.extend_from_slice(&count.to_le_bytes());
    buf.extend_from_slice(&count.to_le_bytes());
    buf.extend_from_slice(&cd_size.to_le_bytes());
    buf.extend_from_slice(&cd_offset.to_le_bytes());
    buf.extend_from_slice(&0u16.to_le_bytes());
    buf
}

fn tiny_abc() -> Vec<u8> {
    let mut b = AbcBuilder::new();
    b.set_api(12, "");
    let cls = b.add_global_class();
    let proto = b.create_proto(Type::Void, &[]);
    let (code, _) = erek_abc_isa::encode(&[Bytecode::Returnundefined]).expect("encode abc");
    b.class_add_method(cls, "func_main_0", proto, AccessFlags::STATIC, &code, 2, 3);
    b.deduplicate();
    b.finalize().expect("finalize abc")
}

#[inline]
fn op_param(dst: u32, param_idx: u32) -> HbcOp {
    HbcOp::LoadParam {
        dst: Reg(dst),
        param_idx,
    }
}

#[inline]
fn op_str(dst: u32, str_id: StringId) -> HbcOp {
    HbcOp::LoadConstString {
        dst: Reg(dst),
        str_id,
    }
}

#[inline]
fn op_try_get(dst: u32, obj: u32, name_id: StringId) -> HbcOp {
    HbcOp::TryGetById {
        dst: Reg(dst),
        obj: Reg(obj),
        cache_idx: 0,
        name_id,
    }
}

#[inline]
fn op_get_id(dst: u32, obj: u32, name_id: StringId) -> HbcOp {
    HbcOp::GetById {
        dst: Reg(dst),
        obj: Reg(obj),
        cache_idx: 0,
        name_id,
    }
}

#[inline]
fn op_put_id(obj: u32, value: u32, name_id: StringId) -> HbcOp {
    HbcOp::PutById {
        obj: Reg(obj),
        value: Reg(value),
        cache_idx: 0,
        name_id,
    }
}

#[inline]
fn op_closure(dst: u32, env: u32, fid: u32) -> HbcOp {
    HbcOp::CreateClosure {
        dst: Reg(dst),
        env: Reg(env),
        func_id: FunctionId(fid),
    }
}

#[inline]
fn op_call2(dst: u32, callee: u32, arg0: u32, arg1: u32) -> HbcOp {
    HbcOp::Call2 {
        dst: Reg(dst),
        callee: Reg(callee),
        arg0: Reg(arg0),
        arg1: Reg(arg1),
    }
}

fn simple_hbc_versioned(version: HbcVersion) -> Vec<u8> {
    let mut b = HbcBuilder::new(version);
    let global_name = b.add_string("global");
    let greet_name = b.add_string("greet");
    let banner = b.add_string("hermes-rn-ready");
    if version.has_bigint_table() {
        let _ = b.add_bigint(9001).expect("bigint");
    }
    b.add_function(FunctionSpec::new(
        global_name,
        1,
        6,
        vec![
            HbcOp::CreateEnvironment { dst: Reg(0) },
            op_closure(1, 0, 1),
            HbcOp::LoadConstUndefined { dst: Reg(2) },
            op_str(3, banner),
            op_call2(4, 1, 2, 3),
            HbcOp::Ret { value: Reg(4) },
        ],
    ));
    b.add_function(FunctionSpec::new(
        greet_name,
        2,
        4,
        vec![op_param(0, 1), HbcOp::Ret { value: Reg(0) }],
    ));
    b.build().expect("build simple .hbc")
}

fn simple_hbc() -> Vec<u8> {
    simple_hbc_versioned(HbcVersion::V96)
}

/// Emit the global Metro `__d(fn1, 0, [1], mod0_path); __d(fn2, 1, [], mod1_path); __r(0);`
/// entry function (`FunctionId(0)`) onto `b`.
fn add_two_module_metro_global(b: &mut HbcBuilder, mod0_path: &str, mod1_path: &str) {
    let s_global = b.add_string("global");
    let s_m0 = b.add_string(mod0_path);
    let s_m1 = b.add_string(mod1_path);
    let id_d = b.add_identifier("__d");
    let id_r = b.add_identifier("__r");
    let frame = 20u32;

    let push_define = |ops: &mut Vec<HbcOp>, fac: u32, mid: u32, deps: u32, vname: u32| {
        for (idx, src) in [(0, 3), (1, fac), (2, mid), (3, deps), (4, vname)] {
            ops.push(HbcOp::Mov {
                dst: call_arg_reg(frame, idx).expect("call slot"),
                src: Reg(src),
            });
        }
        ops.push(HbcOp::Call {
            dst: Reg(4),
            callee: Reg(2),
            argc: 5,
        });
    };

    let mut ops = vec![
        HbcOp::CreateEnvironment { dst: Reg(0) },
        HbcOp::GetGlobalObject { dst: Reg(1) },
        op_try_get(2, 1, id_d),
        HbcOp::LoadConstUndefined { dst: Reg(3) },
        op_closure(4, 0, 1),
        HbcOp::LoadConstZero { dst: Reg(5) },
        HbcOp::NewArray {
            dst: Reg(6),
            size: 1,
        },
        HbcOp::LoadConstInt {
            dst: Reg(7),
            value: 1,
        },
        HbcOp::PutOwnByIndex {
            obj: Reg(6),
            value: Reg(7),
            index: 0,
        },
        op_str(8, s_m0),
    ];
    push_define(&mut ops, 4, 5, 6, 8);
    ops.extend([
        op_closure(4, 0, 2),
        HbcOp::LoadConstInt {
            dst: Reg(5),
            value: 1,
        },
        HbcOp::NewArray {
            dst: Reg(6),
            size: 0,
        },
        op_str(8, s_m1),
    ]);
    push_define(&mut ops, 4, 5, 6, 8);
    ops.extend([
        op_try_get(2, 1, id_r),
        HbcOp::LoadConstZero { dst: Reg(5) },
        op_call2(4, 2, 3, 5),
        HbcOp::Ret { value: Reg(4) },
    ]);
    b.add_function(FunctionSpec::new(s_global, 1, frame, ops));
}

/// 2-module Metro bundle: `src/App.js` (`0`, deps `[1]`) requires `src/lib/util.js` (`1`)
/// and calls `util.helper("hello-metro")`.
fn metro_two_module_hbc() -> Vec<u8> {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    add_two_module_metro_global(&mut b, "src/App.js", "src/lib/util.js");
    let s_app = b.add_string("appFactory");
    let s_util = b.add_string("utilFactory");
    let s_helper = b.add_string("helper");
    let s_msg = b.add_string("hello-metro");
    let id_helper = b.add_identifier("helper");
    let id_boot = b.add_identifier("boot");

    b.add_function(FunctionSpec::new(
        s_app,
        8,
        12,
        vec![
            op_param(0, 2), // _$$_REQUIRE
            op_param(1, 6), // exports
            op_param(2, 7), // _dependencyMap
            HbcOp::LoadConstZero { dst: Reg(3) },
            HbcOp::GetByVal {
                dst: Reg(4),
                obj: Reg(2),
                key: Reg(3),
            },
            HbcOp::LoadConstUndefined { dst: Reg(5) },
            op_call2(6, 0, 5, 4), // util = require(1)
            op_get_id(7, 6, id_helper),
            op_str(8, s_msg),
            op_call2(9, 7, 6, 8), // util.helper("hello-metro")
            op_put_id(1, 9, id_boot),
            HbcOp::Ret { value: Reg(5) },
        ],
    ));
    b.add_function(FunctionSpec::new(
        s_util,
        8,
        10,
        vec![
            HbcOp::CreateEnvironment { dst: Reg(0) },
            op_param(1, 6), // exports
            op_closure(2, 0, 3),
            op_put_id(1, 2, id_helper),
            HbcOp::NewObject { dst: Reg(4) },
            op_put_id(4, 2, id_helper),
            op_get_id(5, 4, id_helper),
            op_call2(6, 5, 4, 1), // box.helper(exports) resolved by Rung-2 PTA -> `helper`
            HbcOp::LoadConstUndefined { dst: Reg(3) },
            HbcOp::Ret { value: Reg(3) },
        ],
    ));
    b.add_function(FunctionSpec::new(
        s_helper,
        2,
        4,
        vec![op_param(0, 1), HbcOp::Ret { value: Reg(0) }],
    ));
    b.build().expect("build metro 2-module .hbc")
}

/// 2-module React Native Metro taint bundle:
/// - Module `1` (`src/deepLink.js`): `exports.initialUrl = Linking.getInitialURL();`
/// - Module `0` (`src/App.js`): `WebView.injectJavaScript(require(1).initialUrl);`
fn rn_metro_taint_hbc() -> Vec<u8> {
    let mut b = HbcBuilder::new(HbcVersion::V96);
    add_two_module_metro_global(&mut b, "src/App.js", "src/deepLink.js");
    let s_app = b.add_string("appFactory");
    let s_dl = b.add_string("deepLinkFactory");
    let id_linking = b.add_identifier("Linking");
    let id_get_init_url = b.add_identifier("getInitialURL");
    let id_webview = b.add_identifier("WebView");
    let id_inject_js = b.add_identifier("injectJavaScript");
    let id_initial_url = b.add_identifier("initialUrl");

    b.add_function(FunctionSpec::new(
        s_app,
        8,
        12,
        vec![
            op_param(0, 2), // _$$_REQUIRE
            op_param(1, 7), // _dependencyMap
            HbcOp::LoadConstZero { dst: Reg(2) },
            HbcOp::GetByVal {
                dst: Reg(3),
                obj: Reg(1),
                key: Reg(2),
            },
            HbcOp::LoadConstUndefined { dst: Reg(4) },
            op_call2(5, 0, 4, 3), // dl = require(1)
            op_get_id(6, 5, id_initial_url),
            HbcOp::GetGlobalObject { dst: Reg(7) },
            op_try_get(8, 7, id_webview),
            op_get_id(9, 8, id_inject_js),
            op_call2(10, 9, 8, 6), // WebView.injectJavaScript(url)
            HbcOp::Ret { value: Reg(4) },
        ],
    ));
    b.add_function(FunctionSpec::new(
        s_dl,
        8,
        10,
        vec![
            op_param(0, 6), // exports
            HbcOp::GetGlobalObject { dst: Reg(1) },
            op_try_get(2, 1, id_linking),
            op_get_id(3, 2, id_get_init_url),
            HbcOp::Call1 {
                dst: Reg(4),
                callee: Reg(3),
                arg0: Reg(2),
            },
            op_put_id(0, 4, id_initial_url),
            HbcOp::LoadConstUndefined { dst: Reg(5) },
            HbcOp::Ret { value: Reg(5) },
        ],
    ));
    b.build().expect("build RN taint Metro .hbc")
}

fn apk_with_bundle(hbc: &[u8]) -> Vec<u8> {
    zip_stored(&[
        ("AndroidManifest.xml", b"\x03\x00\x08\x00manifest"),
        ("classes.dex", b"dex\n035\0stub"),
        ("assets/index.android.bundle", hbc),
    ])
}

fn aab_with_bundle(hbc: &[u8]) -> Vec<u8> {
    zip_stored(&[
        ("BundleConfig.pb", b"\x08\x01"),
        ("base/manifest/AndroidManifest.xml", b"<manifest/>"),
        ("base/assets/index.android.bundle", hbc),
    ])
}

fn ipa_with_bundle(hbc: &[u8]) -> Vec<u8> {
    zip_stored(&[
        ("Payload/App.app/Info.plist", b"bplist00"),
        ("Payload/App.app/main.jsbundle", hbc),
    ])
}

fn rnoh_hybrid_hap(abc: &[u8], hbc: &[u8]) -> Vec<u8> {
    let manifest =
        br#"{"app":{"bundleName":"com.demo.rnoh"},"module":{"name":"entry","type":"entry"}}"#;
    zip_stored(&[
        ("module.json", manifest),
        ("ets/modules.abc", abc),
        ("resources/rawfile/bundle.harmony.js", hbc),
    ])
}

fn run_erek(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_erek"))
        .args(args)
        .output()
        .expect("spawn erek binary")
}

fn run_erek_ok(args: &[&str]) -> std::process::Output {
    let out = run_erek(args);
    assert!(
        out.status.success(),
        "args={args:?}, stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    out
}

#[test]
fn magic_sniffing_and_extract_support_bare_bundle_apk_aab_ipa_and_rnoh_hybrid_hap() {
    let hbc = simple_hbc();
    let abc = tiny_abc();
    let apk = apk_with_bundle(&hbc);
    let aab = aab_with_bundle(&hbc);
    let ipa = ipa_with_bundle(&hbc);
    let hybrid = rnoh_hybrid_hap(&abc, &hbc);

    // 1. Bare .hbc named `index.android.bundle` is classified by magic bytes, not suffix.
    let bare = input::load_bytes(&hbc, "index.android.bundle", ModuleSelection::Single)
        .expect("load bare bundle");
    assert_eq!(bare.len(), 1);
    assert_eq!(bare[0].kind, BytecodeKind::Hbc);
    assert_eq!(bare[0].name, "index.android");
    assert_eq!(bare[0].payload().as_ref(), hbc.as_slice());

    let non_container_err =
        input::load_container_modules(&hbc, "index.android.bundle").unwrap_err();
    assert_eq!(non_container_err.exit_code(), 1);
    assert!(
        non_container_err
            .to_string()
            .contains(".hap/.hsp/.app/.hqf/.apk/.aab/.ipa"),
        "{non_container_err}"
    );

    // 2. `.apk`, `.aab`, and `.ipa` single-module resolution.
    for (bytes, src, expected_name) in [
        (&apk, "app.apk", "index.android"),
        (&aab, "app.aab", "index.android"),
        (&ipa, "App.ipa", "main"),
    ] {
        let mods = input::load_bytes(bytes, src, ModuleSelection::Single).expect(src);
        assert_eq!(mods.len(), 1);
        assert_eq!(mods[0].kind, BytecodeKind::Hbc);
        assert_eq!(mods[0].name, expected_name);
        assert_eq!(mods[0].payload().as_ref(), hbc.as_slice());
    }

    // 3. RNOH hybrid `.hap` yields `entry` (.abc) and `entry__bundle.harmony` (.hbc).
    let ambig = input::load_bytes(&hybrid, "hybrid.hap", ModuleSelection::Single).unwrap_err();
    assert_eq!(ambig.exit_code(), 1);
    assert!(
        ambig.to_string().contains("entry__bundle.harmony"),
        "{ambig}"
    );

    let hybrid_mods =
        input::load_bytes(&hybrid, "hybrid.hap", ModuleSelection::All).expect("load all RNOH");
    assert_eq!(hybrid_mods.len(), 2);
    assert_eq!(hybrid_mods[0].name, "entry");
    assert_eq!(hybrid_mods[0].kind, BytecodeKind::Abc);
    assert_eq!(hybrid_mods[1].name, "entry__bundle.harmony");
    assert_eq!(hybrid_mods[1].kind, BytecodeKind::Hbc);

    // 4. `erek extract` writes `.hbc` for `.apk`/`.ipa` and BOTH `.abc` + `.hbc` on RNOH `.hap`.
    let dir = tempdir("extract");
    let apk_path = dir.join("app.apk");
    let ipa_path = dir.join("App.ipa");
    let hybrid_path = dir.join("hybrid.hap");
    std::fs::write(&apk_path, &apk).unwrap();
    std::fs::write(&ipa_path, &ipa).unwrap();
    std::fs::write(&hybrid_path, &hybrid).unwrap();

    let out_apk = dir.join("out_apk");
    run_erek_ok(&[
        "extract",
        apk_path.to_str().unwrap(),
        "-o",
        out_apk.to_str().unwrap(),
    ]);
    assert_eq!(
        std::fs::read(out_apk.join("index.android.hbc")).unwrap(),
        hbc
    );

    let out_ipa = dir.join("out_ipa");
    run_erek_ok(&[
        "extract",
        ipa_path.to_str().unwrap(),
        "-o",
        out_ipa.to_str().unwrap(),
    ]);
    assert_eq!(std::fs::read(out_ipa.join("main.hbc")).unwrap(), hbc);

    let out_hybrid = dir.join("out_hybrid");
    run_erek_ok(&[
        "extract",
        hybrid_path.to_str().unwrap(),
        "-o",
        out_hybrid.to_str().unwrap(),
    ]);
    assert_eq!(std::fs::read(out_hybrid.join("entry.abc")).unwrap(), abc);
    assert_eq!(
        std::fs::read(out_hybrid.join("entry__bundle.harmony.hbc")).unwrap(),
        hbc
    );
    assert!(out_hybrid.join("entry.module.json").exists());
}

#[test]
fn info_verify_json_supports_hbc_v84_through_v96_and_rejects_tampered_sha1_or_delta() {
    for ver in [
        HbcVersion::V84,
        HbcVersion::V85,
        HbcVersion::V89,
        HbcVersion::V90,
        HbcVersion::V94,
        HbcVersion::V96,
    ] {
        let bytes = simple_hbc_versioned(ver);
        let rep = erek_cli::info::report_hbc("bundle", "bundle.hbc", &bytes, true).unwrap();
        assert_eq!(rep.format_version, format!("hbc-v{}", ver.as_u32()));
        assert_eq!(rep.file_type, "hermes");
        assert_eq!(rep.checksum, 0);
        assert_eq!(rep.header_size, erek_hbc_file::HEADER_SIZE as u32);
        assert_eq!(rep.counts.literal_arrays, 0);
        assert_eq!(rep.counts.entity_index_entries, 0);
        assert_eq!(rep.verify.as_ref().map(|v| v.verdict), Some("ok"));
        let hbc_counts = rep.counts.hbc.as_ref().expect("hbc counts present");
        assert_eq!(
            hbc_counts.bigints,
            usize::from(ver.has_bigint_table()),
            "ver={ver:?}"
        );
        assert_eq!(hbc_counts.footer_sha1.len(), 40);
        assert!(
            hbc_counts
                .footer_sha1
                .bytes()
                .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
        );
    }

    let dir = tempdir("info");
    let hbc = simple_hbc();
    let bare_path = dir.join("index.android.bundle");
    let apk_path = dir.join("app.apk");
    std::fs::write(&bare_path, &hbc).unwrap();
    std::fs::write(&apk_path, apk_with_bundle(&hbc)).unwrap();

    for target in [&bare_path, &apk_path] {
        let out = run_erek_ok(&["info", "--verify", "--json", target.to_str().unwrap()]);
        let val: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid json");
        assert_eq!(val["format_version"], "hbc-v96");
        assert_eq!(val["file_type"], "hermes");
        assert_eq!(val["checksum"], 0);
        assert_eq!(val["header_size"], 128);
        assert_eq!(val["counts"]["methods"], 2);
        assert_eq!(val["counts"]["literal_arrays"], 0);
        assert_eq!(val["counts"]["entity_index_entries"], 0);
        assert_eq!(val["counts"]["hbc"]["bigints"], 1);
        assert_eq!(
            val["counts"]["hbc"]["footer_sha1"].as_str().unwrap().len(),
            40
        );
        assert_eq!(val["verify"]["verdict"], "ok");
        assert_eq!(val["verify"]["methods_checked"], 2);
        assert!(val["verify"]["instructions_decoded"].as_u64().unwrap() >= 6);
    }

    let txt_out = run_erek_ok(&["info", "--verify", bare_path.to_str().unwrap()]);
    let txt = String::from_utf8(txt_out.stdout).unwrap();
    assert!(txt.contains("file type:       hermes\n"), "{txt}");
    assert!(txt.contains("header size:     128\n"), "{txt}");
    assert!(txt.contains("hbc bigints:     1\n"), "{txt}");
    assert!(txt.contains("footer sha1:     "), "{txt}");
    assert!(txt.contains("verify:          ok"), "{txt}");
    assert!(!txt.contains("checksum:"), "{txt}");
    assert!(!txt.contains("literal arrays:"), "{txt}");
    assert!(!txt.contains("entity index:"), "{txt}");

    let mut tampered = hbc.clone();
    let last_idx = tampered.len() - 1;
    tampered[last_idx] ^= 0x5A;
    let tampered_path = dir.join("tampered.bundle");
    std::fs::write(&tampered_path, &tampered).unwrap();
    let bad_out = run_erek(&[
        "info",
        "--verify",
        "--json",
        tampered_path.to_str().unwrap(),
    ]);
    assert_eq!(bad_out.status.code(), Some(2), "{bad_out:?}");

    let mut delta = hbc;
    delta[0..8].copy_from_slice(&HBC_DELTA_MAGIC_U64.to_le_bytes());
    let delta_path = dir.join("delta.hbc");
    std::fs::write(&delta_path, &delta).unwrap();
    let delta_out = run_erek(&["info", delta_path.to_str().unwrap()]);
    assert_eq!(delta_out.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&delta_out.stderr).contains("delta-form Hermes bytecode"),
        "stderr={}",
        String::from_utf8_lossy(&delta_out.stderr)
    );
}

#[test]
fn dis_emits_hasm_on_hbc_and_writes_both_pa_and_hasm_on_rnoh_hybrid_hap() {
    let dir = tempdir("dis");
    let hbc = simple_hbc();
    let abc = tiny_abc();
    let bare_path = dir.join("index.android.bundle");
    let apk_path = dir.join("app.apk");
    let hybrid_path = dir.join("hybrid.hap");
    std::fs::write(&bare_path, &hbc).unwrap();
    std::fs::write(&apk_path, apk_with_bundle(&hbc)).unwrap();
    std::fs::write(&hybrid_path, rnoh_hybrid_hap(&abc, &hbc)).unwrap();

    for target in [&bare_path, &apk_path] {
        let out = run_erek(&["dis", target.to_str().unwrap()]);
        assert!(out.status.success(), "{out:?}");
        let hasm = String::from_utf8(out.stdout).expect("hasm is valid UTF-8");
        assert!(hasm.contains("Bytecode File Information:"), "{hasm}");
        assert!(hasm.contains("Function<global>"), "{hasm}");
        assert!(hasm.contains("Function<greet>"), "{hasm}");
        assert!(hasm.contains("CreateClosure"), "{hasm}");
    }

    let out_dir = dir.join("dis_all");
    run_erek_ok(&[
        "dis",
        hybrid_path.to_str().unwrap(),
        "--all",
        "-o",
        out_dir.to_str().unwrap(),
    ]);
    let pa = std::fs::read_to_string(out_dir.join("entry.pa")).expect("entry.pa written");
    let hasm = std::fs::read_to_string(out_dir.join("entry__bundle.harmony.hasm"))
        .expect("entry__bundle.harmony.hasm written");
    assert!(pa.contains("func_main_0"), "{pa}");
    assert!(hasm.contains("Bytecode File Information:"), "{hasm}");

    // Streaming `.hbc` disassembly matches in-memory `disassemble`, handles `BrokenPipe`,
    // and never creates or truncates `-o <path>` when `.hbc` decode fails (`H2`).
    struct ErrWriter(std::io::ErrorKind);
    impl std::io::Write for ErrWriter {
        fn write(&mut self, _buf: &[u8]) -> std::io::Result<usize> {
            Err(std::io::Error::new(self.0, "simulated writer failure"))
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Err(std::io::Error::new(self.0, "simulated writer failure"))
        }
    }

    let mods = input::load_bytes(&hbc, "bundle.hbc", ModuleSelection::Single).unwrap();
    let expected = erek_cli::dis::disassemble(&mods[0]).expect("in-memory hbc dis");
    let mut streamed = Vec::new();
    let n_writer = erek_cli::dis::disassemble_to_writer(&mods[0], &mut streamed).expect("stream");
    assert_eq!(n_writer, expected.len());
    assert_eq!(streamed, expected);

    assert_eq!(
        erek_cli::dis::disassemble_to_writer(&mods[0], ErrWriter(std::io::ErrorKind::BrokenPipe))
            .expect("BrokenPipe on .hbc dis must return Ok(0)"),
        0
    );
    let io_err = erek_cli::dis::disassemble_to_writer(
        &mods[0],
        ErrWriter(std::io::ErrorKind::PermissionDenied),
    )
    .expect_err("non-BrokenPipe error must fail");
    assert_eq!(io_err.exit_code(), 2);

    let out_hasm = dir.join("streamed.hasm");
    let n_path = erek_cli::dis::disassemble_to_path(&mods[0], &out_hasm).expect("to_path");
    assert_eq!(n_path, expected.len());
    assert_eq!(std::fs::read(&out_hasm).unwrap(), expected);

    let bad_hbc = input::load_bytes(b"corrupt-hbc", "bad.hbc", ModuleSelection::Single).unwrap();
    let never_created = dir.join("never_created.hasm");
    assert!(erek_cli::dis::disassemble_to_path(&bad_hbc[0], &never_created).is_err());
    assert!(
        !never_created.exists(),
        "corrupt .hbc must never create an empty output file"
    );
    assert!(erek_cli::dis::disassemble_to_path(&bad_hbc[0], &out_hasm).is_err());
    assert_eq!(
        std::fs::read(&out_hasm).unwrap(),
        expected,
        "corrupt .hbc must never truncate an existing output file"
    );
}

#[test]
fn decompile_single_and_metro_split_modules_rewrite_relative_requires_and_reject_arkui() {
    let dir = tempdir("decompile");
    let bare_path = dir.join("index.android.bundle");
    std::fs::write(&bare_path, simple_hbc()).unwrap();

    let single_out = run_erek_ok(&["decompile", bare_path.to_str().unwrap()]);
    let js = String::from_utf8(single_out.stdout).expect("utf8 js");
    assert!(js.contains("hermes-rn-ready"), "{js}");

    let arkui_err = run_erek(&["decompile", "--arkui", bare_path.to_str().unwrap()]);
    assert_eq!(arkui_err.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&arkui_err.stderr)
            .contains("--arkui is only supported on OpenHarmony .abc inputs"),
        "stderr={}",
        String::from_utf8_lossy(&arkui_err.stderr)
    );

    let metro_apk_path = dir.join("metro.apk");
    std::fs::write(&metro_apk_path, apk_with_bundle(&metro_two_module_hbc())).unwrap();
    let split_dir = dir.join("split_src");
    run_erek_ok(&[
        "decompile",
        metro_apk_path.to_str().unwrap(),
        "--split-modules",
        "-o",
        split_dir.to_str().unwrap(),
    ]);
    let app_js_path = split_dir.join("src").join("App.js");
    let util_js_path = split_dir.join("src").join("lib").join("util.js");
    assert!(app_js_path.is_file() && util_js_path.is_file());

    let app_js = std::fs::read_to_string(&app_js_path).unwrap();
    let util_js = std::fs::read_to_string(&util_js_path).unwrap();
    assert!(
        app_js.contains("require(\"./lib/util.js\")"),
        "expected rewritten POSIX relative require in src/App.js:\n{app_js}"
    );
    assert!(util_js.contains("helper"), "{util_js}");
}

#[test]
fn analyze_callgraph_and_pta_resolve_cross_module_metro_calls() {
    let dir = tempdir("analyze");
    let ipa_path = dir.join("MetroApp.ipa");
    std::fs::write(&ipa_path, ipa_with_bundle(&metro_two_module_hbc())).unwrap();

    let out = run_erek_ok(&[
        "analyze",
        ipa_path.to_str().unwrap(),
        "--callgraph",
        "--pta",
        "--json",
    ]);
    let val: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid analyze json");
    assert_eq!(val["module"], "main");
    assert_eq!(val["pta"]["alias_rung_used"], 2);
    assert!(
        val["summary"]["resolution"]["resolved_internal"]
            .as_u64()
            .unwrap()
            >= 1,
        "{val}"
    );

    let funcs = val["callgraph"]["functions"]
        .as_array()
        .expect("callgraph functions");
    let app_fn = funcs
        .iter()
        .find(|f| f["function"] == "appFactory")
        .expect("appFactory in callgraph");
    let resolved_util_module = app_fn["sites"].as_array().unwrap().iter().any(|site| {
        site["targets"]
            .as_array()
            .unwrap()
            .iter()
            .any(|t| t["name"] == "utilFactory" && t["external"] == false)
    });
    assert!(
        resolved_util_module,
        "expected cross-module Metro _$$_REQUIRE in appFactory to resolve to internal `utilFactory`: {app_fn}"
    );

    let util_fn = funcs
        .iter()
        .find(|f| f["function"] == "utilFactory")
        .expect("utilFactory in callgraph");
    let pta_resolved_helper = util_fn["sites"].as_array().unwrap().iter().any(|site| {
        site["edge_kind"] == "resolved_value_flow"
            && site["targets"]
                .as_array()
                .unwrap()
                .iter()
                .any(|t| t["name"] == "helper" && t["external"] == false)
    });
    assert!(
        pta_resolved_helper,
        "expected Rung-2 PTA to resolve heap closure call in utilFactory to internal `helper`: {util_fn}"
    );
}

#[test]
fn taint_preset_rn_and_toml_detect_cross_module_react_native_flows() {
    let dir = tempdir("taint-rn");
    let taint_hbc = rn_metro_taint_hbc();
    let apk_path = dir.join("rn_taint.apk");
    std::fs::write(&apk_path, apk_with_bundle(&taint_hbc)).unwrap();

    let out = run_erek_ok(&[
        "taint",
        apk_path.to_str().unwrap(),
        "--preset",
        "rn",
        "--json",
    ]);
    let val: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid taint json");
    let hits = val["hits"].as_array().expect("hits array");
    assert!(!hits.is_empty(), "expected >= 1 RN taint hit, got: {val}");
    assert!(
        hits.iter().any(|h| h["sink"] == "WebView.injectJavaScript"),
        "hits={hits:?}"
    );

    let hbc_path = dir.join("index.android.bundle");
    std::fs::write(&hbc_path, &taint_hbc).unwrap();
    let toml_path = dir.join("rn.toml");
    std::fs::write(&toml_path, "preset = \"rn\"\nrn_lifecycle = false\n").unwrap();

    let toml_out = run_erek_ok(&[
        "taint",
        hbc_path.to_str().unwrap(),
        "--config",
        toml_path.to_str().unwrap(),
        "--json",
    ]);
    let toml_val: serde_json::Value = serde_json::from_slice(&toml_out.stdout).unwrap();
    assert_eq!(toml_val["config"]["ohos_lifecycle"], false);
    assert!(!toml_val["hits"].as_array().unwrap().is_empty());

    let bad_preset = run_erek(&["taint", hbc_path.to_str().unwrap(), "--preset", "bogus"]);
    assert_eq!(bad_preset.status.code(), Some(1));
    let bad_stderr = String::from_utf8_lossy(&bad_preset.stderr);
    assert!(
        bad_stderr.contains("expected \"ohos\", \"rn\", or \"rnoh\""),
        "{bad_stderr}"
    );
}

#[test]
fn forensic_recovery_arc_zero_retention_and_rewrite_v99_hbc() {
    let raw_arc: Arc<[u8]> = Arc::from(simple_hbc());
    let weak = Arc::downgrade(&raw_arc);
    assert_eq!(weak.strong_count(), 1);
    let ir = lift_hbc_arc(
        raw_arc,
        "drop_probe",
        "drop_probe.hbc",
        erek_hbc_lift::LiftOptions::default(),
        ExecContext::default(),
    )
    .expect("lift_hbc_arc must succeed");
    assert_eq!(
        weak.strong_count(),
        0,
        "raw .hbc Arc<[u8]> must reach strong_count == 0 immediately upon lift_hbc_arc return"
    );
    assert_eq!(ir.functions.len(), 2);

    let mut b = HbcBuilder::new(HbcVersion::V96);
    let s_global = b.add_string("global");
    let s_damaged = b.add_string("damaged");
    let s_ok = b.add_string("healthy-global-survived");
    b.add_function(FunctionSpec::new(
        s_global,
        1,
        4,
        vec![op_str(0, s_ok), HbcOp::Ret { value: Reg(0) }],
    ));
    b.add_function(FunctionSpec::new(
        s_damaged,
        1,
        4,
        vec![
            HbcOp::Jmp { target: Label(1) },
            HbcOp::LoadConstUndefined { dst: Reg(0) },
            HbcOp::Ret { value: Reg(0) },
        ],
    ));
    let mut corrupt = b.build().expect("build 2-fn hbc");
    let decoded_clean = erek_hbc_file::HbcFile::decode(&corrupt).expect("decode clean");
    let fn1_off = decoded_clean.functions[1].offset as usize;
    corrupt[fn1_off + 1] = 0x7F; // out-of-bounds Jmp displacement + invalid SHA-1 footer

    let dir = tempdir("forensic-and-rewrite");
    let corrupt_path = dir.join("corrupt.hbc");
    std::fs::write(&corrupt_path, &corrupt).unwrap();

    assert_eq!(
        run_erek(&["dis", corrupt_path.to_str().unwrap()])
            .status
            .code(),
        Some(2)
    );
    assert_eq!(
        run_erek(&["decompile", corrupt_path.to_str().unwrap()])
            .status
            .code(),
        Some(2)
    );

    let f_dis = run_erek_ok(&["--forensic", "dis", corrupt_path.to_str().unwrap()]);
    assert!(String::from_utf8_lossy(&f_dis.stderr).contains("warning:"));
    assert!(String::from_utf8_lossy(&f_dis.stdout).contains("Function<global>"));

    let f_dec = run_erek_ok(&["--forensic", "decompile", corrupt_path.to_str().unwrap()]);
    let f_dec_stderr = String::from_utf8_lossy(&f_dec.stderr);
    assert!(f_dec_stderr.contains("footer_hash"), "{f_dec_stderr}");
    assert!(f_dec_stderr.contains("function_body"), "{f_dec_stderr}");
    assert!(String::from_utf8_lossy(&f_dec.stdout).contains("healthy-global-survived"));

    let clean_path = dir.join("clean.hbc");
    let rewritten_path = dir.join("rewritten_v99.hbc");
    std::fs::write(&clean_path, simple_hbc()).unwrap();
    run_erek_ok(&[
        "rewrite",
        "--opt",
        "--check",
        clean_path.to_str().unwrap(),
        "-o",
        rewritten_path.to_str().unwrap(),
    ]);
    let rewritten_bytes = std::fs::read(&rewritten_path).expect("read rewritten .hbc");
    let redecoded = erek_hbc_file::HbcFile::decode(&rewritten_bytes).expect("decode v99 .hbc");
    assert_eq!(redecoded.header.version, HbcVersion::V99);
}

#[test]
fn corrupt_hbc_reports_hbc_decode_error_and_plaintext_js_bundle_reports_non_bytecode_diagnostic() {
    let dir = tempdir("bare-fallback");

    // 1. Corrupt / truncated `.hbc` and `.hbc.bin` files surface HBC decode errors,
    //    never a Panda `.abc` magic error.
    for (filename, payload) in [
        ("truncated.hbc", &b"not-hbc-at-all"[..]),
        ("CORRUPT.HBC.BIN", &[0xAAu8; 160][..]),
    ] {
        let p = dir.join(filename);
        std::fs::write(&p, payload).unwrap();
        for subcmd in ["info", "dis", "decompile"] {
            let out = run_erek(&[subcmd, p.to_str().unwrap()]);
            assert_eq!(out.status.code(), Some(2), "{subcmd} {filename}");
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                stderr.contains("HBC"),
                "expected HBC decode error for `{subcmd} {filename}`, got: {stderr}"
            );
            assert!(
                !stderr.contains("PANDA"),
                "unexpected Panda .abc error for `{subcmd} {filename}`: {stderr}"
            );
        }
    }

    // 2. Plain-text JavaScript `.bundle` / `.jsbundle` / `.js` / `.mjs` / `.cjs`
    //    return a clear non-bytecode diagnostic instead of an `.abc` magic error.
    let plain_js =
        b"var __BUNDLE_START_TIME__ = 1; (function(global) { console.log(1); })(this);\n";
    for filename in [
        "index.android.bundle",
        "main.jsbundle",
        "app.js",
        "module.mjs",
        "legacy.cjs",
    ] {
        let p = dir.join(filename);
        std::fs::write(&p, plain_js).unwrap();
        for subcmd in ["info", "dis", "decompile"] {
            let out = run_erek(&[subcmd, p.to_str().unwrap()]);
            assert_eq!(out.status.code(), Some(2), "{subcmd} {filename}");
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                stderr.contains(
                    "is not precompiled Hermes (.hbc) or Panda (.abc) bytecode (appears to be plain-text JavaScript source)"
                ),
                "expected plain-text JS diagnostic for `{subcmd} {filename}`, got: {stderr}"
            );
        }
    }
}
