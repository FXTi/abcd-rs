//! End-to-end Stage-3 Hermes V1 (`v99`) `erek rewrite`, RNOH hybrid `.hap`
//! cross-bridge `erek taint --preset rnoh`, and `erek info` V1 metadata CLI
//! integration tests (`ADR-26` §2.2 & §3, `#111`).
//!
//! 100% synthetic programmatic fixtures (`erek_hbc_file::HbcBuilder`,
//! `erek_abc_file::pandasm::parse_file`, and pure-Rust STORED ZIP assembly) —
//! zero binary blobs, zero recursion.

use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use erek_cli::input::{self, ModuleSelection};
use erek_cli::rewrite::{self, RewriteOptions};
use erek_cli::taint;
use erek_hbc_file::{
    FunctionId, FunctionSpec, HbcBuilder, HbcFile, HbcOp, HbcVersion, Reg, SldValue,
};
use erek_pkg::HBC_DELTA_MAGIC_U64;

fn tempdir(tag: &str) -> PathBuf {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir =
        std::env::temp_dir().join(format!("erek-stage3-cli-{}-{tag}-{id}", std::process::id()));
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
        buf.extend_from_slice(&[0; 8]);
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
        buf.extend_from_slice(&[0; 8]);
        buf.extend_from_slice(&crc.to_le_bytes());
        buf.extend_from_slice(&len.to_le_bytes());
        buf.extend_from_slice(&len.to_le_bytes());
        buf.extend_from_slice(&(name.len() as u16).to_le_bytes());
        buf.extend_from_slice(&[0; 12]);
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

fn synth_foldable_hbc(version: HbcVersion) -> Vec<u8> {
    let mut b = HbcBuilder::new(version);
    let g = b.add_string("global");
    let add_fn = b.add_string("calc");
    let create_env = if version.is_v1() {
        HbcOp::CreateTopLevelEnvironment {
            dst: Reg(0),
            size: 0,
        }
    } else {
        HbcOp::CreateEnvironment { dst: Reg(0) }
    };
    b.add_function(FunctionSpec::new(
        g,
        1,
        5,
        vec![
            create_env,
            HbcOp::CreateClosure {
                dst: Reg(1),
                env: Reg(0),
                func_id: FunctionId(1),
            },
            HbcOp::LoadConstUndefined { dst: Reg(2) },
            HbcOp::Call1 {
                dst: Reg(3),
                callee: Reg(1),
                arg0: Reg(2),
            },
            HbcOp::Ret { value: Reg(3) },
        ],
    ));
    b.add_function(FunctionSpec::new(
        add_fn,
        1,
        4,
        vec![
            HbcOp::LoadConstInt {
                dst: Reg(0),
                value: 19,
            },
            HbcOp::LoadConstInt {
                dst: Reg(1),
                value: 23,
            },
            HbcOp::Add {
                dst: Reg(2),
                lhs: Reg(0),
                rhs: Reg(1),
            },
            HbcOp::Ret { value: Reg(2) },
        ],
    ));
    b.build().expect("build foldable .hbc")
}

fn synth_rnoh_arkts_abc() -> Vec<u8> {
    const PA: &str = r#"# source binary: modules.abc

# ====================
# LITERALS

0 0x100 { 4 [ string:"openWant", method:openWant, method_affiliate:1, i32:1, ]}

# ====================
# RECORDS

# ====================
# METHODS

.language ECMAScript
.function any BridgeLauncherTurboModule(any a0, any a1, any a2, any a3) <static> {
	lda a2
	return
}

.language ECMAScript
.function any openWant(any a0, any a1, any a2, any a3) <static> {
	lda a2
	ldobjbyname 0x0, "ctx"
	ldobjbyname 0x1, "uiAbilityContext"
	sta v0
	ldobjbyname 0x2, "startAbility"
	callthis1 0x3, v0, a3
	returnundefined
}

.language ECMAScript
.function any func_main_0(any a0, any a1, any a2) <static> {
	tryldglobalbyname 0x0, "UITurboModule"
	sta v0
	defineclasswithbuffer 0x1, BridgeLauncherTurboModule:(any,any,any,any), { 4 [ string:"openWant", method:openWant, method_affiliate:1, i32:1, ]}, 0x0, v0
	returnundefined
}

# ====================
# STRING

"#;
    let file = erek_abc_file::pandasm::parse_file(PA.as_bytes()).expect("parse pandasm");
    erek_abc_file::encode(&file).expect("encode RNOH ArkTS .abc")
}

fn synth_rnoh_rn_hbc(tm_name: &str, version: HbcVersion) -> Vec<u8> {
    let mut b = HbcBuilder::new(version);
    let g = b.add_identifier("global");
    let id_linking = b.add_identifier("Linking");
    let id_get_url = b.add_identifier("getInitialURL");
    let id_tmr = b.add_identifier("TurboModuleRegistry");
    let id_get_enf = b.add_identifier("getEnforcing");
    let id_open_want = b.add_identifier("openWant");
    let s_tm = b.add_string(tm_name);

    b.add_function(FunctionSpec::new(
        g,
        1,
        8,
        vec![
            HbcOp::GetGlobalObject { dst: Reg(0) },
            HbcOp::TryGetById {
                dst: Reg(1),
                obj: Reg(0),
                cache_idx: 0,
                name_id: id_linking,
            },
            HbcOp::GetById {
                dst: Reg(2),
                obj: Reg(1),
                cache_idx: 1,
                name_id: id_get_url,
            },
            HbcOp::Call1 {
                dst: Reg(3),
                callee: Reg(2),
                arg0: Reg(1),
            },
            HbcOp::TryGetById {
                dst: Reg(4),
                obj: Reg(0),
                cache_idx: 2,
                name_id: id_tmr,
            },
            HbcOp::GetById {
                dst: Reg(5),
                obj: Reg(4),
                cache_idx: 3,
                name_id: id_get_enf,
            },
            HbcOp::LoadConstString {
                dst: Reg(6),
                str_id: s_tm,
            },
            HbcOp::Call2 {
                dst: Reg(4),
                callee: Reg(5),
                arg0: Reg(4),
                arg1: Reg(6),
            },
            HbcOp::GetById {
                dst: Reg(5),
                obj: Reg(4),
                cache_idx: 4,
                name_id: id_open_want,
            },
            HbcOp::Call2 {
                dst: Reg(7),
                callee: Reg(5),
                arg0: Reg(4),
                arg1: Reg(3),
            },
            HbcOp::Ret { value: Reg(7) },
        ],
    ));
    b.build().expect("build RNOH RN .hbc")
}

fn rnoh_hybrid_hap(abc: &[u8], hbc: &[u8]) -> Vec<u8> {
    let manifest = br#"{
  "app": { "bundleName": "com.demo.rnoh" },
  "module": { "name": "entry", "type": "entry" }
}"#;
    zip_stored(&[
        ("module.json", manifest),
        ("ets/modules.abc", abc),
        ("resources/rawfile/bundle.harmony.js", hbc),
    ])
}

#[test]
fn rewrite_opt_check_lowers_v96_and_v99_hbc_and_hybrid_rnoh_hap_to_v99() {
    let dir = tempdir("rewrite-stage3");

    for (tag, ver) in [("v96", HbcVersion::V96), ("v99", HbcVersion::V99)] {
        let src_bytes = synth_foldable_hbc(ver);
        let mods =
            input::load_bytes(&src_bytes, "calc.hbc", ModuleSelection::Single).expect("load hbc");
        let unopt = rewrite::rewrite(
            &mods[0],
            RewriteOptions {
                optimize: false,
                check: true,
            },
        )
        .expect("library rewrite --check");
        assert!(!unopt.stats.optimized_changed);
        assert_eq!(
            HbcFile::decode(&unopt.abc)
                .expect("decode unopt")
                .header
                .version,
            HbcVersion::V99
        );

        let opts = RewriteOptions {
            optimize: true,
            check: true,
        };
        let rw_a = rewrite::rewrite(&mods[0], opts).expect("library rewrite --opt --check");
        let rw_b = rewrite::rewrite(&mods[0], opts).expect("library rewrite deterministic");
        assert_eq!(rw_a.abc, rw_b.abc, "N20 deterministic v99 emit ({tag})");
        assert!(
            rw_a.stats.optimized_changed,
            "expected constant fold ({tag})"
        );
        assert!(
            rw_a.stats.output_instructions < unopt.stats.output_instructions,
            "opt={:?} vs unopt={:?} ({tag})",
            rw_a.stats,
            unopt.stats
        );
        let decoded_lib = HbcFile::decode(&rw_a.abc).expect("decode library v99 output");
        assert_eq!(decoded_lib.header.version, HbcVersion::V99);

        let in_path = dir.join(format!("in_{tag}.hbc"));
        let out_path = dir.join(format!("out_{tag}.hbc"));
        std::fs::write(&in_path, &src_bytes).expect("write input hbc");
        let cli_out = run_erek_ok(&[
            "rewrite",
            "--opt",
            "--check",
            in_path.to_str().expect("utf8 path"),
            "-o",
            out_path.to_str().expect("utf8 path"),
        ]);
        let stdout = String::from_utf8_lossy(&cli_out.stdout);
        assert!(stdout.contains("optimized"), "stdout={stdout}");
        let cli_bytes = std::fs::read(&out_path).expect("read cli rewritten hbc");
        let decoded_cli = HbcFile::decode(&cli_bytes).expect("decode cli v99 hbc");
        assert_eq!(decoded_cli.header.version, HbcVersion::V99);
        assert_eq!(cli_bytes, rw_a.abc);
    }

    let mut delta = synth_foldable_hbc(HbcVersion::V96);
    delta[0..8].copy_from_slice(&HBC_DELTA_MAGIC_U64.to_le_bytes());
    let delta_path = dir.join("delta.hbc");
    std::fs::write(&delta_path, &delta).expect("write delta hbc");
    let bad = run_erek(&["rewrite", "--check", delta_path.to_str().expect("utf8")]);
    assert_eq!(bad.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&bad.stderr).contains("delta-form Hermes bytecode"));

    let abc = synth_rnoh_arkts_abc();
    let hbc = synth_rnoh_rn_hbc("BridgeLauncher", HbcVersion::V96);
    let hap_path = dir.join("hybrid.hap");
    let out_dir = dir.join("rewritten_hap");
    std::fs::write(&hap_path, rnoh_hybrid_hap(&abc, &hbc)).expect("write hybrid hap");

    run_erek_ok(&[
        "rewrite",
        "--all",
        "--opt",
        "--check",
        hap_path.to_str().expect("utf8"),
        "-o",
        out_dir.to_str().expect("utf8"),
    ]);

    let out_abc_bytes = std::fs::read(out_dir.join("entry.abc")).expect("read entry.abc");
    let out_abc = erek_abc_file::decode(&out_abc_bytes).expect("decode rewritten entry.abc");
    assert!(out_abc.all_methods().count() >= 3);

    let out_hbc_bytes = std::fs::read(out_dir.join("entry__bundle.harmony.hbc"))
        .expect("read entry__bundle.harmony.hbc");
    let out_hbc = HbcFile::decode(&out_hbc_bytes).expect("decode rewritten RNOH .hbc");
    assert_eq!(out_hbc.header.version, HbcVersion::V99);
}

#[test]
fn taint_preset_rnoh_links_hybrid_hap_across_turbomodule_bridge() {
    let dir = tempdir("taint-rnoh");
    let abc = synth_rnoh_arkts_abc();
    let hbc_pos = synth_rnoh_rn_hbc("BridgeLauncher", HbcVersion::V99);
    let hap_pos_bytes = rnoh_hybrid_hap(&abc, &hbc_pos);
    let hap_pos_path = dir.join("rnoh_pos.hap");
    std::fs::write(&hap_pos_path, &hap_pos_bytes).expect("write rnoh_pos.hap");

    let out = run_erek_ok(&[
        "taint",
        hap_pos_path.to_str().expect("utf8"),
        "--all",
        "--preset",
        "rnoh",
        "--json",
    ]);
    let val: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid taint json");
    assert_eq!(val["module"], "entry+entry__bundle.harmony");
    let hits = val["hits"].as_array().expect("hits array");
    assert!(!hits.is_empty(), "expected cross-bridge RNOH hit: {val}");
    assert!(
        hits.iter().any(|h| h["sink"]
            .as_str()
            .is_some_and(|s| s.contains("startAbility"))),
        "hits={hits:?}"
    );

    let mods =
        input::load_bytes(&hap_pos_bytes, "rnoh_pos.hap", ModuleSelection::All).expect("load all");
    let cfg = taint::resolve_config(None, Some("rnoh")).expect("resolve rnoh preset");
    let lib_rep = taint::report_linked(&mods, &cfg).expect("report_linked");
    assert_eq!(lib_rep.hits.len(), hits.len());

    let hbc_neg = synth_rnoh_rn_hbc("UnregisteredBridge", HbcVersion::V99);
    let hap_neg_path = dir.join("rnoh_neg.hap");
    std::fs::write(&hap_neg_path, rnoh_hybrid_hap(&abc, &hbc_neg)).expect("write rnoh_neg.hap");
    let neg_out = run_erek_ok(&[
        "taint",
        hap_neg_path.to_str().expect("utf8"),
        "--all",
        "--preset",
        "rnoh",
        "--json",
    ]);
    let neg_val: serde_json::Value = serde_json::from_slice(&neg_out.stdout).expect("neg json");
    assert!(
        neg_val["hits"].as_array().expect("neg hits").is_empty(),
        "unmatched TurboModule must not cross bridge: {neg_val}"
    );
}

#[test]
fn info_verify_json_reports_v99_shape_tables_and_metadata() {
    let mut b = HbcBuilder::new(HbcVersion::V99);
    let g = b.add_string("global");
    let k_alpha = b.add_string("alpha");
    let k_beta = b.add_string("beta");
    let (shape_id, val_buf_idx) = b
        .add_v1_object_literal(
            &[SldValue::String(k_alpha), SldValue::String(k_beta)],
            &[SldValue::Integer(10), SldValue::Integer(20)],
        )
        .expect("v99 shape literal");
    b.add_function(FunctionSpec::new(
        g,
        1,
        3,
        vec![
            HbcOp::NewObjectWithBufferV98 {
                dst: Reg(0),
                shape_id,
                val_buf_idx,
            },
            HbcOp::ToUint32 {
                dst: Reg(1),
                src: Reg(0),
            },
            HbcOp::Ret { value: Reg(1) },
        ],
    ));
    let v99_bytes = b.build().expect("build v99 shape .hbc");

    let dir = tempdir("info-v99");
    let path = dir.join("shaped_v99.hbc");
    std::fs::write(&path, &v99_bytes).expect("write shaped_v99.hbc");

    let out = run_erek_ok(&["info", "--verify", "--json", path.to_str().expect("utf8")]);
    let val: serde_json::Value = serde_json::from_slice(&out.stdout).expect("info json");
    assert_eq!(val["format_version"], "hbc-v99");
    assert_eq!(val["file_type"], "hermes");
    assert_eq!(val["counts"]["hbc"]["obj_shape_tables"], 1);
    assert!(val["counts"]["hbc"]["v98_variant"].is_null());
    assert_eq!(val["verify"]["verdict"], "ok");
    assert_eq!(val["verify"]["methods_checked"], 1);

    let txt_out = run_erek_ok(&["info", "--verify", path.to_str().expect("utf8")]);
    let txt = String::from_utf8(txt_out.stdout).expect("utf8 info text");
    assert!(txt.contains("format version:  hbc-v99\n"), "{txt}");
    assert!(txt.contains("hbc shapes:      1\n"), "{txt}");
}

fn synth_rnoh_arkts_abc_with_webview_stub() -> Vec<u8> {
    const PA: &str = r#"# source binary: modules.abc

# ====================
# LITERALS

0 0x100 { 4 [ string:"openWant", method:openWant, method_affiliate:1, i32:1, ]}
1 0x101 { 4 [ string:"injectJavaScript", method:injectJavaScript, method_affiliate:1, i32:1, ]}

# ====================
# RECORDS

# ====================
# METHODS

.language ECMAScript
.function any BridgeLauncherTurboModule(any a0, any a1, any a2, any a3) <static> {
	lda a2
	return
}

.language ECMAScript
.function any openWant(any a0, any a1, any a2, any a3) <static> {
	lda a2
	ldobjbyname 0x0, "ctx"
	ldobjbyname 0x1, "uiAbilityContext"
	sta v0
	ldobjbyname 0x2, "startAbility"
	callthis1 0x3, v0, a3
	returnundefined
}

.language ECMAScript
.function any RNCWebViewTurboModule(any a0, any a1, any a2, any a3) <static> {
	lda a2
	return
}

.language ECMAScript
.function any injectJavaScript(any a0, any a1, any a2, any a3) <static> {
	returnundefined
}

.language ECMAScript
.function any func_main_0(any a0, any a1, any a2) <static> {
	tryldglobalbyname 0x0, "UITurboModule"
	sta v0
	defineclasswithbuffer 0x1, BridgeLauncherTurboModule:(any,any,any,any), { 4 [ string:"openWant", method:openWant, method_affiliate:1, i32:1, ]}, 0x0, v0
	defineclasswithbuffer 0x2, RNCWebViewTurboModule:(any,any,any,any), { 4 [ string:"injectJavaScript", method:injectJavaScript, method_affiliate:1, i32:1, ]}, 0x0, v0
	returnundefined
}

# ====================
# STRING

"#;
    let file = erek_abc_file::pandasm::parse_file(PA.as_bytes()).expect("parse pandasm");
    erek_abc_file::encode(&file).expect("encode RNOH ArkTS .abc")
}

#[test]
fn taint_preset_rn_preserves_native_modules_sink_on_hybrid_rnoh_hap() {
    let mut b = HbcBuilder::new(HbcVersion::V99);
    let g = b.add_identifier("global");
    let id_linking = b.add_identifier("Linking");
    let id_get_url = b.add_identifier("getInitialURL");
    let id_nm = b.add_identifier("NativeModules");
    let id_custom = b.add_identifier("CustomNative");
    let id_send = b.add_identifier("send");
    let id_intent = b.add_identifier("IntentAndroid");
    let id_open_url = b.add_identifier("openURL");
    let id_rnc_wv = b.add_identifier("RNCWebView");
    let id_inject_js = b.add_identifier("injectJavaScript");
    let id_tmr = b.add_identifier("TurboModuleRegistry");
    let id_get_enf = b.add_identifier("getEnforcing");
    let id_open_want = b.add_identifier("openWant");
    let s_tm = b.add_string("BridgeLauncher");

    let emit_nm_call = |ops: &mut Vec<HbcOp>, mod_id, method_id| {
        ops.extend([
            HbcOp::TryGetById {
                dst: Reg(4),
                obj: Reg(0),
                cache_idx: 0,
                name_id: id_nm,
            },
            HbcOp::GetById {
                dst: Reg(5),
                obj: Reg(4),
                cache_idx: 0,
                name_id: mod_id,
            },
            HbcOp::GetById {
                dst: Reg(6),
                obj: Reg(5),
                cache_idx: 0,
                name_id: method_id,
            },
            HbcOp::Call2 {
                dst: Reg(7),
                callee: Reg(6),
                arg0: Reg(5),
                arg1: Reg(3),
            },
        ]);
    };

    let mut ops = vec![
        HbcOp::GetGlobalObject { dst: Reg(0) },
        HbcOp::TryGetById {
            dst: Reg(1),
            obj: Reg(0),
            cache_idx: 0,
            name_id: id_linking,
        },
        HbcOp::GetById {
            dst: Reg(2),
            obj: Reg(1),
            cache_idx: 1,
            name_id: id_get_url,
        },
        HbcOp::Call1 {
            dst: Reg(3),
            callee: Reg(2),
            arg0: Reg(1),
        },
    ];
    emit_nm_call(&mut ops, id_custom, id_send);
    emit_nm_call(&mut ops, id_intent, id_open_url);
    emit_nm_call(&mut ops, id_rnc_wv, id_inject_js);
    ops.extend([
        HbcOp::TryGetById {
            dst: Reg(4),
            obj: Reg(0),
            cache_idx: 5,
            name_id: id_tmr,
        },
        HbcOp::GetById {
            dst: Reg(5),
            obj: Reg(4),
            cache_idx: 6,
            name_id: id_get_enf,
        },
        HbcOp::LoadConstString {
            dst: Reg(6),
            str_id: s_tm,
        },
        HbcOp::Call2 {
            dst: Reg(4),
            callee: Reg(5),
            arg0: Reg(4),
            arg1: Reg(6),
        },
        HbcOp::GetById {
            dst: Reg(5),
            obj: Reg(4),
            cache_idx: 7,
            name_id: id_open_want,
        },
        HbcOp::Call2 {
            dst: Reg(8),
            callee: Reg(5),
            arg0: Reg(4),
            arg1: Reg(3),
        },
        HbcOp::Ret { value: Reg(8) },
    ]);
    b.add_function(FunctionSpec::new(g, 1, 9, ops));
    let hbc = b.build().expect("build hybrid RN+RNOH .hbc");
    let abc = synth_rnoh_arkts_abc_with_webview_stub();
    let hap_bytes = rnoh_hybrid_hap(&abc, &hbc);

    let dir = tempdir("taint-hybrid-preset-rn");
    let hap_path = dir.join("hybrid_rn.hap");
    std::fs::write(&hap_path, &hap_bytes).expect("write hybrid_rn.hap");
    assert_hybrid_preset_rn_and_rnoh(&hap_path, &hap_bytes);
}

fn assert_hybrid_preset_rn_and_rnoh(hap_path: &std::path::Path, hap_bytes: &[u8]) {
    let rn_out = run_erek_ok(&[
        "taint",
        hap_path.to_str().expect("utf8"),
        "--all",
        "--preset",
        "rn",
        "--json",
    ]);
    let rn_val: serde_json::Value = serde_json::from_slice(&rn_out.stdout).expect("rn taint json");
    let rn_hits = rn_val["hits"].as_array().expect("rn hits array");
    assert!(
        rn_hits
            .iter()
            .any(|h| h["sink"] == "NativeModules.IntentAndroid.openURL"),
        "expected RN008 NativeModules.IntentAndroid.openURL under --preset rn, got hits={rn_hits:?}"
    );
    assert!(
        rn_hits
            .iter()
            .any(|h| h["sink"] == "NativeModules.RNCWebView.injectJavaScript"),
        "expected RN008 NativeModules.RNCWebView.injectJavaScript preserved (not rewritten by RNOH linker) under --preset rn, got hits={rn_hits:?}"
    );
    assert!(
        !rn_hits.iter().any(|h| h["sink"]
            .as_str()
            .is_some_and(|s| s.contains("startAbility"))),
        "--preset rn must not run RNOH cross-language linking, got hits={rn_hits:?}"
    );

    let mods =
        input::load_bytes(hap_bytes, "hybrid_rn.hap", ModuleSelection::All).expect("load all");
    let rn_cfg = taint::resolve_config(None, Some("rn")).expect("resolve rn preset");
    let rn_lib = taint::report_linked(&mods, &rn_cfg).expect("report_linked --preset rn");
    assert_eq!(rn_lib.hits.len(), rn_hits.len());

    let rnoh_out = run_erek_ok(&[
        "taint",
        hap_path.to_str().expect("utf8"),
        "--all",
        "--preset",
        "rnoh",
        "--json",
    ]);
    let rnoh_val: serde_json::Value =
        serde_json::from_slice(&rnoh_out.stdout).expect("rnoh taint json");
    let rnoh_hits = rnoh_val["hits"].as_array().expect("rnoh hits array");
    assert!(
        rnoh_hits.iter().any(|h| h["sink"]
            .as_str()
            .is_some_and(|s| s.contains("startAbility"))),
        "expected RNOH cross-bridge startAbility hit under --preset rnoh, got hits={rnoh_hits:?}"
    );

    // Default auto (`platform_model == None`) on a hybrid container also routes through RNOH linking.
    let mut auto_cfg = taint::resolve_config(None, Some("rnoh")).expect("resolve base rules");
    auto_cfg.platform_model = None;
    let auto_lib = taint::report_linked(&mods, &auto_cfg).expect("report_linked auto");
    assert!(
        auto_lib
            .hits
            .iter()
            .any(|h| h.sink.contains("startAbility")),
        "default auto hybrid linking must route registered TurboModules, got {:?}",
        auto_lib.hits
    );
}
