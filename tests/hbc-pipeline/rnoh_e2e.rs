//! End-to-end hybrid RNOH `.hap` (`ets/modules.abc` + `resources/rawfile/bundle.harmony.js`)
//! cross-crate integration gate across `erek-pkg`, `erek-{abc,hbc}-file`,
//! `erek-{abc,hbc}-lift`, `erek-model-rnoh`, `erek-decompile`, `erek-opt`, and
//! `erek-{abc,hbc}-lower` (`#111`, `ADR-26` §3).

use erek_abc::pandasm::parse_file;
use erek_decompile::{EmitOptions, decompile_module};
use erek_hbc::{FunctionSpec, HbcBuilder, HbcFile, HbcOp, HbcVersion, Reg};
use erek_hbc_ir::lower::lower_to_hbc_v99;
use erek_ir::verify::verify_module;
use erek_model_rnoh::{
    discover_rnoh_from_hap_bytes, link_rnoh_modules, rnoh_preset, run_rnoh_taint,
};

fn crc32_ieee(data: &[u8]) -> u32 {
    let mut crc: u32 = 0xFFFF_FFFF;
    for &b in data {
        crc ^= u32::from(b);
        for _ in 0..8 {
            let mask = (crc & 1).wrapping_neg();
            crc = (crc >> 1) ^ (0xEDB8_8320 & mask);
        }
    }
    !crc
}

fn build_stored_zip(entries: &[(&str, &[u8])]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut cd = Vec::new();
    for &(name, data) in entries {
        let local_off = out.len() as u32;
        let crc = crc32_ieee(data);
        let len = data.len() as u32;
        let nb = name.as_bytes();
        out.extend_from_slice(&0x0403_4B50u32.to_le_bytes());
        out.extend_from_slice(&20u16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&crc.to_le_bytes());
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(&(nb.len() as u16).to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(nb);
        out.extend_from_slice(data);

        cd.extend_from_slice(&0x0201_4B50u32.to_le_bytes());
        cd.extend_from_slice(&20u16.to_le_bytes());
        cd.extend_from_slice(&20u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&crc.to_le_bytes());
        cd.extend_from_slice(&len.to_le_bytes());
        cd.extend_from_slice(&len.to_le_bytes());
        cd.extend_from_slice(&(nb.len() as u16).to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u16.to_le_bytes());
        cd.extend_from_slice(&0u32.to_le_bytes());
        cd.extend_from_slice(&local_off.to_le_bytes());
        cd.extend_from_slice(nb);
    }
    let cd_off = out.len() as u32;
    let cd_len = cd.len() as u32;
    out.extend_from_slice(&cd);
    out.extend_from_slice(&0x0605_4B50u32.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&(entries.len() as u16).to_le_bytes());
    out.extend_from_slice(&(entries.len() as u16).to_le_bytes());
    out.extend_from_slice(&cd_len.to_le_bytes());
    out.extend_from_slice(&cd_off.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out
}

#[test]
fn l1_hybrid_rnoh_hap_full_pipeline_taint_decompile_and_dual_rewrite() {
    // 1. Synthesize ArkTS .abc with BridgeNavTurboModule.launchTarget(url) -> startAbility
    let pa = br#"# source binary: modules.abc

# ====================
# LITERALS

0 0x100 { 4 [ string:"launchTarget", method:launchTarget, method_affiliate:1, i32:1, ]}

# ====================
# RECORDS

# ====================
# METHODS

.language ECMAScript
.function any BridgeNavTurboModule(any a0, any a1, any a2, any a3) <static> {
	lda a2
	return
}

.language ECMAScript
.function any launchTarget(any a0, any a1, any a2, any a3) <static> {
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
	defineclasswithbuffer 0x1, BridgeNavTurboModule:(any,any,any,any), { 4 [ string:"launchTarget", method:launchTarget, method_affiliate:1, i32:1, ]}, 0x0, v0
	returnundefined
}

# ====================
# STRING

"#;
    let abc_file = parse_file(pa).expect("parse ArkTS pandasm");
    let abc_bytes = erek_abc::encode(&abc_file).expect("encode .abc");

    // 2. Synthesize RN v99 .hbc calling Linking.getInitialURL().then((u) => TurboModuleRegistry.getEnforcing("BridgeNav").launchTarget(u))
    let mut hb = HbcBuilder::new(HbcVersion::V99);
    let s_global = hb.add_string("global");
    let s_on_url = hb.add_string("onInitialUrl");
    let s_linking = hb.add_string("Linking");
    let s_get_url = hb.add_string("getInitialURL");
    let s_then = hb.add_string("then");
    let s_tmr = hb.add_string("TurboModuleRegistry");
    let s_get_enf = hb.add_string("getEnforcing");
    let s_mod = hb.add_string("BridgeNav");
    let s_launch = hb.add_string("launchTarget");

    hb.add_function(FunctionSpec::new(
        s_global,
        1,
        10,
        vec![
            HbcOp::GetGlobalObject { dst: Reg(0) },
            HbcOp::GetById {
                dst: Reg(1),
                obj: Reg(0),
                cache_idx: 1,
                name_id: s_linking,
            },
            HbcOp::GetById {
                dst: Reg(2),
                obj: Reg(1),
                cache_idx: 2,
                name_id: s_get_url,
            },
            HbcOp::Call1 {
                dst: Reg(3),
                callee: Reg(2),
                arg0: Reg(1),
            },
            HbcOp::GetById {
                dst: Reg(4),
                obj: Reg(3),
                cache_idx: 3,
                name_id: s_then,
            },
            HbcOp::CreateFunctionEnvironment {
                dst: Reg(5),
                size: 1,
            },
            HbcOp::CreateClosure {
                dst: Reg(6),
                env: Reg(5),
                func_id: erek_hbc::isa::FunctionId(1),
            },
            HbcOp::Call2 {
                dst: Reg(7),
                callee: Reg(4),
                arg0: Reg(3),
                arg1: Reg(6),
            },
            HbcOp::Ret { value: Reg(7) },
        ],
    ));
    hb.add_function(FunctionSpec::new(
        s_on_url,
        2,
        10,
        vec![
            HbcOp::LoadParam {
                dst: Reg(0),
                param_idx: 1,
            },
            HbcOp::GetGlobalObject { dst: Reg(1) },
            HbcOp::GetById {
                dst: Reg(2),
                obj: Reg(1),
                cache_idx: 1,
                name_id: s_tmr,
            },
            HbcOp::GetById {
                dst: Reg(3),
                obj: Reg(2),
                cache_idx: 2,
                name_id: s_get_enf,
            },
            HbcOp::LoadConstString {
                dst: Reg(4),
                str_id: s_mod,
            },
            HbcOp::Call2 {
                dst: Reg(5),
                callee: Reg(3),
                arg0: Reg(2),
                arg1: Reg(4),
            },
            HbcOp::GetById {
                dst: Reg(6),
                obj: Reg(5),
                cache_idx: 3,
                name_id: s_launch,
            },
            HbcOp::Call2 {
                dst: Reg(7),
                callee: Reg(6),
                arg0: Reg(5),
                arg1: Reg(0),
            },
            HbcOp::Ret { value: Reg(7) },
        ],
    ));
    let hbc_bytes = hb.build().expect("build v99 .hbc");

    // 3. Pack into a hybrid RNOH .hap with magic-sniffed .js filename
    let module_json = br#"{"module":{"name":"entry","type":"entry"}}"#;
    let hap_bytes = build_stored_zip(&[
        ("module.json", module_json),
        ("ets/modules.abc", &abc_bytes),
        ("resources/rawfile/bundle.harmony.js", &hbc_bytes),
    ]);

    let (pkg_mods, layout) = discover_rnoh_from_hap_bytes(&hap_bytes).expect("unpack RNOH hap");
    assert!(layout.is_hybrid_rnoh());
    assert_eq!(layout.abc_indices.len(), 1);
    assert_eq!(layout.hbc_indices.len(), 1);

    let abc_dec =
        erek_abc::decode(pkg_mods[layout.abc_indices[0]].data.as_slice()).expect("dec abc");
    let hbc_dec =
        HbcFile::decode(pkg_mods[layout.hbc_indices[0]].data.as_slice()).expect("dec hbc");

    let mut abc_ir = erek_abc_ir::lift::lift_file(&abc_dec).expect("lift abc");
    let mut hbc_ir = erek_hbc_ir::lift::lift_hbc(&hbc_dec).expect("lift hbc");
    assert!(verify_module(&abc_ir).is_ok());
    assert!(verify_module(&hbc_ir).is_ok());

    // Decompile both modules cleanly
    let dec_abc = decompile_module(&abc_ir, &EmitOptions::default());
    let dec_hbc = decompile_module(&hbc_ir, &EmitOptions::default());
    assert_eq!(dec_abc.stats.functions_with_fallbacks, 0);
    assert_eq!(dec_hbc.stats.functions_with_fallbacks, 0);
    assert!(dec_hbc.text.contains("BridgeNav"));

    // Cross-bridge link + RNOH taint
    let cfg = rnoh_preset();
    let (linked_ir, taint_rep, link_rep) = run_rnoh_taint(
        vec![("ets/modules.abc".to_owned(), abc_ir.clone())],
        vec![(
            "resources/rawfile/bundle.harmony.js".to_owned(),
            hbc_ir.clone(),
        )],
        &cfg,
    );
    assert!(verify_module(&linked_ir).is_ok());
    assert!(
        link_rep
            .linked_turbo_modules
            .contains(&"BridgeNav".to_owned())
    );
    assert!(
        taint_rep
            .hits
            .iter()
            .any(|h| h.sink.contains("startAbility")),
        "expected cross-bridge RNOH001 SinkHit on startAbility, got: {:?}",
        taint_rep.hits
    );

    // Also verify standalone link_rnoh_modules + dual-pillar opt + rewrite
    let (linked_only, _) = link_rnoh_modules(
        vec![("ets/modules.abc".to_owned(), abc_ir.clone())],
        vec![(
            "resources/rawfile/bundle.harmony.js".to_owned(),
            hbc_ir.clone(),
        )],
    );
    assert!(verify_module(&linked_only).is_ok());

    erek_opt::optimize_module(&mut abc_ir);
    erek_opt::optimize_module(&mut hbc_ir);
    let rw_abc_file = erek_abc_ir::lower::rewrite_file(
        &abc_ir,
        &abc_dec,
        erek_abc_ir::lower::LowerOptions::default(),
    )
    .expect("rewrite abc");
    let rw_abc_bytes = erek_abc::encode(&rw_abc_file).expect("encode rewritten abc");
    assert!(erek_abc::decode(&rw_abc_bytes).is_ok());

    let rw_hbc_bytes = lower_to_hbc_v99(&hbc_ir).expect("rewrite hbc to v99");
    let rw_hbc_dec = HbcFile::decode(&rw_hbc_bytes).expect("decode rewritten v99 hbc");
    assert_eq!(rw_hbc_dec.header.version, HbcVersion::V99);
}
