//! Shared hermetic `.hap` ZIP, `.abc`, and `v99` `.hbc` synthesis helpers for
//! `erek-model-rnoh` L1 cross-bridge integration tests (`ADR-26` §3, `#111`).

#![allow(
    dead_code,
    reason = "shared integration test helpers used selectively across integration suites"
)]

use erek_abc_file::decode as decode_abc;
use erek_abc_lift::lift_file;
use erek_hbc_file::HbcFile;
use erek_hbc_lift::lift_hbc;
use erek_ir::{Module, verify_module};
use erek_model_rnoh::{RnohContainerLayout, discover_rnoh_from_hap_bytes};
use erek_pkg::ContainerKind;

pub const RNOH_MODULE_JSON: &[u8] = br#"{
  "module": {
    "name": "entry",
    "type": "entry",
    "srcEntry": "./ets/entryability/EntryAbility.ets",
    "abilities": [
      {
        "name": "EntryAbility",
        "srcEntry": "./ets/entryability/EntryAbility.ets"
      }
    ]
  }
}"#;

fn crc32(data: &[u8]) -> u32 {
    let mut crc = 0xFFFF_FFFFu32;
    for &b in data {
        crc ^= u32::from(b);
        for _ in 0..8 {
            let mask = (crc & 1).wrapping_neg();
            crc = (crc >> 1) ^ (0xEDB8_8320 & mask);
        }
    }
    !crc
}

fn w16(out: &mut Vec<u8>, v: u16) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn w32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

/// Build an in-memory STORED `.hap` ZIP archive from `(entry_name, bytes)` pairs.
pub fn build_stored_zip(entries: &[(&str, &[u8])]) -> Vec<u8> {
    const LOCAL_SIG: u32 = 0x0403_4B50;
    const CD_SIG: u32 = 0x0201_4B50;
    const EOCD_SIG: u32 = 0x0605_4B50;

    let mut out = Vec::new();
    let mut local_offsets = Vec::with_capacity(entries.len());
    let mut crcs = Vec::with_capacity(entries.len());

    for &(name, data) in entries {
        local_offsets.push(out.len() as u32);
        let c = crc32(data);
        crcs.push(c);
        w32(&mut out, LOCAL_SIG);
        w16(&mut out, 20);
        w16(&mut out, 0);
        w16(&mut out, 0); // STORED
        w16(&mut out, 0);
        w16(&mut out, 0);
        w32(&mut out, c);
        w32(&mut out, data.len() as u32);
        w32(&mut out, data.len() as u32);
        w16(&mut out, name.len() as u16);
        w16(&mut out, 0);
        out.extend_from_slice(name.as_bytes());
        out.extend_from_slice(data);
    }

    let cd_offset = out.len() as u32;
    for (idx, &(name, data)) in entries.iter().enumerate() {
        w32(&mut out, CD_SIG);
        w16(&mut out, 20);
        w16(&mut out, 20);
        w16(&mut out, 0);
        w16(&mut out, 0); // STORED
        w16(&mut out, 0);
        w16(&mut out, 0);
        w32(&mut out, crcs[idx]);
        w32(&mut out, data.len() as u32);
        w32(&mut out, data.len() as u32);
        w16(&mut out, name.len() as u16);
        w16(&mut out, 0);
        w16(&mut out, 0);
        w16(&mut out, 0);
        w16(&mut out, 0);
        w32(&mut out, 0);
        w32(&mut out, local_offsets[idx]);
        out.extend_from_slice(name.as_bytes());
    }
    let cd_size = (out.len() as u32) - cd_offset;
    w32(&mut out, EOCD_SIG);
    w16(&mut out, 0);
    w16(&mut out, 0);
    w16(&mut out, entries.len() as u16);
    w16(&mut out, entries.len() as u16);
    w32(&mut out, cd_size);
    w32(&mut out, cd_offset);
    w16(&mut out, 0);
    out
}

pub type NamedModule = (String, Module);
pub type LiftedRnohHap = (Vec<NamedModule>, Vec<NamedModule>, RnohContainerLayout);

/// Build a canonical RNOH Stage `.hap` (`module.json` + `ets/modules.abc` +
/// `resources/rawfile/bundle.harmony.js`), unpack via `discover_rnoh_from_hap_bytes`,
/// and lift all `.abc` + `.hbc` payloads into verified `erek_ir::Module`s.
pub fn build_and_lift_rnoh_hap(abc_bytes: &[u8], hbc_bytes: &[u8]) -> LiftedRnohHap {
    let hap = build_stored_zip(&[
        ("module.json", RNOH_MODULE_JSON),
        ("ets/modules.abc", abc_bytes),
        ("resources/rawfile/bundle.harmony.js", hbc_bytes),
    ]);
    let (pkg_mods, layout) = discover_rnoh_from_hap_bytes(&hap).expect("unpack RNOH .hap");
    assert!(
        layout.is_hybrid_rnoh(),
        "expected hybrid RNOH layout: {layout:?}"
    );
    assert_eq!(layout.abc_indices.len(), 1);
    assert_eq!(layout.hbc_indices.len(), 1);

    let mut abc_ir = Vec::new();
    for &idx in &layout.abc_indices {
        let pm = &pkg_mods[idx];
        assert_eq!(pm.container_kind, ContainerKind::HarmonyModule);
        let decoded = decode_abc(pm.data.as_slice()).expect("decode .abc");
        let lifted = lift_file(&decoded).expect("lift .abc");
        assert!(
            verify_module(&lifted).is_ok(),
            "lifted .abc failed verify_module"
        );
        abc_ir.push((pm.entry_name.clone(), lifted));
    }
    let mut hbc_ir = Vec::new();
    for &idx in &layout.hbc_indices {
        let pm = &pkg_mods[idx];
        let decoded = HbcFile::decode(pm.data.as_slice()).expect("decode v99 .hbc");
        let lifted = lift_hbc(&decoded).expect("lift v99 .hbc");
        assert!(
            verify_module(&lifted).is_ok(),
            "lifted .hbc failed verify_module"
        );
        hbc_ir.push((pm.entry_name.clone(), lifted));
    }
    (abc_ir, hbc_ir, layout)
}

/// Assemble pandasm `.pa` text into a binary `.abc` container via
/// `erek_abc_file::pandasm::parse_file` + `erek_abc_file::encode`.
pub fn assemble_abc(pa_text: &str, async_methods: &[&str]) -> Vec<u8> {
    let mut file = erek_abc_file::pandasm::parse_file(pa_text.as_bytes()).expect("parse pandasm");
    if !async_methods.is_empty() {
        for cls in file.classes.values_mut() {
            for m in &mut cls.methods {
                if let Some(name) = file.strings.resolve(m.name)
                    && async_methods.contains(&name)
                {
                    m.function_kind = erek_abc_file::FunctionKind::AsyncFunction;
                }
            }
        }
    }
    erek_abc_file::encode(&file).expect("encode .abc")
}

/// Synthesize an in-memory ArkTS `.abc` container defining:
/// - `BridgeLauncherTurboModule` (`openWant(url)` -> `this.ctx.uiAbilityContext.startAbility(url)`
///   + `@ohos.file.fs.openSync(url)`), and
/// - `PushBridgeTurboModule` (`dispatchPush()` -> `@ohos.identifier.oaid.getOAID()`
///   -> `this.ctx.rnInstance.emitDeviceEvent("onPushSecret", secret)`).
pub fn synth_launcher_and_push_abc() -> Vec<u8> {
    const PA: &str = r#"# source binary: modules.abc

# ====================
# LITERALS

0 0x100 { 2 [
	MODULE_REQUEST_ARRAY: {
		0 : @ohos.file.fs,
		1 : @ohos.identifier.oaid,
	};
	ModuleTag: REGULAR_IMPORT, local_name: fs, import_name: default, module_request: @ohos.file.fs;
	ModuleTag: REGULAR_IMPORT, local_name: getOAID, import_name: getOAID, module_request: @ohos.identifier.oaid;
]}
1 0x200 { 4 [ string:"openWant", method:openWant, method_affiliate:1, i32:1, ]}
2 0x300 { 4 [ string:"dispatchPush", method:dispatchPush, method_affiliate:0, i32:1, ]}

# ====================
# RECORDS

.record _ESModuleRecord {
	u32 EntryArkTs = 0x100
}

# ====================
# METHODS

.language ECMAScript
.function any BridgeLauncherTurboModule(any a0, any a1, any a2, any a3) <static> {
	lda a2
	return
}

.language ECMAScript
.function any PushBridgeTurboModule(any a0, any a1, any a2, any a3) <static> {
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
	ldexternalmodulevar 0x0
	sta v1
	ldobjbyname 0x4, "openSync"
	callthis1 0x5, v1, a3
	returnundefined
}

.language ECMAScript
.function any dispatchPush(any a0, any a1, any a2) <static> {
	ldexternalmodulevar 0x1
	callarg0 0x0
	sta v0
	lda.str "onPushSecret"
	sta v1
	lda a2
	ldobjbyname 0x1, "ctx"
	ldobjbyname 0x2, "rnInstance"
	sta v2
	ldobjbyname 0x3, "emitDeviceEvent"
	callthis2 0x4, v2, v1, v0
	returnundefined
}

.language ECMAScript
.function any func_main_0(any a0, any a1, any a2) <static> {
	tryldglobalbyname 0x0, "UITurboModule"
	sta v0
	defineclasswithbuffer 0x1, BridgeLauncherTurboModule:(any,any,any,any), { 4 [ string:"openWant", method:openWant, method_affiliate:1, i32:1, ]}, 0x0, v0
	defineclasswithbuffer 0x2, PushBridgeTurboModule:(any,any,any,any), { 4 [ string:"dispatchPush", method:dispatchPush, method_affiliate:0, i32:1, ]}, 0x0, v0
	returnundefined
}

# ====================
# STRING

"#;
    assemble_abc(PA, &[])
}
