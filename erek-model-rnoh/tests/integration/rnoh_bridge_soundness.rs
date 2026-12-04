//! Cross-bridge channel isolation, `callRNFunction` event-bus dispatch,
//! rewritten `NativeModules` alias preservation, Metro numeric/lexical carriers,
//! and `try/catch` soundness tests for `erek-model-rnoh` (`ADR-26` §3, `#111`).

use crate::common::{assemble_abc, build_and_lift_rnoh_hap, synth_launcher_and_push_abc};
use erek_analysis::callgraph::ChannelDomain;
use erek_analysis::module_link::ModuleLinkTable;
use erek_hbc_file::{
    FunctionId, FunctionSpec, HbcBuilder, HbcOp, HbcVersion, Label, LabelExceptionHandler,
    Reg as HbcReg, SldValue, call_this_reg_for,
};
use erek_ir::verify_module;
use erek_model_rn::RN_BRIDGE_PAYLOAD_GLOBAL;
use erek_model_rnoh::{
    RNOH_SPECIFIER_POLICY, build_rnoh_reactive_index, rnoh_preset, run_rnoh_taint,
};
use erek_taint::driver::SourceSpec;

fn synth_h1_abc(emit_device_event: bool) -> Vec<u8> {
    let emit_tail = if emit_device_event {
        r#"	lda.str "token"
	sta v3
	lda a2
	ldobjbyname 0x5, "ctx"
	ldobjbyname 0x6, "rnInstance"
	sta v4
	ldobjbyname 0x7, "emitDeviceEvent"
	callthis2 0x8, v4, v3, v0"#
    } else {
        ""
    };
    let pa = format!(
        r#"# source binary: h1_isolation.abc

# ====================
# LITERALS

0 0x100 {{ 2 [
	MODULE_REQUEST_ARRAY: {{
		0 : @ohos.file.fs,
		1 : @ohos.identifier.oaid,
	}};
	ModuleTag: REGULAR_IMPORT, local_name: fs, import_name: default, module_request: @ohos.file.fs;
	ModuleTag: REGULAR_IMPORT, local_name: getOAID, import_name: getOAID, module_request: @ohos.identifier.oaid;
]}}
1 0x200 {{ 4 [ string:"dispatch", method:dispatch, method_affiliate:0, i32:1, ]}}

# ====================
# RECORDS

.record _ESModuleRecord {{
	u32 H1Mod = 0x100
}}

# ====================
# METHODS

.language ECMAScript
.function any H1BridgeTurboModule(any a0, any a1, any a2, any a3) <static> {{
	lda a2
	return
}}

.language ECMAScript
.function any dispatch(any a0, any a1, any a2) <static> {{
	ldexternalmodulevar 0x1
	callarg0 0x0
	sta v0
	tryldglobalbyname 0x1, "AppStorage"
	sta v1
	lda.str "token"
	sta v2
	lda v1
	ldobjbyname 0x2, "setOrCreate"
	callthis2 0x3, v1, v2, v0
	tryldglobalbyname 0x9, "LocalStorage"
	sta v1
	newobjrange 0xa, 0x1, v1
	sta v1
	lda.str "k"
	sta v2
	lda v1
	ldobjbyname 0xb, "get"
	callthis1 0xc, v1, v2
	sta v2
	ldexternalmodulevar 0x0
	sta v1
	ldobjbyname 0xd, "openSync"
	callthis1 0xe, v1, v2
{emit_tail}
	returnundefined
}}

.language ECMAScript
.function any func_main_0(any a0, any a1, any a2) <static> {{
	tryldglobalbyname 0x0, "UITurboModule"
	sta v0
	defineclasswithbuffer 0x1, H1BridgeTurboModule:(any,any,any,any), {{ 4 [ string:"dispatch", method:dispatch, method_affiliate:0, i32:1, ]}}, 0x0, v0
	returnundefined
}}

# ====================
# STRING

"#
    );
    assemble_abc(&pa, &[])
}

/// `H1`: 4-domain channel isolation (`AppStorage` `DOMAIN_0` vs `DeviceEventEmitter`
/// `DOMAIN_2`, and `MMKV` `DOMAIN_3` vs `LocalStorage` `DOMAIN_1`) while real
/// `rnInstance.emitDeviceEvent("token", secret)` DOES trigger `addListener("token", sink)`.
#[test]
fn h1_four_domain_channel_isolation_and_emit_device_event_positive() {
    let hbc_bytes = {
        let mut b = HbcBuilder::new(HbcVersion::V99);
        let g = b.add_identifier("global");
        let on_tok = b.add_identifier("onTok");
        let id_clip = b.add_identifier("Clipboard");
        let id_get_str = b.add_identifier("getString");
        let id_mmkv = b.add_identifier("MMKV");
        let id_set = b.add_identifier("set");
        let id_dee = b.add_identifier("DeviceEventEmitter");
        let id_add = b.add_identifier("addListener");
        let id_wv = b.add_identifier("WebView");
        let id_inj = b.add_identifier("injectJavaScript");
        let s_k = b.add_string("k");
        let s_tok = b.add_string("token");
        let frame_sz = 12u32;
        let this_slot = call_this_reg_for(HbcVersion::V99, frame_sz).expect("v99 this slot");

        b.add_function(FunctionSpec::new(
            g,
            1,
            frame_sz,
            vec![
                HbcOp::GetGlobalObject { dst: HbcReg(0) },
                HbcOp::TryGetById {
                    dst: HbcReg(1),
                    obj: HbcReg(0),
                    cache_idx: 0,
                    name_id: id_clip,
                },
                HbcOp::GetById {
                    dst: HbcReg(2),
                    obj: HbcReg(1),
                    cache_idx: 1,
                    name_id: id_get_str,
                },
                HbcOp::Call1 {
                    dst: HbcReg(3),
                    callee: HbcReg(2),
                    arg0: HbcReg(1),
                },
                HbcOp::TryGetById {
                    dst: HbcReg(4),
                    obj: HbcReg(0),
                    cache_idx: 2,
                    name_id: id_mmkv,
                },
                HbcOp::CreateThisForNew {
                    dst: HbcReg(5),
                    closure: HbcReg(4),
                    cache_idx: 0,
                },
                HbcOp::Mov {
                    dst: this_slot,
                    src: HbcReg(5),
                },
                HbcOp::CallWithNewTarget {
                    dst: HbcReg(6),
                    callee: HbcReg(4),
                    new_target: HbcReg(4),
                    argc: 1,
                },
                HbcOp::SelectObject {
                    dst: HbcReg(5),
                    this_obj: HbcReg(5),
                    constructed: HbcReg(6),
                },
                HbcOp::GetById {
                    dst: HbcReg(6),
                    obj: HbcReg(5),
                    cache_idx: 3,
                    name_id: id_set,
                },
                HbcOp::LoadConstString {
                    dst: HbcReg(7),
                    str_id: s_k,
                },
                HbcOp::Call3 {
                    dst: HbcReg(8),
                    callee: HbcReg(6),
                    arg0: HbcReg(5),
                    arg1: HbcReg(7),
                    arg2: HbcReg(3),
                },
                HbcOp::TryGetById {
                    dst: HbcReg(1),
                    obj: HbcReg(0),
                    cache_idx: 4,
                    name_id: id_dee,
                },
                HbcOp::GetById {
                    dst: HbcReg(2),
                    obj: HbcReg(1),
                    cache_idx: 5,
                    name_id: id_add,
                },
                HbcOp::LoadConstString {
                    dst: HbcReg(3),
                    str_id: s_tok,
                },
                HbcOp::LoadConstUndefined { dst: HbcReg(6) },
                HbcOp::CreateClosure {
                    dst: HbcReg(7),
                    env: HbcReg(6),
                    func_id: FunctionId(1),
                },
                HbcOp::Call3 {
                    dst: HbcReg(8),
                    callee: HbcReg(2),
                    arg0: HbcReg(1),
                    arg1: HbcReg(3),
                    arg2: HbcReg(7),
                },
                HbcOp::Ret { value: HbcReg(8) },
            ],
        ));
        b.add_function(FunctionSpec::new(
            on_tok,
            2,
            6,
            vec![
                HbcOp::LoadParam {
                    dst: HbcReg(0),
                    param_idx: 1,
                },
                HbcOp::GetGlobalObject { dst: HbcReg(1) },
                HbcOp::TryGetById {
                    dst: HbcReg(2),
                    obj: HbcReg(1),
                    cache_idx: 0,
                    name_id: id_wv,
                },
                HbcOp::GetById {
                    dst: HbcReg(3),
                    obj: HbcReg(2),
                    cache_idx: 1,
                    name_id: id_inj,
                },
                HbcOp::Call2 {
                    dst: HbcReg(4),
                    callee: HbcReg(3),
                    arg0: HbcReg(2),
                    arg1: HbcReg(0),
                },
                HbcOp::Ret { value: HbcReg(4) },
            ],
        ));
        b.build().expect("build H1 v99 .hbc")
    };

    let mut cfg = rnoh_preset();
    cfg.sources.retain(
        |s| !matches!(s, SourceSpec::GlobalLoad { name } if name == RN_BRIDGE_PAYLOAD_GLOBAL),
    );

    let (abc_neg, hbc_neg, _) = build_and_lift_rnoh_hap(&synth_h1_abc(false), &hbc_bytes);
    let (linked_neg, rep_neg, link_neg) = run_rnoh_taint(abc_neg, hbc_neg, &cfg);
    assert!(verify_module(&linked_neg).is_ok());
    assert!(link_neg.linked_event_channels.is_empty());
    let links_neg = ModuleLinkTable::build_with_policy(&linked_neg, None, RNOH_SPECIFIER_POLICY);
    let ridx = build_rnoh_reactive_index(&linked_neg, &links_neg);
    assert_eq!(
        ridx.channel_write_site_count[ChannelDomain::DOMAIN_0.idx()],
        1
    );
    assert_eq!(
        ridx.channel_write_site_count[ChannelDomain::DOMAIN_3.idx()],
        1
    );
    let neg_sinks: Vec<&str> = rep_neg.hits.iter().map(|h| h.sink.as_str()).collect();
    assert!(
        !neg_sinks.contains(&"WebView.injectJavaScript"),
        "DOMAIN_0 leaked to DOMAIN_2: {neg_sinks:?}"
    );
    assert!(
        !neg_sinks.contains(&"@ohos.file.fs.openSync"),
        "DOMAIN_3 leaked to DOMAIN_1: {neg_sinks:?}"
    );

    let (abc_pos, hbc_pos, _) = build_and_lift_rnoh_hap(&synth_h1_abc(true), &hbc_bytes);
    let (linked_pos, rep_pos, link_pos) = run_rnoh_taint(abc_pos, hbc_pos, &rnoh_preset());
    assert!(verify_module(&linked_pos).is_ok());
    assert_eq!(link_pos.linked_event_channels, vec!["token"]);
    let pos_sinks: Vec<&str> = rep_pos.hits.iter().map(|h| h.sink.as_str()).collect();
    assert!(
        pos_sinks.contains(&"WebView.injectJavaScript"),
        "missing emitDeviceEvent hit: {pos_sinks:?}"
    );
    assert!(
        !pos_sinks.contains(&"@ohos.file.fs.openSync"),
        "DOMAIN_3 leaked to DOMAIN_1: {pos_sinks:?}"
    );
}

/// `H2`: `ctx.rnInstance.callRNFunction("RCTDeviceEventEmitter", "emit", ["authToken", secret])`
/// flows across the RNOH event bus into `DeviceEventEmitter.addListener("authToken", sink)`.
#[test]
fn h2_call_rn_function_rct_device_event_emitter_emit_flows_to_listener() {
    const PA_H2: &str = r#"# source binary: h2_call_rn.abc

# ====================
# LITERALS

0 0x100 { 1 [
	MODULE_REQUEST_ARRAY: {
		0 : @ohos.identifier.oaid,
	};
	ModuleTag: REGULAR_IMPORT, local_name: getOAID, import_name: getOAID, module_request: @ohos.identifier.oaid;
]}
1 0x200 { 4 [ string:"emitAuth", method:emitAuth, method_affiliate:0, i32:1, ]}

# ====================
# RECORDS

.record _ESModuleRecord {
	u32 H2Mod = 0x100
}

# ====================
# METHODS

.language ECMAScript
.function any AuthBridgeTurboModule(any a0, any a1, any a2, any a3) <static> {
	lda a2
	return
}

.language ECMAScript
.function any emitAuth(any a0, any a1, any a2) <static> {
	ldexternalmodulevar 0x0
	callarg0 0x0
	sta v0
	createemptyarray 0x1
	sta v1
	lda.str "authToken"
	stownbyindex 0x2, v1, 0x0
	lda v0
	stownbyindex 0x3, v1, 0x1
	lda a2
	ldobjbyname 0x4, "ctx"
	ldobjbyname 0x5, "rnInstance"
	sta v2
	lda.str "RCTDeviceEventEmitter"
	sta v3
	lda.str "emit"
	sta v4
	lda v2
	ldobjbyname 0x6, "callRNFunction"
	callthis3 0x7, v2, v3, v4, v1
	returnundefined
}

.language ECMAScript
.function any func_main_0(any a0, any a1, any a2) <static> {
	tryldglobalbyname 0x0, "UITurboModule"
	sta v0
	defineclasswithbuffer 0x1, AuthBridgeTurboModule:(any,any,any,any), { 4 [ string:"emitAuth", method:emitAuth, method_affiliate:0, i32:1, ]}, 0x0, v0
	returnundefined
}

# ====================
# STRING

"#;
    let abc_bytes = assemble_abc(PA_H2, &[]);
    let hbc_bytes = {
        let mut b = HbcBuilder::new(HbcVersion::V99);
        let g = b.add_identifier("global");
        let on_auth = b.add_identifier("onAuth");
        let id_dee = b.add_identifier("DeviceEventEmitter");
        let id_add = b.add_identifier("addListener");
        let id_wv = b.add_identifier("WebView");
        let id_inj = b.add_identifier("injectJavaScript");
        let s_ev = b.add_string("authToken");
        b.add_function(FunctionSpec::new(
            g,
            1,
            6,
            vec![
                HbcOp::GetGlobalObject { dst: HbcReg(0) },
                HbcOp::TryGetById {
                    dst: HbcReg(1),
                    obj: HbcReg(0),
                    cache_idx: 0,
                    name_id: id_dee,
                },
                HbcOp::GetById {
                    dst: HbcReg(2),
                    obj: HbcReg(1),
                    cache_idx: 1,
                    name_id: id_add,
                },
                HbcOp::LoadConstString {
                    dst: HbcReg(3),
                    str_id: s_ev,
                },
                HbcOp::LoadConstUndefined { dst: HbcReg(4) },
                HbcOp::CreateClosure {
                    dst: HbcReg(5),
                    env: HbcReg(4),
                    func_id: FunctionId(1),
                },
                HbcOp::Call3 {
                    dst: HbcReg(4),
                    callee: HbcReg(2),
                    arg0: HbcReg(1),
                    arg1: HbcReg(3),
                    arg2: HbcReg(5),
                },
                HbcOp::Ret { value: HbcReg(4) },
            ],
        ));
        b.add_function(FunctionSpec::new(
            on_auth,
            2,
            6,
            vec![
                HbcOp::LoadParam {
                    dst: HbcReg(0),
                    param_idx: 1,
                },
                HbcOp::GetGlobalObject { dst: HbcReg(1) },
                HbcOp::TryGetById {
                    dst: HbcReg(2),
                    obj: HbcReg(1),
                    cache_idx: 0,
                    name_id: id_wv,
                },
                HbcOp::GetById {
                    dst: HbcReg(3),
                    obj: HbcReg(2),
                    cache_idx: 1,
                    name_id: id_inj,
                },
                HbcOp::Call2 {
                    dst: HbcReg(4),
                    callee: HbcReg(3),
                    arg0: HbcReg(2),
                    arg1: HbcReg(0),
                },
                HbcOp::Ret { value: HbcReg(4) },
            ],
        ));
        b.build().expect("build H2 v99 .hbc")
    };

    let mut cfg = rnoh_preset();
    cfg.sources.retain(
        |s| !matches!(s, SourceSpec::GlobalLoad { name } if name == RN_BRIDGE_PAYLOAD_GLOBAL),
    );
    let (abc_ir, hbc_ir, _) = build_and_lift_rnoh_hap(&abc_bytes, &hbc_bytes);
    let (linked, taint_report, link_report) = run_rnoh_taint(abc_ir, hbc_ir, &cfg);
    assert!(verify_module(&linked).is_ok());
    assert_eq!(link_report.linked_event_channels, vec!["authToken"]);
    let sinks: Vec<&str> = taint_report.hits.iter().map(|h| h.sink.as_str()).collect();
    assert!(
        sinks.contains(&"WebView.injectJavaScript"),
        "missing H2 callRNFunction hit: {sinks:?}"
    );
}

/// `H3` + `M1`: Rewritten `NativeModules.LinkingManager.openURL(secret)` still fires
/// `RN008` via `RnohNameRules::global_alias_cow`, AND unwired
/// `DeviceEventEmitter.addListener("unwiredEvt", sink)` still receives
/// `RN_BRIDGE_PAYLOAD_GLOBAL` even when ArkTS emits another device event.
#[test]
fn h3_and_m1_rewritten_native_modules_rn008_and_unwired_listener_bridge_payload() {
    const PA_H3_M1: &str = r#"# source binary: h3_m1.abc

# ====================
# LITERALS

0 0x100 { 1 [
	MODULE_REQUEST_ARRAY: {
		0 : @ohos.identifier.oaid,
	};
	ModuleTag: REGULAR_IMPORT, local_name: getOAID, import_name: getOAID, module_request: @ohos.identifier.oaid;
]}
1 0x200 { 4 [ string:"openURL", method:openURL, method_affiliate:1, i32:1, ]}
2 0x300 { 4 [ string:"dispatch", method:dispatch, method_affiliate:0, i32:1, ]}

# ====================
# RECORDS

.record _ESModuleRecord {
	u32 H3M1Mod = 0x100
}

# ====================
# METHODS

.language ECMAScript
.function any LinkingManagerTurboModule(any a0, any a1, any a2, any a3) <static> {
	lda a2
	return
}

.language ECMAScript
.function any WiredPushTurboModule(any a0, any a1, any a2, any a3) <static> {
	lda a2
	return
}

.language ECMAScript
.function any openURL(any a0, any a1, any a2, any a3) <static> {
	returnundefined
}

.language ECMAScript
.function any dispatch(any a0, any a1, any a2) <static> {
	ldexternalmodulevar 0x0
	callarg0 0x0
	sta v0
	lda.str "wiredEvt"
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
	defineclasswithbuffer 0x1, LinkingManagerTurboModule:(any,any,any,any), { 4 [ string:"openURL", method:openURL, method_affiliate:1, i32:1, ]}, 0x0, v0
	defineclasswithbuffer 0x2, WiredPushTurboModule:(any,any,any,any), { 4 [ string:"dispatch", method:dispatch, method_affiliate:0, i32:1, ]}, 0x0, v0
	returnundefined
}

# ====================
# STRING

"#;
    let abc_bytes = assemble_abc(PA_H3_M1, &[]);
    let hbc_bytes = {
        let mut b = HbcBuilder::new(HbcVersion::V99);
        let g = b.add_identifier("global");
        let on_unwired = b.add_identifier("onUnwired");
        let id_clip = b.add_identifier("Clipboard");
        let id_get_str = b.add_identifier("getString");
        let id_nm = b.add_identifier("NativeModules");
        let id_lm = b.add_identifier("LinkingManager");
        let id_open = b.add_identifier("openURL");
        let id_dee = b.add_identifier("DeviceEventEmitter");
        let id_add = b.add_identifier("addListener");
        let s_unwired = b.add_string("unwiredEvt");
        b.add_function(FunctionSpec::new(
            g,
            1,
            9,
            vec![
                HbcOp::GetGlobalObject { dst: HbcReg(0) },
                HbcOp::TryGetById {
                    dst: HbcReg(1),
                    obj: HbcReg(0),
                    cache_idx: 0,
                    name_id: id_clip,
                },
                HbcOp::GetById {
                    dst: HbcReg(2),
                    obj: HbcReg(1),
                    cache_idx: 1,
                    name_id: id_get_str,
                },
                HbcOp::Call1 {
                    dst: HbcReg(3),
                    callee: HbcReg(2),
                    arg0: HbcReg(1),
                },
                HbcOp::TryGetById {
                    dst: HbcReg(4),
                    obj: HbcReg(0),
                    cache_idx: 2,
                    name_id: id_nm,
                },
                HbcOp::GetById {
                    dst: HbcReg(5),
                    obj: HbcReg(4),
                    cache_idx: 3,
                    name_id: id_lm,
                },
                HbcOp::GetById {
                    dst: HbcReg(6),
                    obj: HbcReg(5),
                    cache_idx: 4,
                    name_id: id_open,
                },
                HbcOp::Call2 {
                    dst: HbcReg(7),
                    callee: HbcReg(6),
                    arg0: HbcReg(5),
                    arg1: HbcReg(3),
                },
                HbcOp::TryGetById {
                    dst: HbcReg(1),
                    obj: HbcReg(0),
                    cache_idx: 5,
                    name_id: id_dee,
                },
                HbcOp::GetById {
                    dst: HbcReg(2),
                    obj: HbcReg(1),
                    cache_idx: 6,
                    name_id: id_add,
                },
                HbcOp::LoadConstString {
                    dst: HbcReg(3),
                    str_id: s_unwired,
                },
                HbcOp::LoadConstUndefined { dst: HbcReg(6) },
                HbcOp::CreateClosure {
                    dst: HbcReg(8),
                    env: HbcReg(6),
                    func_id: FunctionId(1),
                },
                HbcOp::Call3 {
                    dst: HbcReg(7),
                    callee: HbcReg(2),
                    arg0: HbcReg(1),
                    arg1: HbcReg(3),
                    arg2: HbcReg(8),
                },
                HbcOp::Ret { value: HbcReg(7) },
            ],
        ));
        b.add_function(FunctionSpec::new(
            on_unwired,
            2,
            4,
            vec![
                HbcOp::LoadParam {
                    dst: HbcReg(0),
                    param_idx: 1,
                },
                HbcOp::DirectEval {
                    dst: HbcReg(1),
                    eval_text: HbcReg(0),
                    is_strict: Some(false),
                },
                HbcOp::Ret { value: HbcReg(1) },
            ],
        ));
        b.build().expect("build H3+M1 v99 .hbc")
    };

    let (abc_ir, hbc_ir, _) = build_and_lift_rnoh_hap(&abc_bytes, &hbc_bytes);
    let (linked, taint_report, link_report) = run_rnoh_taint(abc_ir, hbc_ir, &rnoh_preset());
    assert!(verify_module(&linked).is_ok());
    assert_eq!(link_report.linked_turbo_modules, vec!["LinkingManager"]);
    assert_eq!(link_report.rewritten_turbo_module_sites, 1);
    let sinks: Vec<&str> = taint_report.hits.iter().map(|h| h.sink.as_str()).collect();
    assert!(
        sinks.contains(&"NativeModules.LinkingManager.openURL"),
        "missing H3 RN008 hit: {sinks:?}"
    );
    assert!(
        sinks.contains(&"eval"),
        "missing M1 RN_BRIDGE_PAYLOAD_GLOBAL hit: {sinks:?}"
    );
}

/// `M4` + `M5`: Metro `__d` numeric module ID (`42` without `verboseName`) +
/// lexical-slot carrier (`StoreToEnvironment` / `LoadFromEnvironment`) +
/// `try/catch`-protected cross-bridge calls pass `verify_module(&linked)` and propagate taint.
#[test]
fn m4_and_m5_metro_numeric_id_lexical_carrier_and_try_catch_bridge() {
    let abc_bytes = synth_launcher_and_push_abc();
    let hbc_bytes = {
        let mut b = HbcBuilder::new(HbcVersion::V99);
        let g = b.add_identifier("global");
        let mod0 = b.add_identifier("mod0_factory");
        let inner = b.add_identifier("inner_try_bridge");
        let mod42 = b.add_identifier("mod42_factory");
        let on_push = b.add_identifier("onPush");
        let id_d = b.add_identifier("__d");
        let id_r = b.add_identifier("__r");
        let id_linking = b.add_identifier("Linking");
        let id_get_url = b.add_identifier("getInitialURL");
        let id_tmr = b.add_identifier("TurboModuleRegistry");
        let id_get_enf = b.add_identifier("getEnforcing");
        let id_open_want = b.add_identifier("openWant");
        let id_dee = b.add_identifier("DeviceEventEmitter");
        let id_add = b.add_identifier("addListener");
        let id_fetch = b.add_identifier("fetch");
        let s_launcher = b.add_string("BridgeLauncher");
        let s_push = b.add_string("onPushSecret");
        let dm0_off = b
            .append_array_sld(&[SldValue::Integer(42)])
            .expect("dm0 sld");

        b.add_function(FunctionSpec::new(
            g,
            1,
            8,
            vec![
                HbcOp::GetGlobalObject { dst: HbcReg(0) },
                HbcOp::TryGetById {
                    dst: HbcReg(1),
                    obj: HbcReg(0),
                    cache_idx: 0,
                    name_id: id_d,
                },
                HbcOp::LoadConstUndefined { dst: HbcReg(2) },
                HbcOp::CreateClosure {
                    dst: HbcReg(3),
                    env: HbcReg(2),
                    func_id: FunctionId(1),
                },
                HbcOp::LoadConstInt {
                    dst: HbcReg(4),
                    value: 0,
                },
                HbcOp::NewArrayWithBuffer {
                    dst: HbcReg(5),
                    size_hint: 1,
                    static_elements: 1,
                    array_buf_idx: dm0_off,
                },
                HbcOp::Call4 {
                    dst: HbcReg(6),
                    callee: HbcReg(1),
                    arg0: HbcReg(2),
                    arg1: HbcReg(3),
                    arg2: HbcReg(4),
                    arg3: HbcReg(5),
                },
                HbcOp::CreateClosure {
                    dst: HbcReg(3),
                    env: HbcReg(2),
                    func_id: FunctionId(3),
                },
                HbcOp::LoadConstInt {
                    dst: HbcReg(4),
                    value: 42,
                },
                HbcOp::NewArray {
                    dst: HbcReg(5),
                    size: 0,
                },
                HbcOp::Call4 {
                    dst: HbcReg(6),
                    callee: HbcReg(1),
                    arg0: HbcReg(2),
                    arg1: HbcReg(3),
                    arg2: HbcReg(4),
                    arg3: HbcReg(5),
                },
                HbcOp::TryGetById {
                    dst: HbcReg(1),
                    obj: HbcReg(0),
                    cache_idx: 1,
                    name_id: id_r,
                },
                HbcOp::LoadConstInt {
                    dst: HbcReg(4),
                    value: 0,
                },
                HbcOp::Call2 {
                    dst: HbcReg(6),
                    callee: HbcReg(1),
                    arg0: HbcReg(2),
                    arg1: HbcReg(4),
                },
                HbcOp::Ret { value: HbcReg(6) },
            ],
        ));
        b.add_function(FunctionSpec::new(
            mod0,
            8,
            9,
            vec![
                HbcOp::LoadParam {
                    dst: HbcReg(0),
                    param_idx: 2,
                },
                HbcOp::LoadParam {
                    dst: HbcReg(1),
                    param_idx: 7,
                },
                HbcOp::GetGlobalObject { dst: HbcReg(2) },
                HbcOp::TryGetById {
                    dst: HbcReg(3),
                    obj: HbcReg(2),
                    cache_idx: 0,
                    name_id: id_dee,
                },
                HbcOp::CreateFunctionEnvironment {
                    dst: HbcReg(4),
                    size: 3,
                },
                HbcOp::StoreToEnvironment {
                    env: HbcReg(4),
                    slot: 0,
                    value: HbcReg(0),
                },
                HbcOp::StoreToEnvironment {
                    env: HbcReg(4),
                    slot: 1,
                    value: HbcReg(1),
                },
                HbcOp::StoreToEnvironment {
                    env: HbcReg(4),
                    slot: 2,
                    value: HbcReg(3),
                },
                HbcOp::CreateClosure {
                    dst: HbcReg(5),
                    env: HbcReg(4),
                    func_id: FunctionId(2),
                },
                HbcOp::LoadConstUndefined { dst: HbcReg(6) },
                HbcOp::Call1 {
                    dst: HbcReg(7),
                    callee: HbcReg(5),
                    arg0: HbcReg(6),
                },
                HbcOp::Ret { value: HbcReg(7) },
            ],
        ));
        let mut inner_spec = FunctionSpec::new(
            inner,
            1,
            11,
            vec![
                HbcOp::LoadConstInt {
                    dst: HbcReg(7),
                    value: 0,
                },
                HbcOp::GetParentEnvironment {
                    dst: HbcReg(0),
                    level: 0,
                },
                HbcOp::LoadFromEnvironment {
                    dst: HbcReg(1),
                    env: HbcReg(0),
                    slot: 0,
                },
                HbcOp::LoadFromEnvironment {
                    dst: HbcReg(2),
                    env: HbcReg(0),
                    slot: 1,
                },
                HbcOp::LoadFromEnvironment {
                    dst: HbcReg(3),
                    env: HbcReg(0),
                    slot: 2,
                },
                HbcOp::GetByIndex {
                    dst: HbcReg(4),
                    obj: HbcReg(2),
                    index: 0,
                },
                HbcOp::LoadConstUndefined { dst: HbcReg(5) },
                HbcOp::Call2 {
                    dst: HbcReg(1),
                    callee: HbcReg(1),
                    arg0: HbcReg(5),
                    arg1: HbcReg(4),
                },
                HbcOp::GetGlobalObject { dst: HbcReg(2) },
                HbcOp::TryGetById {
                    dst: HbcReg(4),
                    obj: HbcReg(2),
                    cache_idx: 0,
                    name_id: id_linking,
                },
                HbcOp::GetById {
                    dst: HbcReg(6),
                    obj: HbcReg(4),
                    cache_idx: 1,
                    name_id: id_get_url,
                },
                HbcOp::Call1 {
                    dst: HbcReg(6),
                    callee: HbcReg(6),
                    arg0: HbcReg(4),
                },
                HbcOp::GetById {
                    dst: HbcReg(4),
                    obj: HbcReg(1),
                    cache_idx: 2,
                    name_id: id_tmr,
                },
                HbcOp::GetById {
                    dst: HbcReg(8),
                    obj: HbcReg(4),
                    cache_idx: 3,
                    name_id: id_get_enf,
                },
                HbcOp::LoadConstString {
                    dst: HbcReg(9),
                    str_id: s_launcher,
                },
                HbcOp::Call2 {
                    dst: HbcReg(4),
                    callee: HbcReg(8),
                    arg0: HbcReg(4),
                    arg1: HbcReg(9),
                },
                HbcOp::GetById {
                    dst: HbcReg(8),
                    obj: HbcReg(4),
                    cache_idx: 4,
                    name_id: id_open_want,
                },
                HbcOp::Call2 {
                    dst: HbcReg(7),
                    callee: HbcReg(8),
                    arg0: HbcReg(4),
                    arg1: HbcReg(6),
                },
                HbcOp::GetById {
                    dst: HbcReg(4),
                    obj: HbcReg(3),
                    cache_idx: 5,
                    name_id: id_add,
                },
                HbcOp::LoadConstString {
                    dst: HbcReg(8),
                    str_id: s_push,
                },
                HbcOp::CreateClosure {
                    dst: HbcReg(9),
                    env: HbcReg(5),
                    func_id: FunctionId(4),
                },
                HbcOp::Call3 {
                    dst: HbcReg(7),
                    callee: HbcReg(4),
                    arg0: HbcReg(3),
                    arg1: HbcReg(8),
                    arg2: HbcReg(9),
                },
                HbcOp::Jmp { target: Label(24) },
                HbcOp::Catch { dst: HbcReg(7) },
                HbcOp::Ret { value: HbcReg(7) },
            ],
        );
        inner_spec
            .label_exception_handlers
            .push(LabelExceptionHandler {
                start: Label(1),
                end: Label(23),
                target: Label(23),
            });
        b.add_function(inner_spec);
        b.add_function(FunctionSpec::new(
            mod42,
            8,
            5,
            vec![
                HbcOp::LoadParam {
                    dst: HbcReg(0),
                    param_idx: 6,
                },
                HbcOp::GetGlobalObject { dst: HbcReg(1) },
                HbcOp::TryGetById {
                    dst: HbcReg(2),
                    obj: HbcReg(1),
                    cache_idx: 0,
                    name_id: id_tmr,
                },
                HbcOp::PutByIdLoose {
                    obj: HbcReg(0),
                    value: HbcReg(2),
                    cache_idx: 0,
                    name_id: id_tmr,
                },
                HbcOp::Ret { value: HbcReg(0) },
            ],
        ));
        b.add_function(FunctionSpec::new(
            on_push,
            2,
            6,
            vec![
                HbcOp::LoadParam {
                    dst: HbcReg(0),
                    param_idx: 1,
                },
                HbcOp::GetGlobalObject { dst: HbcReg(1) },
                HbcOp::TryGetById {
                    dst: HbcReg(2),
                    obj: HbcReg(1),
                    cache_idx: 0,
                    name_id: id_fetch,
                },
                HbcOp::LoadConstUndefined { dst: HbcReg(3) },
                HbcOp::Call2 {
                    dst: HbcReg(4),
                    callee: HbcReg(2),
                    arg0: HbcReg(3),
                    arg1: HbcReg(0),
                },
                HbcOp::Ret { value: HbcReg(4) },
            ],
        ));
        b.build().expect("build M4+M5 v99 .hbc")
    };

    let mut cfg = rnoh_preset();
    cfg.sources.retain(
        |s| !matches!(s, SourceSpec::GlobalLoad { name } if name == RN_BRIDGE_PAYLOAD_GLOBAL),
    );
    let (abc_ir, hbc_ir, _) = build_and_lift_rnoh_hap(&abc_bytes, &hbc_bytes);
    let (linked, taint_report, link_report) = run_rnoh_taint(abc_ir, hbc_ir, &cfg);
    assert!(
        verify_module(&linked).is_ok(),
        "M5 try/catch-protected linked RNOH IR must pass verify_module"
    );
    assert_eq!(link_report.linked_turbo_modules, vec!["BridgeLauncher"]);
    assert_eq!(link_report.linked_event_channels, vec!["onPushSecret"]);
    let sinks: Vec<&str> = taint_report.hits.iter().map(|h| h.sink.as_str()).collect();
    assert!(
        sinks.iter().any(|s| s.ends_with("startAbility")),
        "missing M4+M5 startAbility hit: {sinks:?}"
    );
    assert!(
        sinks.contains(&"@ohos.file.fs.openSync"),
        "missing M4+M5 fs.openSync hit: {sinks:?}"
    );
    assert!(
        sinks.contains(&"fetch"),
        "missing M4+M5 cross-bridge event fetch hit: {sinks:?}"
    );
}
