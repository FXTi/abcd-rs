//! End-to-end L1 cross-bridge integration tests (`RNOH001`, `RNOH002`, `RNOH003`)
//! over programmatic `.hap` ZIP archives (`ets/modules.abc` + `v99`
//! `resources/rawfile/bundle.harmony.js`, `ADR-26` §3, `#111`).

mod common;

use common::{assemble_abc, build_and_lift_rnoh_hap, synth_launcher_and_push_abc};
use erek_hbc_file::{FunctionId, FunctionSpec, HbcBuilder, HbcOp, HbcVersion, Reg as HbcReg};
use erek_ir::verify::verify_module;
use erek_model_ohos::OHOS_WANT_GLOBAL;
use erek_model_rnoh::{link_rnoh_modules, rnoh_preset, run_rnoh_taint};

/// `RNOH001`: RN `.hbc` (`v99`) `Linking.getInitialURL()` ->
/// `TurboModuleRegistry.getEnforcing("BridgeLauncher").openWant(url)` ->
/// ArkTS `BridgeLauncherTurboModule.openWant(url)` ->
/// `this.ctx.uiAbilityContext.startAbility(url)` + `@ohos.file.fs.openSync(url)`.
#[test]
fn rnoh001_rn_linking_source_to_arkts_turbomodule_start_ability_and_fs_sink() {
    let abc_bytes = synth_launcher_and_push_abc();
    let hbc_bytes = {
        let mut b = HbcBuilder::new(HbcVersion::V99);
        let g = b.add_identifier("global");
        let id_linking = b.add_identifier("Linking");
        let id_get_init_url = b.add_identifier("getInitialURL");
        let id_tmr = b.add_identifier("TurboModuleRegistry");
        let id_get_enf = b.add_identifier("getEnforcing");
        let id_open_want = b.add_identifier("openWant");
        let s_launcher = b.add_string("BridgeLauncher");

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
                    name_id: id_linking,
                },
                HbcOp::GetById {
                    dst: HbcReg(2),
                    obj: HbcReg(1),
                    cache_idx: 1,
                    name_id: id_get_init_url,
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
                    name_id: id_tmr,
                },
                HbcOp::GetById {
                    dst: HbcReg(5),
                    obj: HbcReg(4),
                    cache_idx: 3,
                    name_id: id_get_enf,
                },
                HbcOp::LoadConstString {
                    dst: HbcReg(6),
                    str_id: s_launcher,
                },
                HbcOp::Call2 {
                    dst: HbcReg(4),
                    callee: HbcReg(5),
                    arg0: HbcReg(4),
                    arg1: HbcReg(6),
                },
                HbcOp::GetById {
                    dst: HbcReg(5),
                    obj: HbcReg(4),
                    cache_idx: 4,
                    name_id: id_open_want,
                },
                HbcOp::Call2 {
                    dst: HbcReg(7),
                    callee: HbcReg(5),
                    arg0: HbcReg(4),
                    arg1: HbcReg(3),
                },
                HbcOp::Ret { value: HbcReg(7) },
            ],
        ));
        b.build().expect("build RNOH001 v99 .hbc")
    };

    let (abc_ir, hbc_ir, _) = build_and_lift_rnoh_hap(&abc_bytes, &hbc_bytes);
    let (linked, taint_report, link_report) = run_rnoh_taint(abc_ir, hbc_ir, &rnoh_preset());
    assert!(
        verify_module(&linked).is_ok(),
        "linked RNOH001 IR must verify"
    );
    assert_eq!(link_report.linked_turbo_modules, vec!["BridgeLauncher"]);
    assert_eq!(link_report.rewritten_turbo_module_sites, 1);

    let sinks: Vec<&str> = taint_report.hits.iter().map(|h| h.sink.as_str()).collect();
    assert!(
        sinks.iter().any(|s| s.ends_with("startAbility")),
        "expected cross-bridge UIAbilityContext.startAbility SinkHit, got: {sinks:?}"
    );
    assert!(
        sinks.contains(&"@ohos.file.fs.openSync"),
        "expected cross-bridge @ohos.file.fs.openSync SinkHit, got: {sinks:?}"
    );
}

/// `RNOH002`: ArkTS `DeviceSecretTurboModule` sync `getPasteboardSync()`
/// (`@ohos.pasteboard.getSystemPasteboard().getDataSync()`) -> RN `NativeModules.DeviceSecret.getPasteboardSync()` -> `fetch(secret)`
/// AND async `getDeviceToken()` (`OHOS_WANT_GLOBAL` + `Asyncfunctionresolve`) ->
/// RN `TurboModuleRegistry.getEnforcing("DeviceSecret").getDeviceToken().then((tok) => WebView.injectJavaScript(tok))`.
#[test]
fn rnoh002_arkts_pasteboard_and_want_to_rn_sync_and_promise_then_sinks() {
    let pa = format!(
        r#"# source binary: device_secret.abc

# ====================
# LITERALS

0 0x100 {{ 1 [
	MODULE_REQUEST_ARRAY: {{
		0 : @ohos.pasteboard,
	}};
	ModuleTag: REGULAR_IMPORT, local_name: pasteboard, import_name: default, module_request: @ohos.pasteboard;
]}}
1 0x200 {{ 7 [ string:"getPasteboardSync", method:getPasteboardSync, method_affiliate:0, string:"getDeviceToken", method:getDeviceToken, method_affiliate:0, i32:2, ]}}

# ====================
# RECORDS

.record _ESModuleRecord {{
	u32 DeviceSecretMod = 0x100
}}

# ====================
# METHODS

.language ECMAScript
.function any DeviceSecretTurboModule(any a0, any a1, any a2, any a3) <static> {{
	lda a2
	return
}}

.language ECMAScript
.function any getPasteboardSync(any a0, any a1, any a2) <static> {{
	ldexternalmodulevar 0x0
	sta v0
	ldobjbyname 0x0, "getSystemPasteboard"
	callthis0 0x1, v0
	sta v1
	ldobjbyname 0x2, "getDataSync"
	callthis0 0x3, v1
	return
}}

.language ECMAScript
.function any getDeviceToken(any a0, any a1, any a2) <static> {{
	asyncfunctionenter
	sta v0
	tryldglobalbyname 0x0, "{OHOS_WANT_GLOBAL}"
	asyncfunctionresolve v0
	return
}}

.language ECMAScript
.function any func_main_0(any a0, any a1, any a2) <static> {{
	tryldglobalbyname 0x0, "UITurboModule"
	sta v0
	defineclasswithbuffer 0x1, DeviceSecretTurboModule:(any,any,any,any), {{ 7 [ string:"getPasteboardSync", method:getPasteboardSync, method_affiliate:0, string:"getDeviceToken", method:getDeviceToken, method_affiliate:0, i32:2, ]}}, 0x0, v0
	returnundefined
}}

# ====================
# STRING

"#
    );
    let abc_bytes = assemble_abc(&pa, &["getDeviceToken"]);
    assert_rnoh002_cross_bridge(&abc_bytes);
}

fn assert_rnoh002_cross_bridge(abc_bytes: &[u8]) {
    let hbc_bytes = {
        let mut b = HbcBuilder::new(HbcVersion::V99);
        let g = b.add_identifier("global");
        let on_tok = b.add_identifier("onToken");
        let id_nm = b.add_identifier("NativeModules");
        let id_dev_sec = b.add_identifier("DeviceSecret");
        let id_get_pb = b.add_identifier("getPasteboardSync");
        let id_fetch = b.add_identifier("fetch");
        let id_tmr = b.add_identifier("TurboModuleRegistry");
        let id_get_enf = b.add_identifier("getEnforcing");
        let id_get_tok = b.add_identifier("getDeviceToken");
        let id_then = b.add_identifier("then");
        let id_wv = b.add_identifier("WebView");
        let id_inj = b.add_identifier("injectJavaScript");
        let s_dev_sec = b.add_string("DeviceSecret");

        b.add_function(FunctionSpec::new(
            g,
            1,
            10,
            vec![
                HbcOp::GetGlobalObject { dst: HbcReg(0) },
                HbcOp::TryGetById {
                    dst: HbcReg(1),
                    obj: HbcReg(0),
                    cache_idx: 0,
                    name_id: id_nm,
                },
                HbcOp::GetById {
                    dst: HbcReg(2),
                    obj: HbcReg(1),
                    cache_idx: 1,
                    name_id: id_dev_sec,
                },
                HbcOp::GetById {
                    dst: HbcReg(3),
                    obj: HbcReg(2),
                    cache_idx: 2,
                    name_id: id_get_pb,
                },
                HbcOp::Call1 {
                    dst: HbcReg(4),
                    callee: HbcReg(3),
                    arg0: HbcReg(2),
                },
                HbcOp::TryGetById {
                    dst: HbcReg(5),
                    obj: HbcReg(0),
                    cache_idx: 3,
                    name_id: id_fetch,
                },
                HbcOp::LoadConstUndefined { dst: HbcReg(6) },
                HbcOp::Call2 {
                    dst: HbcReg(7),
                    callee: HbcReg(5),
                    arg0: HbcReg(6),
                    arg1: HbcReg(4),
                },
                HbcOp::TryGetById {
                    dst: HbcReg(1),
                    obj: HbcReg(0),
                    cache_idx: 4,
                    name_id: id_tmr,
                },
                HbcOp::GetById {
                    dst: HbcReg(2),
                    obj: HbcReg(1),
                    cache_idx: 5,
                    name_id: id_get_enf,
                },
                HbcOp::LoadConstString {
                    dst: HbcReg(3),
                    str_id: s_dev_sec,
                },
                HbcOp::Call2 {
                    dst: HbcReg(4),
                    callee: HbcReg(2),
                    arg0: HbcReg(1),
                    arg1: HbcReg(3),
                },
                HbcOp::GetById {
                    dst: HbcReg(5),
                    obj: HbcReg(4),
                    cache_idx: 6,
                    name_id: id_get_tok,
                },
                HbcOp::Call1 {
                    dst: HbcReg(7),
                    callee: HbcReg(5),
                    arg0: HbcReg(4),
                },
                HbcOp::GetById {
                    dst: HbcReg(8),
                    obj: HbcReg(7),
                    cache_idx: 7,
                    name_id: id_then,
                },
                HbcOp::CreateClosure {
                    dst: HbcReg(9),
                    env: HbcReg(6),
                    func_id: FunctionId(1),
                },
                HbcOp::Call2 {
                    dst: HbcReg(7),
                    callee: HbcReg(8),
                    arg0: HbcReg(7),
                    arg1: HbcReg(9),
                },
                HbcOp::Ret { value: HbcReg(7) },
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
        b.build().expect("build RNOH002 v99 .hbc")
    };

    let (abc_ir, hbc_ir, _) = build_and_lift_rnoh_hap(abc_bytes, &hbc_bytes);
    let (linked, taint_report, link_report) = run_rnoh_taint(abc_ir, hbc_ir, &rnoh_preset());
    assert!(
        verify_module(&linked).is_ok(),
        "linked RNOH002 IR must verify"
    );
    assert_eq!(link_report.linked_turbo_modules, vec!["DeviceSecret"]);
    assert_eq!(link_report.rewritten_turbo_module_sites, 2);

    let sinks: Vec<&str> = taint_report.hits.iter().map(|h| h.sink.as_str()).collect();
    assert!(
        sinks.contains(&"fetch"),
        "expected sync NativeModules.DeviceSecret.getPasteboardSync() -> fetch SinkHit, got: {sinks:?}"
    );
    assert!(
        sinks.contains(&"WebView.injectJavaScript"),
        "expected async getDeviceToken().then(...) -> WebView.injectJavaScript SinkHit, got: {sinks:?}"
    );
}

/// `RNOH003`: ArkTS `PushBridgeTurboModule` (`@ohos.identifier.oaid.getOAID()` ->
/// `this.ctx.rnInstance.emitDeviceEvent("onPushSecret", secret)`) ->
/// RN `v99` `.hbc` `DeviceEventEmitter.addListener("onPushSecret", (payload) => Linking.openURL(payload))`.
#[test]
fn rnoh003_arkts_emit_device_event_to_rn_device_event_emitter_listener_sink() {
    let abc_bytes = synth_launcher_and_push_abc();
    let hbc_bytes = {
        let mut b = HbcBuilder::new(HbcVersion::V99);
        let g = b.add_identifier("global");
        let on_push = b.add_identifier("onPushListener");
        let id_dee = b.add_identifier("DeviceEventEmitter");
        let id_add_listener = b.add_identifier("addListener");
        let id_linking = b.add_identifier("Linking");
        let id_open_url = b.add_identifier("openURL");
        let s_ev = b.add_string("onPushSecret");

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
                    name_id: id_dee,
                },
                HbcOp::GetById {
                    dst: HbcReg(2),
                    obj: HbcReg(1),
                    cache_idx: 1,
                    name_id: id_add_listener,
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
                    dst: HbcReg(6),
                    callee: HbcReg(2),
                    arg0: HbcReg(1),
                    arg1: HbcReg(3),
                    arg2: HbcReg(5),
                },
                HbcOp::Ret { value: HbcReg(6) },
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
                    name_id: id_linking,
                },
                HbcOp::GetById {
                    dst: HbcReg(3),
                    obj: HbcReg(2),
                    cache_idx: 1,
                    name_id: id_open_url,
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
        b.build().expect("build RNOH003 v99 .hbc")
    };

    let (abc_ir, hbc_ir, _) = build_and_lift_rnoh_hap(&abc_bytes, &hbc_bytes);
    let (linked, link_probe) = link_rnoh_modules(abc_ir.clone(), hbc_ir.clone());
    assert!(
        verify_module(&linked).is_ok(),
        "linked RNOH003 IR must verify"
    );
    assert_eq!(link_probe.linked_event_channels, vec!["onPushSecret"]);

    let (_, taint_report, link_report) = run_rnoh_taint(abc_ir, hbc_ir, &rnoh_preset());
    assert_eq!(link_report.linked_event_channels, vec!["onPushSecret"]);
    let sinks: Vec<&str> = taint_report.hits.iter().map(|h| h.sink.as_str()).collect();
    assert_eq!(
        sinks,
        vec!["Linking.openURL"],
        "expected exact cross-bridge emitDeviceEvent -> Linking.openURL SinkHit, got: {taint_report:?}"
    );
}

/// Factory-registered ArkTS `CustomPayImpl` (`createTurboModule` `name === "CustomPay"`)
/// linked to RN `v99` `.hbc` `Clipboard.getString().then((clip) => __turboModuleProxy("CustomPay").submitOrder(clip))`
/// -> `this.ctx.uiAbilityContext.startAbility(clip)`.
#[test]
fn factory_registered_turbomodule_and_turbo_module_proxy_clipboard_flow() {
    const PA_FACTORY: &str = r#"# source binary: factory_pay.abc

# ====================
# LITERALS

0 0x100 { 4 [ string:"submitOrder", method:submitOrder, method_affiliate:1, i32:1, ]}

# ====================
# RECORDS

# ====================
# METHODS

.language ECMAScript
.function any CustomPayImpl(any a0, any a1, any a2, any a3) <static> {
	lda a2
	return
}

.language ECMAScript
.function any submitOrder(any a0, any a1, any a2, any a3) <static> {
	lda a2
	ldobjbyname 0x0, "ctx"
	ldobjbyname 0x1, "uiAbilityContext"
	sta v0
	ldobjbyname 0x2, "startAbility"
	callthis1 0x3, v0, a3
	returnundefined
}

.language ECMAScript
.function any createTurboModule(any a0, any a1, any a2, any a3, any a4) <static> {
	lda.str "CustomPay"
	sta v0
	lda a3
	stricteq 0x0, v0
	jeqz miss
	tryldglobalbyname 0x1, "CustomPayImpl"
	sta v1
	mov v2, a4
	newobjrange 0x2, 0x2, v1
	return
miss:
	ldnull
	return
}

.language ECMAScript
.function any func_main_0(any a0, any a1, any a2) <static> {
	tryldglobalbyname 0x0, "Object"
	sta v0
	defineclasswithbuffer 0x1, CustomPayImpl:(any,any,any,any), { 4 [ string:"submitOrder", method:submitOrder, method_affiliate:1, i32:1, ]}, 0x0, v0
	trystglobalbyname 0x2, "CustomPayImpl"
	returnundefined
}

# ====================
# STRING

"#;
    let abc_bytes = assemble_abc(PA_FACTORY, &[]);
    let hbc_bytes = {
        let mut b = HbcBuilder::new(HbcVersion::V99);
        let g = b.add_identifier("global");
        let on_clip = b.add_identifier("onClip");
        let id_clip = b.add_identifier("Clipboard");
        let id_get_str = b.add_identifier("getString");
        let id_then = b.add_identifier("then");
        let id_proxy = b.add_identifier("__turboModuleProxy");
        let id_submit = b.add_identifier("submitOrder");
        let s_custom_pay = b.add_string("CustomPay");

        b.add_function(FunctionSpec::new(
            g,
            1,
            7,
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
                HbcOp::GetById {
                    dst: HbcReg(4),
                    obj: HbcReg(3),
                    cache_idx: 2,
                    name_id: id_then,
                },
                HbcOp::LoadConstUndefined { dst: HbcReg(5) },
                HbcOp::CreateClosure {
                    dst: HbcReg(6),
                    env: HbcReg(5),
                    func_id: FunctionId(1),
                },
                HbcOp::Call2 {
                    dst: HbcReg(3),
                    callee: HbcReg(4),
                    arg0: HbcReg(3),
                    arg1: HbcReg(6),
                },
                HbcOp::Ret { value: HbcReg(3) },
            ],
        ));
        b.add_function(FunctionSpec::new(
            on_clip,
            2,
            7,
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
                    name_id: id_proxy,
                },
                HbcOp::LoadConstUndefined { dst: HbcReg(3) },
                HbcOp::LoadConstString {
                    dst: HbcReg(4),
                    str_id: s_custom_pay,
                },
                HbcOp::Call2 {
                    dst: HbcReg(5),
                    callee: HbcReg(2),
                    arg0: HbcReg(3),
                    arg1: HbcReg(4),
                },
                HbcOp::GetById {
                    dst: HbcReg(6),
                    obj: HbcReg(5),
                    cache_idx: 1,
                    name_id: id_submit,
                },
                HbcOp::Call2 {
                    dst: HbcReg(5),
                    callee: HbcReg(6),
                    arg0: HbcReg(5),
                    arg1: HbcReg(0),
                },
                HbcOp::Ret { value: HbcReg(5) },
            ],
        ));
        b.build().expect("build factory proxy v99 .hbc")
    };

    let (abc_ir, hbc_ir, _) = build_and_lift_rnoh_hap(&abc_bytes, &hbc_bytes);
    let (linked, taint_rep, link_rep) = run_rnoh_taint(abc_ir, hbc_ir, &rnoh_preset());
    assert!(verify_module(&linked).is_ok());
    assert_eq!(link_rep.linked_turbo_modules, vec!["CustomPay"]);
    assert_eq!(link_rep.rewritten_turbo_module_sites, 1);
    assert!(
        taint_rep
            .hits
            .iter()
            .any(|h| h.sink.ends_with("startAbility")),
        "expected Clipboard.getString().then -> __turboModuleProxy('CustomPay').submitOrder -> startAbility hit: {taint_rep:?}"
    );
}
