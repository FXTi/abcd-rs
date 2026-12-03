//! `TurboModuleRegistry.getEnforcing`, `NativeModules`, `Clipboard.getString`,
//! `WebView` `onMessage` -> `eval`, non-escaping telemetry (`Systrace` / `LogBox`),
//! and pnpm `RN_SPECIFIER_POLICY` integration tests.

mod common;

use common::IrTestBuilder;
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::frame::FrameAbi;
use erek_ir::module::{FuncRole, FunctionKind};
use erek_ir::verify_module;
use erek_model_rn::{RN_PRESET_VERSION, RN_RULES, RN_SPECIFIER_POLICY, rn_preset, rn_sources};
use erek_taint::driver::{SourceSpec, run_taint};

#[test]
fn turbomodule_registry_get_enforcing_clipboard_to_linking_open_url() {
    assert_eq!(RN_PRESET_VERSION, "1.0.0");

    let mut b = IrTestBuilder::new();
    let abi = FrameAbi::HERMES_DEFAULT;

    // ESM module importing `{ TurboModuleRegistry, Linking }` from `"react-native"`
    let cid = b.add_esm_class("src/clipboard_flow.ts");
    let (f_entry, b_entry, _) = b.add_func(
        cid,
        "func_main_0",
        FunctionKind::Function,
        FuncRole::ModuleInit,
        abi,
        0,
    );
    b.attach_esm_record(
        cid,
        "src/clipboard_flow.ts",
        f_entry,
        &[
            ("TurboModuleRegistry", "TurboModuleRegistry", "react-native"),
            ("Linking", "Linking", "react-native"),
        ],
        &[],
    );

    let tmr = b.load_external_var(b_entry, 0);
    let linking = b.load_external_var(b_entry, 1);
    let spec_name = b.const_str(b_entry, "NativeClipboard");
    let clip_tm = b.call_method(b_entry, tmr, "getEnforcing", vec![spec_name]);
    let copied = b.call_method(b_entry, clip_tm, "getString", Vec::new());

    // Non-escaping telemetry calls must not interfere or trigger sinks.
    let systrace = b.get_global(b_entry, "Systrace");
    let _ = b.call_method(b_entry, systrace, "beginEvent", vec![copied]);
    let logbox = b.get_global(b_entry, "LogBox");
    let _ = b.call_method(b_entry, logbox, "ignoreLogs", vec![copied]);

    let _ = b.call_method(b_entry, linking, "openURL", vec![copied]);
    b.ret(b_entry, None);

    assert!(verify_module(&b.module).is_ok());
    let report = run_taint(&b.module, &rn_preset());
    assert_eq!(
        report.hits.len(),
        1,
        "expected TurboModuleRegistry.getEnforcing('NativeClipboard').getString() -> Linking.openURL hit, got: {:?}",
        report.hits
    );
    assert_eq!(report.hits[0].sink, "Linking.openURL");
}

#[test]
fn clipboard_promise_and_native_modules_intent_android_flows() {
    let mut b = IrTestBuilder::new();
    let abi = FrameAbi::HERMES_DEFAULT;

    let cid = b.add_esm_class("src/native_bridge.ts");
    let (f_entry, b_entry, _) = b.add_func(
        cid,
        "func_main_0",
        FunctionKind::Function,
        FuncRole::ModuleInit,
        abi,
        0,
    );
    let (f_cb, b_cb, p_cb) =
        b.add_func(cid, "onClip", FunctionKind::Arrow, FuncRole::Normal, abi, 1);

    b.attach_esm_record(
        cid,
        "src/native_bridge.ts",
        f_entry,
        &[
            ("Clipboard", "default", "@react-native-clipboard/clipboard"),
            ("NativeModules", "NativeModules", "react-native"),
        ],
        &[],
    );

    let clip = b.load_external_var(b_entry, 0);
    let prom = b.call_method(b_entry, clip, "getString", Vec::new());
    let cb = b.define_func(b_entry, f_cb, 1);
    let _ = b.call_method(b_entry, prom, "then", vec![cb]);
    b.ret(b_entry, None);

    let nm_in_cb = b.load_external_var(b_cb, 1);
    let intent_android = b.load_prop(b_cb, nm_in_cb, "IntentAndroid");
    let _ = b.call_method(b_cb, intent_android, "openURL", vec![p_cb[1]]);
    b.ret(b_cb, None);

    assert!(verify_module(&b.module).is_ok());
    let report = run_taint(&b.module, &rn_preset());
    assert!(
        !report.hits.is_empty(),
        "expected @react-native-clipboard/clipboard -> NativeModules.IntentAndroid.openURL hit"
    );
}

#[test]
fn webview_on_message_taints_native_event_data_into_eval_and_clean_control() {
    // Positive case: `<WebView onMessage={(ev) => eval(ev.nativeEvent.data)} />`
    let mut b = IrTestBuilder::new();
    let abi = FrameAbi::HERMES_DEFAULT;

    let cid = b.add_esm_class("src/WebScreen.tsx");
    let (f_entry, b_entry, _) = b.add_func(
        cid,
        "func_main_0",
        FunctionKind::Function,
        FuncRole::ModuleInit,
        abi,
        0,
    );
    let (f_on_msg, b_on_msg, p_on_msg) = b.add_func(
        cid,
        "onMessage",
        FunctionKind::Arrow,
        FuncRole::Normal,
        abi,
        1,
    );
    b.attach_esm_record(
        cid,
        "src/WebScreen.tsx",
        f_entry,
        &[("WebView", "WebView", "react-native-webview")],
        &[],
    );

    {
        let native_ev = b.load_prop(b_on_msg, p_on_msg[1], "nativeEvent");
        let data = b.load_prop(b_on_msg, native_ev, "data");
        let eval_fn = b.get_global(b_on_msg, "eval");
        let undef = b.const_undef(b_on_msg);
        let _ = b.call(b_on_msg, eval_fn, Some(undef), vec![data]);
        b.ret(b_on_msg, None);
    }
    {
        let react = b.get_global(b_entry, "React");
        let webview = b.load_external_var(b_entry, 0);
        let props = b.empty_object(b_entry);
        let handler = b.define_func(b_entry, f_on_msg, 1);
        b.store_prop(b_entry, props, "onMessage", handler);
        let _ = b.call_method(b_entry, react, "createElement", vec![webview, props]);
        b.ret(b_entry, None);
    }

    assert!(verify_module(&b.module).is_ok());
    let report = run_taint(&b.module, &rn_preset());
    assert_eq!(
        report.hits.len(),
        1,
        "expected WebView onMessage ev.nativeEvent.data -> eval finding, got: {:?}",
        report.hits
    );
    assert_eq!(report.hits[0].sink, "eval");

    // Negative control: `onMessage: (_ev) => eval("console.log('ok')")`
    let mut b_clean = IrTestBuilder::new();
    let cid_c = b_clean.add_esm_class("src/CleanWebScreen.tsx");
    let (f_c_entry, b_c_entry, _) = b_clean.add_func(
        cid_c,
        "func_main_0",
        FunctionKind::Function,
        FuncRole::ModuleInit,
        abi,
        0,
    );
    let (f_c_msg, b_c_msg, _) = b_clean.add_func(
        cid_c,
        "onCleanMessage",
        FunctionKind::Arrow,
        FuncRole::Normal,
        abi,
        1,
    );
    b_clean.attach_esm_record(
        cid_c,
        "src/CleanWebScreen.tsx",
        f_c_entry,
        &[("WebView", "default", "react-native-webview")],
        &[],
    );
    {
        let eval_fn = b_clean.get_global(b_c_msg, "eval");
        let undef = b_clean.const_undef(b_c_msg);
        let safe_code = b_clean.const_str(b_c_msg, "void 0");
        let _ = b_clean.call(b_c_msg, eval_fn, Some(undef), vec![safe_code]);
        b_clean.ret(b_c_msg, None);

        let webview = b_clean.load_external_var(b_c_entry, 0);
        let props = b_clean.empty_object(b_c_entry);
        let handler = b_clean.define_func(b_c_entry, f_c_msg, 1);
        b_clean.store_prop(b_c_entry, props, "onMessage", handler);
        let undef_e = b_clean.const_undef(b_c_entry);
        let _ = b_clean.call(b_c_entry, webview, Some(undef_e), vec![props]);
        b_clean.ret(b_c_entry, None);
    }

    assert!(verify_module(&b_clean.module).is_ok());
    let clean_report = run_taint(&b_clean.module, &rn_preset());
    assert!(
        clean_report.hits.is_empty(),
        "clean WebView onMessage must produce 0 findings, got: {:?}",
        clean_report.hits
    );
}

#[test]
fn pnpm_bundled_package_subpath_links_bare_specifier_with_rn_policy() {
    let mut b = IrTestBuilder::new();
    let abi = FrameAbi::HERMES_DEFAULT;

    // Bundled pnpm package exporting a tainted value
    let pkg_path =
        "node_modules/.pnpm/my-rn-secret@2.1.0/node_modules/my-rn-secret/lib/module/index.js";
    let cid_pkg = b.add_esm_class(pkg_path);
    let (f_pkg, b_pkg, _) = b.add_func(
        cid_pkg,
        "func_main_0",
        FunctionKind::Function,
        FuncRole::ModuleInit,
        abi,
        0,
    );
    b.attach_esm_record(cid_pkg, pkg_path, f_pkg, &[], &[("tok", "token")]);
    let clip = b.get_global(b_pkg, "Clipboard");
    let secret = b.call_method(b_pkg, clip, "getString", Vec::new());
    b.store_local_var(b_pkg, 0, secret);
    b.ret(b_pkg, None);

    // App module importing bare `"my-rn-secret"`
    let cid_app = b.add_esm_class("src/app.ts");
    let (f_app, b_app, _) = b.add_func(
        cid_app,
        "func_main_0",
        FunctionKind::Function,
        FuncRole::ModuleInit,
        abi,
        0,
    );
    b.attach_esm_record(
        cid_app,
        "src/app.ts",
        f_app,
        &[("token", "token", "my-rn-secret")],
        &[],
    );
    let tok = b.load_external_var(b_app, 0);
    let fetch_fn = b.get_global(b_app, "fetch");
    let undef = b.const_undef(b_app);
    let _ = b.call(b_app, fetch_fn, Some(undef), vec![tok]);
    b.ret(b_app, None);

    assert!(verify_module(&b.module).is_ok());
    let links = ModuleLinkTable::build_with_policy(&b.module, None, RN_SPECIFIER_POLICY);
    let ext = links
        .external_load(cid_app, 0)
        .expect("app import slot 0 must exist");
    assert_eq!(ext.slots.len(), 1);
    assert_eq!(ext.slots[0].class_id, cid_pkg);

    let report = run_taint(&b.module, &rn_preset());
    assert_eq!(report.hits.len(), 1);
    assert_eq!(report.hits[0].sink, "fetch");
}

#[test]
fn geolocation_callback_param_taints_only_success_pos_not_error_or_return() {
    let mut b = IrTestBuilder::new();
    let gcid = b.global_cid;
    let abi = FrameAbi::HERMES_DEFAULT;

    // `func_main_0`:
    // `const ret = Geolocation.getCurrentPosition((pos) => fetch(pos.coords), (err) => fetch(err), { timeout: 5000 });`
    // `Share.share(ret);`
    let (_f_main, b_main, _) = b.add_func(
        gcid,
        "func_main_0",
        FunctionKind::Function,
        FuncRole::ModuleInit,
        abi,
        0,
    );
    let (f_on_pos, b_on_pos, p_on_pos) = b.add_func(
        gcid,
        "onSuccess",
        FunctionKind::Arrow,
        FuncRole::Normal,
        abi,
        1,
    );
    let (f_on_err, b_on_err, p_on_err) = b.add_func(
        gcid,
        "onError",
        FunctionKind::Arrow,
        FuncRole::Normal,
        abi,
        1,
    );
    let (f_watch, b_watch, p_watch) = b.add_func(
        gcid,
        "onWatchPos",
        FunctionKind::Arrow,
        FuncRole::Normal,
        abi,
        1,
    );

    let pos_fetch_call = {
        let coords = b.load_prop(b_on_pos, p_on_pos[1], "coords");
        let fetch_fn = b.get_global(b_on_pos, "fetch");
        let undef = b.const_undef(b_on_pos);
        let (call_iid, ret_v) = b.emit_val(
            b_on_pos,
            erek_ir::op::Op::Call {
                callee: fetch_fn,
                this: Some(undef),
                args: vec![coords],
                kind: erek_ir::op::CallKind::Direct,
            },
        );
        b.ret(b_on_pos, Some(ret_v));
        call_iid
    };

    let err_fetch_call = {
        let fetch_fn = b.get_global(b_on_err, "fetch");
        let undef = b.const_undef(b_on_err);
        let (call_iid, _) = b.emit_val(
            b_on_err,
            erek_ir::op::Op::Call {
                callee: fetch_fn,
                this: Some(undef),
                args: vec![p_on_err[1]],
                kind: erek_ir::op::CallKind::Direct,
            },
        );
        b.ret(b_on_err, None);
        call_iid
    };

    let watch_axios_call = {
        let axios_obj = b.get_global(b_watch, "axios");
        let post_fn = b.load_prop(b_watch, axios_obj, "post");
        let (call_iid, _) = b.emit_val(
            b_watch,
            erek_ir::op::Op::Call {
                callee: post_fn,
                this: Some(axios_obj),
                args: vec![p_watch[1]],
                kind: erek_ir::op::CallKind::Direct,
            },
        );
        b.ret(b_watch, None);
        call_iid
    };

    {
        let geo = b.get_global(b_main, "Geolocation");
        let cb_ok = b.define_func(b_main, f_on_pos, 1);
        let cb_err = b.define_func(b_main, f_on_err, 1);
        let opts = b.empty_object(b_main);
        let timeout_v = b.const_i32(b_main, 5000);
        b.store_prop(b_main, opts, "timeout", timeout_v);

        let ret_val = b.call_method(b_main, geo, "getCurrentPosition", vec![cb_ok, cb_err, opts]);
        let share_obj = b.get_global(b_main, "Share");
        let _ = b.call_method(b_main, share_obj, "share", vec![ret_val]);

        // Also exercise `navigator.geolocation.watchPosition(onWatchPos)`
        let nav = b.get_global(b_main, "navigator");
        let nav_geo = b.load_prop(b_main, nav, "geolocation");
        let cb_w = b.define_func(b_main, f_watch, 1);
        let watch_id = b.call_method(b_main, nav_geo, "watchPosition", vec![cb_w]);
        let _ = b.call_method(b_main, share_obj, "share", vec![watch_id]);

        b.ret(b_main, None);
    }

    assert!(verify_module(&b.module).is_ok());
    let report = run_taint(&b.module, &rn_preset());

    assert!(
        report
            .hits
            .iter()
            .any(|h| h.call == pos_fetch_call && h.sink == "fetch"),
        "expected successCb(pos) -> fetch(pos.coords) hit, got: {:?}",
        report.hits
    );
    assert!(
        report
            .hits
            .iter()
            .any(|h| h.call == watch_axios_call && h.sink == "axios.post"),
        "expected navigator.geolocation.watchPosition -> axios.post hit, got: {:?}",
        report.hits
    );
    assert!(
        !report.hits.iter().any(|h| h.call == err_fetch_call),
        "errorCb(err) at args[1] must NOT be tainted, got: {:?}",
        report.hits
    );
    assert!(
        !report.hits.iter().any(|h| h.sink == "Share.share"),
        "Geolocation return value / watchId must NOT be tainted, got: {:?}",
        report.hits
    );
}

#[test]
fn linking_add_event_listener_taints_event_handler_without_tainting_subscription() {
    let mut b = IrTestBuilder::new();
    let gcid = b.global_cid;
    let abi = FrameAbi::HERMES_DEFAULT;

    // `const sub = Linking.addEventListener("url", (ev) => Linking.openURL(ev.url));`
    // `Share.share(sub);`
    let (_f_main, b_main, _) = b.add_func(
        gcid,
        "func_main_0",
        FunctionKind::Function,
        FuncRole::ModuleInit,
        abi,
        0,
    );
    let (f_handler, b_handler, p_handler) = b.add_func(
        gcid,
        "onDeepLink",
        FunctionKind::Arrow,
        FuncRole::Normal,
        abi,
        1,
    );

    {
        let ev_url = b.load_prop(b_handler, p_handler[1], "url");
        let linking = b.get_global(b_handler, "Linking");
        let r = b.call_method(b_handler, linking, "openURL", vec![ev_url]);
        b.ret(b_handler, Some(r));
    }
    {
        let linking = b.get_global(b_main, "Linking");
        let ev_name = b.const_str(b_main, "url");
        let handler = b.define_func(b_main, f_handler, 1);
        let sub = b.call_method(b_main, linking, "addEventListener", vec![ev_name, handler]);

        let share = b.get_global(b_main, "Share");
        let _ = b.call_method(b_main, share, "share", vec![sub]);
        b.ret(b_main, None);
    }

    assert!(verify_module(&b.module).is_ok());

    for harness_enabled in [true, false] {
        let mut cfg = rn_preset();
        cfg.lifecycle_harness = harness_enabled;
        let report = run_taint(&b.module, &cfg);
        assert!(
            report.hits.iter().any(|h| h.sink == "Linking.openURL"),
            "expected Linking.addEventListener handler ev.url -> Linking.openURL hit (harness={harness_enabled}), got: {:?}",
            report.hits
        );
        assert!(
            !report.hits.iter().any(|h| h.sink == "Share.share"),
            "EmitterSubscription return value `sub` must NOT be tainted (harness={harness_enabled}), got: {:?}",
            report.hits
        );
    }
}

#[test]
fn rn_rules_catalog_and_source_specs_invariants() {
    let ids: Vec<&str> = RN_RULES.iter().map(|r| r.id).collect();
    assert_eq!(
        ids,
        vec![
            "RN001", "RN002", "RN003", "RN004", "RN005", "RN006", "RN007", "RN008"
        ]
    );
    for rule in RN_RULES {
        assert!(!rule.name.is_empty());
        assert!(!rule.summary.is_empty());
    }

    let sources = rn_sources();
    for removed_call_ret in [
        "WebView.onMessage",
        "Geolocation.getCurrentPosition",
        "Linking.addEventListener",
    ] {
        assert!(
            !sources.contains(&SourceSpec::CallReturn {
                name: removed_call_ret.to_owned(),
            }),
            "{removed_call_ret} must not be registered as SourceSpec::CallReturn"
        );
    }
    for (cb_name, expected_arg) in [
        ("Geolocation.getCurrentPosition", 0usize),
        ("Geolocation.watchPosition", 0),
        ("@react-native-community/geolocation.getCurrentPosition", 0),
        ("@react-native-community/geolocation.watchPosition", 0),
        ("navigator.geolocation.getCurrentPosition", 0),
        ("navigator.geolocation.watchPosition", 0),
        ("Linking.addEventListener", 1),
        ("expo-linking.addEventListener", 1),
    ] {
        assert!(
            sources.contains(&SourceSpec::CallbackParam {
                name: cb_name.to_owned(),
                callback_arg: expected_arg,
                tainted_params: vec![0],
            }),
            "missing SourceSpec::CallbackParam for {cb_name} at arg {expected_arg}"
        );
    }
}
