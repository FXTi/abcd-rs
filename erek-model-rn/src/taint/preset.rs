//! Curated React Native, Metro, TurboModule/NativeModules, WebView, and Expo
//! taint rule pack and `RN001`–`RN008` rule catalog (`ADR-26` §3, `#110`).

use std::sync::{Arc, OnceLock};

use erek_taint::driver::{SinkSpec, SourceSpec, TaintConfig};
use erek_taint::platform::TaintPlatformModel;
use erek_taint::summary::{Endpoint, Summary};

use super::RnPlatformModel;
use crate::lifecycle::{RN_BRIDGE_PAYLOAD_GLOBAL, RN_DEEP_LINK_GLOBAL, RN_INITIAL_PROPS_GLOBAL};

/// Semantic version of the built-in React Native taint rule pack.
pub const RN_PRESET_VERSION: &str = "1.0.0";

/// Metadata descriptor for a canonical React Native security or privacy taint rule (`RN001`–`RN008`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RnRuleSpec {
    /// Stable rule identifier (`"RN001"`..=`"RN008"`).
    pub id: &'static str,
    /// Concise human-readable rule name.
    pub name: &'static str,
    /// Description of the modeled source-to-sink security or privacy flow.
    pub summary: &'static str,
}

/// Canonical React Native security & privacy taint rule catalog (`RN001`–`RN008`).
pub const RN_RULES: &[RnRuleSpec; 8] = &[
    RnRuleSpec {
        id: "RN001",
        name: "Deep-Link / Initial-URL to Sink",
        summary: "Inbound deep-link URLs or route parameters (`Linking.getInitialURL`, `Linking.addEventListener`, `expo-linking`, `__rn_deep_link__`) flow to network, navigation, or execution sinks.",
    },
    RnRuleSpec {
        id: "RN002",
        name: "WebView onMessage Bridge to Code/Sink",
        summary: "Untrusted `WebView` `onMessage` payloads (`ev.nativeEvent.data` / `__rn_bridge_payload__`) flow to `eval`, `Function`, navigation, or sensitive sinks.",
    },
    RnRuleSpec {
        id: "RN003",
        name: "Clipboard Read Exfiltration",
        summary: "Clipboard contents (`Clipboard.getString`, `@react-native-clipboard/clipboard.getString`) flow to network, deep-link, or sharing sinks.",
    },
    RnRuleSpec {
        id: "RN004",
        name: "AsyncStorage / MMKV / SecureStore Secret Leak",
        summary: "Persistent storage values (`AsyncStorage.getItem`, `MMKV.getString`, `expo-secure-store.getItemAsync`) flow to external network, file, or share sinks.",
    },
    RnRuleSpec {
        id: "RN005",
        name: "Geolocation Callback Exfiltration",
        summary: "Positional location callbacks (`Geolocation.getCurrentPosition`, `Geolocation.watchPosition`, `navigator.geolocation`) flow to network or external sinks.",
    },
    RnRuleSpec {
        id: "RN006",
        name: "Device Identifier Tracking Exfiltration",
        summary: "Hardware/device identifiers (`react-native-device-info.getUniqueId`, `getDeviceId`) flow to network or third-party sinks.",
    },
    RnRuleSpec {
        id: "RN007",
        name: "WebView injectJavaScript / postMessage XSS",
        summary: "Untrusted input or cross-channel data flows into `WebView.injectJavaScript`, `WebView.postMessage`, or `RNCWebView.injectJavaScript`.",
    },
    RnRuleSpec {
        id: "RN008",
        name: "NativeModules / TurboModule Bridge Injection",
        summary: "Untrusted input flows into sensitive `NativeModules.*` / `TurboModuleRegistry` native bridge invocations (`IntentAndroid.openURL`, `sendIntent`, file writes).",
    },
];

/// Return a shared [`Arc<dyn TaintPlatformModel>`] instance for [`RnPlatformModel`].
#[must_use]
pub fn rn_platform_model() -> Arc<dyn TaintPlatformModel> {
    static MODEL: OnceLock<Arc<dyn TaintPlatformModel>> = OnceLock::new();
    Arc::clone(MODEL.get_or_init(|| Arc::new(RnPlatformModel)))
}

/// Attach [`RnPlatformModel`] onto `config.platform_model` without adding
/// default sources, sinks, or `extra_summaries`.
pub fn attach_rn_model(config: &mut TaintConfig) {
    config.platform_model = Some(rn_platform_model());
}

/// Build a [`TaintConfig`] preloaded with [`RnPlatformModel`] and the React Native
/// source, sink, and framework summary rule pack.
#[must_use]
pub fn rn_preset() -> TaintConfig {
    let mut cfg = TaintConfig::default();
    apply_rn_preset(&mut cfg);
    cfg
}

/// Merge [`RnPlatformModel`] and the React Native rule pack into an existing
/// [`TaintConfig`] (idempotent with respect to duplicate source/sink/summary entries).
pub fn apply_rn_preset(config: &mut TaintConfig) {
    config.lifecycle_harness = true;
    attach_rn_model(config);
    for src in rn_sources() {
        if !config.sources.contains(&src) {
            config.sources.push(src);
        }
    }
    for snk in rn_sinks() {
        if !config.sinks.contains(&snk) {
            config.sinks.push(snk);
        }
    }
    for (name, arity, summary) in rn_summaries() {
        if !config
            .extra_summaries
            .iter()
            .any(|(n, a, _)| n == name && *a == arity)
        {
            config
                .extra_summaries
                .push((name.to_owned(), arity, summary));
        }
    }
}

/// React Native & Expo untrusted-input and privacy-sensitive taint sources.
#[must_use]
pub fn rn_sources() -> Vec<SourceSpec> {
    let global_sources = [
        RN_INITIAL_PROPS_GLOBAL,
        RN_DEEP_LINK_GLOBAL,
        RN_BRIDGE_PAYLOAD_GLOBAL,
    ];
    let call_sources = [
        // Deep links & inbound URLs
        "Linking.getInitialURL",
        "expo-linking.getInitialURL",
        "expo-linking.parseInitialURLAsync",
        // Clipboard
        "Clipboard.getString",
        "@react-native-clipboard/clipboard.getString",
        // Persistent storage reads
        "AsyncStorage.getItem",
        "AsyncStorage.multiGet",
        "@react-native-async-storage/async-storage.getItem",
        "MMKV.getString",
        "expo-secure-store.getItemAsync",
        // Device identifiers
        "react-native-device-info.getUniqueId",
        "react-native-device-info.getDeviceId",
    ];
    let callback_sources: [(&str, usize); 8] = [
        // Geolocation positional success callbacks (`args[0]` = `successCb(position)`)
        ("Geolocation.getCurrentPosition", 0),
        ("Geolocation.watchPosition", 0),
        ("@react-native-community/geolocation.getCurrentPosition", 0),
        ("@react-native-community/geolocation.watchPosition", 0),
        ("navigator.geolocation.getCurrentPosition", 0),
        ("navigator.geolocation.watchPosition", 0),
        // Deep-link event listeners (`args[1]` = `handler(event)`)
        ("Linking.addEventListener", 1),
        ("expo-linking.addEventListener", 1),
    ];

    let mut out =
        Vec::with_capacity(global_sources.len() + call_sources.len() + callback_sources.len());
    for g in global_sources {
        out.push(SourceSpec::GlobalLoad { name: g.to_owned() });
    }
    for c in call_sources {
        out.push(SourceSpec::CallReturn { name: c.to_owned() });
    }
    for (name, callback_arg) in callback_sources {
        out.push(SourceSpec::CallbackParam {
            name: name.to_owned(),
            callback_arg,
            tainted_params: vec![0],
        });
    }
    out
}

/// React Native & Expo network, code-execution, WebView, intent, storage, and
/// native-bridge taint sinks.
#[must_use]
pub fn rn_sinks() -> Vec<SinkSpec> {
    let call_sinks = [
        // Network exfiltration
        "fetch",
        "XMLHttpRequest.open",
        "XMLHttpRequest.send",
        "WebSocket.send",
        "axios",
        "axios.request",
        "axios.get",
        "axios.post",
        "axios.put",
        "axios.delete",
        // Code execution, XSS & deep-link / intent injection
        "eval",
        "Function",
        "WebView.injectJavaScript",
        "WebView.postMessage",
        "Linking.openURL",
        "Linking.sendIntent",
        // File, storage & native bridge writes
        "AsyncStorage.setItem",
        "@react-native-async-storage/async-storage.setItem",
        "MMKV.set",
        "react-native-fs.writeFile",
        "expo-file-system.writeAsStringAsync",
        "Share.share",
        "NativeModules.IntentAndroid.openURL",
        "NativeModules.IntentAndroid.sendIntent",
        "NativeModules.LinkingManager.openURL",
        "NativeModules.RNCWebView.injectJavaScript",
        "NativeModules.RNCWebViewModule.injectJavaScript",
    ];
    call_sinks
        .into_iter()
        .map(|name| SinkSpec::Call {
            name: name.to_owned(),
        })
        .collect()
}

/// React Native framework callback-spawning and URI/JSON propagation summaries.
#[must_use]
pub fn rn_summaries() -> Vec<(&'static str, Option<usize>, Summary)> {
    use Endpoint::{Param, Return};
    vec![
        (
            "AppRegistry.registerComponent",
            None,
            Summary::new("React Native AppRegistry root component provider").spawn_callback(1),
        ),
        (
            "AppRegistry.registerRunnable",
            None,
            Summary::new("React Native AppRegistry runnable registration").spawn_callback(1),
        ),
        (
            "DeviceEventEmitter.addListener",
            None,
            Summary::new("React Native DeviceEventEmitter subscription")
                .spawn_callback(1)
                .exclusive(),
        ),
        (
            "NativeEventEmitter.addListener",
            None,
            Summary::new("React Native NativeEventEmitter subscription")
                .spawn_callback(1)
                .exclusive(),
        ),
        (
            "Linking.addEventListener",
            None,
            Summary::new("React Native Linking URL event listener")
                .spawn_callback(1)
                .exclusive(),
        ),
        (
            "expo-linking.addEventListener",
            None,
            Summary::new("Expo Linking URL event listener")
                .spawn_callback(1)
                .exclusive(),
        ),
        (
            "Geolocation.getCurrentPosition",
            None,
            Summary::new("React Native Geolocation.getCurrentPosition callback")
                .spawn_callback(0)
                .exclusive(),
        ),
        (
            "Geolocation.watchPosition",
            None,
            Summary::new("React Native Geolocation.watchPosition callback")
                .spawn_callback(0)
                .exclusive(),
        ),
        (
            "@react-native-community/geolocation.getCurrentPosition",
            None,
            Summary::new("RN Community Geolocation.getCurrentPosition callback")
                .spawn_callback(0)
                .exclusive(),
        ),
        (
            "@react-native-community/geolocation.watchPosition",
            None,
            Summary::new("RN Community Geolocation.watchPosition callback")
                .spawn_callback(0)
                .exclusive(),
        ),
        (
            "navigator.geolocation.getCurrentPosition",
            None,
            Summary::new("W3C/RN navigator.geolocation.getCurrentPosition callback")
                .spawn_callback(0)
                .exclusive(),
        ),
        (
            "navigator.geolocation.watchPosition",
            None,
            Summary::new("W3C/RN navigator.geolocation.watchPosition callback")
                .spawn_callback(0)
                .exclusive(),
        ),
        (
            "AppState.addEventListener",
            None,
            Summary::new("React Native AppState event listener")
                .spawn_callback(1)
                .exclusive(),
        ),
        (
            "WebView",
            None,
            Summary::new("React Native WebView props callback")
                .spawn_callback(u16::MAX)
                .gap_prop_callback(0, "onMessage"),
        ),
        (
            "React.createElement",
            None,
            Summary::new("React.createElement component & WebView prop callback")
                .spawn_callback(0)
                .gap_prop_callback(1, "onMessage"),
        ),
        (
            "jsx",
            None,
            Summary::new("React JSX runtime element & WebView prop callback")
                .spawn_callback(0)
                .gap_prop_callback(1, "onMessage"),
        ),
        (
            "jsxs",
            None,
            Summary::new("React JSX runtime static children element & WebView prop callback")
                .spawn_callback(0)
                .gap_prop_callback(1, "onMessage"),
        ),
        (
            "jsxDEV",
            None,
            Summary::new("React JSX dev runtime element & WebView prop callback")
                .spawn_callback(0)
                .gap_prop_callback(1, "onMessage"),
        ),
        (
            "encodeURIComponent",
            Some(1),
            Summary::new("URI component encoding preserves taint").flow(Param(0), Return),
        ),
        (
            "decodeURIComponent",
            Some(1),
            Summary::new("URI component decoding preserves taint").flow(Param(0), Return),
        ),
        (
            "encodeURI",
            Some(1),
            Summary::new("URI encoding preserves taint").flow(Param(0), Return),
        ),
        (
            "decodeURI",
            Some(1),
            Summary::new("URI decoding preserves taint").flow(Param(0), Return),
        ),
        (
            "JSON.parse",
            Some(1),
            Summary::new("JSON.parse string taint -> parsed object graph")
                .flow(Param(0), Return)
                .exclusive(),
        ),
        (
            "JSON.stringify",
            None,
            Summary::new("JSON.stringify value taint -> JSON string")
                .flow(Param(0), Return)
                .exclusive()
                .with_returns_primitive()
                .with_json_stringify_like(),
        ),
        (
            "Systrace.beginEvent",
            None,
            Summary::new("React Native Systrace telemetry; void").exclusive(),
        ),
        (
            "Systrace.endEvent",
            None,
            Summary::new("React Native Systrace telemetry; void").exclusive(),
        ),
        (
            "LogBox.ignoreLogs",
            None,
            Summary::new("React Native LogBox configuration; void").exclusive(),
        ),
        (
            "LogBox.ignoreAllLogs",
            None,
            Summary::new("React Native LogBox configuration; void").exclusive(),
        ),
    ]
}
