//! React Native, Metro, TurboModule, NativeModules, and Expo specifier/callee
//! canonicalization rules ([`RnNameRules`], `ADR-26` §3, `#110`).

use std::borrow::Cow;

use erek_taint::platform::{JsBridgeRegistrationSpec, PlatformNameRules};

use crate::lifecycle::{RN_BRIDGE_PAYLOAD_GLOBAL, RN_DEEP_LINK_GLOBAL, RN_INITIAL_PROPS_GLOBAL};
use crate::specifier::{extract_rn_package_subpath, peel_rn_logical_path, split_npm_package_name};

const RN_JSBRIDGE_REGISTRARS: &[JsBridgeRegistrationSpec] = &[JsBridgeRegistrationSpec {
    leaf_name: "registerCallableModule",
    canonical_callee: "BatchedBridge.registerCallableModule",
    proxy_obj_arg: 1,
    method_list_arg: None,
}];

/// Cold-path React Native / Metro / Expo [`PlatformNameRules`] implementation.
#[derive(Clone, Copy, Debug, Default)]
pub struct RnNameRules;

impl PlatformNameRules for RnNameRules {
    fn normalize_specifier<'a>(&self, raw: &'a str) -> Cow<'a, str> {
        match normalize_rn_specifier(raw) {
            Some(s) => Cow::Owned(s),
            None => Cow::Borrowed(raw),
        }
    }

    fn canonical_import_alias(&self, norm_spec: &str, binding: &str) -> Option<&'static str> {
        rn_canonical_import_alias(norm_spec, binding)
    }

    fn factory_return_type(&self, callee_cand: &str) -> Option<&'static str> {
        rn_factory_return_type(callee_cand)
    }

    fn global_alias(&self, global_name: &str) -> Option<&'static str> {
        match global_name {
            "__turboModuleProxy" => Some("__turboModuleProxy"),
            "RN$Bridgeless" => Some("TurboModuleRegistry"),
            _ => None,
        }
    }

    fn this_prop_receiver_alias(&self, prop_leaf: &str) -> Option<&'static str> {
        match prop_leaf {
            "webview" | "webView" | "webViewRef" => Some("WebView"),
            _ => None,
        }
    }

    fn is_sdk_receiver_candidate(&self, cand: &str) -> bool {
        matches!(
            cand,
            "TurboModule"
                | "MMKV"
                | "WebView"
                | "NativeEventEmitter"
                | "DeviceEventEmitter"
                | "AsyncStorage"
                | "Clipboard"
                | "Linking"
                | "Geolocation"
                | "navigator.geolocation"
                | "XMLHttpRequest"
                | "WebSocket"
                | "axios"
        ) || cand.starts_with("NativeModules.")
            || cand.starts_with("TurboModule.")
    }

    fn may_alias_class_prop_leaf(&self, leaf: &str) -> bool {
        matches!(
            leaf,
            "default"
                | "geolocation"
                | "RNCClipboard"
                | "NativeClipboard"
                | "IntentAndroid"
                | "LinkingManager"
                | "NativeLinkingManager"
                | "AsyncSQLiteDBStorage"
                | "AsyncLocalStorage"
                | "RNCAsyncStorage"
                | "ShareModule"
                | "RNCWebView"
                | "RNCWebViewModule"
                | "RNFSManager"
                | "RNDeviceInfo"
        )
    }

    fn returns_async_promise_unless_callback(&self, cand: &str) -> bool {
        matches!(
            cand,
            "Linking.getInitialURL"
                | "Linking.openURL"
                | "Linking.canOpenURL"
                | "Linking.sendIntent"
                | "expo-linking.getInitialURL"
                | "expo-linking.parseInitialURLAsync"
                | "Clipboard.getString"
                | "@react-native-clipboard/clipboard.getString"
                | "AsyncStorage.getItem"
                | "AsyncStorage.setItem"
                | "AsyncStorage.multiGet"
                | "@react-native-async-storage/async-storage.getItem"
                | "@react-native-async-storage/async-storage.setItem"
                | "expo-secure-store.getItemAsync"
                | "expo-secure-store.setItemAsync"
                | "expo-file-system.readAsStringAsync"
                | "expo-file-system.writeAsStringAsync"
                | "react-native-fs.readFile"
                | "react-native-fs.writeFile"
                | "react-native-device-info.getUniqueId"
                | "react-native-device-info.getDeviceId"
                | "Share.share"
                | "PermissionsAndroid.request"
                | "PermissionsAndroid.check"
                | "fetch"
                | "axios"
                | "axios.request"
                | "axios.get"
                | "axios.post"
                | "axios.put"
                | "axios.delete"
        )
    }

    fn is_non_escaping_call(&self, cand: &str, _arg_count: usize, _arg0_non_heap: bool) -> bool {
        cand.starts_with("Systrace.")
            || cand.starts_with("LogBox.")
            || matches!(cand, "Systrace" | "LogBox")
    }

    fn is_non_storing_ui_callee(&self, name: &str) -> bool {
        matches!(
            name,
            "AppRegistry.registerComponent"
                | "AppRegistry.registerRunnable"
                | "Systrace.beginEvent"
                | "Systrace.endEvent"
                | "LogBox.ignoreLogs"
                | "LogBox.ignoreAllLogs"
        )
    }

    fn jsbridge_registrars(&self) -> &[JsBridgeRegistrationSpec] {
        RN_JSBRIDGE_REGISTRARS
    }

    fn global_source_wildcard_depth(&self, global_name: &str) -> u8 {
        if matches!(
            global_name,
            RN_INITIAL_PROPS_GLOBAL | RN_DEEP_LINK_GLOBAL | RN_BRIDGE_PAYLOAD_GLOBAL
        ) {
            2
        } else {
            0
        }
    }

    fn is_unshadowable_sdk_global(&self, global_name: &str) -> bool {
        matches!(global_name, "DeviceEventEmitter" | "MMKV")
    }

    fn is_channel_has_method_name(&self, method_name: &str) -> bool {
        matches!(method_name, "contains" | "has" | "listenerCount")
    }
}

/// Normalize a React Native / Metro / Expo specifier or bundled `node_modules`
/// path onto its canonical module identifier, or `None` if already canonical / user-local.
#[must_use]
pub fn normalize_rn_specifier(raw: &str) -> Option<String> {
    let trimmed = raw.trim();
    if trimmed == "ReactNative" {
        return Some("react-native".to_owned());
    }
    let peeled = peel_rn_logical_path(trimmed);
    let sub = extract_rn_package_subpath(peeled).unwrap_or(peeled);
    let sub_no_ext = strip_js_ext(sub);

    if let Some(rest) = sub_no_ext.strip_prefix("react-native/") {
        return Some(classify_bundled_rn_internal(rest).to_owned());
    }
    if sub_no_ext == "react-native" {
        if trimmed != "react-native" {
            return Some("react-native".to_owned());
        }
        return None;
    }

    if let Some((pkg, _tail)) = split_npm_package_name(sub_no_ext) {
        if let Some(canon) = canonical_npm_package(pkg) {
            if trimmed != canon {
                return Some(canon.to_owned());
            }
            return None;
        }
    } else if let Some(canon) = canonical_npm_package(sub_no_ext)
        && trimmed != canon
    {
        return Some(canon.to_owned());
    }

    None
}

fn classify_bundled_rn_internal(rest: &str) -> &'static str {
    let leaf = rest.rsplit('/').next().unwrap_or(rest);
    match leaf {
        "Linking" | "NativeLinkingManager" => "Linking",
        "NativeModules" => "NativeModules",
        "BatchedBridge" | "MessageQueue" => "BatchedBridge",
        "TurboModuleRegistry" => "TurboModuleRegistry",
        "RCTDeviceEventEmitter" | "DeviceEventEmitter" => "DeviceEventEmitter",
        "NativeEventEmitter" => "NativeEventEmitter",
        "AppRegistry" => "AppRegistry",
        "Clipboard" | "NativeClipboard" => "Clipboard",
        "Share" => "Share",
        "PermissionsAndroid" => "PermissionsAndroid",
        "AppState" => "AppState",
        "AsyncStorage" => "AsyncStorage",
        "Geolocation" => "Geolocation",
        "Systrace" => "Systrace",
        "LogBox" => "LogBox",
        _ => "react-native",
    }
}

fn canonical_npm_package(pkg: &str) -> Option<&'static str> {
    match pkg {
        "@react-native-async-storage/async-storage" => {
            Some("@react-native-async-storage/async-storage")
        }
        "react-native-webview" => Some("react-native-webview"),
        "react-native-mmkv" => Some("react-native-mmkv"),
        "@react-native-clipboard/clipboard" => Some("@react-native-clipboard/clipboard"),
        "expo-linking" => Some("expo-linking"),
        "expo-secure-store" => Some("expo-secure-store"),
        "expo-file-system" => Some("expo-file-system"),
        "react-native-fs" => Some("react-native-fs"),
        "react-native-device-info" => Some("react-native-device-info"),
        "@react-native-community/geolocation" => Some("Geolocation"),
        "axios" => Some("axios"),
        _ => None,
    }
}

fn strip_js_ext(path: &str) -> &str {
    for ext in &[
        ".ios.tsx",
        ".android.tsx",
        ".native.tsx",
        ".ios.ts",
        ".android.ts",
        ".native.ts",
        ".ios.js",
        ".android.js",
        ".native.js",
        ".tsx",
        ".ts",
        ".jsx",
        ".mjs",
        ".cjs",
        ".js",
    ] {
        if let Some(stem) = path.strip_suffix(ext) {
            return stem;
        }
    }
    path
}

/// Map a `(normalized_specifier_or_base, binding_or_prop)` pair onto its
/// canonical React Native / Expo SDK identifier.
#[must_use]
pub fn rn_canonical_import_alias(norm_spec: &str, binding: &str) -> Option<&'static str> {
    match (norm_spec, binding) {
        ("react-native" | "ReactNative", m) => match m {
            "default" => Some("react-native"),
            "Linking" => Some("Linking"),
            "AsyncStorage" => Some("AsyncStorage"),
            "NativeModules" => Some("NativeModules"),
            "BatchedBridge" => Some("BatchedBridge"),
            "TurboModuleRegistry" => Some("TurboModuleRegistry"),
            "DeviceEventEmitter" | "RCTDeviceEventEmitter" => Some("DeviceEventEmitter"),
            "NativeEventEmitter" => Some("NativeEventEmitter"),
            "Clipboard" => Some("Clipboard"),
            "Share" => Some("Share"),
            "PermissionsAndroid" => Some("PermissionsAndroid"),
            "AppRegistry" => Some("AppRegistry"),
            "AppState" => Some("AppState"),
            "Geolocation" => Some("Geolocation"),
            "Systrace" => Some("Systrace"),
            "LogBox" => Some("LogBox"),
            _ => None,
        },
        ("Linking", "default" | "Linking") => Some("Linking"),
        ("NativeModules", "default" | "NativeModules") => Some("NativeModules"),
        ("BatchedBridge", "default" | "BatchedBridge") => Some("BatchedBridge"),
        ("TurboModuleRegistry", "default" | "TurboModuleRegistry") => Some("TurboModuleRegistry"),
        (
            "DeviceEventEmitter" | "RCTDeviceEventEmitter",
            "default" | "DeviceEventEmitter" | "RCTDeviceEventEmitter",
        ) => Some("DeviceEventEmitter"),
        ("NativeEventEmitter", "default" | "NativeEventEmitter") => Some("NativeEventEmitter"),
        ("AppRegistry", "default" | "AppRegistry") => Some("AppRegistry"),
        ("Clipboard", "default" | "Clipboard") => Some("Clipboard"),
        ("Share", "default" | "Share") => Some("Share"),
        ("PermissionsAndroid", "default" | "PermissionsAndroid") => Some("PermissionsAndroid"),
        ("AppState", "default" | "AppState") => Some("AppState"),
        ("AsyncStorage", "default" | "AsyncStorage") => Some("AsyncStorage"),
        ("MMKV", "default" | "MMKV") => Some("MMKV"),
        ("WebView", "default" | "WebView") => Some("WebView"),
        ("Systrace", "default" | "Systrace") => Some("Systrace"),
        ("LogBox", "default" | "LogBox") => Some("LogBox"),
        ("expo-linking", "default") => Some("expo-linking"),
        ("expo-secure-store", "default") => Some("expo-secure-store"),
        ("expo-file-system", "default") => Some("expo-file-system"),
        ("react-native-fs", "default") => Some("react-native-fs"),
        ("react-native-device-info", "default") => Some("react-native-device-info"),
        ("axios", "default") => Some("axios"),
        ("@react-native-async-storage/async-storage", "default" | "AsyncStorage") => {
            Some("AsyncStorage")
        }
        ("@react-native-async-storage/async-storage", "getItem") => Some("AsyncStorage.getItem"),
        ("@react-native-async-storage/async-storage", "setItem" | "multiSet") => {
            Some("AsyncStorage.setItem")
        }
        ("@react-native-async-storage/async-storage", "multiGet") => Some("AsyncStorage.multiGet"),
        ("react-native-webview", "default" | "WebView") => Some("WebView"),
        ("react-native-mmkv", "default" | "MMKV") => Some("MMKV"),
        ("react-native-mmkv", "createMMKV") => Some("MMKV.createMMKV"),
        ("@react-native-clipboard/clipboard", "default" | "Clipboard") => Some("Clipboard"),
        ("@react-native-clipboard/clipboard", "getString") => Some("Clipboard.getString"),
        ("@react-native-clipboard/clipboard", "setString") => Some("Clipboard.setString"),
        ("@react-native-community/geolocation" | "Geolocation", "default" | "Geolocation") => {
            Some("Geolocation")
        }
        ("@react-native-community/geolocation", "getCurrentPosition") => {
            Some("Geolocation.getCurrentPosition")
        }
        ("@react-native-community/geolocation", "watchPosition") => {
            Some("Geolocation.watchPosition")
        }
        ("navigator", "geolocation") => Some("Geolocation"),
        ("expo-linking", "getInitialURL") => Some("expo-linking.getInitialURL"),
        ("expo-linking", "parseInitialURLAsync") => Some("expo-linking.parseInitialURLAsync"),
        ("expo-linking", "openURL") => Some("Linking.openURL"),
        ("expo-linking", "addEventListener") => Some("Linking.addEventListener"),
        ("expo-secure-store", "getItemAsync") => Some("expo-secure-store.getItemAsync"),
        ("expo-secure-store", "setItemAsync") => Some("expo-secure-store.setItemAsync"),
        ("expo-file-system", "writeAsStringAsync") => Some("expo-file-system.writeAsStringAsync"),
        ("expo-file-system", "readAsStringAsync") => Some("expo-file-system.readAsStringAsync"),
        ("react-native-fs", "writeFile" | "appendFile") => Some("react-native-fs.writeFile"),
        ("react-native-fs", "readFile") => Some("react-native-fs.readFile"),
        ("react-native-device-info", "getUniqueId") => Some("react-native-device-info.getUniqueId"),
        ("react-native-device-info", "getDeviceId") => Some("react-native-device-info.getDeviceId"),
        ("NativeModules", m) => match m {
            "Clipboard" | "RNCClipboard" | "NativeClipboard" => Some("Clipboard"),
            "IntentAndroid" | "LinkingManager" | "NativeLinkingManager" => Some("Linking"),
            "AsyncSQLiteDBStorage" | "AsyncLocalStorage" | "RNCAsyncStorage" => {
                Some("AsyncStorage")
            }
            "ShareModule" => Some("Share"),
            "RNCWebView" | "RNCWebViewModule" => Some("WebView"),
            "RNFSManager" => Some("react-native-fs"),
            "RNDeviceInfo" => Some("react-native-device-info"),
            _ => None,
        },
        ("TurboModule", m) => match m {
            "getString" => Some("Clipboard.getString"),
            "setString" => Some("Clipboard.setString"),
            "getInitialURL" => Some("Linking.getInitialURL"),
            "openURL" => Some("Linking.openURL"),
            "sendIntent" => Some("Linking.sendIntent"),
            "getCurrentPosition" => Some("Geolocation.getCurrentPosition"),
            "watchPosition" | "startObserving" => Some("Geolocation.watchPosition"),
            "getItem" => Some("AsyncStorage.getItem"),
            "setItem" | "multiSet" => Some("AsyncStorage.setItem"),
            "multiGet" => Some("AsyncStorage.multiGet"),
            "share" => Some("Share.share"),
            "injectJavaScript" => Some("WebView.injectJavaScript"),
            "postMessage" => Some("WebView.postMessage"),
            "getUniqueId" => Some("react-native-device-info.getUniqueId"),
            "getDeviceId" => Some("react-native-device-info.getDeviceId"),
            "writeFile" => Some("react-native-fs.writeFile"),
            _ => None,
        },
        _ => None,
    }
}

/// Map a two-step React Native / JSI factory call (`TurboModuleRegistry.getEnforcing`,
/// `__turboModuleProxy`, `MMKV.createMMKV`, `axios.create`) onto its returned receiver type.
#[must_use]
pub fn rn_factory_return_type(callee_cand: &str) -> Option<&'static str> {
    match callee_cand {
        "TurboModuleRegistry.get"
        | "TurboModuleRegistry.getEnforcing"
        | "__turboModuleProxy"
        | "global.__turboModuleProxy"
        | "globalThis.__turboModuleProxy" => Some("TurboModule"),
        "MMKV.createMMKV" | "react-native-mmkv.createMMKV" | "createMMKV" => Some("MMKV"),
        "axios.create" => Some("axios"),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bundled_rn_paths_and_turbomodule_aliases() {
        assert_eq!(
            normalize_rn_specifier("node_modules/react-native/Libraries/Linking/Linking.js")
                .as_deref(),
            Some("Linking")
        );
        assert_eq!(
            normalize_rn_specifier(
                "node_modules/.pnpm/react-native-webview@13.6.0/node_modules/react-native-webview/lib/module/WebView.ios.js"
            )
            .as_deref(),
            Some("react-native-webview")
        );
        assert_eq!(
            rn_factory_return_type("TurboModuleRegistry.getEnforcing"),
            Some("TurboModule")
        );
        assert_eq!(
            rn_canonical_import_alias("TurboModule", "getString"),
            Some("Clipboard.getString")
        );
        assert_eq!(
            rn_canonical_import_alias("NativeModules", "IntentAndroid"),
            Some("Linking")
        );
    }
}
