//! OpenHarmony / HarmonyOS NEXT [`PlatformNameRules`] implementation
//! (`@ohos.*` / `@kit.*` specifier & binding canonicalization, two-step factory
//! return types, `UIAbilityContext` / `__ohos_want__` aliases, `ViewPU`
//! intrinsics, `WebviewController.registerJavaScriptProxy`, and telemetry/UI
//! non-escaping call predicates; `ADR-26` §3, `#109`).

use std::borrow::Cow;

use erek_taint::platform::{JsBridgeRegistrationSpec, PlatformNameRules};

use crate::lifecycle::{OHOS_CONTEXT_GLOBAL, OHOS_WANT_GLOBAL};
use crate::ohmurl::{OhmUrl, OhmUrlKind};

const DEVICE_INFO_TAINTED_PROPS: &[&str] = &["ODID", "udid", "serial", "AAID"];

const OHOS_JSBRIDGE_REGISTRARS: &[JsBridgeRegistrationSpec] = &[JsBridgeRegistrationSpec {
    leaf_name: "registerJavaScriptProxy",
    canonical_callee: "@ohos.web.webview.WebviewController.registerJavaScriptProxy",
    proxy_obj_arg: 0,
    method_list_arg: Some(2),
}];

/// Normalize OpenHarmony SDK / OHM URL specifiers (`@ohos:foo` -> `@ohos.foo`,
/// `@hms:foo` -> `@hms.foo`, `@kit:foo` -> `@kit.foo`, `@arkts:foo` -> `@arkts.foo`,
/// `@system:foo` -> `@system.foo`, `@normalized:...` -> logical `import_path`)
/// via [`OhmUrl`].
#[must_use]
pub fn normalize_sdk_specifier(raw: &str) -> Cow<'_, str> {
    if let Some(ohm) = OhmUrl::parse(raw) {
        return match ohm.kind {
            OhmUrlKind::OhosSdk => {
                if raw.starts_with("@ohos.") {
                    Cow::Borrowed(raw)
                } else {
                    Cow::Owned(format!("@ohos.{}", ohm.import_path))
                }
            }
            OhmUrlKind::HmsSdk => {
                if raw.starts_with("@hms.") {
                    Cow::Borrowed(raw)
                } else {
                    Cow::Owned(format!("@hms.{}", ohm.import_path))
                }
            }
            OhmUrlKind::KitSdk => {
                if raw.starts_with("@kit.") {
                    Cow::Borrowed(raw)
                } else {
                    Cow::Owned(format!("@kit.{}", ohm.import_path))
                }
            }
            OhmUrlKind::ArktsSdk => {
                if raw.starts_with("@arkts.") {
                    Cow::Borrowed(raw)
                } else {
                    Cow::Owned(format!("@arkts.{}", ohm.import_path))
                }
            }
            OhmUrlKind::SystemSdk => {
                if raw.starts_with("@system.") {
                    Cow::Borrowed(raw)
                } else {
                    Cow::Owned(format!("@system.{}", ohm.import_path))
                }
            }
            OhmUrlKind::Native => Cow::Borrowed(raw),
            OhmUrlKind::Normalized { .. }
            | OhmUrlKind::Bundle
            | OhmUrlKind::Package
            | OhmUrlKind::App => Cow::Borrowed(ohm.import_path),
        };
    }
    Cow::Borrowed(raw)
}

/// Map HarmonyOS NEXT `@kit.*` named bindings onto canonical `@ohos.*`
/// module prefixes so a single rule pack covers both import styles.
#[must_use]
pub fn kit_canonical_alias(spec: &str, binding: &str) -> Option<&'static str> {
    match (spec, binding) {
        ("@kit.NetworkKit", "http") => Some("@ohos.net.http"),
        ("@kit.NetworkKit", "socket") => Some("@ohos.net.socket"),
        ("@kit.NetworkKit", "webSocket") => Some("@ohos.net.webSocket"),
        ("@kit.NetworkKit", "connection") => Some("@ohos.net.connection"),
        ("@kit.PerformanceAnalysisKit", "hilog") => Some("@ohos.hilog"),
        ("@kit.PerformanceAnalysisKit", "hiSysEvent") => Some("@ohos.hiSysEvent"),
        ("@kit.PerformanceAnalysisKit", "hiTraceMeter") => Some("@ohos.hiTraceMeter"),
        ("@kit.BasicServicesKit", "pasteboard") => Some("@ohos.pasteboard"),
        ("@kit.BasicServicesKit", "deviceInfo") => Some("@ohos.deviceInfo"),
        ("@kit.BasicServicesKit", "commonEventManager") => Some("@ohos.commonEventManager"),
        ("@kit.BasicServicesKit", "request") => Some("@ohos.request"),
        ("@kit.LocationKit", "geoLocationManager") => Some("@ohos.geoLocationManager"),
        ("@kit.ArkWeb", "webview") => Some("@ohos.web.webview"),
        ("@kit.ArkData", "preferences") | ("@kit.ArkData", "dataPreferences") => {
            Some("@ohos.data.preferences")
        }
        ("@kit.ArkData", "relationalStore") => Some("@ohos.data.relationalStore"),
        ("@kit.ArkData", "distributedKVStore") => Some("@ohos.data.distributedKVStore"),
        ("@kit.CoreFileKit", "fileIo") | ("@kit.CoreFileKit", "fs") => Some("@ohos.file.fs"),
        ("@kit.AdsKit", "identifier") => Some("@ohos.identifier.oaid"),
        ("@kit.ContactsKit", "contact") => Some("@ohos.contact"),
        ("@kit.TelephonyKit", "call") => Some("@ohos.telephony.call"),
        ("@kit.TelephonyKit", "radio") => Some("@ohos.telephony.radio"),
        ("@kit.TelephonyKit", "sim") => Some("@ohos.telephony.sim"),
        ("@kit.TelephonyKit", "sms") => Some("@ohos.telephony.sms"),
        ("@kit.AbilityKit", "UIAbility") => Some("@ohos.app.ability.UIAbility"),
        ("@kit.AbilityKit", "Want") => Some("@ohos.app.ability.Want"),
        ("@kit.AbilityKit", "common") => Some("@ohos.app.ability.common"),
        ("@kit.CryptoArchitectureKit", "cryptoFramework") => Some("@ohos.security.cryptoFramework"),
        ("@kit.ArkUI", "router") => Some("@ohos.router"),
        ("@kit.ArkTS", "JSON") => Some("@ohos.util.json"),
        _ => None,
    }
}

/// Map two-step OpenHarmony SDK factory calls to their canonical receiver prefix.
#[must_use]
pub fn sdk_factory_return_type(callee_name: &str) -> Option<&'static str> {
    match callee_name {
        "@ohos.net.http.createHttp" => Some("@ohos.net.http.HttpRequest"),
        "@ohos.net.socket.constructTCPSocketInstance" => Some("@ohos.net.socket.TCPSocket"),
        "@ohos.net.socket.constructUDPSocketInstance" => Some("@ohos.net.socket.UDPSocket"),
        "@ohos.net.socket.constructTLSSocketInstance" => Some("@ohos.net.socket.TLSSocket"),
        "@ohos.pasteboard.getSystemPasteboard" => Some("@ohos.pasteboard.SystemPasteboard"),
        "@ohos.pasteboard.SystemPasteboard.getData"
        | "@ohos.pasteboard.SystemPasteboard.getDataSync"
        | "@ohos.pasteboard.createData" => Some("@ohos.pasteboard.PasteData"),
        "@ohos.data.preferences.getPreferences" | "@ohos.data.preferences.getPreferencesSync" => {
            Some("@ohos.data.preferences.Preferences")
        }
        "@ohos.data.relationalStore.getRdbStore" => Some("@ohos.data.relationalStore.RdbStore"),
        "@ohos.file.fs.open" | "@ohos.file.fs.openSync" => Some("@ohos.file.fs.File"),
        "getContext" | "@ohos.app.ability.common.getContext" => Some("UIAbilityContext"),
        _ => None,
    }
}

fn is_ohos_logging_name(cand: &str) -> bool {
    let is_hilog_m = |m: &str| {
        matches!(
            m,
            "debug" | "info" | "warn" | "error" | "fatal" | "isLoggable"
        )
    };
    let is_hitrace_m = |m: &str| {
        matches!(
            m,
            "startTrace"
                | "finishTrace"
                | "traceByValue"
                | "startSyncTrace"
                | "finishSyncTrace"
                | "startAsyncTrace"
                | "finishAsyncTrace"
        )
    };
    let is_bytrace_m = |m: &str| matches!(m, "startTrace" | "finishTrace" | "traceByValue");
    cand == "@ohos.hiSysEvent.write"
        || cand == "@kit.PerformanceAnalysisKit.hiSysEvent.write"
        || cand.strip_prefix("@ohos.hilog.").is_some_and(is_hilog_m)
        || cand
            .strip_prefix("@kit.PerformanceAnalysisKit.hilog.")
            .is_some_and(is_hilog_m)
        || cand
            .strip_prefix("@kit.PerformanceAnalysisKit.")
            .is_some_and(is_hilog_m)
        || cand
            .strip_prefix("@ohos.hiTraceMeter.")
            .is_some_and(is_hitrace_m)
        || cand
            .strip_prefix("@kit.PerformanceAnalysisKit.hiTraceMeter.")
            .is_some_and(is_hitrace_m)
        || cand
            .strip_prefix("@ohos.bytrace.")
            .is_some_and(is_bytrace_m)
}

fn is_arkui_stack_void(cand: &str, arg_count: usize, arg0_non_heap: bool) -> bool {
    if arg_count == 0 {
        matches!(
            cand,
            "If.pop"
                | "Column.pop"
                | "Row.pop"
                | "Stack.pop"
                | "Flex.pop"
                | "Grid.pop"
                | "List.pop"
                | "ListItem.pop"
                | "Text.pop"
                | "Image.pop"
                | "Button.pop"
                | "Span.pop"
                | "Swiper.pop"
                | "Tabs.pop"
                | "TabContent.pop"
                | "Navigator.pop"
                | "NavDestination.pop"
                | "Navigation.pop"
                | "Scroll.pop"
                | "RelativeContainer.pop"
                | "ForEach.pop"
                | "LazyForEach.pop"
                | "ViewPU.pop"
                | "ViewV2.pop"
                | "__Common__.pop"
        )
    } else if arg_count == 1 {
        matches!(cand, "ViewPU.create" | "ViewV2.create" | "View.create")
            || (cand == "If.branchId" && arg0_non_heap)
    } else {
        false
    }
}

/// Cold-path OpenHarmony / HarmonyOS NEXT / ArkUI [`PlatformNameRules`] implementation.
#[derive(Clone, Copy, Debug, Default)]
pub struct OhosNameRules;

impl PlatformNameRules for OhosNameRules {
    fn normalize_specifier<'a>(&self, raw: &'a str) -> Cow<'a, str> {
        normalize_sdk_specifier(raw)
    }

    fn canonical_import_alias(&self, norm_spec: &str, binding: &str) -> Option<&'static str> {
        kit_canonical_alias(norm_spec, binding)
    }

    fn factory_return_type(&self, callee_cand: &str) -> Option<&'static str> {
        sdk_factory_return_type(callee_cand)
    }

    fn global_alias(&self, global_name: &str) -> Option<&'static str> {
        (global_name == OHOS_CONTEXT_GLOBAL).then_some("UIAbilityContext")
    }

    fn this_prop_receiver_alias(&self, prop_leaf: &str) -> Option<&'static str> {
        (prop_leaf == "context").then_some("UIAbilityContext")
    }

    fn intrinsic_method_prefix(&self, method_leaf: &str) -> Option<&'static str> {
        matches!(
            method_leaf,
            "observeComponentCreation2"
                | "observeComponentCreation"
                | "observeRecycleComponentCreation"
                | "ifElseBranchUpdateFunction"
                | "forEachUpdateFunction"
        )
        .then_some("ViewPU")
    }

    fn is_sdk_receiver_candidate(&self, cand: &str) -> bool {
        cand.starts_with("@ohos.") || cand.starts_with("@kit.") || cand == "UIAbilityContext"
    }

    fn may_alias_class_prop_leaf(&self, leaf: &str) -> bool {
        matches!(
            leaf,
            "context" | "fileIo" | "identifier" | "dataPreferences"
        )
    }

    fn returns_async_promise_unless_callback(&self, cand: &str) -> bool {
        (cand.starts_with("@ohos.") || cand.starts_with("@kit."))
            && !cand.ends_with("Sync")
            && !cand.ends_with("createHttp")
            && !cand.ends_with("getSystemPasteboard")
    }

    fn default_import_tainted_props(
        &self,
        canon_spec: &str,
        requested_import: Option<&str>,
        actual_binding: Option<&str>,
    ) -> Option<&'static [&'static str]> {
        (canon_spec == "@ohos.deviceInfo"
            && matches!(requested_import, None | Some("deviceInfo"))
            && actual_binding.is_none_or(|b| matches!(b, "default" | "*" | "deviceInfo")))
        .then_some(DEVICE_INFO_TAINTED_PROPS)
    }

    fn is_non_escaping_call(&self, cand: &str, arg_count: usize, arg0_non_heap: bool) -> bool {
        is_ohos_logging_name(cand) || is_arkui_stack_void(cand, arg_count, arg0_non_heap)
    }

    fn is_non_storing_ui_callee(&self, name: &str) -> bool {
        matches!(
            name,
            "Context.animateTo"
                | "Context.animateToImmediately"
                | "ViewPU.create"
                | "ViewV2.create"
                | "View.create"
                | "BaseCustomDialog.create"
                | "SubscriberManager.Get"
                | "ViewPU.observeComponentCreation"
                | "ViewPU.observeComponentCreation2"
                | "ViewPU.observeRecycleComponentCreation"
                | "ViewPU.ifElseBranchUpdateFunction"
                | "ViewPU.forEachUpdateFunction"
                | "ViewPU.declareWatch"
        )
    }

    fn jsbridge_registrars(&self) -> &[JsBridgeRegistrationSpec] {
        OHOS_JSBRIDGE_REGISTRARS
    }

    fn global_source_wildcard_depth(&self, global_name: &str) -> u8 {
        if global_name == OHOS_WANT_GLOBAL {
            2
        } else {
            0
        }
    }

    fn is_unshadowable_sdk_global(&self, global_name: &str) -> bool {
        matches!(
            global_name,
            "AppStorage" | "LocalStorage" | "Environment" | "PersistentStorage" | "console"
        )
    }

    fn is_channel_has_method_name(&self, method_name: &str) -> bool {
        matches!(method_name, "has" | "Has" | "hasProp" | "HasProp")
    }
}
