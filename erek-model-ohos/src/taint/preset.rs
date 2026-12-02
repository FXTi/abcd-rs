//! Curated OpenHarmony (`@ohos.*` / `@kit.*`) taint rule pack (`ADR-26` §3, `#109`).
//!
//! Provides a versioned preset ([`ohos_preset`] / [`apply_ohos_preset`] /
//! [`attach_ohos_model`]) covering OpenHarmony Stage/FA lifecycle `Want` inputs,
//! privacy-sensitive SDK sources, network/WebView/file/IPC/RDB/logging sinks,
//! and ArkUI declarative render/event callback propagation.

use std::sync::{Arc, OnceLock};

use erek_taint::driver::{SinkSpec, SourceSpec, TaintConfig};
use erek_taint::platform::TaintPlatformModel;
use erek_taint::summary::{Endpoint, Summary};

use super::OhosPlatformModel;
use crate::lifecycle::OHOS_WANT_GLOBAL;

/// Semantic version of the built-in OpenHarmony taint rule pack.
pub const OHOS_PRESET_VERSION: &str = "1.0.0";

/// Return a shared [`Arc<dyn TaintPlatformModel>`] instance for [`OhosPlatformModel`].
#[must_use]
pub fn ohos_platform_model() -> Arc<dyn TaintPlatformModel> {
    static MODEL: OnceLock<Arc<dyn TaintPlatformModel>> = OnceLock::new();
    Arc::clone(MODEL.get_or_init(|| Arc::new(OhosPlatformModel)))
}

/// Attach [`OhosPlatformModel`] onto `config.platform_model` without adding
/// default sources, sinks, or `extra_summaries`.
pub fn attach_ohos_model(config: &mut TaintConfig) {
    config.platform_model = Some(ohos_platform_model());
}

/// Build a [`TaintConfig`] preloaded with [`OhosPlatformModel`] and the
/// OpenHarmony source, sink, and framework summary rule pack.
#[must_use]
pub fn ohos_preset() -> TaintConfig {
    let mut cfg = TaintConfig::default();
    apply_ohos_preset(&mut cfg);
    cfg
}

/// Merge [`OhosPlatformModel`] and the OpenHarmony rule pack into an existing
/// [`TaintConfig`] (idempotent with respect to duplicate source/sink/summary entries).
pub fn apply_ohos_preset(config: &mut TaintConfig) {
    config.lifecycle_harness = true;
    attach_ohos_model(config);
    for src in ohos_sources() {
        if !config.sources.contains(&src) {
            config.sources.push(src);
        }
    }
    for snk in ohos_sinks() {
        if !config.sinks.contains(&snk) {
            config.sinks.push(snk);
        }
    }
    for (name, arity, summary) in ohos_summaries() {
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

/// OpenHarmony privacy and untrusted-input taint sources.
#[must_use]
pub fn ohos_sources() -> Vec<SourceSpec> {
    let call_sources = [
        // Location (`@ohos.geoLocationManager` / `@kit.LocationKit`)
        "@ohos.geoLocationManager.getCurrentLocation",
        "@ohos.geoLocationManager.getLastLocation",
        "@ohos.geoLocationManager.getAddressesFromLocation",
        "@ohos.geoLocationManager.getAddressesFromLocationName",
        // Pasteboard (`@ohos.pasteboard` / `@kit.BasicServicesKit`)
        "@ohos.pasteboard.SystemPasteboard.getData",
        "@ohos.pasteboard.SystemPasteboard.getDataSync",
        "@ohos.pasteboard.SystemPasteboard.getUnifiedData",
        "@ohos.pasteboard.SystemPasteboard.getUnifiedDataSync",
        "@ohos.pasteboard.PasteData.getPrimaryText",
        "@ohos.pasteboard.PasteData.getPrimaryHtml",
        "@ohos.pasteboard.PasteData.getPrimaryUri",
        // Device / OAID / Telephony (`@ohos.identifier.oaid`, `@ohos.telephony.*`)
        "@ohos.identifier.oaid.getOAID",
        "@ohos.telephony.sim.getSimAccountInfo",
        "@ohos.telephony.sim.getSimTelephoneNumber",
        "@ohos.telephony.sim.getISOCountryCodeForSim",
        "@ohos.telephony.sim.getSimSpn",
        "@ohos.telephony.radio.getIMEI",
        "@ohos.telephony.radio.getIMEISV",
        "@ohos.telephony.radio.getMEID",
        "@ohos.telephony.radio.getUniqueDeviceId",
        "@ohos.telephony.radio.getNetworkState",
        "@ohos.telephony.radio.getSignalInformation",
        "@ohos.telephony.call.getCallState",
        "@ohos.telephony.sms.createMessage",
        // Contacts (`@ohos.contact` / `@kit.ContactsKit`)
        "@ohos.contact.selectContacts",
        "@ohos.contact.selectContact",
        "@ohos.contact.queryContacts",
        "@ohos.contact.queryContact",
        "@ohos.contact.queryContactsByEmail",
        "@ohos.contact.queryContactsByPhoneNumber",
        "@ohos.contact.queryMyCard",
        // Persistent storage reads (`@ohos.data.preferences`, `@ohos.data.relationalStore`)
        "@ohos.data.preferences.Preferences.get",
        "@ohos.data.preferences.Preferences.getSync",
        "@ohos.data.preferences.Preferences.getAll",
        "@ohos.data.preferences.Preferences.getAllSync",
        "@ohos.data.relationalStore.RdbStore.query",
        "@ohos.data.relationalStore.RdbStore.querySql",
        "@ohos.data.relationalStore.RdbStore.querySqlSync",
        // Router parameters (`@ohos.router`)
        "@ohos.router.getParams",
    ];

    let mut out = Vec::with_capacity(call_sources.len() + 3);
    // Stage / FA Ability & ExtensionAbility `Want` (`want`, `want.uri`, `want.parameters.*`).
    out.push(SourceSpec::GlobalLoad {
        name: OHOS_WANT_GLOBAL.to_owned(),
    });
    // `@ohos.deviceInfo` / `@kit.BasicServicesKit` (`deviceInfo.ODID`, `deviceInfo.serial`, ...).
    out.push(SourceSpec::ModuleImport {
        specifier: "@ohos.deviceInfo".to_owned(),
        import_name: None,
    });
    out.push(SourceSpec::ModuleImport {
        specifier: "@kit.BasicServicesKit".to_owned(),
        import_name: Some("deviceInfo".to_owned()),
    });
    for name in call_sources {
        out.push(SourceSpec::CallReturn {
            name: name.to_owned(),
        });
    }
    out
}

/// OpenHarmony exfiltration, injection, IPC, storage, and logging sinks.
#[must_use]
pub fn ohos_sinks() -> Vec<SinkSpec> {
    let call_sinks = [
        // Network exfiltration (`@ohos.net.http`, `@ohos.net.socket`)
        "@ohos.net.http.HttpRequest.request",
        "@ohos.net.http.HttpRequest.requestInStream",
        "@ohos.net.socket.TCPSocket.send",
        "@ohos.net.socket.UDPSocket.send",
        "@ohos.net.socket.TLSSocket.send",
        // WebView navigation & JS execution (`@ohos.web.webview`)
        "@ohos.web.webview.WebviewController.loadUrl",
        "@ohos.web.webview.WebviewController.loadData",
        "@ohos.web.webview.WebviewController.runJavaScript",
        "@ohos.web.webview.WebviewController.runJavaScriptExt",
        // File write (`@ohos.file.fs`)
        "@ohos.file.fs.write",
        "@ohos.file.fs.writeSync",
        // IPC / Ability launch (`UIAbilityContext`, `@ohos.commonEventManager`)
        "UIAbilityContext.startAbility",
        "UIAbilityContext.startAbilityForResult",
        "UIAbilityContext.connectServiceExtensionAbility",
        "@ohos.commonEventManager.publish",
        // RelationalStore SQL execution (`@ohos.data.relationalStore`)
        "@ohos.data.relationalStore.RdbStore.executeSql",
        "@ohos.data.relationalStore.RdbStore.execute",
        "@ohos.data.relationalStore.RdbStore.querySql",
        "@ohos.data.relationalStore.RdbStore.querySqlSync",
        "@ohos.data.relationalStore.RdbStore.insert",
        "@ohos.data.relationalStore.RdbStore.batchInsert",
        // Logging (`@ohos.hilog`)
        "@ohos.hilog.debug",
        "@ohos.hilog.info",
        "@ohos.hilog.warn",
        "@ohos.hilog.error",
        "@ohos.hilog.fatal",
    ];
    call_sinks
        .into_iter()
        .map(|name| SinkSpec::Call {
            name: name.to_owned(),
        })
        .collect()
}

/// Framework propagation and callback-spawning summaries for OpenHarmony & ArkUI.
#[must_use]
pub fn ohos_summaries() -> Vec<(&'static str, Option<usize>, Summary)> {
    use Endpoint::*;
    let mut out = vec![
        // ArkUI `ViewPU` declarative render / branch / loop closures.
        (
            "ViewPU.observeComponentCreation2",
            None,
            Summary::new("ArkUI ViewPU render closure").spawn_callback(0),
        ),
        (
            "ViewPU.observeComponentCreation",
            None,
            Summary::new("ArkUI ViewPU legacy render closure").spawn_callback(0),
        ),
        (
            "ViewPU.observeRecycleComponentCreation",
            None,
            Summary::new("ArkUI recycle component closure").spawn_callback(1),
        ),
        (
            "ViewPU.ifElseBranchUpdateFunction",
            None,
            Summary::new("ArkUI If branch closure").spawn_callback(1),
        ),
        (
            "ViewPU.forEachUpdateFunction",
            None,
            Summary::new("ArkUI ForEach item generator closure").spawn_callback(2),
        ),
        (
            "ViewPU.create",
            Some(1),
            Summary::new("ArkUI ViewPU component creation; void"),
        ),
        (
            "ViewV2.create",
            Some(1),
            Summary::new("ArkUI ViewV2 component creation; void"),
        ),
        (
            "View.create",
            Some(1),
            Summary::new("ArkUI View component creation; void"),
        ),
        (
            "BaseCustomDialog.create",
            Some(1),
            Summary::new("ArkUI BaseCustomDialog creation; void"),
        ),
        (
            "SubscriberManager.Get",
            Some(0),
            Summary::new("ArkUI SubscriberManager singleton; pure bookkeeping"),
        ),
        (
            "Context.animateTo",
            None,
            Summary::new("ArkUI Context.animateTo closure")
                .spawn_callback(1)
                .gap_prop_callback(0, "onFinish"),
        ),
        (
            "Context.animateToImmediately",
            None,
            Summary::new("ArkUI Context.animateToImmediately closure")
                .spawn_callback(1)
                .gap_prop_callback(0, "onFinish"),
        ),
        // Pasteboard helpers.
        (
            "@ohos.pasteboard.createData",
            None,
            Summary::new("ohos pasteboard createData; payload -> PasteData").flow(Param(1), Return),
        ),
        (
            "@ohos.pasteboard.PasteData.getPrimaryText",
            Some(0),
            Summary::new("ohos PasteData.getPrimaryText; base -> string").flow(Base, Return),
        ),
        (
            "@ohos.pasteboard.PasteData.getPrimaryHtml",
            Some(0),
            Summary::new("ohos PasteData.getPrimaryHtml; base -> string").flow(Base, Return),
        ),
        (
            "@ohos.pasteboard.PasteData.getPrimaryUri",
            Some(0),
            Summary::new("ohos PasteData.getPrimaryUri; base -> string").flow(Base, Return),
        ),
        // URI encoding helpers frequently wrapping exfiltrated query strings.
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
        // HiLog sinks return void and do not taint their return slot.
        (
            "@ohos.hilog.debug",
            None,
            Summary::new("ohos hilog.debug; void sink"),
        ),
        (
            "@ohos.hilog.info",
            None,
            Summary::new("ohos hilog.info; void sink"),
        ),
        (
            "@ohos.hilog.warn",
            None,
            Summary::new("ohos hilog.warn; void sink"),
        ),
        (
            "@ohos.hilog.error",
            None,
            Summary::new("ohos hilog.error; void sink"),
        ),
        (
            "@ohos.hilog.fatal",
            None,
            Summary::new("ohos hilog.fatal; void sink"),
        ),
    ];

    const UI_COMPONENTS_CLICK: &[&str] = &[
        "Button.onClick",
        "Text.onClick",
        "Row.onClick",
        "Column.onClick",
        "Image.onClick",
        "ListItem.onClick",
        "__Common__.onClick",
        "Button.onTouch",
        "Row.onTouch",
        "Column.onTouch",
        "__Common__.onTouch",
        "Row.onAppear",
        "Column.onAppear",
        "__Common__.onAppear",
        "TextInput.onChange",
        "TextInput.onSubmit",
        "TextArea.onChange",
        "Search.onChange",
        "Search.onSubmit",
        "Toggle.onChange",
        "Slider.onChange",
        "Web.onPageBegin",
        "Web.onPageEnd",
    ];
    for &ui_ev in UI_COMPONENTS_CLICK {
        out.push((
            ui_ev,
            None,
            Summary::new("ArkUI component event callback").spawn_callback(0),
        ));
    }

    const ARKUI_REACTIVE_WRAPPERS: &[&str] = &[
        "ObservedPropertySimplePU",
        "ObservedPropertyObjectPU",
        "ObservedPropertySimple",
        "ObservedPropertyObject",
        "ObservedPropertyAbstractPU",
        "SynchedPropertySimpleOneWayPU",
        "SynchedPropertyObjectOneWayPU",
        "SynchedPropertySimpleOneWay",
        "SynchedPropertyObjectOneWay",
        "SynchedPropertySimpleTwoWayPU",
        "SynchedPropertyObjectTwoWayPU",
        "SynchedPropertySimpleTwoWay",
        "SynchedPropertyObjectTwoWay",
        "SynchedPropertyNesedObjectPU",
        "SynchedPropertyNestedObjectPU",
        "ObservedObject.GetRawObject",
    ];
    for &wrapper in ARKUI_REACTIVE_WRAPPERS {
        out.push((
            wrapper,
            None,
            Summary::new("ArkUI reactive state wrapper; value -> wrapper").flow(Param(0), Return),
        ));
    }

    out
}
