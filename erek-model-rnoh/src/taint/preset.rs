//! Curated React Native for OpenHarmony (`RNOH`) cross-bridge taint rule pack
//! and `RNOH001`–`RNOH004` catalog (`ADR-26` §3, `#111`).

use std::collections::HashSet;
use std::sync::{Arc, OnceLock};

use erek_ir::Module;
use erek_model_ohos::{ohos_sinks, ohos_sources, ohos_summaries};
use erek_model_rn::{rn_sinks, rn_sources, rn_summaries};
use erek_taint::driver::{
    PreparedModule, SinkSpec, SourceSpec, TaintConfig, TaintReport, run_taint_prepared,
};
use erek_taint::platform::TaintPlatformModel;
use erek_taint::summary::Summary;

use super::RnohPlatformModel;
use crate::link::{RnohLinkReport, link_rnoh_modules};

/// Semantic version of the built-in RNOH cross-bridge taint rule pack.
pub const RNOH_PRESET_VERSION: &str = "1.0.0";

/// Metadata descriptor for a canonical RNOH cross-bridge security or privacy rule (`RNOH001`–`RNOH004`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RnohRuleSpec {
    /// Stable rule identifier (`"RNOH001"`..=`"RNOH004"`).
    pub id: &'static str,
    /// Concise human-readable rule name.
    pub name: &'static str,
    /// Description of the modeled cross-bridge source-to-sink security or privacy flow.
    pub summary: &'static str,
}

/// Canonical RNOH cross-bridge security & privacy taint rule catalog (`RNOH001`–`RNOH004`).
pub const RNOH_RULES: &[RnohRuleSpec; 4] = &[
    RnohRuleSpec {
        id: "RNOH001",
        name: "RN JS Source to ArkTS TurboModule / @ohos Sink",
        summary: "Untrusted or privacy-sensitive React Native JS inputs (`Linking`, `Clipboard`, `WebView`, deep links) flow across `TurboModuleRegistry` / `NativeModules` into ArkTS `@ohos.*` / `UIAbilityContext` sinks.",
    },
    RnohRuleSpec {
        id: "RNOH002",
        name: "ArkTS @ohos Source to RN JS Sink via TurboModule Return/Promise",
        summary: "OpenHarmony `@ohos.*` / `Want` sensitive data returned synchronously or resolved via `Promise.prototype.then` from an ArkTS `TurboModule` method flows into React Native JS network, `WebView`, or navigation sinks.",
    },
    RnohRuleSpec {
        id: "RNOH003",
        name: "ArkTS @ohos Source to RN JS Sink via emitDeviceEvent",
        summary: "OpenHarmony `@ohos.*` / `Want` sensitive data emitted from ArkTS via `rnInstance.emitDeviceEvent` flows into React Native `DeviceEventEmitter` / `NativeEventEmitter` listener sinks.",
    },
    RnohRuleSpec {
        id: "RNOH004",
        name: "RN JS Source to ArkTS Sink via Cross-Bridge Callback / Event",
        summary: "React Native JS untrusted or sensitive data passed via TurboModule callback arguments or cross-bridge events flows into ArkTS `@ohos.*` sinks (or vice versa).",
    },
];

/// Return a shared [`Arc<dyn TaintPlatformModel>`] instance for [`RnohPlatformModel`].
#[must_use]
pub fn rnoh_platform_model() -> Arc<dyn TaintPlatformModel> {
    static MODEL: OnceLock<Arc<dyn TaintPlatformModel>> = OnceLock::new();
    Arc::clone(MODEL.get_or_init(|| Arc::new(RnohPlatformModel)))
}

/// Attach [`RnohPlatformModel`] onto `config.platform_model` without adding
/// default sources, sinks, or `extra_summaries`.
pub fn attach_rnoh_model(config: &mut TaintConfig) {
    config.platform_model = Some(rnoh_platform_model());
}

/// Build a [`TaintConfig`] preloaded with [`RnohPlatformModel`] and the combined
/// OpenHarmony + React Native + RNOH cross-bridge rule pack.
#[must_use]
pub fn rnoh_preset() -> TaintConfig {
    let mut cfg = TaintConfig::default();
    apply_rnoh_preset(&mut cfg);
    cfg
}

#[derive(PartialEq, Eq, Hash)]
enum SourceKey {
    FunctionParams(String, Option<Vec<u16>>),
    GlobalLoad(String),
    CallReturn(String),
    ModuleImport(String, Option<String>),
    CallbackParam(String, usize, Vec<u16>),
}

fn source_key(spec: &SourceSpec) -> SourceKey {
    match spec {
        SourceSpec::FunctionParams { name, params } => {
            SourceKey::FunctionParams(name.clone(), params.clone())
        }
        SourceSpec::GlobalLoad { name } => SourceKey::GlobalLoad(name.clone()),
        SourceSpec::CallReturn { name } => SourceKey::CallReturn(name.clone()),
        SourceSpec::ModuleImport {
            specifier,
            import_name,
        } => SourceKey::ModuleImport(specifier.clone(), import_name.clone()),
        SourceSpec::CallbackParam {
            name,
            callback_arg,
            tainted_params,
        } => SourceKey::CallbackParam(name.clone(), *callback_arg, tainted_params.clone()),
    }
}

fn sink_key(spec: &SinkSpec) -> String {
    match spec {
        SinkSpec::Call { name } => name.clone(),
    }
}

/// Merge [`RnohPlatformModel`] and the RNOH rule pack into an existing
/// [`TaintConfig`] (idempotent with respect to duplicate source/sink/summary entries).
pub fn apply_rnoh_preset(config: &mut TaintConfig) {
    config.lifecycle_harness = true;
    attach_rnoh_model(config);
    let mut seen_sources: HashSet<SourceKey> = config.sources.iter().map(source_key).collect();
    for src in rnoh_sources() {
        if seen_sources.insert(source_key(&src)) {
            config.sources.push(src);
        }
    }
    let mut seen_sinks: HashSet<String> = config.sinks.iter().map(sink_key).collect();
    for snk in rnoh_sinks() {
        if seen_sinks.insert(sink_key(&snk)) {
            config.sinks.push(snk);
        }
    }
    let mut seen_summaries: HashSet<(String, Option<usize>)> = config
        .extra_summaries
        .iter()
        .map(|(n, a, _)| (n.clone(), *a))
        .collect();
    for (name, arity, summary) in rnoh_summaries() {
        if seen_summaries.insert((name.to_owned(), arity)) {
            config
                .extra_summaries
                .push((name.to_owned(), arity, summary));
        }
    }
}

/// Combined OpenHarmony (`@ohos.*` / `Want`) + React Native (`Linking`, `Clipboard`,
/// `AsyncStorage`, `WebView`, …) taint sources in deterministic order.
#[must_use]
pub fn rnoh_sources() -> Vec<SourceSpec> {
    let mut out = ohos_sources();
    let mut seen: HashSet<SourceKey> = out.iter().map(source_key).collect();
    for src in rn_sources() {
        if seen.insert(source_key(&src)) {
            out.push(src);
        }
    }
    out
}

/// Combined OpenHarmony + React Native + RNOH context taint sinks in deterministic order.
#[must_use]
pub fn rnoh_sinks() -> Vec<SinkSpec> {
    let mut out = ohos_sinks();
    let mut seen: HashSet<String> = out.iter().map(sink_key).collect();
    for snk in rn_sinks() {
        if seen.insert(sink_key(&snk)) {
            out.push(snk);
        }
    }
    for extra in ["@ohos.file.fs.open", "@ohos.file.fs.openSync"] {
        let spec = SinkSpec::Call {
            name: extra.to_owned(),
        };
        if seen.insert(sink_key(&spec)) {
            out.push(spec);
        }
    }
    out
}

/// Combined OpenHarmony + React Native framework propagation summaries in deterministic order.
#[must_use]
pub fn rnoh_summaries() -> Vec<(&'static str, Option<usize>, Summary)> {
    let mut out = ohos_summaries();
    let mut seen: HashSet<(&'static str, Option<usize>)> =
        out.iter().map(|&(n, a, _)| (n, a)).collect();
    for (name, arity, summary) in rn_summaries() {
        if seen.insert((name, arity)) {
            out.push((name, arity, summary));
        }
    }
    out
}

/// Link `.abc` and `.hbc` [`Module`]s via [`link_rnoh_modules`] and run whole-program
/// cross-bridge IFDS taint analysis with `config`.
#[must_use]
pub fn run_rnoh_taint(
    abc_modules: Vec<(String, Module)>,
    hbc_modules: Vec<(String, Module)>,
    config: &TaintConfig,
) -> (Module, TaintReport, RnohLinkReport) {
    let (linked, link_report) = link_rnoh_modules(abc_modules, hbc_modules);
    let prepared = PreparedModule::owned(linked, config);
    let taint_report = run_taint_prepared(&prepared, config);
    (prepared.into_module(), taint_report, link_report)
}
