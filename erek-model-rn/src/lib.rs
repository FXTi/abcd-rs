//! # erek-model-rn — React Native & Metro domain model pack
//!
//! Pluggable React Native, Metro (`__d` / `_$$_REQUIRE` / `__r`), TurboModule /
//! NativeModules / BatchedBridge, WebView, and Expo domain model pack
//! (`ADR-26` §3, `#110`) layered cleanly on top of the engine-neutral
//! `erek-ir` + `erek-analysis` + `erek-taint` core.

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![cfg_attr(not(test), deny(clippy::unwrap_used))]

pub mod lifecycle;
pub mod metro;
pub mod reactive;
pub mod specifier;
pub mod taint;

pub use lifecycle::{
    DiscoveredRnEntry, RN_BRIDGE_PAYLOAD_GLOBAL, RN_COND_GLOBAL, RN_DEEP_LINK_GLOBAL,
    RN_HARNESS_FUNC, RN_INITIAL_PROPS_GLOBAL, RN_LIFECYCLE_COND_GLOBAL, RnEntryKind,
    discover_rn_entries, plan_rn_entry_model, synthesize_rn_harness,
};
pub use metro::{MetroModuleInfo, MetroRecoveryStats, recover_metro_modules};
pub use reactive::{
    RN_CHANNEL_CANARY_POLICY, build_rn_reactive_index, build_rn_reactive_index_with_lex_env,
};
pub use specifier::{
    RN_SPECIFIER_POLICY, collapse_rn_package_subpath, extract_rn_package_subpath,
    is_rn_external_sdk, is_rn_package_path, peel_rn_logical_path, strip_rn_descriptor,
};
pub use taint::{
    RN_PRESET_VERSION, RN_RULES, RnNameRules, RnPlatformModel, RnRuleSpec, apply_rn_preset,
    attach_rn_model, normalize_rn_specifier, rn_canonical_import_alias, rn_factory_return_type,
    rn_platform_model, rn_preset, rn_sinks, rn_sources, rn_summaries,
};
