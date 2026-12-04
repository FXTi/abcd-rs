//! # erek-model-rnoh — React Native for OpenHarmony (`RNOH`) Cross-Bridge Model Pack
//!
//! Hybrid `.hap` container discovery (`ets/*.abc` ↔ `resources/rawfile/*.hbc`),
//! bidirectional ArkTS `TurboModule` / `emitDeviceEvent` ↔ React Native JS
//! `TurboModuleRegistry` / `NativeModules` / `DeviceEventEmitter` surface
//! extraction, `verify_module`-clean pure-IR cross-bridge linking, and unified
//! `RNOH001`–`RNOH004` IFDS taint modeling (`ADR-26` §3, `#111`).

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![cfg_attr(not(test), deny(clippy::unwrap_used))]

pub mod bridge;
pub mod container;
pub mod link;
pub mod taint;

pub use bridge::{
    ArkTsBridgeSurface, ArkTsDeviceEventEmit, ArkTsRnFunctionCall, ArkTsTurboModule,
    RnBridgeSurface, RnEventEmitSite, RnEventListenerSite, RnTurboModuleSite,
    extract_arkts_bridge_surface, extract_arkts_bridge_surface_in_range, extract_rn_bridge_surface,
    extract_rn_bridge_surface_in_range,
};
pub use container::{
    PkgError, RnohContainerLayout, discover_rnoh_container, discover_rnoh_from_hap_bytes,
};
pub use link::{
    RNOH_BRIDGE_INIT_FUNC, RNOH_EVENT_CB_GLOBAL_PREFIX, RNOH_TM_GLOBAL_PREFIX, RnohLinkReport,
    link_rnoh_modules, link_rnoh_tagged_modules,
};
pub use taint::{
    RNOH_COND_GLOBAL, RNOH_HARNESS_FUNC, RNOH_PRESET_VERSION, RNOH_RULES, RNOH_SPECIFIER_POLICY,
    RnohNameRules, RnohPlatformModel, RnohRuleSpec, apply_rnoh_preset, attach_rnoh_model,
    build_rnoh_reactive_index, is_rnoh_external_sdk, peel_rnoh_logical_path, plan_rnoh_entry_model,
    rnoh_platform_model, rnoh_preset, rnoh_sinks, rnoh_sources, rnoh_summaries, run_rnoh_taint,
    strip_rnoh_descriptor,
};
