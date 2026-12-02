//! # erek-model-ohos — OpenHarmony / HarmonyOS NEXT domain model pack
//!
//! Pluggable OpenHarmony / ArkUI / OHMUrl domain pack (`ADR-26` §3, `#109`)
//! layered cleanly on top of the engine-neutral `erek-ir` + `erek-analysis` +
//! `erek-taint` core (and optionally `erek-decompile` under `feature = "decompile"`).

#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![cfg_attr(not(test), deny(clippy::unwrap_used))]

#[cfg(feature = "decompile")]
pub mod decompile;
pub mod lifecycle;
pub mod ohmurl;
pub mod reactive;
pub mod taint;

pub use lifecycle::{
    DiscoveredComponent, OHOS_COND_GLOBAL, OHOS_CONTEXT_GLOBAL, OHOS_HARNESS_FUNC,
    OHOS_LIFECYCLE_COND_GLOBAL, OHOS_WANT_GLOBAL, OhosComponentKind, discover_components,
    parse_manifest_src_entries, plan_ohos_entry_model, synthesize_ohos_harness,
};
pub use ohmurl::{OHOS_SPECIFIER_POLICY, OhmUrl, OhmUrlKind};
pub use reactive::{
    OHOS_CHANNEL_CANARY_POLICY, build_ohos_reactive_index, build_ohos_reactive_index_with_lex_env,
};
pub use taint::{
    OHOS_PRESET_VERSION, OhosNameRules, OhosPlatformModel, apply_ohos_preset, attach_ohos_model,
    ohos_platform_model, ohos_preset, ohos_sinks, ohos_sources, ohos_summaries,
};
