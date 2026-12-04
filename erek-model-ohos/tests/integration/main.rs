//! Consolidated integration test suite for `erek-model-ohos`.

pub mod common;

#[cfg(feature = "decompile")]
mod golden_split_arkui;
mod lifecycle_ohos;
mod module_link_ohos;
mod pta_ohos_and_arkui;
mod taint_ohos_e2e;
mod taint_preset_and_names;
mod taint_reactive;
