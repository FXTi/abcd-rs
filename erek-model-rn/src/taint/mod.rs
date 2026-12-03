//! React Native, Metro, TurboModule/NativeModules, WebView, and Expo taint
//! platform model ([`RnPlatformModel`]), name rules ([`RnNameRules`]), reactive
//! channel index, and curated rule pack ([`rn_preset`]; `ADR-26` §3, `#110`).

pub mod names;
pub mod preset;
mod reactive_index;

use std::collections::BTreeMap;

use erek_analysis::callgraph::{ChannelCanaryPolicy, ReactiveModelIndex};
use erek_analysis::lifecycle::EntryPlan;
use erek_analysis::module_link::{ModuleLinkTable, SpecifierPolicy};
use erek_ir::{FuncId, InstId, Module};
use erek_taint::platform::{
    PlatformNameRules, ReactiveTaintBuildCtx, ReactiveTaintViewCtx, TaintPlatformModel,
};
use erek_taint::reactive::ReactiveTaintIndex;
use erek_taint::summary::Summary;

use crate::lifecycle::plan_rn_entry_model;
use crate::reactive::{RN_CHANNEL_CANARY_POLICY, build_rn_reactive_index};
use crate::specifier::RN_SPECIFIER_POLICY;
pub use names::{
    RnNameRules, normalize_rn_specifier, rn_canonical_import_alias, rn_factory_return_type,
};
pub use preset::{
    RN_PRESET_VERSION, RN_RULES, RnRuleSpec, apply_rn_preset, attach_rn_model, rn_platform_model,
    rn_preset, rn_sinks, rn_sources, rn_summaries,
};

static RN_NAME_RULES: RnNameRules = RnNameRules;

/// Pluggable React Native / Metro / Expo [`TaintPlatformModel`].
#[derive(Clone, Copy, Debug, Default)]
pub struct RnPlatformModel;

impl TaintPlatformModel for RnPlatformModel {
    fn specifier_policy(&self) -> SpecifierPolicy {
        RN_SPECIFIER_POLICY
    }

    fn name_rules(&self) -> &dyn PlatformNameRules {
        &RN_NAME_RULES
    }

    fn plan_entry(
        &self,
        module: &Module,
        links: &ModuleLinkTable,
        manifest_json: Option<&str>,
    ) -> EntryPlan {
        plan_rn_entry_model(module, links, manifest_json)
    }

    fn build_reactive_model(&self, module: &Module, links: &ModuleLinkTable) -> ReactiveModelIndex {
        build_rn_reactive_index(module, links)
    }

    fn canary_policy(&self) -> ChannelCanaryPolicy {
        RN_CHANNEL_CANARY_POLICY
    }

    fn framework_summaries(&self) -> Vec<(&'static str, Option<usize>, Summary)> {
        rn_summaries()
    }

    fn build_reactive_taint(&self, ctx: &ReactiveTaintBuildCtx<'_>) -> ReactiveTaintIndex {
        reactive_index::build_rn_reactive_taint(ctx)
    }

    fn populate_reactive_view_edges(
        &self,
        ctx: &ReactiveTaintViewCtx<'_, '_>,
        index: &mut ReactiveTaintIndex,
        gap_edges: &mut BTreeMap<InstId, Vec<FuncId>>,
    ) {
        reactive_index::populate_rn_view_edges(ctx, index, gap_edges);
    }
}
