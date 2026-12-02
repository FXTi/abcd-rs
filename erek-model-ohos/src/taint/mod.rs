//! OpenHarmony / HarmonyOS NEXT / ArkUI taint platform model, name rules,
//! reactive state/storage taint index, and curated source/sink/summary preset.

mod hierarchy;
mod lazy_datasource;
pub mod names;
mod ohos_sdk;
pub mod preset;
mod reactive_index;
mod reactive_props;
mod storage;
mod view;

use std::collections::BTreeMap;

use erek_analysis::callgraph::{ChannelCanaryPolicy, ReactiveModelIndex};
use erek_analysis::lifecycle::EntryPlan;
use erek_analysis::module_link::{ModuleLinkTable, SpecifierPolicy};
use erek_ir::{FuncId, InstId, Module};
use erek_taint::platform::{
    PlatformNameRules, ReactiveTaintBuildCtx, ReactiveTaintViewCtx, TaintPlatformModel,
};
use erek_taint::reactive::ReactiveTaintIndex;
use erek_taint::summary::{Endpoint, Summary};

use crate::lifecycle::plan_ohos_entry_model;
use crate::ohmurl::OHOS_SPECIFIER_POLICY;
use crate::reactive::{OHOS_CHANNEL_CANARY_POLICY, build_ohos_reactive_index};
pub use names::{
    OhosNameRules, kit_canonical_alias, normalize_sdk_specifier, sdk_factory_return_type,
};
pub use preset::{
    OHOS_PRESET_VERSION, apply_ohos_preset, attach_ohos_model, ohos_platform_model, ohos_preset,
    ohos_sinks, ohos_sources, ohos_summaries,
};

static OHOS_NAME_RULES: OhosNameRules = OhosNameRules;

/// Pluggable OpenHarmony / HarmonyOS NEXT / ArkUI [`TaintPlatformModel`].
#[derive(Clone, Copy, Debug, Default)]
pub struct OhosPlatformModel;

impl TaintPlatformModel for OhosPlatformModel {
    fn specifier_policy(&self) -> SpecifierPolicy {
        OHOS_SPECIFIER_POLICY
    }

    fn name_rules(&self) -> &dyn PlatformNameRules {
        &OHOS_NAME_RULES
    }

    fn plan_entry(
        &self,
        module: &Module,
        links: &ModuleLinkTable,
        manifest_json: Option<&str>,
    ) -> EntryPlan {
        plan_ohos_entry_model(module, links, manifest_json)
    }

    fn build_reactive_model(&self, module: &Module, links: &ModuleLinkTable) -> ReactiveModelIndex {
        build_ohos_reactive_index(module, links)
    }

    fn canary_policy(&self) -> ChannelCanaryPolicy {
        OHOS_CHANNEL_CANARY_POLICY
    }

    fn framework_summaries(&self) -> Vec<(&'static str, Option<usize>, Summary)> {
        use Endpoint::{Param, Return};
        vec![
            (
                "@ohos.util.json.stringify",
                None,
                Summary::new("canonical; value taint → JSON string")
                    .flow(Param(0), Return)
                    .exclusive()
                    .with_returns_primitive()
                    .with_json_stringify_like(),
            ),
            (
                "@kit.ArkTS.JSON.stringify",
                None,
                Summary::new("canonical; value taint → JSON string")
                    .flow(Param(0), Return)
                    .exclusive()
                    .with_returns_primitive()
                    .with_json_stringify_like(),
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
        ]
    }

    fn build_reactive_taint(&self, ctx: &ReactiveTaintBuildCtx<'_>) -> ReactiveTaintIndex {
        reactive_index::build_ohos_reactive_taint(ctx)
    }

    fn populate_reactive_view_edges(
        &self,
        ctx: &ReactiveTaintViewCtx<'_, '_>,
        index: &mut ReactiveTaintIndex,
        gap_edges: &mut BTreeMap<InstId, Vec<FuncId>>,
    ) {
        view::populate_ohos_view_edges(ctx, index, gap_edges);
    }
}
