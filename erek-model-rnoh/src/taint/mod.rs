//! Hybrid React Native for OpenHarmony (`RNOH`) [`TaintPlatformModel`],
//! [`RnohNameRules`], [`RNOH_SPECIFIER_POLICY`], lifecycle entry planner, and
//! `RNOH001`–`RNOH004` rule pack (`ADR-26` §3, `#111`).

pub mod names;
pub mod preset;
mod reactive_merge;
pub mod specifier;

use std::collections::{BTreeMap, BTreeSet};

use erek_analysis::callgraph::{ChannelCanaryPolicy, ReactiveModelIndex};
use erek_analysis::dataflow::{StaticLexEnvIndex, peel_movs};
use erek_analysis::lifecycle::{
    EntryPlan, LifecycleArgSpec, LifecycleComponentSpec, LifecycleHarnessConfig, LifecycleHookCall,
};
use erek_analysis::module_link::{ModuleLinkTable, SpecifierPolicy};
use erek_ir::function::ValueDef;
use erek_ir::id::{ClassId, FuncId, InstId, ValueId};
use erek_ir::module::{FunctionKind, Module};
use erek_ir::op::{LexEnvKind, Op};
use erek_model_ohos::{OHOS_CHANNEL_CANARY_POLICY, OhosPlatformModel, plan_ohos_entry_model};
use erek_model_rn::{
    RN_BRIDGE_PAYLOAD_GLOBAL, RN_CHANNEL_CANARY_POLICY, RnEntryKind, discover_rn_entries,
    plan_rn_entry_model, rn_summaries,
};
use erek_taint::platform::{
    PlatformNameRules, ReactiveTaintBuildCtx, ReactiveTaintViewCtx, TaintPlatformModel,
};
use erek_taint::reactive::ReactiveTaintIndex;
use erek_taint::summary::Summary;

use crate::bridge::{
    extract_arkts_bridge_surface, extract_rn_bridge_surface, extract_rn_function_emit_info,
    peel_closure_func, sym_str,
};
use crate::link::RNOH_BRIDGE_INIT_FUNC;

pub use self::names::RnohNameRules;
pub use self::preset::{
    RNOH_PRESET_VERSION, RNOH_RULES, RnohRuleSpec, apply_rnoh_preset, attach_rnoh_model,
    rnoh_platform_model, rnoh_preset, rnoh_sinks, rnoh_sources, rnoh_summaries, run_rnoh_taint,
};
pub use self::reactive_merge::build_rnoh_reactive_index;
pub use self::specifier::{
    RNOH_SPECIFIER_POLICY, is_rnoh_external_sdk, peel_rnoh_logical_path, strip_rnoh_descriptor,
};

/// Synthetic RNOH lifecycle harness function name.
pub const RNOH_HARNESS_FUNC: &str = "__erek_rnoh_harness__";

/// Synthetic non-deterministic branch condition global for [`RNOH_HARNESS_FUNC`].
pub const RNOH_COND_GLOBAL: &str = "__rnoh_lifecycle_cond__";

static RNOH_NAME_RULES: RnohNameRules = RnohNameRules;

/// Pluggable hybrid RNOH (`.abc` ArkTS ↔ `.hbc` React Native) [`TaintPlatformModel`].
#[derive(Clone, Copy, Debug, Default)]
pub struct RnohPlatformModel;

impl TaintPlatformModel for RnohPlatformModel {
    fn specifier_policy(&self) -> SpecifierPolicy {
        RNOH_SPECIFIER_POLICY
    }

    fn name_rules(&self) -> &dyn PlatformNameRules {
        &RNOH_NAME_RULES
    }

    fn plan_entry(
        &self,
        module: &Module,
        links: &ModuleLinkTable,
        manifest_json: Option<&str>,
    ) -> EntryPlan {
        plan_rnoh_entry_model(module, links, manifest_json)
    }

    fn build_reactive_model(&self, module: &Module, links: &ModuleLinkTable) -> ReactiveModelIndex {
        build_rnoh_reactive_index(module, links)
    }

    fn canary_policy(&self) -> ChannelCanaryPolicy {
        ChannelCanaryPolicy {
            max_exact_catchall_writes: OHOS_CHANNEL_CANARY_POLICY
                .max_exact_catchall_writes
                .max(RN_CHANNEL_CANARY_POLICY.max_exact_catchall_writes),
            max_exact_wildcard_writes: OHOS_CHANNEL_CANARY_POLICY
                .max_exact_wildcard_writes
                .max(RN_CHANNEL_CANARY_POLICY.max_exact_wildcard_writes),
        }
    }

    fn framework_summaries(&self) -> Vec<(&'static str, Option<usize>, Summary)> {
        let mut out = OhosPlatformModel.framework_summaries();
        for (name, arity, summary) in rn_summaries() {
            if !out.iter().any(|(n, a, _)| *n == name && *a == arity) {
                out.push((name, arity, summary));
            }
        }
        out
    }

    fn build_reactive_taint(&self, ctx: &ReactiveTaintBuildCtx<'_>) -> ReactiveTaintIndex {
        reactive_merge::build_rnoh_reactive_taint(ctx)
    }

    fn populate_reactive_view_edges(
        &self,
        ctx: &ReactiveTaintViewCtx<'_, '_>,
        index: &mut ReactiveTaintIndex,
        gap_edges: &mut BTreeMap<InstId, Vec<FuncId>>,
    ) {
        reactive_merge::populate_rnoh_view_edges(ctx, index, gap_edges);
    }
}

/// Plan the hybrid RNOH lifecycle [`EntryPlan`], scheduling
/// [`RNOH_BRIDGE_INIT_FUNC`] first, followed by OpenHarmony + React Native
/// module initializers, Stage/ArkUI components, React Native components/listeners,
/// and discovered ArkTS `TurboModule` / `RNPackage` methods.
#[must_use]
pub fn plan_rnoh_entry_model(
    module: &Module,
    links: &ModuleLinkTable,
    manifest_json: Option<&str>,
) -> EntryPlan {
    let ohos_plan = plan_ohos_entry_model(module, links, manifest_json);
    let mut rn_plan = plan_rn_entry_model(module, links, manifest_json);

    let bridge_init_fid = module.functions.iter().enumerate().find_map(|(fi, fd)| {
        (!fd.is_external
            && !fd.blocks.is_empty()
            && sym_str(module, fd.name) == RNOH_BRIDGE_INIT_FUNC)
            .then_some(FuncId::new(fi as u32))
    });

    let arkts_surface = extract_arkts_bridge_surface(module);
    let mut arkts_emitted_events: BTreeSet<String> = BTreeSet::new();
    for em in &arkts_surface.device_event_emits {
        if let Some(ev) = em.event_name.as_deref().filter(|s| !s.is_empty()) {
            arkts_emitted_events.insert(ev.to_owned());
        }
    }
    for rcall in &arkts_surface.rn_function_calls {
        if let Some(info) = extract_rn_function_emit_info(module, rcall)
            && let Some(ev) = info.event_name.as_deref().filter(|s| !s.is_empty())
        {
            arkts_emitted_events.insert(ev.to_owned());
        }
    }

    if !arkts_emitted_events.is_empty() {
        let entry_listener_fids: BTreeSet<FuncId> =
            discover_rn_entries(module, links, manifest_json)
                .into_iter()
                .filter_map(|e| match e.kind {
                    RnEntryKind::BridgeEventListener { .. } => Some(e.primary_func),
                    _ => None,
                })
                .collect();
        if !entry_listener_fids.is_empty() {
            let rn_surface = extract_rn_bridge_surface(module);
            let lex_env = StaticLexEnvIndex::build(module, links);
            let mut wired_device_fids: BTreeSet<FuncId> = BTreeSet::new();
            let mut preserve_payload_fids: BTreeSet<FuncId> = BTreeSet::new();
            for l in &rn_surface.event_listeners {
                let cbs = resolve_listener_callback_fids(module, &lex_env, l.callback);
                let is_wired_device = l.is_device_emitter
                    && l.event_name
                        .as_deref()
                        .is_some_and(|ev| arkts_emitted_events.contains(ev));
                for fid in cbs {
                    if is_wired_device {
                        wired_device_fids.insert(fid);
                    } else {
                        preserve_payload_fids.insert(fid);
                    }
                }
            }
            for comp in &mut rn_plan.components {
                for hook in &mut comp.steady_calls {
                    if entry_listener_fids.contains(&hook.func)
                        && wired_device_fids.contains(&hook.func)
                        && !preserve_payload_fids.contains(&hook.func)
                    {
                        for arg in &mut hook.args {
                            if *arg == LifecycleArgSpec::GlobalLoad(RN_BRIDGE_PAYLOAD_GLOBAL) {
                                *arg = LifecycleArgSpec::Undefined;
                            }
                        }
                    }
                }
            }
        }
    }

    let mut init_funcs = Vec::new();
    let mut seen_inits = BTreeSet::new();
    if let Some(bfid) = bridge_init_fid
        && seen_inits.insert(bfid)
    {
        init_funcs.push(bfid);
    }
    for fid in ohos_plan.init_funcs.into_iter().chain(rn_plan.init_funcs) {
        if seen_inits.insert(fid) {
            init_funcs.push(fid);
        }
    }

    let mut components = ohos_plan.components;
    components.extend(rn_plan.components);

    let mut scheduled_tm_methods = BTreeSet::new();
    let mut tm_steady_calls = Vec::new();
    for tm in &arkts_surface.turbo_modules {
        for fids in tm.methods.values() {
            for &mfid in fids {
                if scheduled_tm_methods.insert(mfid)
                    && let Some(fd) = module.func(mfid)
                    && !fd.is_external
                    && !fd.blocks.is_empty()
                    && fd.kind != FunctionKind::Constructor
                {
                    tm_steady_calls.push(LifecycleHookCall {
                        func: mfid,
                        args: Vec::new(),
                    });
                }
            }
        }
    }
    if !tm_steady_calls.is_empty() {
        components.push(LifecycleComponentSpec {
            class_id: ClassId::new(0),
            ctor: FuncId::new(u32::MAX),
            ctor_args: Vec::new(),
            context_prop: None,
            creation_calls: Vec::new(),
            steady_calls: tm_steady_calls,
            teardown_calls: Vec::new(),
        });
    }

    EntryPlan {
        config: LifecycleHarnessConfig {
            harness_func_name: RNOH_HARNESS_FUNC,
            cond_global: RNOH_COND_GLOBAL,
        },
        init_funcs,
        shared_preamble: ohos_plan.shared_preamble,
        pre_intern_syms: ohos_plan.pre_intern_syms,
        components,
        has_classes: !module.classes.is_empty(),
    }
}

fn resolve_listener_callback_fids(
    module: &Module,
    lex_env: &StaticLexEnvIndex,
    callback: ValueId,
) -> Vec<FuncId> {
    if let Some(fid) = peel_closure_func(module, callback) {
        return vec![fid];
    }
    let root = peel_movs(module, callback);
    let Some(ValueDef::Inst(get_iid)) = module.value(root).map(|v| v.def) else {
        return Vec::new();
    };
    let Some(Op::GetLexVar { slot, kind, .. }) = module.inst(get_iid).map(|i| &i.op) else {
        return Vec::new();
    };
    if *kind == LexEnvKind::Patch {
        return Vec::new();
    }
    let target_slot = *slot;
    let target_eids: BTreeSet<u32> = lex_env.env_ids_at(get_iid).iter().copied().collect();
    if target_eids.is_empty() {
        return Vec::new();
    }
    let mut out = BTreeSet::new();
    for fd in &module.functions {
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                if let Some(Op::PutLexVar {
                    slot: pslot,
                    value,
                    kind: pkind,
                    ..
                }) = module.inst(iid).map(|i| &i.op)
                    && *pkind != LexEnvKind::Patch
                    && *pslot == target_slot
                    && lex_env
                        .env_ids_at(iid)
                        .iter()
                        .any(|e| target_eids.contains(e))
                    && let Some(fid) = peel_closure_func(module, *value)
                {
                    out.insert(fid);
                }
            }
        }
    }
    out.into_iter().collect()
}
