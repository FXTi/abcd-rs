//! Reactive ArkUI V1/V2, `AppStorage`/`LocalStorage`, thin storage wrappers, `@Watch`,
//! `ViewPU` render closures, and `UIAbility` `super` taint precision test suites.

#![allow(
    dead_code,
    unused_imports,
    reason = "shared test harness helpers and re-exports across topic submodules"
)]

use std::collections::HashSet;
use std::sync::Arc;

pub(crate) use erek_analysis::callgraph::{CallGraph, ClosedDispatchOracle};
pub(crate) use erek_analysis::dataflow::heap::{FieldChain, FieldKey};
pub(crate) use erek_analysis::dataflow::ifds::{CallGraphOracle, FactId};
pub(crate) use erek_analysis::dataflow::pta::{PtaConfig, analyze_with_links_and_roots};
pub(crate) use erek_analysis::dataflow::{Rung2AliasOracle, StaticLexEnvIndex};
pub(crate) use erek_analysis::module_link::ModuleLinkTable;
pub(crate) use erek_ir::module::{
    ClassData, ClassRole, EsModule, ExportDecl, FuncRole, ImportDecl, ModuleRecord,
    ModuleRecordKind, ModuleRequest,
};
pub(crate) use erek_ir::op::{
    BinOp, CmpOp, DefineClassData, EnvBase, MemberAttrs, ModuleVarKind, OwnStoreKind, SuperKey,
    UnOp,
};
pub(crate) use erek_ir::ty::Ty;
pub(crate) use erek_ir::{
    Block, BlockId, CallKind, ClassId, Const, ConstId, Edge, EdgeKind, FuncId, FunctionData,
    FunctionKind, Inst, InstId, LexEnvKind, LitMethodKind, Modifiers, Module, Op, Sym, Value,
    ValueDef, ValueId,
};
pub(crate) use erek_model_ohos::{
    OHOS_CHANNEL_CANARY_POLICY, OHOS_SPECIFIER_POLICY, OhosPlatformModel, attach_ohos_model,
    build_ohos_reactive_index, ohos_platform_model, ohos_preset, plan_ohos_entry_model,
    synthesize_ohos_harness,
};
pub(crate) use erek_taint::TaintProblem;
pub(crate) use erek_taint::driver::{SinkSpec, SourceSpec, TaintConfig, run_taint};
pub(crate) use erek_taint::fact::{Fact, HeapKey, TaintBase, TaintFact};
pub(crate) use erek_taint::names::ClassPropStores;
pub(crate) use erek_taint::oracle::Oracle;
pub(crate) use erek_taint::platform::TaintPlatformModel;
pub(crate) use erek_taint::summary::SummaryRegistry;

pub(crate) fn ohos_default_taint_cfg() -> TaintConfig {
    let mut cfg = TaintConfig::default();
    attach_ohos_model(&mut cfg);
    cfg
}

pub(crate) fn synth_cloned(m: &Module, manifest_json: Option<&str>) -> Option<(Module, FuncId)> {
    let links = ModuleLinkTable::build_with_policy(m, None, OHOS_SPECIFIER_POLICY);
    let plan = plan_ohos_entry_model(m, &links, manifest_json);
    if !plan.needs_harness() {
        return None;
    }
    let mut aug = m.clone();
    let harness = synthesize_ohos_harness(&mut aug, &links, manifest_json);
    harness.func.map(|fid| (aug, fid))
}

pub(crate) struct TestArkUiWrap {
    modeled_calls: Vec<bool>,
    local_storage_new_calls: HashSet<InstId>,
    pub dynamic_domain_0_readers: Vec<FuncId>,
    pub specialized_thin_storage_calls: HashSet<InstId>,
}

impl TestArkUiWrap {
    pub fn is_modeled_arkui_call(&self, iid: InstId) -> bool {
        self.modeled_calls
            .get(iid.index())
            .copied()
            .unwrap_or(false)
    }

    pub fn is_local_storage_new_call(&self, iid: InstId) -> bool {
        self.local_storage_new_calls.contains(&iid)
    }

    pub fn dynamic_app_storage_reader_funcs(&self) -> &[FuncId] {
        &self.dynamic_domain_0_readers
    }
}

pub(crate) struct TestTaintInspector<'m> {
    pub cg: CallGraph,
    pub r2: Rung2AliasOracle<'m>,
    pub arkui: TestArkUiWrap,
    pub has_dyn_global_store: bool,
    site_escaped: Vec<bool>,
}

impl<'m> TestTaintInspector<'m> {
    pub fn build(m: &'m Module, harness_fid: Option<FuncId>) -> Self {
        let cfg = ohos_default_taint_cfg();
        Self::build_with_cfg(m, harness_fid, &cfg)
    }

    pub fn build_with_cfg(m: &'m Module, harness_fid: Option<FuncId>, cfg: &TaintConfig) -> Self {
        let links = ModuleLinkTable::build_with_policy(m, harness_fid, OHOS_SPECIFIER_POLICY);
        let reactive = Arc::new(build_ohos_reactive_index(m, &links));
        let base_cg = CallGraph::build_with_reactive(m, &links, &reactive);
        let pta_cfg = PtaConfig {
            harness_func: harness_fid,
            reactive_model: Some(reactive),
            canary_policy: OHOS_CHANNEL_CANARY_POLICY,
            ..PtaConfig::default()
        };
        let (cg, tables, stats) =
            analyze_with_links_and_roots(m, &links, &base_cg, &pta_cfg, None).into_parts();
        let r2 = Rung2AliasOracle::new(m, tables, stats);
        let (_, tables2, stats2) =
            analyze_with_links_and_roots(m, &links, &base_cg, &pta_cfg, None).into_parts();
        let oracle = Oracle::rung2(Rung2AliasOracle::new(m, tables2, stats2));
        let mut reg = SummaryRegistry::with_builtins();
        for (name, arity, sum) in OhosPlatformModel.framework_summaries() {
            reg.register(name, arity, sum);
        }
        let prob = TaintProblem::new_with_harness(m, links, &cg, oracle, &reg, cfg, harness_fid);

        let n_insts = m.insts.len();
        let modeled_calls = (0..n_insts)
            .map(|i| {
                prob.reactive()
                    .is_modeled_reactive_call(InstId::new(i as u32))
            })
            .collect();
        let local_storage_new_calls = prob.reactive().domain_1_handle_new_calls.clone();
        let dynamic_domain_0_readers = prob.reactive().dynamic_domain_0_reader_funcs.clone();
        let specialized_thin_storage_calls = prob.reactive().specialized_thin_channel_calls.clone();
        let site_escaped = (0..n_insts)
            .map(|i| prob.site_may_reach_unknown(InstId::new(i as u32)))
            .collect();
        let has_dyn_global_store = prob.has_dyn_global_store();

        Self {
            cg,
            r2,
            arkui: TestArkUiWrap {
                modeled_calls,
                local_storage_new_calls,
                dynamic_domain_0_readers,
                specialized_thin_storage_calls,
            },
            has_dyn_global_store,
            site_escaped,
        }
    }

    pub fn site_may_reach_unknown(&self, iid: InstId) -> bool {
        self.site_escaped.get(iid.index()).copied().unwrap_or(true)
    }
}

#[path = "taint_reactive_suite/ability_super_and_sealed.rs"]
mod ability_super_and_sealed;
#[path = "taint_reactive_suite/dyn_key_ctor_dominance.rs"]
mod dyn_key_ctor_dominance;
#[path = "taint_reactive_suite/imperative_and_reactive_storage.rs"]
mod imperative_and_reactive_storage;
#[path = "taint_reactive_suite/storage_const_carriers_and_lex.rs"]
mod storage_const_carriers_and_lex;
#[path = "taint_reactive_suite/thin_storage_wrappers_const.rs"]
mod thin_storage_wrappers_const;
#[path = "taint_reactive_suite/thin_storage_wrappers_helpers.rs"]
mod thin_storage_wrappers_helpers;
#[path = "taint_reactive_suite/thin_storage_wrappers_hilog.rs"]
mod thin_storage_wrappers_hilog;
#[path = "taint_reactive_suite/viewpu_declare_watch.rs"]
mod viewpu_declare_watch;
#[path = "taint_reactive_suite/viewpu_render_and_foreach.rs"]
mod viewpu_render_and_foreach;
#[path = "taint_reactive_suite/wave10_arrow_listener.rs"]
mod wave10_arrow_listener;
#[path = "taint_reactive_suite/wave10_constants_and_json.rs"]
mod wave10_constants_and_json;
#[path = "taint_reactive_suite/wave11_ability_super_and_spread.rs"]
mod wave11_ability_super_and_spread;
#[path = "taint_reactive_suite/wave11_helpers.rs"]
mod wave11_helpers;
#[path = "taint_reactive_suite/wave11_picker_ui_extension.rs"]
mod wave11_picker_ui_extension;
#[path = "taint_reactive_suite/wave27_channel_and_harness.rs"]
mod wave27_channel_and_harness;
