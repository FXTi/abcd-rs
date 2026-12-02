//! Whole-module & root-sliced Rung-2 PTA + Closed-Dispatch suites for OpenHarmony / ArkUI.

#![allow(
    unused_imports,
    reason = "shared test harness re-exports across topic submodules"
)]

#[path = "common/analysis_testutil.rs"]
mod analysis_testutil;
mod common {
    pub(crate) use super::analysis_testutil;
}

use std::sync::Arc;

pub(crate) use analysis_testutil::*;
pub(crate) use erek_analysis::callgraph::reactive::{ChannelDomain, ReactiveWrapperKind};
pub(crate) use erek_analysis::callgraph::{
    CallEdgeKind, CallGraph, CallTargets, ClosedDispatchIndex, ClosedDispatchOracle,
};
pub(crate) use erek_analysis::dataflow::heap::AllocSiteSet;
pub(crate) use erek_analysis::dataflow::ifds::CallGraphOracle;
pub(crate) use erek_analysis::dataflow::pta::{
    DEFAULT_CONTEXT_COLLAPSE_THRESHOLD, DEFAULT_MAX_ENV_DEPTH, DEFAULT_STEP_BUDGET, EnvAnswer,
    PtaConfig, PtaOutcome, PtaSession, PtaStats, Rung2AliasOracle, Rung2Tables,
};
pub(crate) use erek_analysis::module_link::ModuleLinkTable;
pub(crate) use erek_ir::function::{Block, Inst, Value};
pub(crate) use erek_ir::op::{BinOp, CmpOp, DefineClassData, OwnStoreKind};
pub(crate) use erek_ir::ty::Ty;
pub(crate) use erek_ir::{
    BlockId, CallKind, ClassId, Const, FuncId, InstId, Modifiers, Module, Op, Sym, ValueDef,
    ValueId,
};
pub(crate) use erek_model_ohos::{
    OHOS_CHANNEL_CANARY_POLICY, OHOS_SPECIFIER_POLICY, build_ohos_reactive_index,
    plan_ohos_entry_model, synthesize_ohos_harness,
};

pub(crate) fn ohos_links(m: &Module) -> ModuleLinkTable {
    ModuleLinkTable::build_with_policy(m, None, OHOS_SPECIFIER_POLICY)
}

pub(crate) fn ohos_links_with_harness(m: &Module, harness: Option<FuncId>) -> ModuleLinkTable {
    ModuleLinkTable::build_with_policy(m, harness, OHOS_SPECIFIER_POLICY)
}

pub(crate) fn ohos_cg(m: &Module) -> CallGraph {
    let links = ohos_links(m);
    let reactive = Arc::new(build_ohos_reactive_index(m, &links));
    CallGraph::build_with_reactive(m, &links, &reactive)
}

pub(crate) fn ohos_cg_with_links(m: &Module, links: &ModuleLinkTable) -> CallGraph {
    let reactive = Arc::new(build_ohos_reactive_index(m, links));
    CallGraph::build_with_reactive(m, links, &reactive)
}

pub(crate) fn ohos_closed_dispatch_default<O: ClosedDispatchOracle>(
    m: &Module,
    links: &ModuleLinkTable,
    cg: &CallGraph,
    oracle: &O,
    harness_func: Option<FuncId>,
) -> ClosedDispatchIndex {
    let reactive = build_ohos_reactive_index(m, links);
    ClosedDispatchIndex::build_default_with_reactive(m, links, &reactive, cg, oracle, harness_func)
}

pub(crate) fn enrich_pta_cfg(m: &Module, links: &ModuleLinkTable, cfg: &PtaConfig) -> PtaConfig {
    let mut out = cfg.clone();
    if out.reactive_model.is_none() {
        out.reactive_model = Some(Arc::new(build_ohos_reactive_index(m, links)));
    }
    out.canary_policy = OHOS_CHANNEL_CANARY_POLICY;
    out
}

pub(crate) fn analyze(m: &Module, _base: &CallGraph, config: &PtaConfig) -> PtaOutcome {
    let links = ohos_links_with_harness(m, config.harness_func);
    let cfg = enrich_pta_cfg(m, &links, config);
    let base = CallGraph::build_with_reactive(m, &links, cfg.reactive_model.as_ref().unwrap());
    erek_analysis::dataflow::pta::analyze_with_links_and_roots(m, &links, &base, &cfg, None)
}

pub(crate) fn analyze_with_links_and_roots(
    m: &Module,
    links: &ModuleLinkTable,
    _base: &CallGraph,
    config: &PtaConfig,
    roots: Option<&[FuncId]>,
) -> PtaOutcome {
    let cfg = enrich_pta_cfg(m, links, config);
    let base = CallGraph::build_with_reactive(m, links, cfg.reactive_model.as_ref().unwrap());
    erek_analysis::dataflow::pta::analyze_with_links_and_roots(m, links, &base, &cfg, roots)
}

pub(crate) fn ohos_pta_session<'m>(
    m: &'m Module,
    links: &'m ModuleLinkTable,
    base: &'m CallGraph,
    config: &PtaConfig,
) -> PtaSession<'m> {
    let cfg = enrich_pta_cfg(m, links, config);
    PtaSession::new(m, links, base, &cfg)
}

pub(crate) fn run(m: &Module) -> PtaOutcome {
    let links = ohos_links(m);
    let cfg = enrich_pta_cfg(m, &links, &PtaConfig::default());
    let base = CallGraph::build_with_reactive(m, &links, cfg.reactive_model.as_ref().unwrap());
    erek_analysis::dataflow::pta::analyze_with_links_and_roots(m, &links, &base, &cfg, None)
}

pub(crate) fn synth_cloned(m: &Module, manifest_json: Option<&str>) -> Option<(Module, FuncId)> {
    let links = ohos_links(m);
    let plan = plan_ohos_entry_model(m, &links, manifest_json);
    if !plan.needs_harness() {
        return None;
    }
    let mut aug = m.clone();
    let harness = synthesize_ohos_harness(&mut aug, &links, manifest_json);
    harness.func.map(|fid| (aug, fid))
}

pub(crate) struct EntryModelCompat {
    pub augmented_module: Option<Module>,
    pub harness_func: Option<FuncId>,
    pub entry_funcs: Vec<FuncId>,
}

impl EntryModelCompat {
    pub fn build(m: &Module, manifest_json: Option<&str>) -> Self {
        let links = ohos_links(m);
        let plan = plan_ohos_entry_model(m, &links, manifest_json);
        if !plan.needs_harness() {
            let h = plan.into_noop_harness(m);
            return Self {
                augmented_module: None,
                harness_func: None,
                entry_funcs: h.entry_funcs,
            };
        }
        let mut aug = m.clone();
        let harness = plan.append(&mut aug);
        Self {
            augmented_module: Some(aug),
            harness_func: harness.func,
            entry_funcs: harness.entry_funcs,
        }
    }

    pub fn active_module<'a>(&'a self, orig: &'a Module) -> &'a Module {
        self.augmented_module.as_ref().unwrap_or(orig)
    }
}

pub(crate) fn add_static_func(m: &mut Module, name: &str, formals: u16) -> (FuncId, Vec<ValueId>) {
    let f = add_func_named(m, name);
    m.func_mut(f).unwrap().modifiers = Modifiers::STATIC;
    let mut params = Vec::new();
    for i in 0..(3 + formals) {
        params.push(add_param(m, f, i));
    }
    (f, params)
}

pub(crate) fn closure_of(m: &mut Module, b: BlockId, body: FuncId) -> ValueId {
    let def = emit(
        m,
        b,
        Op::DefineFunc {
            env: erek_ir::EnvBase::Current,
            body,
            captures: vec![],
            length: 0,
        },
    );
    emit(m, b, Op::AllocClosure { func: def })
}

pub(crate) fn new_lex_env(m: &mut Module, b: BlockId) -> InstId {
    emit(
        m,
        b,
        Op::NewLexEnv {
            parent: erek_ir::EnvBase::Current,
            num_vars: 1,
            kind: erek_ir::LexEnvKind::Plain,
        },
    );
    InstId::new(m.insts.len() as u32 - 1)
}

pub(crate) fn add_record_fn(
    m: &mut Module,
    cid: ClassId,
    name: &str,
    formals: u16,
) -> (FuncId, BlockId, Vec<ValueId>) {
    let role = match name {
        "func_main_0" => erek_ir::FuncRole::ModuleInit,
        "<cctor>" => erek_ir::FuncRole::ClassStaticInit,
        _ => erek_ir::FuncRole::Normal,
    };
    let sym = m.sym.intern(name);
    let fid = FuncId::new(m.functions.len() as u32);
    let mut fd = erek_ir::FunctionData::new(cid, sym, erek_ir::FunctionKind::Function);
    fd.modifiers = Modifiers::PUBLIC.union(Modifiers::STATIC);
    fd.role = role;
    let bid = BlockId::new(m.blocks.len() as u32);
    m.blocks.push(erek_ir::function::Block::default());
    fd.blocks.push(bid);
    let mut params = Vec::new();
    for i in 0..(3 + formals) {
        let vid = ValueId::new(m.values.len() as u32);
        m.values.push(erek_ir::function::Value {
            def: ValueDef::Param(i),
            ty: erek_ir::ty::Ty::Any,
        });
        fd.params.push(vid);
        params.push(vid);
    }
    m.functions.push(fd);
    m.classes[cid.index()].methods.push(fid);
    (fid, bid, params)
}

#[path = "pta_suite/app_storage_const_carriers.rs"]
mod app_storage_const_carriers;
#[path = "pta_suite/app_storage_isolation.rs"]
mod app_storage_isolation;
#[path = "pta_suite/app_storage_primitive_and_map.rs"]
mod app_storage_primitive_and_map;
#[path = "pta_suite/cd_album_page_fixture.rs"]
mod cd_album_page_fixture;
#[path = "pta_suite/cd_polymorphic_and_slicing.rs"]
mod cd_polymorphic_and_slicing;
#[path = "pta_suite/cd_provide_and_object_link.rs"]
mod cd_provide_and_object_link;
#[path = "pta_suite/cd_view_gating_and_sealing.rs"]
mod cd_view_gating_and_sealing;
#[path = "pta_suite/ctor_0cfa_and_super.rs"]
mod ctor_0cfa_and_super;
#[path = "pta_suite/dyn_import_const_carriers.rs"]
mod dyn_import_const_carriers;
#[path = "pta_suite/dyn_import_disqualifiers.rs"]
mod dyn_import_disqualifiers;
#[path = "pta_suite/dyn_storage_canary_and_tdz.rs"]
mod dyn_storage_canary_and_tdz;
#[path = "pta_suite/extension_storage_and_this_filter.rs"]
mod extension_storage_and_this_filter;
#[path = "pta_suite/lazy_foreach.rs"]
mod lazy_foreach;
#[path = "pta_suite/mega_channel_canaries.rs"]
mod mega_channel_canaries;
#[path = "pta_suite/ohos_sdk_lifecycle_super.rs"]
mod ohos_sdk_lifecycle_super;
#[path = "pta_suite/static_init_and_provide_aliases.rs"]
mod static_init_and_provide_aliases;
#[path = "pta_suite/storage_channel_and_enum.rs"]
mod storage_channel_and_enum;
#[path = "pta_suite/view_v2_and_animate.rs"]
mod view_v2_and_animate;
#[path = "pta_suite/viewpu_sdk_fixture.rs"]
mod viewpu_sdk_fixture;
#[path = "pta_suite/viewpu_sdk_super_and_watch.rs"]
mod viewpu_sdk_super_and_watch;
#[path = "pta_suite/whole_app_dead_mutators.rs"]
mod whole_app_dead_mutators;
#[path = "pta_suite/whole_app_singleton_sealing.rs"]
mod whole_app_singleton_sealing;
#[path = "pta_suite/xray_branching_and_storage.rs"]
mod xray_branching_and_storage;
