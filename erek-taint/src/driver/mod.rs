//! The taint driver: source/sink configuration, the IFDS run over the
//! call graph + rung-selected alias oracle (default rung-2 PTA), and the taint-path report.
//!
//! ## Configuration
//!
//! Sources and sinks are NAME-keyed (`design/analysis.md`: the
//! registry and the config key on `Sym`; the driver interns spec strings
//! per module so one config serves every module — corpus reality is that
//! ~97% of call sites are `UnknownCallees`, so name matching through
//! the global-load chain, [`crate::names`], is the mechanism that makes
//! sinks like `print` fire at all):
//!
//! - [`SourceSpec::FunctionParams`] — parameters of a named function
//!   (the smoke seeds all params of `func_main_0`, the abc module entry
//!   point: every module has one and its params are the classic
//!   "environment input" stand-in).
//! - [`SourceSpec::GlobalLoad`] — every `TryGetGlobal(name)` result is a
//!   source (e.g. a host-provided global).
//! - [`SinkSpec::Call`] — calls whose callee names resolve to `name`
//!   (through the global-load chain OR a resolved callee's
//!   [`erek_ir::FunctionData::name`]).
//!
//! ## The report
//!
//! [`TaintReport`] carries every sink hit with: the sink site + its
//! `Inst.loc` line/column (T8), the tainted argument position, the fact,
//! the seed it derived from, a best-effort propagation path (backward
//! BFS over the solver's path-edge set — deterministic; documented as
//! approximate across call/return anchor switches), the applied-summary
//! log, and the registry miss counters.

mod path_replay;

use std::borrow::Cow;

use erek_analysis::callgraph::CallGraph;
use erek_analysis::dataflow::Rung1AliasOracle;
use erek_analysis::dataflow::heap::{DEFAULT_MAX_FIELD_CHAIN, Rung0AliasOracle};
use erek_analysis::dataflow::ifds::{CallGraphOracle, IfdsConfig, IfdsResult, IfdsSolver};
use erek_analysis::dataflow::pta::{PtaConfig, Rung2AliasOracle};
use erek_analysis::module_link::ModuleLinkTable;
use erek_analysis::ohos_lifecycle::{OhosHarness, plan_entry_model};
use erek_ir::{FuncId, InstId, Loc, Module, Op};

use crate::fact::{Fact, TaintFact};
use crate::gap::GapCallGraph;
use crate::names::{ClassPropStores, call_base_value, callee_name_candidates_indexed};
use crate::oracle::Oracle;
use crate::problem::TaintProblem;
use crate::summary::{RegistryStats, Summary, SummaryRegistry};

use self::path_replay::{PathIndex, op_tag, reconstruct_path};

/// A taint source specification (name-keyed).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SourceSpec {
    /// Parameters of every function with this name are tainted.
    /// `params: None` = all parameter slots (including the leading implicit
    /// `[func][new.target][this]` frame slots when present; see [`erek_ir::frame`]).
    FunctionParams {
        /// The function name (`func_main_0` for module entry points).
        name: String,
        /// Specific parameter indices; `None` = all.
        params: Option<Vec<u16>>,
    },
    /// Every `TryGetGlobal(name)` result is tainted.
    GlobalLoad {
        /// The global's name.
        name: String,
    },
    /// Every call whose callee-name candidates match `name` taints its return
    /// value (and, when invoked with a trailing `(err, data)` / `(data)`
    /// callback closure, enters taint onto the callback's data parameter).
    CallReturn {
        /// Canonical or qualified callee name (e.g.
        /// `"@ohos.pasteboard.SystemPasteboard.getData"`).
        name: String,
    },
    /// Every ES module import binding from `specifier` (optionally restricted
    /// to `import_name`) is tainted at load.
    ModuleImport {
        /// Module specifier (e.g. `"@ohos.deviceInfo"` or `"./secret"`).
        specifier: String,
        /// Exported binding name; `None` matches all bindings from `specifier`.
        import_name: Option<String>,
    },
}

/// A taint sink specification (name-keyed).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SinkSpec {
    /// A call whose callee-name candidates include `name`.
    Call {
        /// The callee name (bare global like `print`, or qualified like
        /// `console.log`).
        name: String,
    },
}

/// Driver configuration.
#[derive(Clone, Debug)]
pub struct TaintConfig {
    /// Sources.
    pub sources: Vec<SourceSpec>,
    /// Sinks.
    pub sinks: Vec<SinkSpec>,
    /// Register the top-20 corpus builtins (default true).
    pub builtin_summaries: bool,
    /// Additional user summaries `(name, arity, summary)`.
    pub extra_summaries: Vec<(String, Option<usize>, Summary)>,
    /// Seed every function with the zero fact (dummy-main coverage:
    /// functions unreachable from the sources through the call graph are
    /// still analyzed for global-source tagging). Default true.
    pub seed_all_functions: bool,
    /// Propagate return flows past initial seeds (unbalanced returns). Default true.
    pub follow_returns_past_seeds: bool,
    /// The native/unknown fallback's identity heuristic: tainted
    /// operand ⇒ tainted return. Default true.
    pub native_identity: bool,
    /// The access-path k-limit (default
    /// [`DEFAULT_MAX_FIELD_CHAIN`] = 5).
    pub max_field_chain: usize,
    /// The alias-oracle rung (`design/analysis.md`): 0 = local
    /// def chains; 1 = the on-demand backward `points_to` engine
    /// (memoized, depth-capped, rung-0 fallback) plus the points_to-fed
    /// call-graph refinement; 2 = the whole-module context-sensitive
    /// PTA (1-call-site contexts, field-sensitive, on-the-fly
    /// call-graph co-evolution — the call graph the solver runs against
    /// is the PTA's own). Default 2; 0/1 stay selectable for A/B/C
    /// measurement in the probe runner.
    pub alias_rung: u8,
    /// Override for the rung-2 PTA's propagation-step budget
    /// ([`erek_analysis::dataflow::pta::PtaConfig::step_budget`]);
    /// `None` (the default) uses the engine default. A budget cut
    /// degrades the run to the rung-1 pipeline, recorded loudly in
    /// [`TaintReport::alias_rung_used`] — the knob exists so operators
    /// facing a pathological module (and tests pinning the degrade arm)
    /// can exercise it without a 25M-step module.
    pub pta_step_budget: Option<usize>,
    /// Synthesize OpenHarmony Stage/FA Ability, ExtensionAbility, ArkUI `ViewPU`,
    /// and multi-record `func_main_0` lifecycle harness when applicable
    /// (default `true`; no-op on plain single-module JS inputs).
    pub ohos_lifecycle: bool,
    /// Optional `module.json` / `config.json` text for `srcEntry` discovery.
    pub manifest_json: Option<String>,
    /// Optional IFDS tabulation step budget (`None` = unbounded, the default; `#99`).
    /// When reached with pending work remaining, [`TaintReport::ifds_capped`] is
    /// set to `true` and partial hits discovered so far are returned deterministically.
    pub ifds_step_budget: Option<usize>,
}

impl Default for TaintConfig {
    fn default() -> Self {
        TaintConfig {
            sources: Vec::new(),
            sinks: Vec::new(),
            builtin_summaries: true,
            extra_summaries: Vec::new(),
            seed_all_functions: true,
            follow_returns_past_seeds: true,
            native_identity: true,
            max_field_chain: DEFAULT_MAX_FIELD_CHAIN,
            alias_rung: 2,
            pta_step_budget: None,
            ohos_lifecycle: true,
            manifest_json: None,
            ifds_step_budget: None,
        }
    }
}

/// One step of a reported taint path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PathStep {
    /// The instruction.
    pub inst: InstId,
    /// Its source location (T8), when the source carried line info.
    pub loc: Option<Loc>,
    /// A short op-kind tag (the `Op` variant name).
    pub op: String,
}

/// One source→sink hit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SinkHit {
    /// The sink name that matched.
    pub sink: String,
    /// The sink call instruction.
    pub call: InstId,
    /// Its source location (T8).
    pub loc: Option<Loc>,
    /// Which call operand carried the taint (`arg N`, `this`, `base`,
    /// `callee`).
    pub position: String,
    /// The taint fact at the sink.
    pub fact: TaintFact,
    /// The seed the flow derived from `(anchor function, seed fact)`.
    pub seed: (FuncId, Fact),
    /// The propagation path, seed-first (best-effort; see module docs).
    pub path: Vec<PathStep>,
}

/// The analysis result.
#[derive(Clone, Debug)]
pub struct TaintReport {
    /// Sink hits, in deterministic order (`InstId`, position, fact).
    pub hits: Vec<SinkHit>,
    /// The summary/fallback counters.
    pub stats: RegistryStats,
    /// `(call site, summary name)` in canonical `InstId` order (`N20`).
    pub summaries_applied: Vec<(InstId, String)>,
    /// Summary hits by NAME (resolved; aggregation-safe across modules).
    pub summary_hits: std::collections::BTreeMap<String, usize>,
    /// Named misses by NAME — the "report missing" backlog
    /// (aggregation-safe across modules).
    pub summary_misses: std::collections::BTreeMap<String, usize>,
    /// Total propagated path edges (solver work).
    pub path_edges: usize,
    /// Callback-gap counters: callback-summary call sites whose
    /// callback value resolved to user bodies (the full gap propagator
    /// entered them).
    pub gap_sites_resolved: usize,
    /// Callback-summary sites whose callback value did NOT resolve —
    /// the honest fallback (mini-gap tag only; `gap.rs` module docs).
    pub gap_sites_unresolved: usize,
    /// The alias rung the analysis actually ran at (rung 2 degrades to
    /// rung 1 when the PTA's step budget cuts — loud, never silent).
    pub alias_rung_used: u8,
    /// Whether the rung-2 PTA ran in demand-driven root-sliced mode (`false`
    /// under adaptive whole-module PTA; `#98`).
    pub pta_root_sliced: bool,
    /// Total IFDS solver dispatch steps executed (`#99`).
    pub ifds_steps: usize,
    /// Whether [`TaintConfig::ifds_step_budget`] stopped tabulation before fixed point (`#99`).
    pub ifds_capped: bool,
}

/// Pre-linked, optionally lifecycle-augmented [`Module`] ready for taint analysis (`#71`, `#74`).
///
/// Builds [`ModuleLinkTable`] once, appends the OpenHarmony lifecycle harness
/// in-place when `config.ohos_lifecycle` discovers components or multi-record
/// initializers (extending `links` incrementally via [`ModuleLinkTable::extend_appended`]),
/// and drops symbol/constant deduplication hash tables on owned modules before
/// points-to and IFDS tabulation run.
///
/// Rendering [`SinkHit::fact`] against [`Self::module`] preserves every symbol
/// interned during harness synthesis (`"context"`, `"__ohos_want__"`, etc.),
/// preventing `<sym N>` fallback strings (`#74`).
#[derive(Clone, Debug)]
pub struct PreparedModule<'m> {
    module: Cow<'m, Module>,
    links: ModuleLinkTable,
    harness: Option<OhosHarness>,
}

impl PreparedModule<'static> {
    /// Prepare an owned [`Module`] in-place with zero `Module::clone()` (`#71`).
    #[must_use]
    pub fn owned(mut module: Module, config: &TaintConfig) -> Self {
        let mut links = ModuleLinkTable::build(&module);
        let harness = if config.ohos_lifecycle {
            let plan = plan_entry_model(&module, &links, config.manifest_json.as_deref());
            if plan.needs_harness() {
                let h = plan.append(&mut module);
                links.extend_appended(&module);
                Some(h)
            } else {
                Some(plan.into_noop_harness(&module))
            }
        } else {
            None
        };
        module.sym.drop_index();
        module.consts.drop_index();
        Self {
            module: Cow::Owned(module),
            links,
            harness,
        }
    }
}

impl<'m> PreparedModule<'m> {
    /// Prepare a borrowed [`Module`], cloning ONLY when `config.ohos_lifecycle`
    /// requires synthesizing an entry harness (`#71`).
    #[must_use]
    pub fn borrowed(module: &'m Module, config: &TaintConfig) -> Self {
        let mut links = ModuleLinkTable::build(module);
        if config.ohos_lifecycle {
            let plan = plan_entry_model(module, &links, config.manifest_json.as_deref());
            if plan.needs_harness() {
                let mut owned = module.clone();
                let h = plan.append(&mut owned);
                links.extend_appended(&owned);
                owned.sym.drop_index();
                owned.consts.drop_index();
                Self {
                    module: Cow::Owned(owned),
                    links,
                    harness: Some(h),
                }
            } else {
                let h = plan.into_noop_harness(module);
                Self {
                    module: Cow::Borrowed(module),
                    links,
                    harness: Some(h),
                }
            }
        } else {
            Self {
                module: Cow::Borrowed(module),
                links,
                harness: None,
            }
        }
    }

    /// Borrow the active [`Module`] (including any harness-interned symbols).
    #[must_use]
    #[inline]
    pub fn module(&self) -> &Module {
        &self.module
    }

    /// Consume the prepared wrapper and return the active [`Module`].
    #[must_use]
    pub fn into_module(self) -> Module {
        self.module.into_owned()
    }

    /// Borrow the OpenHarmony lifecycle harness metadata, when `ohos_lifecycle` ran.
    #[must_use]
    #[inline]
    pub fn harness(&self) -> Option<&OhosHarness> {
        self.harness.as_ref()
    }

    /// Borrow the prebuilt cross-module ES linkage index.
    #[must_use]
    #[inline]
    pub fn links(&self) -> &ModuleLinkTable {
        &self.links
    }
}

/// Run the taint analysis over `module`.
pub fn run_taint(module: &Module, config: &TaintConfig) -> TaintReport {
    let prepared = PreparedModule::borrowed(module, config);
    run_taint_prepared(&prepared, config)
}

/// Run the taint analysis over a pre-linked [`PreparedModule`].
pub fn run_taint_prepared(prepared: &PreparedModule<'_>, config: &TaintConfig) -> TaintReport {
    run_taint_prepared_full(prepared, config).0
}

/// Run the analysis, also returning the raw solver result (for tests
/// that assert on facts at arbitrary program points).
pub fn run_taint_full(module: &Module, config: &TaintConfig) -> (TaintReport, IfdsResult<Fact>) {
    let prepared = PreparedModule::borrowed(module, config);
    run_taint_prepared_full(&prepared, config)
}

/// Run the analysis over a pre-linked [`PreparedModule`], also returning the
/// raw [`IfdsResult`] (`#71`, `#78`).
pub fn run_taint_prepared_full(
    prepared: &PreparedModule<'_>,
    config: &TaintConfig,
) -> (TaintReport, IfdsResult<Fact>) {
    run_taint_prepared_full_inner(prepared, config, false)
}

#[cfg(test)]
pub(crate) fn run_taint_with_sparse_for_test(
    module: &Module,
    config: &TaintConfig,
    enable_sparse: bool,
) -> (TaintReport, IfdsResult<Fact>) {
    let prepared = PreparedModule::borrowed(module, config);
    run_taint_prepared_full_inner(&prepared, config, !enable_sparse)
}

fn run_taint_prepared_full_inner(
    prepared: &PreparedModule<'_>,
    config: &TaintConfig,
    disable_sparse_for_test: bool,
) -> (TaintReport, IfdsResult<Fact>) {
    let work_mod = prepared.module();
    let links = prepared.links();
    let harness = prepared.harness();
    let harness_fid = harness.and_then(|h| h.func).or_else(|| {
        work_mod
            .functions
            .iter()
            .position(|fd| fd.role == erek_ir::FuncRole::SyntheticHarness)
            .map(|i| FuncId::new(i as u32))
    });
    let has_augmented = harness_fid.is_some();
    let orig_func_len = harness.map_or(work_mod.functions.len(), |h| h.base_funcs);
    let orig_inst_len = harness.map_or(work_mod.insts.len(), |h| h.base_insts);

    let prop_stores = ClassPropStores::build(work_mod);
    let mut base_graph = Some(CallGraph::build_with_links(work_mod, links));
    // The alias ladder (`design/analysis.md`):
    // - rung 0 solves against the base graph with def-chain answers;
    // - rung 1 builds the on-demand engine over the BASE graph and
    //   refines the graph once with the engine's points_to (one
    //   engine, two consumers; one pass, no fixed point);
    // - rung 2 runs adaptive whole-module PTA (`1-CFA` collapsing high-fan-in
    //   callees above `DEFAULT_CONTEXT_COLLAPSE_THRESHOLD` into `0-CFA`, with a
    //   whole-module `0-CFA` fallback before degrading to rung 1; `#98`).
    let rung2_parts = if config.alias_rung == 2
        && let Some(bg) = base_graph.as_ref()
    {
        let pta_config = PtaConfig {
            step_budget: config
                .pta_step_budget
                .unwrap_or(erek_analysis::dataflow::pta::DEFAULT_STEP_BUDGET),
            harness_func: harness_fid,
            ..PtaConfig::default()
        };
        let mut outcome = erek_analysis::dataflow::pta::analyze_with_links_and_roots(
            work_mod,
            links,
            bg,
            &pta_config,
            None,
        );
        if outcome.stats().capped && config.pta_step_budget.is_none() {
            drop(outcome);
            let fallback_0cfa = PtaConfig {
                context_collapse_threshold: Some(0),
                ..pta_config
            };
            outcome = erek_analysis::dataflow::pta::analyze_with_links_and_roots(
                work_mod,
                links,
                bg,
                &fallback_0cfa,
                None,
            );
        }
        if outcome.stats().capped {
            drop(outcome);
            None
        } else {
            Some(outcome.into_parts())
        }
    } else {
        None
    };
    if rung2_parts.is_some() {
        base_graph = None;
    } else if base_graph.is_none() {
        base_graph = Some(CallGraph::build_with_links(work_mod, links));
    }

    let (refined, oracle, rung_used, pta_root_sliced) = match (config.alias_rung, rung2_parts) {
        (0, _) => match base_graph.as_ref() {
            Some(bg) => (
                None,
                Oracle::Rung0(Rung0AliasOracle::with_links_and_graph(
                    work_mod,
                    links,
                    bg,
                    harness_fid,
                )),
                0u8,
                false,
            ),
            None => unreachable!("base_graph is populated when rung2_parts is None"),
        },
        (2, Some((graph, tables, stats))) => {
            let root_sliced = stats.root_sliced;
            (
                Some(graph),
                Oracle::rung2(Rung2AliasOracle::new(work_mod, tables, stats)),
                2u8,
                root_sliced,
            )
        }
        _ => match base_graph.as_ref() {
            Some(bg) => {
                let engine = Rung1AliasOracle::with_links(work_mod, bg, links, harness_fid);
                let g = CallGraph::refine_with_points_to(work_mod, bg, &engine);
                (Some(g), Oracle::rung1(engine), 1u8, false)
            }
            None => unreachable!("base_graph is populated when rung2_parts is None"),
        },
    };
    let Some(callgraph) = refined.as_ref().or(base_graph.as_ref()) else {
        unreachable!("either refined or base_graph is always populated");
    };
    let mut registry = if config.builtin_summaries {
        SummaryRegistry::with_builtins()
    } else {
        SummaryRegistry::new()
    };
    for (name, arity, summary) in &config.extra_summaries {
        registry.register(name, *arity, summary.clone());
    }

    let mut problem = TaintProblem::new_with_indexed(
        work_mod,
        Cow::Borrowed(links),
        prop_stores,
        callgraph,
        oracle,
        &registry,
        config,
        harness_fid,
    );
    #[cfg(test)]
    if disable_sparse_for_test {
        problem.set_disable_sparse_for_test(true);
    }
    #[cfg(not(test))]
    let _ = disable_sparse_for_test;
    // Callback-gap layer: the eager scan's callback edges ride the
    // solver's call-graph oracle (the base graph itself is untouched —
    // sink collection and path reconstruction keep consuming it).
    let gap_graph = GapCallGraph::new(callgraph, problem.gap_edges())
        .with_extra_edges(problem.require_module_edges());
    let solver = IfdsSolver::new(
        work_mod,
        &problem,
        &gap_graph,
        IfdsConfig {
            follow_returns_past_seeds: config.follow_returns_past_seeds,
            step_budget: config.ifds_step_budget,
        },
    )
    .with_block_func(links.block_func_slice());
    let result = solver.solve();
    problem.reconcile_sparse_skipped_calls(work_mod, &result);

    let hits = collect_hits(
        work_mod,
        &problem,
        config,
        callgraph,
        &result,
        orig_inst_len,
    );
    let applied = problem
        .applied_summaries()
        .into_iter()
        .filter(|(iid, _)| iid.index() < orig_inst_len)
        .collect();
    let (gap_sites_resolved, gap_sites_unresolved) = problem.gap_counts();
    let stats = registry.stats();
    let resolve_map = |m: &std::collections::BTreeMap<erek_ir::Sym, usize>| {
        m.iter()
            .map(|(s, n)| (registry.resolve(*s).unwrap_or_default(), *n))
            .collect()
    };
    let mut report = TaintReport {
        hits,
        summary_hits: resolve_map(&stats.hits),
        summary_misses: resolve_map(&stats.misses_named),
        stats,
        summaries_applied: applied,
        path_edges: result.path_edge_count(),
        gap_sites_resolved,
        gap_sites_unresolved,
        alias_rung_used: rung_used,
        pta_root_sliced,
        ifds_steps: result.steps_taken(),
        ifds_capped: result.is_capped(),
    };
    report.hits.retain(|h| h.call.index() < orig_inst_len);
    if report.hits.is_empty() {
        drop(gap_graph);
        drop(problem);
        drop(refined);
        drop(base_graph);
    } else {
        problem.shrink_for_path_replay(&result);
        let path_index = PathIndex::build(work_mod, links, &result);
        for hit in &mut report.hits {
            let (mut seed, mut path) =
                reconstruct_path(work_mod, &problem, &gap_graph, &result, &path_index, hit);
            if has_augmented {
                path.retain(|step| step.inst.index() < orig_inst_len);
                if path.is_empty()
                    && let Some(inst) = work_mod.inst(hit.call)
                {
                    path.push(PathStep {
                        inst: hit.call,
                        loc: inst.loc,
                        op: op_tag(&inst.op),
                    });
                }
                if seed.0.index() >= orig_func_len {
                    let first_inst = path.first().map(|s| s.inst).unwrap_or(hit.call);
                    let user_func = path_index
                        .func_of_inst(work_mod, first_inst)
                        .filter(|f| f.index() < orig_func_len)
                        .unwrap_or(FuncId::new(0));
                    seed = (user_func, Fact::Zero);
                }
            }
            hit.seed = seed;
            hit.path = path;
        }
        drop(path_index);
        drop(gap_graph);
        drop(problem);
        drop(refined);
        drop(base_graph);
        report.hits.sort_by(|a, b| {
            (a.call, &a.position, &a.fact, &a.sink).cmp(&(b.call, &b.position, &b.fact, &b.sink))
        });
    }
    (report, result)
}

/// Scan call sites for sink matches with tainted operands.
fn collect_hits(
    module: &Module,
    problem: &TaintProblem<'_>,
    config: &TaintConfig,
    callgraph: &CallGraph,
    result: &IfdsResult<Fact>,
    orig_inst_len: usize,
) -> Vec<SinkHit> {
    if config.sinks.is_empty() {
        return Vec::new();
    }
    let zero = Fact::Zero;
    let mut hits = Vec::new();
    for (iid, edge) in callgraph.sites() {
        if iid.index() >= orig_inst_len
            || !problem.is_sink_call_site(iid)
            || !result.has_non_zero_fact_at(iid, &zero)
        {
            continue;
        }
        let Some(inst) = module.inst(iid) else {
            continue;
        };
        let Op::Call {
            callee, this, args, ..
        } = &inst.op
        else {
            continue;
        };
        let mut names = callee_name_candidates_indexed(
            module,
            problem.links(),
            Some(problem.prop_stores()),
            edge.caller,
            *callee,
        );
        for f in callgraph.callees_of_call_at(iid) {
            if let Some(fd) = module.func(*f)
                && let Some(n) = module.sym.resolve(fd.name)
                && !names.iter().any(|x| x == n)
            {
                names.push(n.to_owned());
            }
        }
        if !config
            .sinks
            .iter()
            .any(|SinkSpec::Call { name }| names.iter().any(|n| n == name))
        {
            continue;
        }
        let facts = result.facts_at(iid, &zero);
        if facts.is_empty() {
            continue;
        }
        for sink in &config.sinks {
            let SinkSpec::Call { name } = sink;
            if !names.iter().any(|n| n == name) {
                continue;
            }
            let base = call_base_value(module, inst);
            for fact in &facts {
                let Fact::Taint(tf) = &fact else { continue };
                let position = if let Some(pos) = args
                    .iter()
                    .position(|&a| problem.operand_matches_fact(a, tf, iid))
                {
                    format!("arg {pos}")
                } else if this.is_some_and(|t| problem.operand_matches_fact(t, tf, iid)) {
                    "this".to_owned()
                } else if base.is_some_and(|b| problem.operand_matches_fact(b, tf, iid)) {
                    "base".to_owned()
                } else if problem.operand_matches_fact(*callee, tf, iid) {
                    "callee".to_owned()
                } else {
                    continue; // unrelated fact at the call node
                };
                hits.push(SinkHit {
                    sink: name.clone(),
                    call: iid,
                    loc: inst.loc,
                    position,
                    fact: tf.clone(),
                    seed: (FuncId::new(0), Fact::Zero), // filled by reconstruct
                    path: Vec::new(),                   // filled by reconstruct
                });
            }
        }
    }
    if config
        .sinks
        .iter()
        .any(|SinkSpec::Call { name }| name == "require")
    {
        for raw in 0..orig_inst_len {
            let iid = InstId::new(raw as u32);
            if !problem.is_sink_call_site(iid) || !result.has_non_zero_fact_at(iid, &zero) {
                continue;
            }
            let Some(inst) = module.inst(iid) else {
                continue;
            };
            let Op::RequireModule { specifier } = &inst.op else {
                continue;
            };
            let facts = result.facts_at(iid, &zero);
            for fact in &facts {
                let Fact::Taint(tf) = fact else { continue };
                if problem.operand_matches_fact(*specifier, tf, iid) {
                    hits.push(SinkHit {
                        sink: "require".to_owned(),
                        call: iid,
                        loc: inst.loc,
                        position: "arg 0".to_owned(),
                        fact: tf.clone(),
                        seed: (FuncId::new(0), Fact::Zero),
                        path: Vec::new(),
                    });
                }
            }
        }
    }
    hits
}

#[cfg(test)]
mod tests;
