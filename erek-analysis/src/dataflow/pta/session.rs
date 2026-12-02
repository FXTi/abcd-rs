//! Resumable pointer-analysis session (`PtaSession`) supporting whole-module
//! and multi-wave incremental root-sliced demand expansion (`#98`).

use std::collections::BTreeSet;
use std::sync::Arc;

use erek_ir::{FuncId, Module, ValueDef, ValueId};

use crate::callgraph::CallGraph;
use crate::dataflow::heap::SingletonSiteClassifier;
use crate::module_link::ModuleLinkTable;

use super::env::{EnvAnalysisOut, EnvState, env_analysis};
use super::oracle::{INCOMPLETE_ANSWER_SLOT, NON_HEAP_ANSWER_SLOT, Rung2Tables};
use super::scan::compute_sliced_bfs;
use super::solver::Pta;
use super::{MAX_SLICED_BASE_HOP, PtaConfig, PtaOutcome, PtaStats};

/// Resumable Rung-2 pointer-analysis session (`#98`).
///
/// Runs the lexical-environment capture pre-pass once in [`Self::new`], then
/// supports one or more monotone [`Self::expand_roots`] waves (either bounded
/// demand slices `Some(root_funcs)` or whole-module `None`) before consuming
/// the session into [`PtaOutcome`] via [`Self::finish`].
pub struct PtaSession<'m> {
    module: &'m Module,
    links: &'m ModuleLinkTable,
    base: &'m CallGraph,
    config: PtaConfig,
    engine: Option<Pta<'m>>,
    env_sites: Vec<bool>,
    env_rounds: usize,
    env_capped: bool,
    steps: usize,
    whole_module: bool,
    accumulated_roots: BTreeSet<FuncId>,
}

impl<'m> PtaSession<'m> {
    /// Construct a new resumable session over `module`, `links`, and `base`,
    /// running the lexical-environment capture analysis once up front.
    #[must_use]
    pub fn new(
        module: &'m Module,
        links: &'m ModuleLinkTable,
        base: &'m CallGraph,
        config: &PtaConfig,
    ) -> Self {
        let mut cfg = config.clone();
        if cfg.harness_func.is_none() {
            cfg.harness_func = module.functions.iter().enumerate().find_map(|(fi, fd)| {
                (fd.role == erek_ir::FuncRole::SyntheticHarness).then_some(FuncId::new(fi as u32))
            });
        }
        let mut steps = 0usize;
        let EnvAnalysisOut {
            env_stack_at,
            env_sites,
            const_method_refs,
            rounds: env_rounds,
            capped: env_capped,
        } = env_analysis(module, cfg.max_env_depth, cfg.step_budget, &mut steps);

        let engine_cfg = cfg.clone();
        let engine = (!env_capped).then(|| {
            Pta::new(
                module,
                links,
                base,
                engine_cfg,
                env_stack_at,
                None,
                const_method_refs,
            )
        });

        Self {
            module,
            links,
            base,
            config: cfg,
            engine,
            env_sites,
            env_rounds,
            env_capped,
            steps,
            whole_module: false,
            accumulated_roots: BTreeSet::new(),
        }
    }

    /// Whether `step_budget` has already terminated this session.
    #[must_use]
    #[inline]
    pub fn is_capped(&self) -> bool {
        self.env_capped || self.engine.as_ref().is_some_and(|e| e.stats.capped)
    }

    /// Total propagation steps consumed so far (including `env_analysis`).
    #[must_use]
    #[inline]
    pub fn steps_taken(&self) -> usize {
        self.steps
    }

    /// Expand the session to include `roots` (`None` = whole-module mode;
    /// `Some(root_funcs)` = monotone demand-driven expansion from `root_funcs`)
    /// and pump the delta worklist to fixed point (or `step_budget`).
    pub fn expand_roots(&mut self, roots: Option<&[FuncId]>) {
        if self.is_capped() || self.whole_module {
            return;
        }
        let Some(engine) = &mut self.engine else {
            return;
        };

        match roots {
            None => {
                self.whole_module = true;
                self.accumulated_roots.clear();
                engine.promote_to_whole_module(&mut self.steps);
            }
            Some(root_funcs) => {
                for &rf in root_funcs {
                    self.accumulated_roots.insert(rf);
                }
                let all_roots: Vec<FuncId> = self.accumulated_roots.iter().copied().collect();
                let (new_allow, new_hop) = compute_sliced_bfs(
                    self.module,
                    self.links,
                    self.base,
                    &engine.reactive,
                    &engine.env_stack_at,
                    &all_roots,
                    &self.accumulated_roots,
                    MAX_SLICED_BASE_HOP,
                    self.config.harness_func,
                );
                engine.expand_sliced(
                    &self.accumulated_roots,
                    &new_allow,
                    &new_hop,
                    root_funcs,
                    &mut self.steps,
                );
            }
        }
    }

    /// Finalize the session, assembling the co-evolved [`CallGraph`], sparse
    /// [`Rung2Tables`], and [`PtaStats`].
    #[must_use]
    pub fn finish(self) -> PtaOutcome {
        let root_sliced = !self.whole_module
            && self.module.functions.iter().enumerate().any(|(fi, fd)| {
                !fd.is_external
                    && !fd.blocks.is_empty()
                    && !self.accumulated_roots.contains(&FuncId::new(fi as u32))
            });

        let Some(engine) = self.engine else {
            let mut answer_slot = vec![INCOMPLETE_ANSWER_SLOT; self.module.values.len()];
            for (v, slot) in answer_slot.iter_mut().enumerate() {
                if matches!(
                    self.module.value(ValueId::new(v as u32)).map(|val| val.def),
                    Some(ValueDef::Const(_))
                ) {
                    *slot = NON_HEAP_ANSWER_SLOT;
                }
            }
            let empty_env = Arc::new(EnvState::default());
            let singletons = SingletonSiteClassifier::build_with_links(
                self.module,
                self.links,
                self.base,
                self.config.harness_func,
            );
            let n_funcs = self.module.functions.len();
            let mut externally_invocable_bits = vec![0u64; n_funcs.div_ceil(64)].into_boxed_slice();
            for fi in 0..n_funcs {
                externally_invocable_bits[fi >> 6] |= 1u64 << (fi & 63);
            }
            return PtaOutcome {
                graph: self.base.clone(),
                tables: Rung2Tables {
                    answer_slot,
                    answer_entries: Vec::new(),
                    env_stack_at: vec![empty_env; self.module.insts.len()],
                    env_sites: self.env_sites,
                    singletons,
                    externally_invocable_bits,
                    escaped_site_bits: Box::new([]),
                    known_sites_valid_bits: Box::new([]),
                    scanned_complete_bits: Box::new([]),
                    closed_dispatch: None,
                },
                stats: PtaStats {
                    env_rounds: self.env_rounds,
                    capped: true,
                    root_sliced,
                    ..PtaStats::default()
                },
            };
        };

        let roots_vec: Option<Vec<FuncId>> =
            (!self.whole_module).then(|| self.accumulated_roots.into_iter().collect());
        let (
            graph,
            answer_slot,
            answer_entries,
            env_stack_at,
            singletons,
            externally_invocable_bits,
            escaped_site_bits,
            known_sites_valid_bits,
            scanned_complete_bits,
            closed_dispatch,
            stats,
        ) = engine.into_solved(self.env_rounds, root_sliced, roots_vec.as_deref());
        PtaOutcome {
            graph,
            tables: Rung2Tables {
                answer_slot,
                answer_entries,
                env_stack_at,
                env_sites: self.env_sites,
                singletons,
                externally_invocable_bits,
                escaped_site_bits,
                known_sites_valid_bits,
                scanned_complete_bits,
                closed_dispatch,
            },
            stats,
        }
    }
}
