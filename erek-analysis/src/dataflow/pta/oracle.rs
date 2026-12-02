//! Post-solve call-graph and sparse answer-table materialization (`Pta::into_solved`),
//! transitive escape classification (`compute_externally_invocable`), and [`Rung2AliasOracle`].

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::Arc;

use super::Slot;
use super::graph::{DetHashMap, DetHashSet, PtrId, SettledPts};
use super::this_filter::ThisFilterIndex;

use erek_ir::{FuncId, InstId, Module, Op, Sym, ValueDef, ValueId};

use crate::callgraph::{
    ArkUiPropertyIndex, CallEdge, CallEdgeKind, CallGraph, CallTargets, ClosedDispatchIndex,
    ClosedDispatchOracle,
};
use crate::dataflow::alias::QueryAnswer;
use crate::dataflow::heap::{
    AliasOracle, AllocSiteSet, SingletonSiteClassifier, SiteInfo, resolve_alloc_sites,
    value_has_local_phi,
};
use crate::dataflow::ifds::CallGraphOracle;
use crate::module_link::{ModuleLinkTable, ModuleSlotRef};

#[cfg(doc)]
use super::analyze;
use super::arkui_storage_canary::StorageCanaryGroup;
use super::env::{EnvAnswer, EnvState};
use super::scan::{
    ConstMethodRefMemo, callable_body, is_harness_func, is_object_assign_callee, is_super_call_kind,
};
use super::solver::Pta;
use super::{Obj, ObjLoc, PackedCtx, PtaStats, Ptr};

/// Sentinel in [`Rung2Tables::answer_slot`] encoding `{ sites: empty, has_unknown: true }`.
pub(super) const INCOMPLETE_ANSWER_SLOT: u32 = u32::MAX;

/// Sentinel in [`Rung2Tables::answer_slot`] encoding `{ sites: empty, has_unknown: false }`
/// (non-heap `ValueDef::Const(_)` constants).
pub(super) const NON_HEAP_ANSWER_SLOT: u32 = u32::MAX - 1;

/// A value's stripped answer.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct ValueAnswer {
    pub(super) sites: AllocSiteSet,
    pub(super) has_unknown: bool,
}

fn set_value_answer(
    answer_slot: &mut [u32],
    answer_entries: &mut Vec<ValueAnswer>,
    vid: ValueId,
    ans: ValueAnswer,
) {
    let Some(slot) = answer_slot.get_mut(vid.index()) else {
        return;
    };
    if ans.sites.is_empty() {
        *slot = if ans.has_unknown {
            INCOMPLETE_ANSWER_SLOT
        } else {
            NON_HEAP_ANSWER_SLOT
        };
        return;
    }
    if *slot < NON_HEAP_ANSWER_SLOT {
        answer_entries[*slot as usize] = ans;
    } else {
        let idx = answer_entries.len() as u32;
        debug_assert!(idx < NON_HEAP_ANSWER_SLOT);
        answer_entries.push(ans);
        *slot = idx;
    }
}

/// The precomputed query tables (the oracle's data; built once at the
/// end of [`analyze`]; `#78`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rung2Tables {
    /// Dense `ValueId::index() -> u32` slot (`INCOMPLETE_ANSWER_SLOT` = `u32::MAX`
    /// for pure-incomplete answers, `NON_HEAP_ANSWER_SLOT` = `u32::MAX - 1` for
    /// non-heap constants, else index into `answer_entries`).
    pub(super) answer_slot: Vec<u32>,
    /// Sparse table storing ONLY answers with non-empty `sites`.
    pub(super) answer_entries: Vec<ValueAnswer>,
    /// Instruction index → dual lexical-environment state BEFORE it.
    pub(super) env_stack_at: Vec<Arc<EnvState>>,
    /// Instruction index → whether it is a `NewLexEnv`/`NewLexEnvWithName`.
    pub(super) env_sites: Vec<bool>,
    /// Precomputed `O(1)` concrete-singleton classifier over the co-evolved graph (`D5`).
    pub(super) singletons: SingletonSiteClassifier,
    /// Packed bitset (`FuncId::index()`) marking functions that may be invoked
    /// from outside the recorded call graph (conservatively set when PTA is
    /// budget-capped, root-sliced, or a function was not scanned).
    pub(super) externally_invocable_bits: Box<[u64]>,
    /// Packed bitset (`InstId::index()`) marking allocation sites that may
    /// escape to the host (`tainted_locs`, `escaped_objs`, or unscanned functions).
    pub(super) escaped_site_bits: Box<[u64]>,
    /// Packed bitset (`ValueId::index()`) marking SSA values whose whole-module
    /// `answer_slot` covers all reachable runtime activations (`known_sites_ignoring_unknown`).
    pub(super) known_sites_valid_bits: Box<[u64]>,
    /// Packed bitset (`ValueId::index()`) marking SSA values whose owner was scanned
    /// across all reachable runtime activations (`scanned_concrete_sites_at`, `#98`, `#99`).
    pub(super) scanned_complete_bits: Box<[u64]>,
    /// Precomputed whole-module [`ClosedDispatchIndex`] when PTA ran uncapped
    /// and whole-module (`!stats.capped && !stats.root_sliced`).
    pub(super) closed_dispatch: Option<Arc<ClosedDispatchIndex>>,
}

impl Rung2Tables {
    /// Borrow the precomputed [`SingletonSiteClassifier`] (`D5`).
    #[must_use]
    pub fn singletons(&self) -> &SingletonSiteClassifier {
        &self.singletons
    }

    /// Borrow the precomputed whole-module [`ClosedDispatchIndex`], when available.
    #[must_use]
    pub fn closed_dispatch(&self) -> Option<&Arc<ClosedDispatchIndex>> {
        self.closed_dispatch.as_ref()
    }

    fn answer_for(&self, vid: ValueId) -> ValueAnswer {
        match self
            .answer_slot
            .get(vid.index())
            .copied()
            .unwrap_or(INCOMPLETE_ANSWER_SLOT)
        {
            INCOMPLETE_ANSWER_SLOT => ValueAnswer {
                sites: AllocSiteSet::new(),
                has_unknown: true,
            },
            NON_HEAP_ANSWER_SLOT => ValueAnswer {
                sites: AllocSiteSet::new(),
                has_unknown: false,
            },
            slot => self
                .answer_entries
                .get(slot as usize)
                .cloned()
                .unwrap_or(ValueAnswer {
                    sites: AllocSiteSet::new(),
                    has_unknown: true,
                }),
        }
    }
}

impl<'m> Pta<'m> {
    /// Consume the solver after pumping, immediately releasing dead
    /// propagation, worklist, and handler tables before building [`CallGraph`]
    /// and sparse [`Rung2Tables`] components (`#78`, `#98`).
    #[expect(
        clippy::type_complexity,
        reason = "internal destructuring tuple consumed solely by PtaSession::finish"
    )]
    pub(super) fn into_solved(
        mut self,
        env_rounds: usize,
        root_sliced: bool,
        roots: Option<&[FuncId]>,
    ) -> (
        CallGraph,
        Vec<u32>,
        Vec<ValueAnswer>,
        Vec<Arc<EnvState>>,
        SingletonSiteClassifier,
        Box<[u64]>,
        Box<[u64]>,
        Box<[u64]>,
        Box<[u64]>,
        Option<Arc<ClosedDispatchIndex>>,
        PtaStats,
    ) {
        if root_sliced && !self.stats.capped {
            let scanned_funcs: DetHashSet<FuncId> = self.scanned.iter().map(|&(f, _)| f).collect();
            let mut seeded_unscanned = false;
            let mut read_named_keys: BTreeSet<(
                crate::callgraph::arkui_state::StorageChannel,
                Sym,
            )> = BTreeSet::new();
            let mut read_all_channels: BTreeSet<crate::callgraph::arkui_state::StorageChannel> =
                BTreeSet::new();
            for raw_pid in 0..self.graph.ptr_len() {
                let pid = PtrId(raw_pid as u32);
                if self.graph.out_edges_is_empty_id(pid) {
                    continue;
                }
                match self.graph.ptr(pid) {
                    Ptr::Field(ObjLoc::ArkUiStorageNamed(ch, ksym, _), Slot::ArkUiWrapperVal) => {
                        read_named_keys.insert((ch, ksym));
                    }
                    Ptr::Field(ObjLoc::ArkUiStorageAll(ch, _), Slot::ArkUiWrapperVal) => {
                        read_all_channels.insert(ch);
                    }
                    _ => {}
                }
            }
            for ch in crate::callgraph::arkui_state::StorageChannel::ALL {
                if self
                    .arkui
                    .dyn_storage_writer_funcs(ch)
                    .iter()
                    .any(|wf| !scanned_funcs.contains(wf))
                {
                    for is_rec in [false, true] {
                        self.add_fact(
                            Ptr::Field(ObjLoc::ArkUiStorageDyn(ch, is_rec), Slot::ArkUiWrapperVal),
                            Obj::Unknown,
                        );
                    }
                    seeded_unscanned = true;
                }
                if read_all_channels.contains(&ch)
                    && self
                        .arkui
                        .all_storage_writer_funcs(ch)
                        .iter()
                        .any(|wf| !scanned_funcs.contains(wf))
                {
                    for is_rec in [false, true] {
                        self.add_fact(
                            Ptr::Field(ObjLoc::ArkUiStorageAll(ch, is_rec), Slot::ArkUiWrapperVal),
                            Obj::Unknown,
                        );
                    }
                    seeded_unscanned = true;
                }
            }
            for (ch, ksym) in read_named_keys {
                if self
                    .arkui
                    .storage_writer_funcs_for_key(ch, ksym)
                    .iter()
                    .any(|wf| !scanned_funcs.contains(wf))
                {
                    for is_rec in [false, true] {
                        self.add_fact(
                            Ptr::Field(
                                ObjLoc::ArkUiStorageNamed(ch, ksym, is_rec),
                                Slot::ArkUiWrapperVal,
                            ),
                            Obj::Unknown,
                        );
                    }
                    seeded_unscanned = true;
                }
            }
            if seeded_unscanned {
                let mut finish_steps = 0usize;
                self.pump(&mut finish_steps);
            }
        }
        let object_assign_shadowed = self.object_assign_shadowed;
        let external_super_ctors = self.external_super_ctors;
        let Pta {
            module,
            links,
            base,
            config,
            env_stack_at,
            coroutines,
            static_lex_env,
            arkui,
            global_dyn_written,
            root_keep,
            slice_allow,
            func_hop,
            max_dyn_hop,
            graph: solver_graph,
            activated,
            pending_activations,
            scanned,
            handlers,
            fire_stack,
            dyn_loads_by_obj,
            buckets,
            tainted_locs,
            copied_locs,
            activation_escaped_locs,
            escaped_class_sites,
            loc_accessor_funcs,
            copy_excluded,
            own_class_members,
            class_sites,
            external_super_class_sites,
            sdk_lifecycle_super_ctors,
            this_filter,
            local_storage_locs,
            storage_link_wrappers,
            mega_storage_write_ptrs,
            mega_storage_direct_objs,
            ctor_class_activations,
            ctor_class_sites,
            class_super_sites,
            inst_classes,
            loc_accessors,
            accessor_props,
            named_loads_by_loc,
            wrapper_locs,
            proto_syms,
            value_syms,
            variadic_sinks,
            lex_writers,
            lex_captured_mutated,
            ssa_escaped_env_sites_by_kind,
            unknown_target_mutated_active,
            ctor_inst_methods,
            mut const_method_refs,
            collapsed_0cfa,
            counted_collapsed,
            distinct_call_sites_by_callee,
            recorded_calls_by_callee,
            wired,
            wired_news_by_ctor,
            call_targets,
            call_unknown,
            hop_cut_calls,
            scanned_calls,
            untainted_calls,
            tainted_calls,
            load_results,
            returns_of,
            stats: stats_engine,
            ..
        } = self;

        let pts = solver_graph.into_settled();
        drop((
            root_keep,
            slice_allow,
            func_hop,
            max_dyn_hop,
            activated,
            pending_activations,
            handlers,
            fire_stack,
            dyn_loads_by_obj,
            buckets,
            copied_locs,
            activation_escaped_locs,
            escaped_class_sites,
            loc_accessor_funcs,
            copy_excluded,
            own_class_members,
            class_sites,
            external_super_class_sites,
            sdk_lifecycle_super_ctors,
            local_storage_locs,
            storage_link_wrappers,
            ctor_class_activations,
            ctor_class_sites,
            class_super_sites,
            inst_classes,
            loc_accessors,
            accessor_props,
            named_loads_by_loc,
            wrapper_locs,
            proto_syms,
            value_syms,
            variadic_sinks,
            lex_captured_mutated,
            ssa_escaped_env_sites_by_kind,
            ctor_inst_methods,
            collapsed_0cfa,
            counted_collapsed,
            distinct_call_sites_by_callee,
            recorded_calls_by_callee,
            wired,
            wired_news_by_ctor,
            scanned_calls,
            untainted_calls,
            load_results,
            returns_of,
        ));

        let scanned_funcs: BTreeSet<FuncId> = scanned.iter().map(|&(f, _)| f).collect();
        let mut base_scanned = vec![false; module.functions.len()];
        for &(f, c) in &scanned {
            if c.is_none()
                && let Some(slot) = base_scanned.get_mut(f.index())
            {
                *slot = true;
            }
        }

        // ── Preliminary graph & recorded/base call-site partition ────────
        let mut base_call_targets: BTreeMap<InstId, BTreeSet<FuncId>> = BTreeMap::new();
        let mut rec_call_targets: BTreeMap<InstId, BTreeSet<FuncId>> = BTreeMap::new();
        let mut pta_targets: BTreeMap<InstId, BTreeSet<FuncId>> = BTreeMap::new();
        for ((call, ctx), bodies) in call_targets {
            if ctx.is_none() {
                base_call_targets
                    .entry(call)
                    .or_default()
                    .extend(bodies.iter().copied());
            } else {
                rec_call_targets
                    .entry(call)
                    .or_default()
                    .extend(bodies.iter().copied());
            }
            pta_targets.entry(call).or_default().extend(bodies);
        }
        let mut base_partial: BTreeSet<InstId> = BTreeSet::new();
        let mut rec_partial: BTreeSet<InstId> = BTreeSet::new();
        let mut pta_partial: BTreeSet<InstId> = BTreeSet::new();
        for (call, ctx) in call_unknown {
            if ctx.is_none() {
                base_partial.insert(call);
            } else {
                rec_partial.insert(call);
            }
            pta_partial.insert(call);
        }
        let mut sites: BTreeMap<InstId, CallEdge> = BTreeMap::new();
        for (iid, base_edge) in base.sites() {
            let mut targets: BTreeSet<FuncId> = BTreeSet::new();
            if let CallTargets::Resolved(ts) = &base_edge.targets {
                targets.extend(ts.iter().copied());
            }
            if let Some(ts) = pta_targets.get(&iid) {
                targets.extend(ts.iter().copied());
            }
            let edge = if targets.is_empty() {
                CallEdge {
                    caller: base_edge.caller,
                    kind: base_edge.kind,
                    edge_kind: CallEdgeKind::UnknownCallees,
                    targets: CallTargets::UnknownCallees,
                    resolution_complete: false,
                }
            } else {
                let resolution_complete = if base_edge.resolution_complete {
                    true
                } else if stats_engine.capped || hop_cut_calls.contains(&iid) {
                    false
                } else if roots.is_none() || scanned_funcs.contains(&base_edge.caller) {
                    !pta_partial.contains(&iid) && pta_targets.contains_key(&iid)
                } else {
                    false
                };
                CallEdge {
                    caller: base_edge.caller,
                    kind: base_edge.kind,
                    edge_kind: if base_edge.edge_kind == CallEdgeKind::UnknownCallees {
                        CallEdgeKind::ResolvedValueFlow
                    } else {
                        base_edge.edge_kind
                    },
                    targets: CallTargets::Resolved(targets.into_iter().collect()),
                    resolution_complete,
                }
            };
            sites.insert(iid, edge);
        }
        drop(pta_targets);

        let mut graph = CallGraph::from_edges(sites);

        // ── Externally-invocable classification & Sparse Value answers ───
        let recorded_funcs: BTreeSet<FuncId> = scanned
            .iter()
            .filter_map(|&(f, c)| (!c.is_none()).then_some(f))
            .collect();
        let (externally_invocable, may_run_unrecorded, value_owner, escaped_site_bits) =
            compute_externally_invocable(
                module,
                links,
                &pts,
                &tainted_locs,
                &scanned,
                &scanned_funcs,
                &base_scanned,
                &tainted_calls,
                &base_partial,
                &rec_partial,
                &rec_call_targets,
                &hop_cut_calls,
                stats_engine.capped,
                &graph,
                &recorded_funcs,
                roots,
                config.harness_func,
                object_assign_shadowed,
                &external_super_ctors,
                &arkui,
                &this_filter,
                &mega_storage_write_ptrs,
                &mega_storage_direct_objs,
                &mut const_method_refs,
            );
        drop((
            tainted_locs,
            tainted_calls,
            pta_partial,
            this_filter,
            mega_storage_write_ptrs,
            mega_storage_direct_objs,
            const_method_refs,
        ));

        let n_funcs = module.functions.len();
        let mut externally_invocable_bits = vec![0u64; n_funcs.div_ceil(64)].into_boxed_slice();
        for fi in 0..n_funcs {
            let fid = FuncId::new(fi as u32);
            let is_ext = stats_engine.capped
                || root_sliced
                || !scanned_funcs.contains(&fid)
                || externally_invocable.get(fi).copied().unwrap_or(true);
            if is_ext {
                externally_invocable_bits[fi >> 6] |= 1u64 << (fi & 63);
            }
        }

        // Rebuild `graph` stripping unreachable `ctx = None` artifacts on callers
        // that provably execute ONLY through recorded `ctx != None` edges
        // (`!externally_invocable[caller]`, matching `flush_group` below).
        if !stats_engine.capped {
            let mut refined_sites: BTreeMap<InstId, CallEdge> = BTreeMap::new();
            for (iid, base_edge) in base.sites() {
                let retain_base = externally_invocable
                    .get(base_edge.caller.index())
                    .copied()
                    .unwrap_or(true);
                let mut targets: BTreeSet<FuncId> = BTreeSet::new();
                if let CallTargets::Resolved(ts) = &base_edge.targets {
                    targets.extend(ts.iter().copied());
                }
                if retain_base && let Some(ts) = base_call_targets.get(&iid) {
                    targets.extend(ts.iter().copied());
                }
                if let Some(ts) = rec_call_targets.get(&iid) {
                    targets.extend(ts.iter().copied());
                }
                let edge = if targets.is_empty() {
                    CallEdge {
                        caller: base_edge.caller,
                        kind: base_edge.kind,
                        edge_kind: CallEdgeKind::UnknownCallees,
                        targets: CallTargets::UnknownCallees,
                        resolution_complete: false,
                    }
                } else {
                    let resolution_complete = if base_edge.resolution_complete {
                        true
                    } else if hop_cut_calls.contains(&iid) {
                        false
                    } else if !retain_base {
                        !rec_partial.contains(&iid) && rec_call_targets.contains_key(&iid)
                    } else if roots.is_none() || scanned_funcs.contains(&base_edge.caller) {
                        let caller_base_ok = base_scanned
                            .get(base_edge.caller.index())
                            .copied()
                            .unwrap_or(false)
                            || !may_run_unrecorded
                                .get(base_edge.caller.index())
                                .copied()
                                .unwrap_or(true);
                        caller_base_ok
                            && !base_partial.contains(&iid)
                            && !rec_partial.contains(&iid)
                            && (base_call_targets.contains_key(&iid)
                                || rec_call_targets.contains_key(&iid))
                    } else {
                        false
                    };
                    CallEdge {
                        caller: base_edge.caller,
                        kind: base_edge.kind,
                        edge_kind: if base_edge.edge_kind == CallEdgeKind::UnknownCallees {
                            CallEdgeKind::ResolvedValueFlow
                        } else {
                            base_edge.edge_kind
                        },
                        targets: CallTargets::Resolved(targets.into_iter().collect()),
                        resolution_complete,
                    }
                };
                refined_sites.insert(iid, edge);
            }
            graph = CallGraph::from_edges(refined_sites);
        }
        drop((
            base_call_targets,
            rec_call_targets,
            base_partial,
            rec_partial,
            hop_cut_calls,
        ));

        // Any non-base-complete call edge inside a caller that may run outside
        // recorded call sites (`may_run_unrecorded[caller]`) while its
        // `PackedCtx::NONE` activation was never scanned (`!base_scanned[caller]`)
        // cannot be `resolution_complete`, because those unrecorded invocations
        // were never scanned (`#104` P3-ANA-1).
        graph.mark_edges_incomplete_where(|iid, edge| {
            let base_complete = base.edge_at(iid).is_some_and(|be| be.resolution_complete);
            !base_complete
                && may_run_unrecorded
                    .get(edge.caller.index())
                    .copied()
                    .unwrap_or(true)
                && !base_scanned
                    .get(edge.caller.index())
                    .copied()
                    .unwrap_or(false)
        });

        let mut answer_slot = vec![INCOMPLETE_ANSWER_SLOT; module.values.len()];
        for (v, slot) in answer_slot.iter_mut().enumerate() {
            if matches!(
                module.value(ValueId::new(v as u32)).map(|val| val.def),
                Some(ValueDef::Const(_))
            ) {
                *slot = NON_HEAP_ANSWER_SLOT;
            }
        }
        let mut answer_entries: Vec<ValueAnswer> = Vec::new();

        // Single linear group-by scan over contiguous `Ptr::Local(vid, ctx)`
        // keys at the front of `pts` (zero intermediate `acc` map).
        let mut cur_vid: Option<ValueId> = None;
        let mut base_sites: Vec<InstId> = Vec::new();
        let mut rec_sites: Vec<InstId> = Vec::new();
        let mut base_unknown = false;
        let mut rec_unknown = false;
        let mut base_nonempty = false;
        let mut rec_nonempty = false;
        let mut has_recorded = false;

        let flush_group = |vid: ValueId,
                           base_sites: &mut Vec<InstId>,
                           rec_sites: &mut Vec<InstId>,
                           base_unknown: bool,
                           rec_unknown: bool,
                           base_nonempty: bool,
                           rec_nonempty: bool,
                           has_recorded: bool,
                           answer_slot: &mut [u32],
                           answer_entries: &mut Vec<ValueAnswer>| {
            if !matches!(
                module.value(vid).map(|val| val.def),
                Some(ValueDef::Param(_) | ValueDef::Inst(_))
            ) {
                base_sites.clear();
                rec_sites.clear();
                return;
            }
            let owner_fid = value_owner.get(vid.index()).copied().flatten();
            let retain_base = owner_fid.is_none_or(|fid| {
                externally_invocable
                    .get(fid.index())
                    .copied()
                    .unwrap_or(true)
            });
            let ans = if has_recorded && !retain_base {
                rec_sites.sort_unstable();
                rec_sites.dedup();
                ValueAnswer {
                    sites: AllocSiteSet::from_sorted_unique(rec_sites),
                    has_unknown: rec_unknown || !rec_nonempty,
                }
            } else {
                let unscanned_base = retain_base
                    && owner_fid.is_some_and(|fid| {
                        !base_scanned.get(fid.index()).copied().unwrap_or(false)
                    });
                base_sites.extend_from_slice(rec_sites);
                base_sites.sort_unstable();
                base_sites.dedup();
                ValueAnswer {
                    sites: AllocSiteSet::from_sorted_unique(base_sites),
                    has_unknown: unscanned_base
                        || base_unknown
                        || rec_unknown
                        || !(base_nonempty || rec_nonempty),
                }
            };
            set_value_answer(answer_slot, answer_entries, vid, ans);
            base_sites.clear();
            rec_sites.clear();
        };

        let mut local_keys: Vec<(ValueId, PackedCtx, PtrId)> = Vec::new();
        for raw_pid in 0..pts.ptr_len() {
            let pid = PtrId(raw_pid as u32);
            if !pts.is_empty_id(pid)
                && let Ptr::Local(vid, ctx) = pts.ptr(pid)
            {
                local_keys.push((vid, ctx, pid));
            }
        }
        local_keys.sort_unstable_by_key(|&(v, c, _)| (v, c));

        let mut mega_canary_vids: DetHashSet<usize> = DetHashSet::default();
        let is_mega_canary_obj = |o: &Obj| -> bool {
            matches!(
                o,
                Obj::Proto(
                    ObjLoc::ArkUiStorageAll(_, _)
                        | ObjLoc::ArkUiStorageAllDeep(_)
                        | ObjLoc::ArkUiStorageDyn(_, _)
                        | ObjLoc::ArkUiStorageDynDeep(_)
                )
            )
        };
        let mut base_has_mega_canary = false;
        let mut rec_has_mega_canary = false;

        for (vid, ctx, pid) in local_keys {
            if let Some(prev) = cur_vid
                && prev != vid
            {
                let retain_prev_base = value_owner
                    .get(prev.index())
                    .copied()
                    .flatten()
                    .and_then(|f| externally_invocable.get(f.index()).copied())
                    .unwrap_or(true);
                if rec_has_mega_canary || (retain_prev_base && base_has_mega_canary) {
                    mega_canary_vids.insert(prev.index());
                }
                flush_group(
                    prev,
                    &mut base_sites,
                    &mut rec_sites,
                    base_unknown,
                    rec_unknown,
                    base_nonempty,
                    rec_nonempty,
                    has_recorded,
                    &mut answer_slot,
                    &mut answer_entries,
                );
                base_unknown = false;
                rec_unknown = false;
                base_nonempty = false;
                rec_nonempty = false;
                has_recorded = false;
                base_has_mega_canary = false;
                rec_has_mega_canary = false;
            }
            cur_vid = Some(vid);
            if ctx.is_none() {
                pts.for_each_obj_id(pid, |o| {
                    base_nonempty = true;
                    if is_mega_canary_obj(&o) {
                        base_has_mega_canary = true;
                    }
                    match o {
                        Obj::Unknown | Obj::GlobalThis | Obj::Proto(_) => base_unknown = true,
                        Obj::Site {
                            site, keyed: true, ..
                        } => base_sites.push(site),
                        Obj::Site { keyed: false, .. } => base_unknown = true,
                    }
                });
            } else {
                has_recorded = true;
                pts.for_each_obj_id(pid, |o| {
                    rec_nonempty = true;
                    if is_mega_canary_obj(&o) {
                        rec_has_mega_canary = true;
                    }
                    match o {
                        Obj::Unknown | Obj::GlobalThis | Obj::Proto(_) => rec_unknown = true,
                        Obj::Site {
                            site, keyed: true, ..
                        } => rec_sites.push(site),
                        Obj::Site { keyed: false, .. } => rec_unknown = true,
                    }
                });
            }
        }
        if let Some(last) = cur_vid {
            let retain_last_base = value_owner
                .get(last.index())
                .copied()
                .flatten()
                .and_then(|f| externally_invocable.get(f.index()).copied())
                .unwrap_or(true);
            if rec_has_mega_canary || (retain_last_base && base_has_mega_canary) {
                mega_canary_vids.insert(last.index());
            }
            flush_group(
                last,
                &mut base_sites,
                &mut rec_sites,
                base_unknown,
                rec_unknown,
                base_nonempty,
                rec_nonempty,
                has_recorded,
                &mut answer_slot,
                &mut answer_entries,
            );
        }

        let lex_funcs: Vec<FuncId> = if roots.is_some() {
            scanned_funcs.iter().copied().collect()
        } else {
            (0..module.functions.len())
                .map(|fi| FuncId::new(fi as u32))
                .collect()
        };
        let mut lex_sites_buf: Vec<InstId> = Vec::new();
        for func in lex_funcs {
            let Some(f) = module.func(func) else {
                continue;
            };
            for &b in &f.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    if let Op::GetLexVar {
                        level, slot, kind, ..
                    } = &inst.op
                        && let Some(res_vid) = inst.result
                        && let Some(env_state) = env_stack_at.get(iid.index())
                        && let Some(chain) = env_state.chain(*kind)
                        && let Some(entry) = chain.at_level(*level)
                        && !entry.unknown
                        && !entry.sites.is_empty()
                    {
                        lex_sites_buf.clear();
                        let mut has_unknown = false;
                        let mut nonempty = false;
                        let mut lex_has_mega_canary = false;
                        for &env_site in &entry.sites {
                            if unknown_target_mutated_active.contains(&(env_site, *slot)) {
                                has_unknown = true;
                                pts.for_each_obj(Ptr::LexVarAll(env_site, *slot), |o| {
                                    nonempty = true;
                                    if is_mega_canary_obj(&o) {
                                        lex_has_mega_canary = true;
                                    }
                                    match o {
                                        Obj::Unknown | Obj::GlobalThis | Obj::Proto(_) => {
                                            has_unknown = true;
                                        }
                                        Obj::Site {
                                            site, keyed: true, ..
                                        } => lex_sites_buf.push(site),
                                        Obj::Site { keyed: false, .. } => {
                                            has_unknown = true;
                                        }
                                    }
                                });
                            }
                            if let Some(writers) = lex_writers.get(&(env_site, *slot)) {
                                for &writer_fn in writers {
                                    let w_has_rec = recorded_funcs.contains(&writer_fn);
                                    let w_unrec = may_run_unrecorded
                                        .get(writer_fn.index())
                                        .copied()
                                        .unwrap_or(true);
                                    if w_has_rec {
                                        pts.for_each_obj(
                                            Ptr::LexVar(env_site, writer_fn, *slot, true),
                                            |o| {
                                                nonempty = true;
                                                if is_mega_canary_obj(&o) {
                                                    lex_has_mega_canary = true;
                                                }
                                                match o {
                                                    Obj::Unknown
                                                    | Obj::GlobalThis
                                                    | Obj::Proto(_) => {
                                                        has_unknown = true;
                                                    }
                                                    Obj::Site {
                                                        site, keyed: true, ..
                                                    } => lex_sites_buf.push(site),
                                                    Obj::Site { keyed: false, .. } => {
                                                        has_unknown = true;
                                                    }
                                                }
                                            },
                                        );
                                    }
                                    // Include `ctx == None` writes iff `writer_fn` may
                                    // genuinely execute outside recorded call sites (or
                                    // when querying inside an uncalled `writer_fn` itself).
                                    if w_unrec || (!w_has_rec && writer_fn == func) {
                                        if !base_scanned
                                            .get(writer_fn.index())
                                            .copied()
                                            .unwrap_or(false)
                                        {
                                            has_unknown = true;
                                        }
                                        pts.for_each_obj(
                                            Ptr::LexVar(env_site, writer_fn, *slot, false),
                                            |o| {
                                                nonempty = true;
                                                if is_mega_canary_obj(&o) {
                                                    lex_has_mega_canary = true;
                                                }
                                                match o {
                                                    Obj::Unknown
                                                    | Obj::GlobalThis
                                                    | Obj::Proto(_) => {
                                                        has_unknown = true;
                                                    }
                                                    Obj::Site {
                                                        site, keyed: true, ..
                                                    } => lex_sites_buf.push(site),
                                                    Obj::Site { keyed: false, .. } => {
                                                        has_unknown = true;
                                                    }
                                                }
                                            },
                                        );
                                    }
                                }
                            }
                        }
                        if lex_has_mega_canary {
                            mega_canary_vids.insert(res_vid.index());
                        }
                        lex_sites_buf.sort_unstable();
                        lex_sites_buf.dedup();
                        let ans = ValueAnswer {
                            sites: AllocSiteSet::from_sorted_unique(&lex_sites_buf),
                            has_unknown: has_unknown || !nonempty,
                        };
                        set_value_answer(&mut answer_slot, &mut answer_entries, res_vid, ans);
                    }
                }
            }
        }
        drop((pts, scanned, lex_writers, unknown_target_mutated_active));

        let n_vals = module.values.len();
        let val_words = n_vals.div_ceil(64);
        let mut known_sites_valid_bits = vec![0u64; val_words].into_boxed_slice();
        let mut scanned_complete_bits = vec![0u64; val_words].into_boxed_slice();
        if !stats_engine.capped && !root_sliced {
            for vi in 0..n_vals {
                let is_const = matches!(
                    module.value(ValueId::new(vi as u32)).map(|val| val.def),
                    Some(ValueDef::Const(_))
                );
                let scanned_complete = is_const
                    || value_owner.get(vi).copied().flatten().is_some_and(|fid| {
                        let fi = fid.index();
                        scanned_funcs.contains(&fid)
                            && (!externally_invocable.get(fi).copied().unwrap_or(true)
                                || base_scanned.get(fi).copied().unwrap_or(false))
                    });
                if scanned_complete {
                    let word = vi >> 6;
                    let mask = 1u64 << (vi & 63);
                    scanned_complete_bits[word] |= mask;
                    if !mega_canary_vids.contains(&vi) {
                        known_sites_valid_bits[word] |= mask;
                    }
                }
            }
        }
        drop((
            mega_canary_vids,
            value_owner,
            externally_invocable,
            may_run_unrecorded,
            base_scanned,
        ));

        // Whole-module closed-dispatch refinement (`#97`): upgrades sealed class
        // & ArkUI reactive `ViewPU` method calls (including uncalled methods like
        // `onActive()`) before computing `singletons`.
        let closed_dispatch = if !stats_engine.capped && !root_sliced {
            let raw_oracle = RawAnswersOracle {
                module,
                answer_slot: &answer_slot,
                answer_entries: &answer_entries,
                escaped_site_bits: &escaped_site_bits,
                known_sites_valid_bits: &known_sites_valid_bits,
            };
            let closed = Arc::new(ClosedDispatchIndex::build_with_arkui(
                module,
                links,
                &static_lex_env,
                &coroutines,
                &arkui,
                &graph,
                &raw_oracle,
                config.harness_func,
                global_dyn_written,
            ));
            graph = CallGraph::refine_with_closed_dispatch(module, links, &graph, &closed);
            Some(closed)
        } else {
            None
        };
        drop((coroutines, static_lex_env, arkui));

        let singletons =
            SingletonSiteClassifier::build_with_links(module, links, &graph, config.harness_func);

        let stats = PtaStats {
            env_rounds,
            root_sliced,
            ..stats_engine
        };
        (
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
        )
    }
}

struct RawAnswersOracle<'a> {
    module: &'a Module,
    answer_slot: &'a [u32],
    answer_entries: &'a [ValueAnswer],
    escaped_site_bits: &'a [u64],
    known_sites_valid_bits: &'a [u64],
}

impl RawAnswersOracle<'_> {
    fn raw_answer(&self, vid: ValueId) -> Option<&ValueAnswer> {
        let slot = self.answer_slot.get(vid.index()).copied()?;
        if slot >= NON_HEAP_ANSWER_SLOT {
            return None;
        }
        self.answer_entries.get(slot as usize)
    }
}

impl ClosedDispatchOracle for RawAnswersOracle<'_> {
    fn precise_sites_at(&self, value: ValueId, _at: InstId) -> Option<AllocSiteSet> {
        let ans = self.raw_answer(value)?;
        if ans.has_unknown || ans.sites.is_empty() || value_has_local_phi(self.module, value) {
            return None;
        }
        Some(ans.sites.clone())
    }

    fn may_sites_at(&self, value: ValueId, _at: InstId) -> Option<AllocSiteSet> {
        let slot = self
            .answer_slot
            .get(value.index())
            .copied()
            .unwrap_or(INCOMPLETE_ANSWER_SLOT);
        match slot {
            INCOMPLETE_ANSWER_SLOT => None,
            NON_HEAP_ANSWER_SLOT => Some(AllocSiteSet::new()),
            idx => {
                let ans = self.answer_entries.get(idx as usize)?;
                (!ans.has_unknown).then(|| ans.sites.clone())
            }
        }
    }

    fn site_may_escape_to_host(&self, site: InstId) -> Option<bool> {
        let idx = site.index();
        if idx >= self.module.insts.len() {
            return Some(true);
        }
        Some(
            self.escaped_site_bits
                .get(idx >> 6)
                .is_none_or(|&w| ((w >> (idx & 63)) & 1) != 0),
        )
    }

    fn known_sites_ignoring_unknown(&self, value: ValueId, _at: InstId) -> Option<AllocSiteSet> {
        let root = crate::dataflow::heap::peel_movs(self.module, value);
        let idx = root.index();
        let is_valid = self
            .known_sites_valid_bits
            .get(idx >> 6)
            .is_some_and(|&w| ((w >> (idx & 63)) & 1) != 0);
        if !is_valid {
            return None;
        }
        match self
            .answer_slot
            .get(idx)
            .copied()
            .unwrap_or(INCOMPLETE_ANSWER_SLOT)
        {
            INCOMPLETE_ANSWER_SLOT | NON_HEAP_ANSWER_SLOT => Some(AllocSiteSet::new()),
            slot => self
                .answer_entries
                .get(slot as usize)
                .map(|ans| ans.sites.clone()),
        }
    }
}

/// Classify:
/// 1. `ext[fi]`: whether SSA values inside `fi` must retain base (`ctx = None`)
///    points-to facts (`may_run_unrecorded[fi] || !recorded_funcs.contains(&fid)`),
/// 2. `may_run_unrecorded[fi]`: whether `fi` can actually execute at runtime
///    outside recorded internal `ctx = Some(call)` edges (used to check
///    writer/reader lexical activation compatibility without phantom dead-closure
///    pollution, `#94`), and
/// 3. `value_owner`: dense `ValueId -> Option<FuncId>` ownership table.
type ExternallyInvocableOut = (Vec<bool>, Vec<bool>, Vec<Option<FuncId>>, Box<[u64]>);

#[allow(
    clippy::too_many_arguments,
    reason = "post-solve escape classification borrows destructured PTA tables without cloning"
)]
fn compute_externally_invocable(
    module: &Module,
    links: &ModuleLinkTable,
    pts: &SettledPts,
    tainted_locs: &DetHashSet<ObjLoc>,
    scanned: &BTreeSet<(FuncId, PackedCtx)>,
    scanned_funcs: &BTreeSet<FuncId>,
    base_scanned: &[bool],
    tainted_calls: &BTreeSet<(InstId, PackedCtx)>,
    base_partial: &BTreeSet<InstId>,
    rec_partial: &BTreeSet<InstId>,
    rec_call_targets: &BTreeMap<InstId, BTreeSet<FuncId>>,
    hop_cut_calls: &BTreeSet<InstId>,
    stats_capped: bool,
    graph: &CallGraph,
    recorded_funcs: &BTreeSet<FuncId>,
    roots: Option<&[FuncId]>,
    explicit_harness: Option<FuncId>,
    object_assign_shadowed: bool,
    external_super_ctors: &DetHashSet<FuncId>,
    arkui: &ArkUiPropertyIndex,
    this_filter: &ThisFilterIndex,
    mega_storage_write_ptrs: &[Vec<Ptr>; 4],
    mega_storage_direct_objs: &[Vec<Obj>; 4],
    const_method_refs: &mut ConstMethodRefMemo,
) -> ExternallyInvocableOut {
    let n_funcs = module.functions.len();
    let mut unrec = vec![false; n_funcs];
    let mut value_owner = vec![None; module.values.len()];
    let mut has_harness = false;
    let mut has_harness_components = false;
    let mut has_named_main = false;

    for (fi, fd) in module.functions.iter().enumerate() {
        let fid = FuncId::new(fi as u32);
        let is_this_harness = is_harness_func(module, fid, explicit_harness);
        if is_this_harness {
            has_harness = true;
            unrec[fi] = true;
        }
        if crate::module_link::is_singleton_init_func(module, fd) {
            has_named_main = true;
        }
        for &p in &fd.params {
            if let Some(slot) = value_owner.get_mut(p.index()) {
                *slot = Some(fid);
            }
        }
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                if let Some(inst) = module.inst(iid) {
                    if is_this_harness
                        && matches!(
                            inst.op,
                            Op::Call {
                                kind: erek_ir::CallKind::New | erek_ir::CallKind::NewSpread,
                                ..
                            }
                        )
                    {
                        has_harness_components = true;
                    }
                    if let Some(r) = inst.result
                        && let Some(slot) = value_owner.get_mut(r.index())
                    {
                        *slot = Some(fid);
                    }
                }
            }
        }
    }

    if !has_harness {
        for &init_fid in links.init_order() {
            if let Some(slot) = unrec.get_mut(init_fid.index()) {
                *slot = true;
            }
        }
        for (fi, fd) in module.functions.iter().enumerate() {
            if crate::module_link::is_singleton_init_func(module, fd) {
                unrec[fi] = true;
            }
        }
        if let Some(root_funcs) = roots {
            for &rf in root_funcs {
                if let Some(slot) = unrec.get_mut(rf.index()) {
                    *slot = true;
                }
            }
        }
        for comp in crate::ohos_lifecycle::discover_components(module, links, None) {
            if let Some(slot) = unrec.get_mut(comp.ctor.index()) {
                *slot = true;
            }
            for fids in comp.methods.values() {
                for &mfid in fids {
                    if let Some(slot) = unrec.get_mut(mfid.index()) {
                        *slot = true;
                    }
                }
            }
        }
        // Synthetic unit-test modules with no `func_main_0`: treat 0-caller
        // non-captured top-level functions as external entry points.
        if !has_named_main && roots.is_none() {
            for (fi, fd) in module.functions.iter().enumerate() {
                let fid = FuncId::new(fi as u32);
                if !fd.is_external
                    && !fd.blocks.is_empty()
                    && graph.callers_of(fid).is_empty()
                    && !recorded_funcs.contains(&fid)
                {
                    unrec[fi] = true;
                }
            }
        }
    }

    // Any function targeted by a non-contextual / unresolved / unscanned /
    // budget-capped / hop-cut call edge (`CallEdge::resolution_complete` stays
    // `true` on syntactically closed base edges even when PTA caps or hop-cuts,
    // while `unrec` must remain conservative whenever PTA did not finish or
    // skipped wiring `call_iid`).
    for (call_iid, edge) in graph.sites() {
        if let CallTargets::Resolved(targets) = &edge.targets {
            let caller_scanned = scanned_funcs.contains(&edge.caller);
            if !stats_capped && roots.is_none() && !caller_scanned {
                continue;
            }
            let caller_recorded = recorded_funcs.contains(&edge.caller);
            let rec_incomplete = caller_recorded
                && !edge.resolution_complete
                && (rec_partial.contains(&call_iid) || !rec_call_targets.contains_key(&call_iid));
            let unrec_caller_incomplete = !caller_recorded && !edge.resolution_complete;
            if stats_capped
                || !caller_scanned
                || hop_cut_calls.contains(&call_iid)
                || rec_incomplete
                || unrec_caller_incomplete
            {
                for &t in targets {
                    let protected = !stats_capped
                        && roots.is_none()
                        && caller_scanned
                        && !hop_cut_calls.contains(&call_iid)
                        && !rec_partial.contains(&call_iid)
                        && this_filter.is_protected_from_unrecorded_this_dispatch(
                            module,
                            edge.caller,
                            call_iid,
                            t,
                        );
                    if !protected && let Some(slot) = unrec.get_mut(t.index()) {
                        *slot = true;
                    }
                }
            }
        }
    }

    // Index object fields `ObjLoc -> Vec<Ptr::Field>` once so transitive
    // heap escape runs in linear time over `pts` in deterministic `PtrId` order (`N20`).
    let mut fields_by_obj: DetHashMap<ObjLoc, Vec<Ptr>> = DetHashMap::default();
    let mut storage_field_ptrs: [[Vec<Ptr>; 2]; 2] =
        std::array::from_fn(|_| [Vec::new(), Vec::new()]);
    let mut escaped_objs: DetHashSet<Obj> = DetHashSet::default();
    let mut obj_queue: VecDeque<Obj> = VecDeque::new();
    let enqueue_ptr =
        |p: Ptr, pts: &SettledPts, escaped: &mut DetHashSet<Obj>, q: &mut VecDeque<Obj>| {
            pts.for_each_obj(p, |o| {
                if escaped.insert(o) {
                    q.push_back(o);
                }
            });
        };

    let seal_internal_esm_exports =
        has_harness && has_harness_components && roots.is_none() && links.has_multi_record_esm();

    for raw_pid in 0..pts.ptr_len() {
        let pid = PtrId(raw_pid as u32);
        if pts.is_empty_id(pid) {
            continue;
        }
        let p = pts.ptr(pid);
        match p {
            Ptr::Field(loc, _) => {
                fields_by_obj.entry(loc).or_default().push(p);
                if let ObjLoc::ArkUiStorageNamed(ch, _, is_rec)
                | ObjLoc::ArkUiStorageDyn(ch, is_rec) = loc
                {
                    storage_field_ptrs[ch.idx()][usize::from(is_rec)].push(p);
                }
                if roots.is_some()
                    && matches!(
                        loc,
                        ObjLoc::ArkUiProvide(_, _)
                            | ObjLoc::ArkUiStorageNamed(_, _, _)
                            | ObjLoc::ArkUiStorageDyn(_, _)
                            | ObjLoc::ArkUiStorageDynDeep(_)
                            | ObjLoc::ArkUiStorageAll(_, _)
                            | ObjLoc::ArkUiStorageAllDeep(_)
                    )
                {
                    pts.for_each_obj_id(pid, |o| {
                        if escaped_objs.insert(o) {
                            obj_queue.push_back(o);
                        }
                    });
                }
            }
            Ptr::Global(_) | Ptr::GlobalDynamic | Ptr::UnknownLexVar(_, _, _) => {
                pts.for_each_obj_id(pid, |o| {
                    if escaped_objs.insert(o) {
                        obj_queue.push_back(o);
                    }
                });
            }
            Ptr::ModuleVar(cid, slot)
                if !seal_internal_esm_exports
                    || links.is_module_slot_dynamically_imported(ModuleSlotRef {
                        class_id: cid,
                        slot,
                    }) =>
            {
                pts.for_each_obj_id(pid, |o| {
                    if escaped_objs.insert(o) {
                        obj_queue.push_back(o);
                    }
                });
            }
            _ => {}
        }
    }

    if roots.is_some() {
        for gi in 0..4 {
            for &vp in &mega_storage_write_ptrs[gi] {
                enqueue_ptr(vp, pts, &mut escaped_objs, &mut obj_queue);
            }
            for &dobj in &mega_storage_direct_objs[gi] {
                if escaped_objs.insert(dobj) {
                    obj_queue.push_back(dobj);
                }
            }
        }
    }

    for &loc in tainted_locs {
        if let Some(fptrs) = fields_by_obj.get(&loc) {
            for &fp in fptrs {
                enqueue_ptr(fp, pts, &mut escaped_objs, &mut obj_queue);
            }
        }
    }

    // Arguments / `this` escaping into incomplete / external calls.
    for &(call, caller_ctx) in tainted_calls {
        if let Some(Op::Call { this, args, .. }) = module.inst(call).map(|i| &i.op) {
            if let Some(t) = this {
                enqueue_ptr(
                    Ptr::Local(*t, caller_ctx),
                    pts,
                    &mut escaped_objs,
                    &mut obj_queue,
                );
            }
            for &a in args {
                enqueue_ptr(
                    Ptr::Local(a, caller_ctx),
                    pts,
                    &mut escaped_objs,
                    &mut obj_queue,
                );
            }
        }
    }

    // Pre-collect scanned contexts per function for return/yield escape seeding.
    let mut ctxs_by_func: Vec<Vec<PackedCtx>> = vec![Vec::new(); n_funcs];
    for &(f, c) in scanned {
        if let Some(list) = ctxs_by_func.get_mut(f.index()) {
            list.push(c);
        }
    }

    let mut unrec_queue: VecDeque<usize> = (0..n_funcs).filter(|&fi| unrec[fi]).collect();
    let mark_unrec = |idx: usize, unrec: &mut [bool], q: &mut VecDeque<usize>| {
        if let Some(slot) = unrec.get_mut(idx)
            && !*slot
        {
            *slot = true;
            q.push_back(idx);
        }
    };

    let scan_activation_escapes =
        |func: FuncId,
         ctx: PackedCtx,
         const_method_refs: &mut ConstMethodRefMemo,
         unrec: &mut [bool],
         unrec_queue: &mut VecDeque<usize>,
         escaped_objs: &mut DetHashSet<Obj>,
         obj_queue: &mut VecDeque<Obj>| {
            let Some(fd) = module.func(func) else {
                return;
            };
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::StoreProp { object, value, .. }
                        | Op::StoreOwnPropName { object, value, .. }
                        | Op::StorePropIdx { object, value, .. }
                        | Op::StoreOwnPropIdx { object, value, .. }
                        | Op::StorePropDyn { object, value, .. }
                        | Op::StoreOwnPropDyn { object, value, .. }
                        | Op::StoreSuper {
                            this_value: object,
                            value,
                            ..
                        }
                        | Op::StorePrivate {
                            obj: object, value, ..
                        }
                        | Op::DefinePrivate {
                            obj: object, value, ..
                        }
                        | Op::DefineMethod {
                            object,
                            func: value,
                            ..
                        }
                        | Op::CopyDataProps {
                            dst: object,
                            src: value,
                        } => {
                            if pts.contains_unknown_or_global(Ptr::Local(*object, ctx)) {
                                enqueue_ptr(Ptr::Local(*value, ctx), pts, escaped_objs, obj_queue);
                            }
                        }
                        Op::Call {
                            callee, args, kind, ..
                        } => {
                            if !object_assign_shadowed
                                && matches!(
                                    kind,
                                    erek_ir::CallKind::Direct | erek_ir::CallKind::Dynamic
                                )
                                && is_object_assign_callee(module, *callee)
                            {
                                if let Some(&dst) = args.first()
                                    && pts.contains_unknown_or_global(Ptr::Local(dst, ctx))
                                {
                                    for &src in &args[1..] {
                                        enqueue_ptr(
                                            Ptr::Local(src, ctx),
                                            pts,
                                            escaped_objs,
                                            obj_queue,
                                        );
                                    }
                                }
                            } else if is_super_call_kind(*kind)
                                && external_super_ctors.contains(&func)
                                && *kind != erek_ir::CallKind::SuperForwardAllArgs
                            {
                                for &a in args {
                                    enqueue_ptr(Ptr::Local(a, ctx), pts, escaped_objs, obj_queue);
                                }
                            }
                        }
                        Op::DefineGetterSetterByValue {
                            obj,
                            getter,
                            setter,
                            ..
                        } => {
                            let sealed_cls_attach = arkui.is_sealed_accessor_attach(iid)
                                && !pts.contains_unknown_or_global(Ptr::Local(*obj, ctx));
                            if !sealed_cls_attach {
                                for &v in [getter, setter] {
                                    enqueue_ptr(Ptr::Local(v, ctx), pts, escaped_objs, obj_queue);
                                    if let Some(body) = callable_body(module, v) {
                                        mark_unrec(body.index(), unrec, unrec_queue);
                                    }
                                }
                            }
                        }
                        Op::DefineClass(cls) | Op::DefineSendableClass(cls) => {
                            for &mfid in const_method_refs.get(module, cls.members) {
                                if module.func(mfid).is_some_and(|mfd| {
                                    matches!(
                                        mfd.kind,
                                        erek_ir::FunctionKind::Getter
                                            | erek_ir::FunctionKind::Setter
                                    )
                                }) && arkui
                                    .bridges_of_class(iid)
                                    .iter()
                                    .all(|b| b.getter != mfid && b.setter != Some(mfid))
                                {
                                    mark_unrec(mfid.index(), unrec, unrec_queue);
                                }
                            }
                        }
                        Op::Throw { value }
                        | Op::NotifyConcurrentResult { value }
                        | Op::SuspendGenerator { value, .. }
                        | Op::CreateIterResultObj { value, .. }
                        | Op::Await { value }
                        | Op::AwaitUncaught { value, .. }
                        | Op::AsyncResolve { value, .. }
                        | Op::AsyncReject { value, .. }
                        | Op::AsyncGeneratorResolve { value, .. }
                        | Op::AsyncGeneratorReject { value, .. } => {
                            enqueue_ptr(Ptr::Local(*value, ctx), pts, escaped_objs, obj_queue);
                        }
                        _ => {}
                    }
                }
            }
        };

    // Property/private stores onto `Obj::Unknown`, getter/setter attachments,
    // and generator / async / throw escapes (`#94`): skip unreachable
    // `(func, PackedCtx::NONE)` scans on purely internal functions unless/until
    // `func` enters `unrec`.
    let mut scanned_escape_acts: DetHashSet<(FuncId, PackedCtx)> = DetHashSet::default();
    for &(func, ctx) in scanned {
        if ctx.is_none() && recorded_funcs.contains(&func) && !unrec[func.index()] {
            continue;
        }
        scanned_escape_acts.insert((func, ctx));
        scan_activation_escapes(
            func,
            ctx,
            const_method_refs,
            &mut unrec,
            &mut unrec_queue,
            &mut escaped_objs,
            &mut obj_queue,
        );
    }

    // Fixed point over escaped objects and values returned by `unrec[fid]`
    // functions, driven by an explicit `unrec_queue` (`O(n_funcs + |Insts| + |EscapedObjs|)`
    // instead of rescanning `0..n_funcs` inside `loop`; `#104` P3-ANA-3).
    loop {
        while let Some(fi) = unrec_queue.pop_front() {
            let fid = FuncId::new(fi as u32);
            if scanned.contains(&(fid, PackedCtx::NONE))
                && scanned_escape_acts.insert((fid, PackedCtx::NONE))
            {
                scan_activation_escapes(
                    fid,
                    PackedCtx::NONE,
                    const_method_refs,
                    &mut unrec,
                    &mut unrec_queue,
                    &mut escaped_objs,
                    &mut obj_queue,
                );
            }
            let caller_base_unscanned = !base_scanned.get(fi).copied().unwrap_or(false);
            if let Some(fd) = module.func(fid) {
                for &b in &fd.blocks {
                    let Some(bb) = module.block(b) else { continue };
                    for &iid in &bb.insts {
                        if let Some(Op::Return { value: Some(rv) }) =
                            module.inst(iid).map(|i| &i.op)
                        {
                            if scanned.contains(&(fid, PackedCtx::NONE)) {
                                enqueue_ptr(
                                    Ptr::Local(*rv, PackedCtx::NONE),
                                    pts,
                                    &mut escaped_objs,
                                    &mut obj_queue,
                                );
                            } else {
                                for &c in &ctxs_by_func[fi] {
                                    enqueue_ptr(
                                        Ptr::Local(*rv, c),
                                        pts,
                                        &mut escaped_objs,
                                        &mut obj_queue,
                                    );
                                }
                            }
                        }
                        if let Some(edge) = graph.edge_at(iid)
                            && let CallTargets::Resolved(targets) = &edge.targets
                            && (caller_base_unscanned
                                || !edge.resolution_complete
                                || base_partial.contains(&iid))
                        {
                            for &t in targets {
                                if !stats_capped
                                    && roots.is_none()
                                    && !hop_cut_calls.contains(&iid)
                                    && !rec_partial.contains(&iid)
                                    && this_filter.is_protected_from_unrecorded_this_dispatch(
                                        module, fid, iid, t,
                                    )
                                {
                                    continue;
                                }
                                mark_unrec(t.index(), &mut unrec, &mut unrec_queue);
                            }
                        }
                    }
                }
            }
        }
        let Some(o) = obj_queue.pop_front() else {
            break;
        };
        match o {
            Obj::Site {
                site,
                ctx,
                callable,
                keyed,
            } => {
                if let Some(cfid) = callable.to_opt() {
                    mark_unrec(cfid.index(), &mut unrec, &mut unrec_queue);
                }
                let is_pooled_method_wrapper = !keyed
                    && callable.is_some()
                    && matches!(
                        module.inst(site).map(|i| &i.op),
                        Some(
                            Op::DefineClass(_)
                                | Op::DefineSendableClass(_)
                                | Op::Call {
                                    kind: erek_ir::CallKind::New | erek_ir::CallKind::NewSpread,
                                    ..
                                }
                        )
                    );
                if keyed
                    && let Some(Op::DefineClass(cls) | Op::DefineSendableClass(cls)) =
                        module.inst(site).map(|i| &i.op)
                {
                    mark_unrec(cls.ctor.index(), &mut unrec, &mut unrec_queue);
                    for &mfid in const_method_refs.get(module, cls.members) {
                        mark_unrec(mfid.index(), &mut unrec, &mut unrec_queue);
                    }
                    for acc in arkui.accessors_of_class(site) {
                        if let Some(gf) = acc.getter {
                            mark_unrec(gf.index(), &mut unrec, &mut unrec_queue);
                        }
                        if let Some(sf) = acc.setter {
                            mark_unrec(sf.index(), &mut unrec, &mut unrec_queue);
                        }
                    }
                    if let Some(fptrs) = fields_by_obj.get(&ObjLoc::ClassProto(site, ctx)) {
                        for &fp in fptrs {
                            enqueue_ptr(fp, pts, &mut escaped_objs, &mut obj_queue);
                        }
                    }
                }
                if !is_pooled_method_wrapper
                    && let Some(fptrs) = fields_by_obj.get(&ObjLoc::Site(site, ctx))
                {
                    for &fp in fptrs {
                        enqueue_ptr(fp, pts, &mut escaped_objs, &mut obj_queue);
                    }
                }
            }
            Obj::Proto(loc) => {
                if let Some(fptrs) = fields_by_obj.get(&loc) {
                    for &fp in fptrs {
                        enqueue_ptr(fp, pts, &mut escaped_objs, &mut obj_queue);
                    }
                }
                let enqueue_canary_group =
                    |grp: StorageCanaryGroup,
                     escaped: &mut DetHashSet<Obj>,
                     q: &mut VecDeque<Obj>| {
                        let gi = grp.idx();
                        for &vp in &mega_storage_write_ptrs[gi] {
                            enqueue_ptr(vp, pts, escaped, q);
                        }
                        for &dobj in &mega_storage_direct_objs[gi] {
                            if escaped.insert(dobj) {
                                q.push_back(dobj);
                            }
                        }
                    };
                match loc {
                    ObjLoc::ArkUiStorageAll(ch, is_rec) => {
                        enqueue_canary_group(
                            StorageCanaryGroup::all_group(ch),
                            &mut escaped_objs,
                            &mut obj_queue,
                        );
                        for &fp in &storage_field_ptrs[ch.idx()][usize::from(is_rec)] {
                            enqueue_ptr(fp, pts, &mut escaped_objs, &mut obj_queue);
                        }
                    }
                    ObjLoc::ArkUiStorageAllDeep(ch) => {
                        enqueue_canary_group(
                            StorageCanaryGroup::all_group(ch),
                            &mut escaped_objs,
                            &mut obj_queue,
                        );
                        for bucket in &storage_field_ptrs[ch.idx()] {
                            for &fp in bucket {
                                enqueue_ptr(fp, pts, &mut escaped_objs, &mut obj_queue);
                            }
                        }
                    }
                    ObjLoc::ArkUiStorageDyn(ch, _) | ObjLoc::ArkUiStorageDynDeep(ch) => {
                        enqueue_canary_group(
                            StorageCanaryGroup::dyn_group(ch),
                            &mut escaped_objs,
                            &mut obj_queue,
                        );
                    }
                    _ => {}
                }
            }
            Obj::Unknown | Obj::GlobalThis => {}
        }
    }

    let mut ext = unrec.clone();
    for (fi, slot) in ext.iter_mut().enumerate() {
        if !recorded_funcs.contains(&FuncId::new(fi as u32)) {
            *slot = true;
        }
    }

    let n_insts = module.insts.len();
    let mut escaped_site_bits = vec![0u64; n_insts.div_ceil(64)].into_boxed_slice();
    for &o in &escaped_objs {
        if let Obj::Site {
            site,
            callable,
            keyed,
            ..
        } = o
        {
            let is_pooled_method_wrapper = !keyed
                && callable.is_some()
                && matches!(
                    module.inst(site).map(|i| &i.op),
                    Some(
                        Op::DefineClass(_)
                            | Op::DefineSendableClass(_)
                            | Op::Call {
                                kind: erek_ir::CallKind::New | erek_ir::CallKind::NewSpread,
                                ..
                            }
                    )
                );
            if !is_pooled_method_wrapper {
                let idx = site.index();
                if let Some(w) = escaped_site_bits.get_mut(idx >> 6) {
                    *w |= 1u64 << (idx & 63);
                }
            }
        }
    }

    for &loc in tainted_locs {
        if let ObjLoc::Site(site, _) = loc {
            let idx = site.index();
            if let Some(w) = escaped_site_bits.get_mut(idx >> 6) {
                *w |= 1u64 << (idx & 63);
            }
        }
    }
    for (fi, fd) in module.functions.iter().enumerate() {
        let fid = FuncId::new(fi as u32);
        if !scanned_funcs.contains(&fid) {
            for &b in &fd.blocks {
                if let Some(bb) = module.block(b) {
                    for &iid in &bb.insts {
                        let idx = iid.index();
                        if let Some(w) = escaped_site_bits.get_mut(idx >> 6) {
                            *w |= 1u64 << (idx & 63);
                        }
                    }
                }
            }
        }
    }

    (ext, unrec, value_owner, escaped_site_bits)
}

/// The rung-2 oracle: whole-module PTA answers behind the same seam —
/// [`Rung2AliasOracle::site_info_at`] keeps the ladder's fallback rule
/// (complete answers only; anything else is the rung-0 floor), and
/// [`Rung2AliasOracle::lex_env_at`] exposes the environment-identity
/// channel to the taint layer's lexical-slot rules.
pub struct Rung2AliasOracle<'m> {
    module: &'m Module,
    tables: Rung2Tables,
    stats: PtaStats,
}

impl<'m> Rung2AliasOracle<'m> {
    /// An oracle over `module` from the analysis tables.
    pub fn new(module: &'m Module, tables: Rung2Tables, stats: PtaStats) -> Self {
        Rung2AliasOracle {
            module,
            tables,
            stats,
        }
    }

    /// The module the engine ran over.
    pub fn module(&self) -> &'m Module {
        self.module
    }

    /// Precomputed [`SingletonSiteClassifier`] over the co-evolved call graph (`D5`).
    #[must_use]
    pub fn singletons(&self) -> &SingletonSiteClassifier {
        &self.tables.singletons
    }

    /// Precomputed whole-module [`ClosedDispatchIndex`], available whenever PTA
    /// ran uncapped and whole-module (`!stats.capped && !stats.root_sliced`).
    #[must_use]
    pub fn closed_dispatch(&self) -> Option<&Arc<ClosedDispatchIndex>> {
        self.tables.closed_dispatch.as_ref()
    }

    /// `O(1)` query: whether `site` executes at most once in a concrete program run (`D5`).
    #[must_use]
    #[inline]
    pub fn is_concrete_singleton_site(&self, site: InstId) -> bool {
        self.tables.singletons.site_is_concrete(site)
    }

    /// Whether `func` may be invoked from outside the recorded call graph
    /// (entry root, lifecycle component method, getter/setter, unrecorded or
    /// incomplete call site, or escaped callable). Returns `true` conservatively
    /// whenever PTA was budget-capped (`self.stats.capped`), root-sliced
    /// (`self.stats.root_sliced`), or `func` is out of range.
    #[must_use]
    #[inline]
    pub fn is_func_externally_invocable(&self, func: FuncId) -> bool {
        if self.stats.capped || self.stats.root_sliced {
            return true;
        }
        let idx = func.index();
        if idx >= self.module.functions.len() {
            return true;
        }
        self.tables
            .externally_invocable_bits
            .get(idx >> 6)
            .is_none_or(|&w| ((w >> (idx & 63)) & 1) != 0)
    }

    /// The rich query, in the rung-1 [`QueryAnswer`] vocabulary:
    /// `sites` are the keyed alloc sites (contexts stripped),
    /// `has_unknown` marks any incompleteness (unknown object, unkeyed
    /// object, empty/unanalyzed definition), `has_phi` comes from the
    /// local def-chain walk (the strong-update discipline's phi flag —
    /// unchanged across rungs). `unbalanced` never fires: the balanced
    /// discipline is folded into the fixed point (parameter answers
    /// union over recorded contexts only). `at` is point-independent
    /// (the analysis is flow-insensitive over SSA values, like rung 1).
    pub fn query(&self, base: ValueId, at: InstId) -> QueryAnswer {
        let _ = at;
        let answer = self.tables.answer_for(base);
        let has_phi = !answer.has_unknown
            && !answer.sites.is_empty()
            && value_has_local_phi(self.module, base);
        QueryAnswer {
            sites: answer.sites,
            has_phi,
            has_unknown: answer.has_unknown,
            unbalanced: false,
            capped: self.stats.capped,
            may_be_non_object: false,
        }
    }

    /// The consumer-facing answer: the PTA result when it is complete,
    /// else the rung-0 local def-chain answer (the sound floor — the
    /// ladder's unchanged fallback rule), gated by [`SingletonSiteClassifier`]
    /// so non-singleton sites never trigger unsound strong updates (`D5`, `#94`).
    pub fn site_info_at(&self, base: ValueId, at: InstId) -> SiteInfo {
        let ans = self.query(base, at);
        let raw = if ans.precise_for_keying() {
            SiteInfo {
                sites: ans.sites,
                has_phi: ans.has_phi,
                has_unknown: false,
            }
        } else {
            resolve_alloc_sites(self.module, base)
        };
        self.tables.singletons.gate_site_info(raw)
    }

    /// The lexical environment a `GetLexVar`/`PutLexVar` at `at` with
    /// scope-chain `level` denotes (see module docs).
    ///
    /// Inspects the instruction at `at` to select the matching
    /// [`erek_ir::LexEnvKind`] chain (`Plain`, `Sendable`, or `Patch`),
    /// defaulting to `Plain` when `at` is not a lexical-slot op.
    pub fn lex_env_at(&self, at: InstId, level: u16) -> EnvAnswer {
        let kind = match self.module.inst(at).map(|i| &i.op) {
            Some(Op::GetLexVar { kind, .. } | Op::PutLexVar { kind, .. }) => *kind,
            _ => erek_ir::LexEnvKind::Plain,
        };
        self.lex_env_at_kind(at, level, kind)
    }

    /// The `Sendable` lexical environment at `at` with scope-chain `level`.
    pub fn sendable_env_at(&self, at: InstId, level: u16) -> EnvAnswer {
        self.lex_env_at_kind(at, level, erek_ir::LexEnvKind::Sendable)
    }

    /// Kind-explicit lexical-environment query at `at` and scope-chain `level`.
    pub fn lex_env_at_kind(&self, at: InstId, level: u16, kind: erek_ir::LexEnvKind) -> EnvAnswer {
        let Some(entry) = self
            .tables
            .env_stack_at
            .get(at.index())
            .and_then(|state| state.chain(kind))
            .and_then(|chain| chain.at_level(level))
        else {
            return EnvAnswer {
                has_unknown: true,
                ..EnvAnswer::default()
            };
        };
        let mut sites = AllocSiteSet::new();
        for &s in &entry.sites {
            sites.insert(s);
        }
        EnvAnswer {
            sites,
            has_unknown: entry.unknown,
        }
    }

    /// Whether `site` is a lexical-environment allocation (used by the
    /// taint layer's may-direction env fallback: an imprecise
    /// `GetLexVar` may read any env-keyed fact).
    pub fn is_env_site(&self, site: InstId) -> bool {
        self.tables
            .env_sites
            .get(site.index())
            .copied()
            .unwrap_or(false)
    }

    /// Whole-module uncapped host-escape query for [`ClosedDispatchOracle`].
    pub(crate) fn rung2_site_may_escape_to_host(&self, site: InstId) -> Option<bool> {
        if self.stats.capped || self.stats.root_sliced {
            return None;
        }
        let idx = site.index();
        if idx >= self.module.insts.len() {
            return Some(true);
        }
        Some(
            self.tables
                .escaped_site_bits
                .get(idx >> 6)
                .is_none_or(|&w| ((w >> (idx & 63)) & 1) != 0),
        )
    }

    /// Concrete keyed allocation sites recorded for `value` across all reachable
    /// activations when whole-module uncapped Rung-2 PTA scanned `value`'s owner
    /// in every reachable context (`!stats.capped && !stats.root_sliced`, `#98`, `#99`).
    ///
    /// Unlike [`ClosedDispatchOracle::known_sites_ignoring_unknown`] (which returns
    /// `None` when `value` also carries a thresholded `ArkUiStorage` canary), this
    /// returns `Some(sites)` even when `value` carries `Obj::Unknown` or a storage
    /// canary, certifying that every concrete `Obj::Site { keyed: true }` reaching
    /// `value` was scanned at `value`'s owner.
    #[must_use]
    pub fn scanned_concrete_sites_at(&self, value: ValueId) -> Option<AllocSiteSet> {
        if self.stats.capped || self.stats.root_sliced {
            return None;
        }
        let idx = value.index();
        if idx >= self.module.values.len() {
            return None;
        }
        let is_complete = self
            .tables
            .scanned_complete_bits
            .get(idx >> 6)
            .is_some_and(|&w| ((w >> (idx & 63)) & 1) != 0);
        if !is_complete {
            return None;
        }
        Some(self.tables.answer_for(value).sites)
    }

    /// Whole-module uncapped concrete allocation-site query ignoring `has_unknown`
    /// for [`ClosedDispatchOracle`].
    pub(crate) fn rung2_known_sites_ignoring_unknown(
        &self,
        value: ValueId,
    ) -> Option<AllocSiteSet> {
        if self.stats.capped || self.stats.root_sliced {
            return None;
        }
        let root = crate::dataflow::heap::peel_movs(self.module, value);
        let idx = root.index();
        let is_valid = self
            .tables
            .known_sites_valid_bits
            .get(idx >> 6)
            .is_some_and(|&w| ((w >> (idx & 63)) & 1) != 0);
        if !is_valid {
            return None;
        }
        match self
            .tables
            .answer_slot
            .get(idx)
            .copied()
            .unwrap_or(INCOMPLETE_ANSWER_SLOT)
        {
            INCOMPLETE_ANSWER_SLOT | NON_HEAP_ANSWER_SLOT => Some(AllocSiteSet::new()),
            slot => self
                .tables
                .answer_entries
                .get(slot as usize)
                .map(|ans| ans.sites.clone()),
        }
    }
}

impl<F> AliasOracle<F> for Rung2AliasOracle<'_> {}
