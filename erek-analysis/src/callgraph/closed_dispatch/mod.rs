//! Whole-module closed class, method, object-singleton, lexical-scope, and
//! reactive reactive state dispatch index (`#84`, `#97`).
//!
//! Precomputes in strictly monotone, non-recursive passes — followed by
//! fixed-point deflationary verification — which call sites in [`CallGraph`]
//! have a provably closed, un-monkey-patched internal callee set.

mod eval;
mod harvest;
mod pta_sealing;
mod reactive_sealing;
mod sealing;
#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use erek_ir::{CallKind, FuncId, InstId, Module, Op, Sym, ValueDef, ValueId};

use self::eval::{
    ClosedClassInfo, ClosedEvalCtx, ClosedProvItem, ClosedSelfSlot, ClosedSuperRef,
    MAX_CLASS_HIERARCHY, MAX_CLOSED_PROV, SdkBaseKind, eval_closed_prov_iter,
    is_clean_external_base_val, is_fresh_plain_alloc_val, is_nullish_const_val, is_subclass_or_eq,
    merge_closed_prov_set, peel_closure_func_val,
};
pub use self::eval::{func_or_lit_defines_prop, is_closed_local_cb_arg};
use self::harvest::ClosedHarvest;
use crate::callgraph::CallGraph;
use crate::callgraph::reactive::{ReactiveModelIndex, ReactiveWrapperKind, WrapperMethodOp};
use crate::control::CoroutineIndex;
use crate::dataflow::alias::Rung1AliasOracle;
use crate::dataflow::callable::{
    ParamBinding, classify_dyn_prop_key, definitely_not_callable, param_binding,
};
use crate::dataflow::heap::{AllocSiteSet, FieldKey, Rung0AliasOracle, peel_movs};
use crate::dataflow::ifds::CallGraphOracle;
use crate::dataflow::lex_env::StaticLexEnvIndex;
use crate::dataflow::pta::Rung2AliasOracle;
use crate::module_link::{ModuleLinkTable, ModuleSlotRef};

/// Point-aware allocation-site oracle consumed by [`ClosedDispatchIndex`] (`#97`).
pub trait ClosedDispatchOracle {
    /// Return the allocation-site set of `value` at `at` ONLY when the answer
    /// is complete, balanced, and free of unknown aliases (`precise_for_keying`).
    fn precise_sites_at(&self, value: ValueId, at: InstId) -> Option<AllocSiteSet>;

    /// Return the may-alias allocation-site set of `value` at `at` when complete
    /// modulo the recorded call graph (`complete_for_resolution`).
    fn may_sites_at(&self, value: ValueId, at: InstId) -> Option<AllocSiteSet> {
        self.precise_sites_at(value, at)
    }

    /// Whether objects allocated at `site` may escape to the host / external callers
    /// (`Some(false)` when whole-module uncapped PTA proves `site` never escapes
    /// to external code; `None` when unavailable).
    fn site_may_escape_to_host(&self, _site: InstId) -> Option<bool> {
        None
    }

    /// Return the concrete keyed allocation sites that `value` at `at` may point
    /// to across all reachable activations, ignoring `has_unknown` when whole-module
    /// uncapped PTA covered the owning function (`None` when unavailable).
    fn known_sites_ignoring_unknown(&self, _value: ValueId, _at: InstId) -> Option<AllocSiteSet> {
        None
    }
}

/// Zero-state [`ClosedDispatchOracle`] implementation when no alias oracle has
/// been constructed.
#[derive(Clone, Copy, Debug, Default)]
pub struct NoAliasOracle;

impl ClosedDispatchOracle for NoAliasOracle {
    fn precise_sites_at(&self, _value: ValueId, _at: InstId) -> Option<AllocSiteSet> {
        None
    }

    fn may_sites_at(&self, _value: ValueId, _at: InstId) -> Option<AllocSiteSet> {
        None
    }
}

impl ClosedDispatchOracle for Rung0AliasOracle<'_> {
    fn precise_sites_at(&self, value: ValueId, _at: InstId) -> Option<AllocSiteSet> {
        let info = self.resolve(value);
        (!info.has_unknown && !info.sites.is_empty()).then_some(info.sites)
    }

    fn may_sites_at(&self, value: ValueId, _at: InstId) -> Option<AllocSiteSet> {
        let info = self.resolve(value);
        (!info.has_unknown).then_some(info.sites)
    }
}

impl ClosedDispatchOracle for Rung1AliasOracle<'_> {
    fn precise_sites_at(&self, value: ValueId, at: InstId) -> Option<AllocSiteSet> {
        let ans = self.query(value, at);
        (ans.precise_for_keying() && !ans.sites.is_empty()).then_some(ans.sites)
    }

    fn may_sites_at(&self, value: ValueId, at: InstId) -> Option<AllocSiteSet> {
        let ans = self.query(value, at);
        ans.complete_for_resolution().then_some(ans.sites)
    }
}

impl ClosedDispatchOracle for Rung2AliasOracle<'_> {
    fn precise_sites_at(&self, value: ValueId, at: InstId) -> Option<AllocSiteSet> {
        let ans = self.query(value, at);
        (ans.precise_for_keying() && !ans.sites.is_empty()).then_some(ans.sites)
    }

    fn may_sites_at(&self, value: ValueId, at: InstId) -> Option<AllocSiteSet> {
        let ans = self.query(value, at);
        ans.complete_for_resolution().then_some(ans.sites)
    }

    fn site_may_escape_to_host(&self, site: InstId) -> Option<bool> {
        self.rung2_site_may_escape_to_host(site)
    }

    fn known_sites_ignoring_unknown(&self, value: ValueId, _at: InstId) -> Option<AllocSiteSet> {
        self.rung2_known_sites_ignoring_unknown(value)
    }
}

/// Whole-module closed class/method/singleton/reactive dispatch index (`#84`, `#97`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosedDispatchIndex {
    closed_calls: Box<[u64]>,
    resolved_callees: BTreeMap<InstId, Vec<FuncId>>,
    lex_explicit_readers: HashMap<(InstId, u16), Vec<(FuncId, ValueId)>>,
    unsealed_lex_env_sites: HashSet<InstId>,
}

impl ClosedDispatchIndex {
    /// Convenience constructor building [`StaticLexEnvIndex`], [`CoroutineIndex`],
    /// [`ReactiveModelIndex`], and `has_dyn_global_store` automatically (`#97`).
    /// Convenience constructor building [`StaticLexEnvIndex`], [`CoroutineIndex`],
    /// and `has_dyn_global_store` automatically while accepting a caller-supplied
    /// [`ReactiveModelIndex`].
    #[must_use]
    pub fn build_default_with_reactive(
        module: &Module,
        links: &ModuleLinkTable,
        reactive: &ReactiveModelIndex,
        callgraph: &CallGraph,
        oracle: &dyn ClosedDispatchOracle,
        harness_fid: Option<FuncId>,
    ) -> Self {
        let static_lex_env = StaticLexEnvIndex::build(module, links);
        let coroutine_idx = CoroutineIndex::build(module);
        let has_dyn_global_store = scan_has_dyn_global_store(module);
        Self::build_with_reactive(
            module,
            links,
            &static_lex_env,
            &coroutine_idx,
            reactive,
            callgraph,
            oracle,
            harness_fid,
            has_dyn_global_store,
        )
    }

    /// Build [`ClosedDispatchIndex`] using default ECMAScript accessor harvesting
    /// ([`ReactiveModelIndex::from_es_accessors_with_links_and_lex_env`]).
    #[must_use]
    pub fn build_default(
        module: &Module,
        links: &ModuleLinkTable,
        callgraph: &CallGraph,
        oracle: &dyn ClosedDispatchOracle,
        harness_fid: Option<FuncId>,
    ) -> Self {
        let static_lex_env = StaticLexEnvIndex::build(module, links);
        let coroutine_idx = CoroutineIndex::build(module);
        let reactive = ReactiveModelIndex::from_es_accessors_with_links_and_lex_env(
            module,
            links,
            &static_lex_env,
        );
        let has_dyn_global_store = scan_has_dyn_global_store(module);
        Self::build_with_reactive(
            module,
            links,
            &static_lex_env,
            &coroutine_idx,
            &reactive,
            callgraph,
            oracle,
            harness_fid,
            has_dyn_global_store,
        )
    }

    /// Build [`ClosedDispatchIndex`] reusing caller-supplied [`StaticLexEnvIndex`]
    /// and [`CoroutineIndex`] (`#97`).
    #[expect(
        clippy::too_many_arguments,
        reason = "canonical pre-indexed analysis tables shared with erek-taint and PTA"
    )]
    #[must_use]
    pub fn build(
        module: &Module,
        links: &ModuleLinkTable,
        static_lex_env: &StaticLexEnvIndex,
        coroutine_idx: &CoroutineIndex,
        callgraph: &CallGraph,
        oracle: &dyn ClosedDispatchOracle,
        harness_fid: Option<FuncId>,
        has_dyn_global_store: bool,
    ) -> Self {
        let reactive = ReactiveModelIndex::from_es_accessors_with_links_and_lex_env(
            module,
            links,
            static_lex_env,
        );
        Self::build_with_reactive(
            module,
            links,
            static_lex_env,
            coroutine_idx,
            &reactive,
            callgraph,
            oracle,
            harness_fid,
            has_dyn_global_store,
        )
    }

    /// Build [`ClosedDispatchIndex`] reusing precomputed [`StaticLexEnvIndex`],
    /// [`CoroutineIndex`], and [`ReactiveModelIndex`] tables (`#97`).
    #[expect(
        clippy::too_many_arguments,
        reason = "canonical pre-indexed analysis tables shared with erek-taint and PTA"
    )]
    #[must_use]
    pub fn build_with_reactive(
        module: &Module,
        links: &ModuleLinkTable,
        static_lex_env: &StaticLexEnvIndex,
        coroutine_idx: &CoroutineIndex,
        reactive: &ReactiveModelIndex,
        callgraph: &CallGraph,
        oracle: &dyn ClosedDispatchOracle,
        harness_fid: Option<FuncId>,
        has_dyn_global_store: bool,
    ) -> Self {
        let n_insts = module.insts.len();
        let harness_fid = harness_fid.or_else(|| {
            (0..module.functions.len())
                .map(|fi| FuncId::new(fi as u32))
                .find(|&fid| crate::module_link::is_synthetic_harness_func(module, fid, None))
        });
        let mut harvest = ClosedHarvest::build(
            module,
            links,
            static_lex_env,
            coroutine_idx,
            reactive,
            callgraph,
            oracle,
            harness_fid,
            has_dyn_global_store,
        );
        let classes = std::mem::take(&mut harvest.classes);
        let mut round_state = RoundState::new(module, &harvest, classes);

        let mut base_closed_callees: BTreeMap<InstId, Vec<FuncId>> = BTreeMap::new();
        for (call_iid, edge) in callgraph.sites() {
            if edge.resolution_complete {
                let callees = callgraph.callees_of_call_at(call_iid);
                if !callees.is_empty()
                    && callees.iter().all(|&f| {
                        module
                            .func(f)
                            .is_some_and(|fd| !fd.is_external && !fd.blocks.is_empty())
                    })
                {
                    base_closed_callees.insert(call_iid, callees.to_vec());
                }
            }
        }
        let mut call_closed_callees = base_closed_callees.clone();

        // Phase 1: Monotone outer rounds stabilizing closed provenance + candidate call sites.
        let mut phase1_converged = false;
        for _round in 0..8 {
            round_state.stabilize_provenance(
                module,
                links,
                static_lex_env,
                coroutine_idx,
                reactive,
                callgraph,
                oracle,
                harness_fid,
                has_dyn_global_store,
                &harvest,
                &call_closed_callees,
            );
            let next_calls = round_state.certify_all_calls(
                module,
                links,
                static_lex_env,
                coroutine_idx,
                reactive,
                callgraph,
                oracle,
                harness_fid,
                &harvest,
                &base_closed_callees,
                &call_closed_callees,
            );
            if next_calls == call_closed_callees {
                phase1_converged = true;
                break;
            }
            call_closed_callees = next_calls;
        }

        // Phase 2: Post-deflation grounded fixed-point verification (`#97(b)`).
        // Recomputes all provenance tables from scratch (`reset_derived_provenance`)
        // to fixed point for the current `call_closed_callees` before re-certifying
        // every provisionally closed call site, repeating until no call is withdrawn.
        // When Phase 1 already converged (`phase1_converged`), `round_state` was already
        // stabilized from scratch for `call_closed_callees` and every non-base call site
        // certified identically, so Phase 2 is already satisfied.
        let mut verified = phase1_converged;
        if !phase1_converged {
            for _verify_round in 0..8 {
                round_state.stabilize_provenance(
                    module,
                    links,
                    static_lex_env,
                    coroutine_idx,
                    reactive,
                    callgraph,
                    oracle,
                    harness_fid,
                    has_dyn_global_store,
                    &harvest,
                    &call_closed_callees,
                );
                let eval_ctx = round_state.eval_ctx(
                    module,
                    links,
                    static_lex_env,
                    coroutine_idx,
                    reactive,
                    callgraph,
                    oracle,
                    harness_fid,
                    &harvest,
                    &call_closed_callees,
                );
                let mut next_verified = base_closed_callees.clone();
                let mut shrunk = false;
                for (&call_iid, prev_callees) in &call_closed_callees {
                    if base_closed_callees.contains_key(&call_iid) {
                        continue;
                    }
                    let Some(edge) = callgraph.edge_at(call_iid) else {
                        shrunk = true;
                        continue;
                    };
                    let base_cals = callgraph.callees_of_call_at(call_iid);
                    match certify_call_site_callees(&eval_ctx, call_iid, edge.caller, base_cals) {
                        Some(certified) if certified == *prev_callees => {
                            next_verified.insert(call_iid, certified);
                        }
                        _ => {
                            shrunk = true;
                        }
                    }
                }
                drop(eval_ctx);
                call_closed_callees = next_verified;
                if !shrunk {
                    verified = true;
                    break;
                }
            }
        }
        if !verified {
            call_closed_callees = base_closed_callees;
        }

        let mut closed_calls = vec![0u64; n_insts.div_ceil(64)].into_boxed_slice();
        for &call_iid in call_closed_callees.keys() {
            let idx = call_iid.index();
            if let Some(w) = closed_calls.get_mut(idx >> 6) {
                *w |= 1u64 << (idx & 63);
            }
        }

        Self {
            closed_calls,
            resolved_callees: call_closed_callees,
            lex_explicit_readers: harvest.lex_explicit_readers,
            unsealed_lex_env_sites: harvest.unsealed_lex_env_sites,
        }
    }

    /// Whether `call` has a certified closed internal callee set.
    #[must_use]
    #[inline]
    pub fn is_call_closed(&self, call: InstId) -> bool {
        let idx = call.index();
        self.closed_calls
            .get(idx >> 6)
            .is_some_and(|w| ((w >> (idx & 63)) & 1) != 0)
    }

    /// Internal callees proven for `call` when [`Self::is_call_closed`] holds
    /// (including callees newly resolved through reactive reactive bridges or `@Observed`
    /// even when `base` recorded `CallTargets::UnknownCallees`).
    #[must_use]
    #[inline]
    pub fn resolved_callees(&self, call: InstId) -> Option<&[FuncId]> {
        self.resolved_callees.get(&call).map(Vec::as_slice)
    }

    /// `NewLexEnv` / `NewLexEnvWithName` sites located in functions that perform
    /// unmapped lexical reads.
    #[must_use]
    #[inline]
    pub fn unsealed_lex_env_sites(&self) -> &HashSet<InstId> {
        &self.unsealed_lex_env_sites
    }

    /// Explicit `(reader_func, result_val)` pairs reading `(env_site, slot)`.
    #[must_use]
    #[inline]
    pub fn lex_explicit_readers(&self, env_site: InstId, slot: u16) -> &[(FuncId, ValueId)] {
        self.lex_explicit_readers
            .get(&(env_site, slot))
            .map_or(&[], Vec::as_slice)
    }
}

struct RoundState {
    classes: Vec<ClosedClassInfo>,
    base_class_obj_sealed: Vec<bool>,
    base_class_inst_sealed: Vec<bool>,
    initial_open_callable_written: HashSet<Sym>,
    method_this_open: Vec<bool>,
    open_callable_written: HashSet<Sym>,
    inst_callable_written: Vec<HashSet<Sym>>,
    lex_slot_prov: BTreeMap<(u32, u16), BTreeSet<ClosedProvItem>>,
    mod_slot_prov: BTreeMap<ModuleSlotRef, BTreeSet<ClosedProvItem>>,
    static_field_prov: BTreeMap<(u32, Sym), BTreeSet<ClosedProvItem>>,
    inst_field_prov: BTreeMap<(u32, Sym), BTreeSet<ClosedProvItem>>,
    obj_lit_prop_prov: BTreeMap<(InstId, Sym), BTreeSet<ClosedProvItem>>,
    param_prov: BTreeMap<ValueId, BTreeSet<ClosedProvItem>>,
    wrapper_prov: BTreeMap<InstId, BTreeSet<ClosedProvItem>>,
    provide_prov: BTreeMap<Sym, BTreeSet<ClosedProvItem>>,
    func_ret_prov: Vec<Option<BTreeSet<ClosedProvItem>>>,
}

impl RoundState {
    fn new(module: &Module, harvest: &ClosedHarvest, classes: Vec<ClosedClassInfo>) -> Self {
        let n_classes = classes.len();
        let n_funcs = module.functions.len();
        let base_class_obj_sealed = classes.iter().map(|c| c.class_obj_sealed).collect();
        let base_class_inst_sealed = classes.iter().map(|c| c.class_inst_sealed).collect();
        let mut initial_open_callable_written = harvest.open_callable_written_base.clone();
        for &(_sfid, sobj, sname, sval) in &harvest.all_named_stores {
            if !is_fresh_plain_alloc_val(module, sobj) && !definitely_not_callable(module, sval) {
                initial_open_callable_written.insert(sname);
            }
        }
        let open_callable_written = initial_open_callable_written.clone();
        Self {
            classes,
            base_class_obj_sealed,
            base_class_inst_sealed,
            initial_open_callable_written,
            method_this_open: harvest.base_method_this_open.clone(),
            open_callable_written,
            inst_callable_written: vec![HashSet::new(); n_classes],
            lex_slot_prov: BTreeMap::new(),
            mod_slot_prov: BTreeMap::new(),
            static_field_prov: BTreeMap::new(),
            inst_field_prov: BTreeMap::new(),
            obj_lit_prop_prov: BTreeMap::new(),
            param_prov: BTreeMap::new(),
            wrapper_prov: BTreeMap::new(),
            provide_prov: BTreeMap::new(),
            func_ret_prov: vec![None; n_funcs],
        }
    }

    fn reset_derived_provenance(&mut self, harvest: &ClosedHarvest) {
        self.method_this_open
            .clone_from(&harvest.base_method_this_open);
        self.open_callable_written
            .clone_from(&self.initial_open_callable_written);
        for s in &mut self.inst_callable_written {
            s.clear();
        }
        self.lex_slot_prov.clear();
        self.mod_slot_prov.clear();
        self.static_field_prov.clear();
        self.inst_field_prov.clear();
        self.obj_lit_prop_prov.clear();
        self.param_prov.clear();
        self.wrapper_prov.clear();
        self.provide_prov.clear();
        self.func_ret_prov.fill(None);
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "computes grounded fixed-point provenance from scratch for call_closed_callees"
    )]
    fn stabilize_provenance(
        &mut self,
        module: &Module,
        links: &ModuleLinkTable,
        static_lex_env: &StaticLexEnvIndex,
        coroutines: &CoroutineIndex,
        reactive: &ReactiveModelIndex,
        callgraph: &CallGraph,
        oracle: &dyn ClosedDispatchOracle,
        harness_fid: Option<FuncId>,
        has_dyn_global_store: bool,
        harvest: &ClosedHarvest,
        call_closed_callees: &BTreeMap<InstId, Vec<FuncId>>,
    ) {
        self.reset_derived_provenance(harvest);
        for _iter in 0..16 {
            let changed = self.compute_provenance_from_calls(
                module,
                links,
                static_lex_env,
                coroutines,
                reactive,
                callgraph,
                oracle,
                harness_fid,
                has_dyn_global_store,
                harvest,
                call_closed_callees,
            );
            if !changed {
                break;
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "borrows immutable module tables alongside current round state"
    )]
    fn eval_ctx<'a>(
        &'a self,
        module: &'a Module,
        links: &'a ModuleLinkTable,
        static_lex_env: &'a StaticLexEnvIndex,
        coroutines: &'a CoroutineIndex,
        reactive: &'a ReactiveModelIndex,
        callgraph: &'a CallGraph,
        oracle: &'a dyn ClosedDispatchOracle,
        harness_fid: Option<FuncId>,
        harvest: &'a ClosedHarvest,
        call_closed_callees: &'a BTreeMap<InstId, Vec<FuncId>>,
    ) -> ClosedEvalCtx<'a> {
        ClosedEvalCtx {
            module,
            links,
            static_lex_env,
            coroutines,
            reactive,
            callgraph,
            oracle,
            harness_fid,
            harvest,
            classes: &self.classes,
            method_this_open: &self.method_this_open,
            open_callable_written: &self.open_callable_written,
            inst_callable_written: &self.inst_callable_written,
            lex_slot_prov: &self.lex_slot_prov,
            mod_slot_prov: &self.mod_slot_prov,
            static_field_prov: &self.static_field_prov,
            inst_field_prov: &self.inst_field_prov,
            obj_lit_prop_prov: &self.obj_lit_prop_prov,
            param_prov: &self.param_prov,
            wrapper_prov: &self.wrapper_prov,
            func_ret_prov: &self.func_ret_prov,
            call_closed_callees,
            memo: std::cell::RefCell::new(HashMap::new()),
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "executes one full provenance round over precomputed harvest tables"
    )]
    fn compute_provenance_from_calls(
        &mut self,
        module: &Module,
        links: &ModuleLinkTable,
        static_lex_env: &StaticLexEnvIndex,
        coroutines: &CoroutineIndex,
        reactive: &ReactiveModelIndex,
        callgraph: &CallGraph,
        oracle: &dyn ClosedDispatchOracle,
        harness_fid: Option<FuncId>,
        has_dyn_global_store: bool,
        harvest: &ClosedHarvest,
        call_closed_callees: &BTreeMap<InstId, Vec<FuncId>>,
    ) -> bool {
        let mut changed = false;
        let n_funcs = module.functions.len();
        let n_classes = self.classes.len();

        // 0. Update `method_this_open` from `CallKind::Apply` receiver provenance (`#97(b)`).
        {
            let ctx = self.eval_ctx(
                module,
                links,
                static_lex_env,
                coroutine_idx_ref(coroutines),
                reactive,
                callgraph,
                oracle,
                harness_fid,
                harvest,
                call_closed_callees,
            );
            let mut next_open = harvest.base_method_this_open.clone();
            for ac in &harvest.apply_calls {
                let cal_prov = eval_closed_prov_iter(&ctx, None, ac.caller, ac.callee);
                let this_prov = ac
                    .this
                    .and_then(|tv| eval_closed_prov_iter(&ctx, None, ac.caller, tv));
                let mut target_methods: Vec<FuncId> =
                    callgraph.callees_of_call_at(ac.call_iid).to_vec();
                if let Some(ref cp) = cal_prov {
                    for item in cp {
                        if let ClosedProvItem::Callable(mf) = *item
                            && !target_methods.contains(&mf)
                        {
                            target_methods.push(mf);
                        }
                    }
                } else {
                    if let Some(df) = peel_closure_func_val(module, ac.callee)
                        && !target_methods.contains(&df)
                    {
                        target_methods.push(df);
                    }
                    let pcal = peel_movs(module, ac.callee);
                    if let Some(ValueDef::Inst(ciid)) = module.value(pcal).map(|v| v.def)
                        && let Some(Op::LoadProp { name, .. }) = module.inst(ciid).map(|i| &i.op)
                    {
                        for (mfi, msym_opt) in harvest.method_sym_of.iter().enumerate() {
                            if *msym_opt == Some(*name) {
                                let mf = FuncId::new(mfi as u32);
                                if !target_methods.contains(&mf) {
                                    target_methods.push(mf);
                                }
                            }
                        }
                    }
                }
                for mf in target_methods {
                    if let Some((owner_cidx, is_static)) =
                        harvest.method_owner.get(mf.index()).copied().flatten()
                    {
                        let recv_ok = cal_prov.is_some()
                            && this_prov.as_ref().is_some_and(|tp| {
                                !tp.is_empty()
                                    && tp.iter().all(|it| {
                                        receiver_item_matches_owner(
                                            &self.classes,
                                            *it,
                                            owner_cidx,
                                            is_static,
                                        )
                                    })
                            });
                        if !recv_ok && let Some(slot) = next_open.get_mut(mf.index()) {
                            *slot = true;
                        }
                    }
                }
            }
            drop(ctx);
            changed |= next_open != self.method_this_open;
            self.method_this_open = next_open;
        }

        // 1. Sealed object literal properties.
        {
            let ctx = self.eval_ctx(
                module,
                links,
                static_lex_env,
                coroutines,
                reactive,
                callgraph,
                oracle,
                harness_fid,
                harvest,
                call_closed_callees,
            );
            let mut next_obj_lit_prop_prov = BTreeMap::new();
            for (&lit_iid, lit) in &harvest.obj_lits {
                if !lit.sealed {
                    continue;
                }
                let mut all_props: BTreeSet<Sym> = BTreeSet::new();
                all_props.extend(lit.methods.keys().copied());
                all_props.extend(lit.stores.keys().copied());
                for prop in all_props {
                    if lit.invalid_props.contains(&prop) {
                        continue;
                    }
                    let mut acc: Option<BTreeSet<ClosedProvItem>> = Some(BTreeSet::new());
                    let mut any_non_null = false;
                    if let Some(mfuncs) = lit.methods.get(&prop) {
                        for &mf in mfuncs {
                            any_non_null = true;
                            if let Some(s) = acc.as_mut() {
                                s.insert(ClosedProvItem::Callable(mf));
                                if s.len() > MAX_CLOSED_PROV {
                                    acc = None;
                                }
                            }
                        }
                    }
                    if acc.is_some()
                        && let Some(stores) = lit.stores.get(&prop)
                    {
                        for &(sfid, sval) in stores {
                            if is_nullish_const_val(module, sval) {
                                continue;
                            }
                            let p = eval_closed_prov_iter(&ctx, None, sfid, sval);
                            if let Some(ref ps) = p
                                && ps.is_empty()
                            {
                                continue;
                            }
                            any_non_null = true;
                            if !merge_closed_prov_set(&mut acc, p.as_ref()) {
                                break;
                            }
                        }
                    }
                    if any_non_null
                        && let Some(s) = acc
                        && !s.is_empty()
                    {
                        next_obj_lit_prop_prov.insert((lit_iid, prop), s);
                    }
                }
            }
            drop(ctx);
            changed |= next_obj_lit_prop_prov != self.obj_lit_prop_prov;
            self.obj_lit_prop_prov = next_obj_lit_prop_prov;
        }

        // 2. Closed lexical slots.
        {
            let ctx = self.eval_ctx(
                module,
                links,
                static_lex_env,
                coroutines,
                reactive,
                callgraph,
                oracle,
                harness_fid,
                harvest,
                call_closed_callees,
            );
            let mut next_lex_slot_prov = BTreeMap::new();
            for (&key, stores) in &harvest.lex_stores {
                let any_unmapped_cls = stores.iter().any(|&(sfid, _)| {
                    links
                        .func_class(sfid)
                        .is_some_and(|cid| harvest.unmapped_lex_put_classes.contains(&cid))
                });
                if any_unmapped_cls {
                    continue;
                }
                let mut acc: Option<BTreeSet<ClosedProvItem>> = Some(BTreeSet::new());
                let mut any_non_null = false;
                for &(sfid, sval) in stores {
                    if is_nullish_const_val(module, sval) {
                        continue;
                    }
                    let p = eval_closed_prov_iter(
                        &ctx,
                        Some(ClosedSelfSlot::Lex(key.0, key.1)),
                        sfid,
                        sval,
                    );
                    if let Some(ref ps) = p
                        && ps.is_empty()
                    {
                        continue;
                    }
                    any_non_null = true;
                    if !merge_closed_prov_set(&mut acc, p.as_ref()) {
                        break;
                    }
                }
                if any_non_null
                    && let Some(s) = acc
                    && !s.is_empty()
                {
                    next_lex_slot_prov.insert(key, s);
                }
            }
            drop(ctx);
            changed |= next_lex_slot_prov != self.lex_slot_prov;
            self.lex_slot_prov = next_lex_slot_prov;
        }

        // 3. Closed ES module slots.
        {
            let ctx = self.eval_ctx(
                module,
                links,
                static_lex_env,
                coroutines,
                reactive,
                callgraph,
                oracle,
                harness_fid,
                harvest,
                call_closed_callees,
            );
            let mut next_mod_slot_prov = BTreeMap::new();
            if links.has_multi_record_esm() {
                for &sr in &harvest.mod_slot_keys {
                    let stores = links.stored_values(sr);
                    if stores.is_empty() {
                        continue;
                    }
                    let mut acc: Option<BTreeSet<ClosedProvItem>> = Some(BTreeSet::new());
                    let mut any_non_null = false;
                    for &(sfid, sval) in stores {
                        if is_nullish_const_val(module, sval) {
                            continue;
                        }
                        let p =
                            eval_closed_prov_iter(&ctx, Some(ClosedSelfSlot::Mod(sr)), sfid, sval);
                        if let Some(ref ps) = p
                            && ps.is_empty()
                        {
                            continue;
                        }
                        any_non_null = true;
                        if !merge_closed_prov_set(&mut acc, p.as_ref()) {
                            break;
                        }
                    }
                    if any_non_null
                        && let Some(s) = acc
                        && !s.is_empty()
                    {
                        next_mod_slot_prov.insert(sr, s);
                    }
                }
            }
            drop(ctx);
            changed |= next_mod_slot_prov != self.mod_slot_prov;
            self.mod_slot_prov = next_mod_slot_prov;
        }

        // 4. Class heritage, subclass graph, ctor_chain_well_behaved, and sealing.
        for (cidx_u, cls) in self.classes.iter_mut().enumerate() {
            cls.sub_classes.clear();
            cls.class_obj_sealed = self.base_class_obj_sealed[cidx_u];
            cls.class_inst_sealed = self.base_class_inst_sealed[cidx_u];
        }
        if self.classes.iter().any(|c| c.heritage.is_some()) {
            let resolved_supers: Vec<ClosedSuperRef> = {
                let ctx = self.eval_ctx(
                    module,
                    links,
                    static_lex_env,
                    coroutines,
                    reactive,
                    callgraph,
                    oracle,
                    harness_fid,
                    harvest,
                    call_closed_callees,
                );
                (0..n_classes)
                    .map(|cidx_u| {
                        let cidx = cidx_u as u32;
                        let cls = &self.classes[cidx_u];
                        match cls.heritage {
                            None => ClosedSuperRef::Root,
                            Some(hv) => eval_closed_prov_iter(&ctx, None, cls.enclosing_func, hv)
                                .and_then(|set| {
                                    if set.len() == 1
                                        && let Some(&ClosedProvItem::ClassObj(sup)) =
                                            set.iter().next()
                                        && sup != cidx
                                    {
                                        Some(ClosedSuperRef::Internal(sup))
                                    } else {
                                        None
                                    }
                                })
                                .unwrap_or_else(|| {
                                    if reactive.is_direct_sdk_view_class(cls.def_inst) {
                                        ClosedSuperRef::KnownSdkBase(SdkBaseKind::ReactiveView)
                                    } else if reactive.is_direct_sdk_lifecycle_class(cls.def_inst) {
                                        ClosedSuperRef::KnownSdkBase(SdkBaseKind::HostLifecycle)
                                    } else if !has_dyn_global_store
                                        && is_clean_external_base_val(
                                            module,
                                            links,
                                            &harvest.global_written_syms,
                                            cls.enclosing_func,
                                            hv,
                                        )
                                    {
                                        ClosedSuperRef::ExternalBase
                                    } else {
                                        ClosedSuperRef::Unresolved
                                    }
                                }),
                        }
                    })
                    .collect()
            };
            for (cidx_u, resolved_sup) in resolved_supers.into_iter().enumerate() {
                if self.classes[cidx_u].super_ref != resolved_sup {
                    self.classes[cidx_u].super_ref = resolved_sup;
                    changed = true;
                }
            }
        } else {
            for cls in &mut self.classes {
                if cls.super_ref != ClosedSuperRef::Root {
                    cls.super_ref = ClosedSuperRef::Root;
                    changed = true;
                }
            }
        }
        for cidx_u in 0..n_classes {
            let cidx = cidx_u as u32;
            if let ClosedSuperRef::Internal(sup) = self.classes[cidx_u].super_ref
                && let Some(sup_cls) = self.classes.get_mut(sup as usize)
                && !sup_cls.sub_classes.contains(&cidx)
            {
                sup_cls.sub_classes.push(cidx);
            }
        }
        let mut seal_changed = true;
        while seal_changed {
            seal_changed = false;
            for cidx_u in 0..n_classes {
                if !self.classes[cidx_u].class_obj_sealed
                    && let ClosedSuperRef::Internal(sup) = self.classes[cidx_u].super_ref
                    && self.classes[sup as usize].class_obj_sealed
                {
                    self.classes[sup as usize].class_obj_sealed = false;
                    seal_changed = true;
                }
                if !self.classes[cidx_u].class_inst_sealed
                    && let ClosedSuperRef::Internal(sup) = self.classes[cidx_u].super_ref
                    && self.classes[sup as usize].class_inst_sealed
                {
                    self.classes[sup as usize].class_inst_sealed = false;
                    seal_changed = true;
                }
            }
        }
        for cidx_u in 0..n_classes {
            let mut cur = cidx_u as u32;
            let mut visited = HashSet::new();
            let mut ok = true;
            loop {
                if visited.len() >= MAX_CLASS_HIERARCHY || !visited.insert(cur) {
                    ok = false;
                    break;
                }
                let cls = &self.classes[cur as usize];
                if !cls.ctor_self_well_behaved {
                    ok = false;
                    break;
                }
                match cls.super_ref {
                    ClosedSuperRef::Internal(sup) => cur = sup,
                    ClosedSuperRef::Root
                    | ClosedSuperRef::KnownSdkBase(_)
                    | ClosedSuperRef::ExternalBase => break,
                    ClosedSuperRef::Unresolved => {
                        ok = false;
                        break;
                    }
                }
            }
            self.classes[cidx_u].ctor_chain_well_behaved = ok;
        }
        for cidx_u in 0..n_classes {
            let mut subs = vec![cidx_u as u32];
            let mut qi = 0usize;
            let mut ok = true;
            while qi < subs.len() {
                if subs.len() > MAX_CLASS_HIERARCHY {
                    ok = false;
                    break;
                }
                let cur = subs[qi];
                qi += 1;
                let cls = &self.classes[cur as usize];
                if !cls.class_obj_sealed || !cls.ctor_chain_well_behaved || !cls.class_inst_sealed {
                    ok = false;
                    break;
                }
                for &sc in &cls.sub_classes {
                    if !subs.contains(&sc) {
                        subs.push(sc);
                    }
                }
            }
            self.classes[cidx_u].all_subclasses_sealed = ok;
        }

        // 4b. Closed formal parameter provenance across closed non-escaping call sites.
        {
            let mut unclosed_prop_calls: HashSet<Sym> = HashSet::new();
            for &(ciid, psym) in &harvest.all_prop_calls {
                if !call_closed_callees.contains_key(&ciid) {
                    unclosed_prop_calls.insert(psym);
                }
            }
            let mut cand_calls: Vec<Option<Vec<InstId>>> = vec![None; n_funcs];
            for (fi, fd) in module.functions.iter().enumerate() {
                let fid = FuncId::new(fi as u32);
                if Some(fid) == harness_fid
                    || fd.is_external
                    || fd.blocks.is_empty()
                    || harvest.func_has_variadic[fi]
                    || harvest.func_escaped_as_val.get(fi)
                {
                    continue;
                }
                let cg_callers = callgraph.callers_of(fid);
                if cg_callers.iter().any(|&ciid| {
                    links.inst_func(module, ciid) != harness_fid
                        && !call_closed_callees.contains_key(&ciid)
                }) {
                    continue;
                }
                let mut calls = cg_callers.to_vec();
                let ok = if let Some(cidx) = harvest.ctor_owner[fi] {
                    let cls = &self.classes[cidx as usize];
                    let ctor_prop_ok = harvest.ctor_sym.is_none_or(|cs| {
                        !harvest.torn_off_prop_syms.contains(&cs)
                            && !unclosed_prop_calls.contains(&cs)
                    });
                    if !cls.class_obj_sealed || !cls.class_inst_sealed || !ctor_prop_ok {
                        false
                    } else {
                        let mut all_ok = true;
                        for &nc in &harvest.ctor_new_calls[cidx as usize] {
                            if !call_closed_callees.contains_key(&nc) {
                                all_ok = false;
                                break;
                            }
                            if !calls.contains(&nc) {
                                calls.push(nc);
                            }
                        }
                        if all_ok {
                            for &sub in &cls.sub_classes {
                                for &sc in &harvest.ctor_super_calls[sub as usize] {
                                    if !call_closed_callees.contains_key(&sc) {
                                        all_ok = false;
                                        break;
                                    }
                                    if !calls.contains(&sc) {
                                        calls.push(sc);
                                    }
                                }
                                if !all_ok {
                                    break;
                                }
                            }
                        }
                        all_ok
                    }
                } else if let Some((cidx, is_static)) = harvest.method_owner[fi] {
                    harvest.method_sym_of[fi].is_some_and(|msym| {
                        !harvest.torn_off_prop_syms.contains(&msym)
                            && !unclosed_prop_calls.contains(&msym)
                            && if is_static {
                                self.classes[cidx as usize].class_obj_sealed
                                    && !harvest.static_written[cidx as usize].contains(&msym)
                            } else {
                                self.classes[cidx as usize].class_obj_sealed
                                    && self.classes[cidx as usize].class_inst_sealed
                                    && !self.open_callable_written.contains(&msym)
                                    && !self.inst_callable_written[cidx as usize].contains(&msym)
                            }
                    })
                } else if harvest.obj_lit_method_funcs.get(fi) {
                    false
                } else {
                    let mut all_ok = true;
                    if let Some(dcs) = harvest.direct_func_calls.get(&fid) {
                        for &dc in dcs {
                            if !call_closed_callees.contains_key(&dc) {
                                all_ok = false;
                                break;
                            }
                            if !calls.contains(&dc) {
                                calls.push(dc);
                            }
                        }
                    }
                    all_ok
                };
                if ok && !calls.is_empty() {
                    cand_calls[fi] = Some(calls);
                }
            }

            let ctx = self.eval_ctx(
                module,
                links,
                static_lex_env,
                coroutines,
                reactive,
                callgraph,
                oracle,
                harness_fid,
                harvest,
                call_closed_callees,
            );
            let mut next_param_prov = BTreeMap::new();
            for (fi, fd) in module.functions.iter().enumerate() {
                let Some(base_calls) = cand_calls[fi].as_ref() else {
                    continue;
                };
                let fid = FuncId::new(fi as u32);
                let ParamBinding::Precise { formal_base, .. } = param_binding(module, fid) else {
                    continue;
                };
                for (arg_i, &p_val) in fd.params.iter().skip(formal_base).enumerate() {
                    let mut acc: Option<BTreeSet<ClosedProvItem>> = Some(BTreeSet::new());
                    let mut any_non_null = false;
                    let mut call_stack: Vec<InstId> = base_calls.clone();
                    let mut vis_fwd: HashSet<FuncId> = HashSet::from([fid]);
                    while let Some(ciid) = call_stack.pop() {
                        if reactive.is_indirect_callback_call(ciid) {
                            acc = None;
                            break;
                        }
                        let Some(caller_fid) = links.inst_func(module, ciid) else {
                            acc = None;
                            break;
                        };
                        if Some(caller_fid) == harness_fid {
                            match module.inst(ciid).map(|i| &i.op) {
                                Some(Op::Call {
                                    args,
                                    kind: CallKind::New,
                                    ..
                                }) => {
                                    if let Some(&av) = args.get(arg_i)
                                        && !is_nullish_const_val(module, av)
                                    {
                                        // Allow `LifecycleHarness`'s empty `{}` `params` object ONLY on
                                        // `arg_i == 1` of non-escaped `reactive component` constructors (`CallKind::New`).
                                        let pv = peel_movs(module, av);
                                        if arg_i == 1
                                            && let Some(ValueDef::Inst(aiid)) =
                                                module.value(pv).map(|v| v.def)
                                            && harvest
                                                .obj_lits
                                                .get(&aiid)
                                                .is_some_and(|lit| lit.sealed)
                                        {
                                            any_non_null = true;
                                            let single =
                                                BTreeSet::from([ClosedProvItem::ObjLit(aiid)]);
                                            if !merge_closed_prov_set(&mut acc, Some(&single)) {
                                                break;
                                            }
                                        } else {
                                            acc = None;
                                            break;
                                        }
                                    }
                                    continue;
                                }
                                Some(Op::Call {
                                    args,
                                    kind: CallKind::Direct | CallKind::Dynamic,
                                    ..
                                }) => {
                                    if args
                                        .get(arg_i)
                                        .is_some_and(|&av| !is_nullish_const_val(module, av))
                                    {
                                        acc = None;
                                        break;
                                    }
                                    continue;
                                }
                                _ => {
                                    acc = None;
                                    break;
                                }
                            }
                        }
                        match module.inst(ciid).map(|i| &i.op) {
                            Some(Op::Call {
                                args,
                                kind:
                                    CallKind::Direct
                                    | CallKind::Dynamic
                                    | CallKind::New
                                    | CallKind::Super
                                    | CallKind::SuperArrow
                                    | CallKind::ClassInit,
                                ..
                            }) => {
                                if let Some(&av) = args.get(arg_i) {
                                    if is_nullish_const_val(module, av) {
                                        continue;
                                    }
                                    let p = eval_closed_prov_iter(&ctx, None, caller_fid, av);
                                    if let Some(ref ps) = p
                                        && ps.is_empty()
                                    {
                                        continue;
                                    }
                                    any_non_null = true;
                                    if !merge_closed_prov_set(&mut acc, p.as_ref()) {
                                        break;
                                    }
                                }
                            }
                            Some(Op::Call {
                                kind: CallKind::SuperForwardAllArgs,
                                ..
                            }) => {
                                let Some(fwd_calls) = cand_calls[caller_fid.index()].as_ref()
                                else {
                                    acc = None;
                                    break;
                                };
                                if vis_fwd.insert(caller_fid) {
                                    call_stack.extend(fwd_calls.iter().copied());
                                }
                            }
                            _ => {
                                acc = None;
                                break;
                            }
                        }
                    }
                    if any_non_null
                        && let Some(s) = acc
                        && !s.is_empty()
                    {
                        next_param_prov.insert(p_val, s);
                    }
                }
            }
            drop(ctx);
            changed |= next_param_prov != self.param_prov;
            self.param_prov = next_param_prov;
        }

        // 5. Static & instance fields (plus bridged reactive setter writes).
        let mut bridged_setter_writes: Vec<(u32, Sym, Option<BTreeSet<ClosedProvItem>>)> =
            Vec::new();
        let mut open_written_props: HashSet<Sym> = HashSet::new();
        {
            let ctx = self.eval_ctx(
                module,
                links,
                static_lex_env,
                coroutines,
                reactive,
                callgraph,
                oracle,
                harness_fid,
                harvest,
                call_closed_callees,
            );
            let mut static_acc: BTreeMap<(u32, Sym), Option<BTreeSet<ClosedProvItem>>> =
                BTreeMap::new();
            let mut inst_acc: BTreeMap<(u32, Sym), Option<BTreeSet<ClosedProvItem>>> =
                BTreeMap::new();
            let mut next_open_callable = harvest.open_callable_written_base.clone();
            let mut next_inst_callable: Vec<HashSet<Sym>> = vec![HashSet::new(); n_classes];

            for &(sfid, sobj, sname, sval) in &harvest.all_named_stores {
                let may_be_callable = !definitely_not_callable(module, sval);
                let Some(obj_prov) = eval_closed_prov_iter(&ctx, None, sfid, sobj) else {
                    if !is_fresh_plain_alloc_val(module, sobj) {
                        open_written_props.insert(sname);
                        if may_be_callable {
                            next_open_callable.insert(sname);
                        }
                    }
                    continue;
                };
                if may_be_callable {
                    for item in &obj_prov {
                        match *item {
                            ClosedProvItem::ClassInstExact(cidx)
                            | ClosedProvItem::ClassInstSubtree(cidx) => {
                                let has_own_prop_override = module.func(sfid).is_some_and(|fd| {
                                    fd.blocks.iter().any(|&b| {
                                        module.block(b).is_some_and(|bb| {
                                            bb.insts.iter().any(|&i| {
                                                matches!(
                                                    module.inst(i).map(|ins| &ins.op),
                                                    Some(Op::StoreOwnPropName { name, .. })
                                                        if *name == sname
                                                )
                                            })
                                        })
                                    })
                                });
                                for rc in related_class_family(&self.classes, cidx) {
                                    let cls_def = self.classes[rc as usize].def_inst;
                                    if has_own_prop_override
                                        || reactive.bridge_for(cls_def, sname).is_none()
                                    {
                                        next_inst_callable[rc as usize].insert(sname);
                                    }
                                }
                            }
                            ClosedProvItem::Callable(_)
                            | ClosedProvItem::ModuleNs(_)
                            | ClosedProvItem::ReactiveWrapper(_) => {
                                next_open_callable.insert(sname);
                            }
                            ClosedProvItem::ClassObj(_) | ClosedProvItem::ObjLit(_) => {}
                        }
                    }
                }
                if n_classes == 0 || is_nullish_const_val(module, sval) {
                    continue;
                }
                let val_prov = eval_closed_prov_iter(&ctx, None, sfid, sval);
                if let Some(ref ps) = val_prov
                    && ps.is_empty()
                {
                    continue;
                }
                for item in obj_prov {
                    match item {
                        ClosedProvItem::ClassObj(cidx) => {
                            let entry = static_acc
                                .entry((cidx, sname))
                                .or_insert_with(|| Some(BTreeSet::new()));
                            let _ = merge_closed_prov_set(entry, val_prov.as_ref());
                        }
                        ClosedProvItem::ClassInstExact(cidx)
                        | ClosedProvItem::ClassInstSubtree(cidx) => {
                            for rc in related_class_family(&self.classes, cidx) {
                                let cls_def = self.classes[rc as usize].def_inst;
                                if let Some(bridge) = reactive.bridge_for(cls_def, sname) {
                                    if bridge.setter.is_some() {
                                        bridged_setter_writes.push((
                                            rc,
                                            bridge.backing_prop,
                                            val_prov.clone(),
                                        ));
                                    }
                                } else {
                                    let entry = inst_acc
                                        .entry((rc, sname))
                                        .or_insert_with(|| Some(BTreeSet::new()));
                                    let _ = merge_closed_prov_set(entry, val_prov.as_ref());
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            drop(ctx);
            changed |= next_open_callable != self.open_callable_written;
            self.open_callable_written = next_open_callable;
            changed |= next_inst_callable != self.inst_callable_written;
            self.inst_callable_written = next_inst_callable;

            let mut next_static_field_prov = BTreeMap::new();
            let mut next_inst_field_prov = BTreeMap::new();
            if n_classes > 0 {
                for ((cidx, sname), opt_set) in static_acc {
                    let cls = &self.classes[cidx as usize];
                    if cls.class_obj_sealed
                        && cls.sub_classes.is_empty()
                        && !cls.static_accessors.contains(&sname)
                        && !cls.static_methods.contains_key(&sname)
                        && let Some(s) = opt_set
                        && !s.is_empty()
                    {
                        next_static_field_prov.insert((cidx, sname), s);
                    }
                }
                for ((cidx, sname), opt_set) in inst_acc {
                    let is_host_prop = reactive.is_host_injected_inst_prop(sname);
                    let cls = &self.classes[cidx as usize];
                    if !is_host_prop
                        && !open_written_props.contains(&sname)
                        && cls.class_inst_sealed
                        && !cls.instance_accessors.contains(&sname)
                        && !cls.instance_methods.contains_key(&sname)
                        && let Some(s) = opt_set
                        && !s.is_empty()
                    {
                        next_inst_field_prov.insert((cidx, sname), s);
                    }
                }
            }
            changed |= next_static_field_prov != self.static_field_prov;
            self.static_field_prov = next_static_field_prov;
            changed |= next_inst_field_prov != self.inst_field_prov;
            self.inst_field_prov = next_inst_field_prov;
        }

        // 5b. reactive reactive wrapper & `@Provide` / `@Consume` provenance (`#97(a)`).
        {
            let ctx = self.eval_ctx(
                module,
                links,
                static_lex_env,
                coroutines,
                reactive,
                callgraph,
                oracle,
                harness_fid,
                harvest,
                call_closed_callees,
            );
            let unwrap_items = |raw: Option<BTreeSet<ClosedProvItem>>,
                                cur_wp: &BTreeMap<InstId, BTreeSet<ClosedProvItem>>|
             -> Option<BTreeSet<ClosedProvItem>> {
                let set = raw?;
                if set.is_empty() {
                    return Some(set);
                }
                let mut out = BTreeSet::new();
                for it in set {
                    match it {
                        ClosedProvItem::ReactiveWrapper(wiid) => {
                            let inner = cur_wp.get(&wiid)?;
                            out.extend(inner.iter().copied());
                        }
                        other => {
                            out.insert(other);
                        }
                    }
                    if out.len() > MAX_CLOSED_PROV {
                        return None;
                    }
                }
                Some(out)
            };

            let mut wrapper_acc: BTreeMap<InstId, Option<BTreeSet<ClosedProvItem>>> =
                BTreeMap::new();
            let mut two_way_links: Vec<(InstId, InstId)> = Vec::new();

            for (w_iid, wcall) in reactive.wrapper_calls_iter() {
                if harvest.unsealed_wrappers.contains(&w_iid) {
                    continue;
                }
                match wcall.kind {
                    ReactiveWrapperKind::ChannelBacked => {}
                    ReactiveWrapperKind::ObservedLocal
                    | ReactiveWrapperKind::SynchedOneWay
                    | ReactiveWrapperKind::SynchedTwoWay
                    | ReactiveWrapperKind::SynchedObjectLink => {
                        let entry = wrapper_acc
                            .entry(w_iid)
                            .or_insert_with(|| Some(BTreeSet::new()));
                        if let Some(init_v) = wcall.init_arg
                            && !is_nullish_const_val(module, init_v)
                        {
                            let raw = eval_closed_prov_iter(&ctx, None, wcall.func, init_v);
                            if let Some(ref raw_set) = raw {
                                if raw_set.is_empty() {
                                    continue;
                                }
                                if wcall.kind == ReactiveWrapperKind::SynchedTwoWay {
                                    for it in raw_set {
                                        if let ClosedProvItem::ReactiveWrapper(src_w) = *it {
                                            two_way_links.push((w_iid, src_w));
                                        }
                                    }
                                }
                            }
                            let unwrapped = unwrap_items(raw, &self.wrapper_prov);
                            let _ = merge_closed_prov_set(entry, unwrapped.as_ref());
                        }
                    }
                    ReactiveWrapperKind::ContextConsume { alias } => {
                        if reactive.has_dynamic_provide_alias() || !reactive.has_provider_for(alias)
                        {
                            wrapper_acc.insert(w_iid, None);
                        } else {
                            let entry = wrapper_acc
                                .entry(w_iid)
                                .or_insert_with(|| Some(BTreeSet::new()));
                            if let Some(prov) = self.provide_prov.get(&alias) {
                                let _ = merge_closed_prov_set(entry, Some(prov));
                            }
                        }
                    }
                }
            }

            // Direct `.set(v)` / `.reset(v)` writes (ignoring getter/setter bridge bodies
            // only when `v` is the setter's own formal parameter AND already accounted for
            // via `bridged_setter_writes`? No: evaluating `wsite` in setter uses `param_prov`,
            // EXCEPT bridged setters are called implicitly via `this.prop = v`, not `Op::Call`,
            // so `param_prov` of setter's `newValue` would be `None`! Skip recognized bridge
            // setter functions here since `bridged_setter_writes` handles `this.prop = v`!).
            let bridge_setter_funcs: HashSet<FuncId> = self
                .classes
                .iter()
                .flat_map(|cls| reactive.bridges_of_class(cls.def_inst).iter())
                .filter_map(|b| b.setter)
                .collect();

            for (_call_iid, wsite) in reactive.wrapper_method_calls_iter() {
                let WrapperMethodOp::Set(val_arg) = wsite.op else {
                    continue;
                };
                if bridge_setter_funcs.contains(&wsite.func) {
                    continue;
                }
                let Some(recv_prov) = eval_closed_prov_iter(&ctx, None, wsite.func, wsite.recv)
                else {
                    continue;
                };
                if is_nullish_const_val(module, val_arg) {
                    continue;
                }
                let val_prov = unwrap_items(
                    eval_closed_prov_iter(&ctx, None, wsite.func, val_arg),
                    &self.wrapper_prov,
                );
                if let Some(ref ps) = val_prov
                    && ps.is_empty()
                {
                    continue;
                }
                for r_item in recv_prov {
                    if let ClosedProvItem::ReactiveWrapper(target_w) = r_item {
                        let entry = wrapper_acc
                            .entry(target_w)
                            .or_insert_with(|| Some(BTreeSet::new()));
                        let _ = merge_closed_prov_set(entry, val_prov.as_ref());
                    }
                }
            }

            // Bridged `this.<prop> = val` writes and open-receiver poison on bridged props.
            for (rc, backing_prop, val_prov_raw) in bridged_setter_writes {
                let unwrapped = unwrap_items(val_prov_raw, &self.wrapper_prov);
                if let Some(bset) = self.inst_field_prov.get(&(rc, backing_prop)) {
                    for bitem in bset {
                        if let ClosedProvItem::ReactiveWrapper(target_w) = *bitem {
                            let entry = wrapper_acc
                                .entry(target_w)
                                .or_insert_with(|| Some(BTreeSet::new()));
                            let _ = merge_closed_prov_set(entry, unwrapped.as_ref());
                        }
                    }
                }
            }
            for cls in &self.classes {
                for bridge in reactive.bridges_of_class(cls.def_inst) {
                    if open_written_props.contains(&bridge.prop)
                        && let Some(cidx) = harvest
                            .class_by_inst
                            .get(cls.def_inst.index())
                            .copied()
                            .flatten()
                        && let Some(bset) = self.inst_field_prov.get(&(cidx, bridge.backing_prop))
                    {
                        for bitem in bset {
                            if let ClosedProvItem::ReactiveWrapper(target_w) = *bitem {
                                wrapper_acc.insert(target_w, None);
                            }
                        }
                    }
                }
            }

            // Propagate two-way `@Link` writes back to source wrapper.
            for (child_w, parent_w) in two_way_links {
                let child_val = wrapper_acc.get(&child_w).cloned().flatten();
                let entry = wrapper_acc
                    .entry(parent_w)
                    .or_insert_with(|| Some(BTreeSet::new()));
                let _ = merge_closed_prov_set(entry, child_val.as_ref());
            }

            // Collect `@Consume(alias)` writes (and unsealed `@Consume` wrappers) so
            // bidirectional `@Provide(alias)` <-> `@Consume(alias)` sync stays sound (`S10.5`).
            let mut consume_writes_by_alias: BTreeMap<Sym, Option<BTreeSet<ClosedProvItem>>> =
                BTreeMap::new();
            for &unsealed_w in &harvest.unsealed_wrappers {
                if let Some(ReactiveWrapperKind::ContextConsume { alias }) =
                    reactive.wrapper_kind(unsealed_w)
                {
                    consume_writes_by_alias.insert(alias, None);
                }
            }
            for (&w_iid, opt_set) in &wrapper_acc {
                if let Some(ReactiveWrapperKind::ContextConsume { alias }) =
                    reactive.wrapper_kind(w_iid)
                {
                    match opt_set {
                        None => {
                            consume_writes_by_alias.insert(alias, None);
                        }
                        Some(s) if !s.is_empty() => {
                            let entry = consume_writes_by_alias
                                .entry(alias)
                                .or_insert_with(|| Some(BTreeSet::new()));
                            let _ = merge_closed_prov_set(entry, Some(s));
                        }
                        Some(_) => {}
                    }
                }
            }

            let mut next_wrapper_prov = BTreeMap::new();
            for (w_iid, opt_set) in wrapper_acc {
                if !harvest.unsealed_wrappers.contains(&w_iid)
                    && let Some(s) = opt_set
                    && !s.is_empty()
                {
                    next_wrapper_prov.insert(w_iid, s);
                }
            }
            drop(ctx);
            let prev_wrapper_prov = std::mem::replace(&mut self.wrapper_prov, next_wrapper_prov);

            // Compute `provide_prov` from `addProvidedVar(alias, wrapper_or_val)` + `@Consume` writes,
            // and propagate merged provider provenance (or open-write poison) back to `@Provide`
            // and `@Consume` wrappers.
            let mut provider_wrappers_by_alias: BTreeMap<Sym, Vec<InstId>> = BTreeMap::new();
            let ctx = self.eval_ctx(
                module,
                links,
                static_lex_env,
                coroutines,
                reactive,
                callgraph,
                oracle,
                harness_fid,
                harvest,
                call_closed_callees,
            );
            let mut next_provide_prov = BTreeMap::new();
            let mut poisoned_provide_aliases: HashSet<Sym> = HashSet::new();
            if !reactive.has_dynamic_provide_alias() {
                for (&alias, sites) in reactive.all_providers() {
                    if sites.is_empty() {
                        continue;
                    }
                    let mut acc: Option<BTreeSet<ClosedProvItem>> = Some(BTreeSet::new());
                    let mut any_non_null = false;
                    for psite in sites {
                        if is_nullish_const_val(module, psite.value) {
                            continue;
                        }
                        let raw = eval_closed_prov_iter(&ctx, None, psite.func, psite.value);
                        if let Some(ref raw_set) = raw {
                            for it in raw_set {
                                if let ClosedProvItem::ReactiveWrapper(pw) = *it {
                                    provider_wrappers_by_alias
                                        .entry(alias)
                                        .or_default()
                                        .push(pw);
                                }
                            }
                        }
                        let unwrapped = unwrap_items(raw, &self.wrapper_prov);
                        if let Some(ref us) = unwrapped
                            && us.is_empty()
                        {
                            continue;
                        }
                        any_non_null = true;
                        if !merge_closed_prov_set(&mut acc, unwrapped.as_ref()) {
                            break;
                        }
                    }
                    if let Some(cons_write) = consume_writes_by_alias.get(&alias) {
                        any_non_null = true;
                        let _ = merge_closed_prov_set(&mut acc, cons_write.as_ref());
                    }
                    match acc {
                        Some(s) if any_non_null && !s.is_empty() => {
                            next_provide_prov.insert(alias, s);
                        }
                        None => {
                            poisoned_provide_aliases.insert(alias);
                        }
                        _ => {}
                    }
                }
            }
            drop(ctx);
            for alias in &poisoned_provide_aliases {
                if let Some(pws) = provider_wrappers_by_alias.get(alias) {
                    for &pw in pws {
                        self.wrapper_prov.remove(&pw);
                    }
                }
            }
            for (&alias, pset) in &next_provide_prov {
                if let Some(pws) = provider_wrappers_by_alias.get(&alias) {
                    for &pw in pws {
                        if !harvest.unsealed_wrappers.contains(&pw) {
                            let entry = self.wrapper_prov.entry(pw).or_default();
                            entry.extend(pset.iter().copied());
                            if entry.len() > MAX_CLOSED_PROV {
                                self.wrapper_prov.remove(&pw);
                            }
                        }
                    }
                }
            }
            for (w_iid, wcall) in reactive.wrapper_calls_iter() {
                if harvest.unsealed_wrappers.contains(&w_iid) {
                    continue;
                }
                if let ReactiveWrapperKind::ContextConsume { alias } = wcall.kind {
                    if reactive.has_dynamic_provide_alias()
                        || !reactive.has_provider_for(alias)
                        || poisoned_provide_aliases.contains(&alias)
                    {
                        self.wrapper_prov.remove(&w_iid);
                    } else if let Some(pset) = next_provide_prov.get(&alias) {
                        self.wrapper_prov.insert(w_iid, pset.clone());
                    }
                }
            }
            changed |= self.wrapper_prov != prev_wrapper_prov;
            changed |= next_provide_prov != self.provide_prov;
            self.provide_prov = next_provide_prov;
        }

        // 6. Synchronous function return provenance.
        {
            let ctx = self.eval_ctx(
                module,
                links,
                static_lex_env,
                coroutines,
                reactive,
                callgraph,
                oracle,
                harness_fid,
                harvest,
                call_closed_callees,
            );
            let mut ret_updates: Vec<(usize, Option<BTreeSet<ClosedProvItem>>)> = Vec::new();
            for &fid in &harvest.sync_return_funcs {
                let fi = fid.index();
                let rvs = &harvest.func_sync_returns[fi];
                let mut acc: Option<BTreeSet<ClosedProvItem>> = Some(BTreeSet::new());
                let mut any_non_null = false;
                for &rv in rvs {
                    if is_nullish_const_val(module, rv) {
                        continue;
                    }
                    let p = eval_closed_prov_iter(&ctx, None, fid, rv);
                    if let Some(ref ps) = p
                        && ps.is_empty()
                    {
                        continue;
                    }
                    any_non_null = true;
                    if !merge_closed_prov_set(&mut acc, p.as_ref()) {
                        break;
                    }
                }
                let next_val = acc.filter(|s| any_non_null && !s.is_empty());
                if self.func_ret_prov[fi] != next_val {
                    ret_updates.push((fi, next_val));
                }
            }
            drop(ctx);
            if !ret_updates.is_empty() {
                changed = true;
                for (fi, next_val) in ret_updates {
                    self.func_ret_prov[fi] = next_val;
                }
            }
        }
        changed
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "certifies all non-base-complete call sites against current round provenance"
    )]
    fn certify_all_calls(
        &self,
        module: &Module,
        links: &ModuleLinkTable,
        static_lex_env: &StaticLexEnvIndex,
        coroutines: &CoroutineIndex,
        reactive: &ReactiveModelIndex,
        callgraph: &CallGraph,
        oracle: &dyn ClosedDispatchOracle,
        harness_fid: Option<FuncId>,
        harvest: &ClosedHarvest,
        base_closed_callees: &BTreeMap<InstId, Vec<FuncId>>,
        call_closed_callees: &BTreeMap<InstId, Vec<FuncId>>,
    ) -> BTreeMap<InstId, Vec<FuncId>> {
        let eval_ctx = self.eval_ctx(
            module,
            links,
            static_lex_env,
            coroutines,
            reactive,
            callgraph,
            oracle,
            harness_fid,
            harvest,
            call_closed_callees,
        );
        let mut next = base_closed_callees.clone();
        for (call_iid, edge) in callgraph.sites() {
            if edge.resolution_complete {
                continue;
            }
            let base_cals = callgraph.callees_of_call_at(call_iid);
            if let Some(certified) =
                certify_call_site_callees(&eval_ctx, call_iid, edge.caller, base_cals)
            {
                next.insert(call_iid, certified);
            }
        }
        next
    }
}

#[inline]
fn coroutine_idx_ref(c: &CoroutineIndex) -> &CoroutineIndex {
    c
}

fn related_class_family(classes: &[ClosedClassInfo], cidx: u32) -> Vec<u32> {
    let mut rel = vec![cidx];
    let mut cur = cidx;
    let mut vis = HashSet::new();
    while vis.len() < MAX_CLASS_HIERARCHY
        && vis.insert(cur)
        && let ClosedSuperRef::Internal(sup) = classes[cur as usize].super_ref
    {
        if !rel.contains(&sup) {
            rel.push(sup);
        }
        cur = sup;
    }
    let mut qi = 0usize;
    while qi < rel.len() && rel.len() <= MAX_CLASS_HIERARCHY {
        let rc = rel[qi];
        qi += 1;
        for &sc in &classes[rc as usize].sub_classes {
            if !rel.contains(&sc) {
                rel.push(sc);
            }
        }
    }
    rel
}

fn receiver_item_matches_owner(
    classes: &[ClosedClassInfo],
    item: ClosedProvItem,
    owner_cidx: u32,
    is_static: bool,
) -> bool {
    if is_static {
        match item {
            ClosedProvItem::ClassObj(rc) => is_subclass_or_eq(classes, rc, owner_cidx),
            _ => false,
        }
    } else {
        match item {
            ClosedProvItem::ClassInstExact(rc) => is_subclass_or_eq(classes, rc, owner_cidx),
            ClosedProvItem::ClassInstSubtree(rc) => {
                is_subclass_or_eq(classes, rc, owner_cidx)
                    && classes
                        .get(rc as usize)
                        .is_some_and(|c| c.all_subclasses_sealed)
            }
            _ => false,
        }
    }
}

fn is_internal_body_func(module: &Module, f: FuncId) -> bool {
    module
        .func(f)
        .is_some_and(|fd| !fd.is_external && !fd.blocks.is_empty())
}

fn certify_call_site_callees(
    ctx: &ClosedEvalCtx<'_>,
    call_iid: InstId,
    caller: FuncId,
    base_callees: &[FuncId],
) -> Option<Vec<FuncId>> {
    if base_callees
        .iter()
        .any(|&f| !is_internal_body_func(ctx.module, f))
    {
        return None;
    }
    let inst = ctx.module.inst(call_iid)?;
    let Op::Call {
        callee, this, kind, ..
    } = &inst.op
    else {
        return None;
    };
    match kind {
        CallKind::New => {
            let prov = eval_closed_prov_iter(ctx, None, caller, *callee)?;
            if prov.is_empty() {
                return None;
            }
            let mut targets = BTreeSet::new();
            for item in prov {
                let ClosedProvItem::ClassObj(cidx) = item else {
                    return None;
                };
                let cls = ctx.classes.get(cidx as usize)?;
                if !cls.ctor_chain_well_behaved || !is_internal_body_func(ctx.module, cls.ctor) {
                    return None;
                }
                targets.insert(cls.ctor);
            }
            if !base_callees.iter().all(|bc| targets.contains(bc)) {
                return None;
            }
            Some(targets.into_iter().collect())
        }
        CallKind::Super | CallKind::SuperForwardAllArgs => {
            let owner_cidx = ctx
                .harvest
                .method_owner
                .get(caller.index())
                .copied()
                .flatten()
                .map(|(c, _)| c)
                .or_else(|| {
                    ctx.harvest
                        .ctor_owner
                        .get(caller.index())
                        .copied()
                        .flatten()
                })?;
            let ClosedSuperRef::Internal(sup) = ctx.classes.get(owner_cidx as usize)?.super_ref
            else {
                return None;
            };
            let scls = ctx.classes.get(sup as usize)?;
            if !scls.ctor_chain_well_behaved || !is_internal_body_func(ctx.module, scls.ctor) {
                return None;
            }
            if !base_callees.iter().all(|&bc| bc == scls.ctor) {
                return None;
            }
            Some(vec![scls.ctor])
        }
        CallKind::Direct | CallKind::Dynamic | CallKind::SuperArrow | CallKind::ClassInit => {
            let pcal = peel_movs(ctx.module, *callee);
            let recv_matches = match ctx.module.value(pcal).map(|v| v.def) {
                Some(ValueDef::Inst(ciid)) => match ctx.module.inst(ciid).map(|i| &i.op) {
                    Some(Op::LoadProp { object, .. }) => this
                        .is_none_or(|t| peel_movs(ctx.module, t) == peel_movs(ctx.module, *object)),
                    Some(Op::LoadSuper { this_value, .. }) => this.is_none_or(|t| {
                        peel_movs(ctx.module, t) == peel_movs(ctx.module, *this_value)
                    }),
                    _ => true,
                },
                _ => true,
            };
            if !recv_matches {
                return None;
            }
            let prov = eval_closed_prov_iter(ctx, None, caller, *callee)?;
            if prov.is_empty() {
                return None;
            }
            let mut targets = BTreeSet::new();
            for item in prov {
                let ClosedProvItem::Callable(mfid) = item else {
                    return None;
                };
                if !is_internal_body_func(ctx.module, mfid) {
                    return None;
                }
                targets.insert(mfid);
            }
            if !base_callees.iter().all(|bc| targets.contains(bc)) {
                return None;
            }
            Some(targets.into_iter().collect())
        }
        CallKind::Apply => {
            let prov = eval_closed_prov_iter(ctx, None, caller, *callee)?;
            if prov.is_empty() {
                return None;
            }
            let mut targets = BTreeSet::new();
            let mut this_prov_lazy: Option<Option<BTreeSet<ClosedProvItem>>> = None;
            for item in prov {
                let ClosedProvItem::Callable(mfid) = item else {
                    return None;
                };
                if !is_internal_body_func(ctx.module, mfid) {
                    return None;
                }
                if let Some((owner_cidx, is_static)) = ctx
                    .harvest
                    .method_owner
                    .get(mfid.index())
                    .copied()
                    .flatten()
                {
                    let t_val = (*this)?;
                    let tp_opt = this_prov_lazy
                        .get_or_insert_with(|| eval_closed_prov_iter(ctx, None, caller, t_val));
                    let tp = tp_opt.as_ref()?;
                    if tp.is_empty()
                        || !tp.iter().all(|it| {
                            receiver_item_matches_owner(ctx.classes, *it, owner_cidx, is_static)
                        })
                    {
                        return None;
                    }
                }
                targets.insert(mfid);
            }
            if !base_callees.iter().all(|bc| targets.contains(bc)) {
                return None;
            }
            Some(targets.into_iter().collect())
        }
        CallKind::NewSpread | CallKind::SuperSpread => None,
    }
}

pub(crate) fn scan_has_dyn_global_store(module: &Module) -> bool {
    for fd in &module.functions {
        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                if let Op::StorePropDyn { object, key, .. }
                | Op::StoreOwnPropDyn { object, key, .. } = &inst.op
                {
                    let po = peel_movs(module, *object);
                    let is_glob = matches!(
                        module.value(po).and_then(|v| match v.def {
                            ValueDef::Inst(gi) => module.inst(gi).map(|i| &i.op),
                            _ => None,
                        }),
                        Some(Op::LoadGlobalObject)
                    );
                    if is_glob && !matches!(classify_dyn_prop_key(module, *key), FieldKey::Named(_))
                    {
                        return true;
                    }
                }
            }
        }
    }
    false
}
