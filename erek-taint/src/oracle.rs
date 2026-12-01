//! The taint problem's alias-oracle switch (`design/analysis.md`):
//! rung 0 ([`Rung0AliasOracle`], the trivial baseline), rung 1
//! ([`Rung1AliasOracle`], the demand-driven backward points-to engine),
//! or rung 2 ([`Rung2AliasOracle`], the whole-module context-sensitive
//! PTA), selected by [`crate::driver::TaintConfig::alias_rung`].
//!
//! ## What the refined arms change for the flow functions
//!
//! - [`Oracle::site_info_at`] — the point-aware resolution used by the
//!   store/load rules and summary endpoints. Rung 0: the local def-chain
//!   walk. Rung 1: the engine's memoized interprocedural query WHEN it is
//!   complete and balanced, else the rung-0 answer (the sound floor —
//!   the engine can only ever make keying *more* precise, never less
//!   sound; see `erek_analysis::dataflow::alias` module docs). Rung 2:
//!   the PTA's fixed-point answer under the same completeness rule.
//! - [`Oracle::aliases_of_store`] — client-side store-base alias
//!   resolution: a taint written to the heap at a
//!   store is re-keyed by the REFINED sites of the store's base. This
//!   lives here and not inside the trait impl because re-keying needs
//!   the fact algebra (`TaintFact`), which the `F`-generic
//!   `AliasOracle<F>` seam deliberately cannot express — the trait
//!   method stays for key-level oracles (rung 0: empty) and later
//!   value-level rebasing.
//! - [`Oracle::lex_env_at`] — the rung-2-only environment-identity
//!   channel: `None` on rungs 0/1 (the legacy `(level, slot)` keying
//!   stands); `Some(answer)` on rung 2, consumed by the lexical-slot
//!   rules in `problem.rs` (b2).

use std::cell::RefCell;
use std::sync::Arc;

use erek_analysis::callgraph::{ClosedDispatchIndex, ClosedDispatchOracle};
use erek_analysis::dataflow::alias::Rung1AliasOracle;
use erek_analysis::dataflow::heap::{
    self, AliasOracle, AllocSiteSet, FieldChain, FieldKey, Rung0AliasOracle,
    SingletonSiteClassifier, SiteInfo,
};
use erek_analysis::dataflow::pta::{EnvAnswer, Rung2AliasOracle};
use erek_ir::{FuncId, InstId, Module, ValueId};

use crate::fact::{HeapKey, TaintBase, TaintFact};
use crate::problem::DetHashMap;

/// Memoized local def-chain resolution cache (`ValueId -> SiteInfo`) shared by
/// refined oracle arms (`Rung1`, `Rung2`) so fallback floor queries run in `O(1)`
/// amortized via deterministic integer hashing without `SipHasher` overhead (`#78`, `#84`, `#99`).
#[derive(Default)]
pub struct ResolveMemo(RefCell<DetHashMap<ValueId, SiteInfo>>);

impl ResolveMemo {
    #[inline]
    fn resolve_with(&self, module: &Module, value: ValueId) -> SiteInfo {
        if let Some(hit) = self.0.borrow().get(&value) {
            return hit.clone();
        }
        let info = heap::resolve_alloc_sites(module, value);
        self.0.borrow_mut().insert(value, info.clone());
        info
    }

    #[inline]
    fn resolve_contains(&self, module: &Module, value: ValueId, site: InstId) -> bool {
        if let Some(hit) = self.0.borrow().get(&value) {
            return hit.sites.contains(site);
        }
        let info = heap::resolve_alloc_sites(module, value);
        let matched = info.sites.contains(site);
        self.0.borrow_mut().insert(value, info);
        matched
    }

    #[inline]
    fn resolve_intersects(&self, module: &Module, value: ValueId, target: &AllocSiteSet) -> bool {
        if let Some(hit) = self.0.borrow().get(&value) {
            return hit.sites.intersects(target);
        }
        let info = heap::resolve_alloc_sites(module, value);
        let matched = info.sites.intersects(target);
        self.0.borrow_mut().insert(value, info);
        matched
    }
}

/// The oracle the [`crate::problem::TaintProblem`] runs against.
#[expect(
    clippy::large_enum_variant,
    reason = "Oracle is instantiated once per TaintProblem and never stored in collections"
)]
pub enum Oracle<'m> {
    /// Rung 0: local def chains only.
    Rung0(Rung0AliasOracle<'m>),
    /// Rung 1: the demand-driven engine + memoized rung-0 fallback.
    Rung1(Rung1AliasOracle<'m>, ResolveMemo),
    /// Rung 2: the whole-module PTA + memoized rung-0 fallback.
    Rung2(Rung2AliasOracle<'m>, ResolveMemo),
}

impl<'m> Oracle<'m> {
    /// Construct a [`Self::Rung1`] oracle with an empty fallback memo.
    #[must_use]
    pub fn rung1(engine: Rung1AliasOracle<'m>) -> Self {
        Self::Rung1(engine, ResolveMemo::default())
    }

    /// Construct a [`Self::Rung2`] oracle with an empty fallback memo.
    #[must_use]
    pub fn rung2(pta: Rung2AliasOracle<'m>) -> Self {
        Self::Rung2(pta, ResolveMemo::default())
    }

    /// The rung-0 local def-chain resolution (identical on all arms —
    /// the floor every refined answer is checked against), memoized per `ValueId`.
    pub fn resolve(&self, value: ValueId) -> SiteInfo {
        match self {
            Oracle::Rung0(o) => o.resolve(value),
            Oracle::Rung1(o, memo) => memo.resolve_with(o.module(), value),
            Oracle::Rung2(o, memo) => memo.resolve_with(o.module(), value),
        }
    }

    /// The point-aware resolution: the refined arms answer through
    /// their engines when the answer is complete; rung 0 (and any
    /// imprecise query) answers with the memoized local def chain, gated by
    /// [`SingletonSiteClassifier`] (`D5`).
    pub fn site_info_at(&self, value: ValueId, at: InstId) -> SiteInfo {
        match self {
            Oracle::Rung0(o) => o.site_info_at(value, at),
            Oracle::Rung1(o, memo) => {
                let ans = o.query(value, at);
                let raw = if ans.precise_for_keying() {
                    SiteInfo {
                        sites: ans.sites,
                        has_phi: ans.has_phi,
                        has_unknown: false,
                    }
                } else {
                    memo.resolve_with(o.module(), value)
                };
                o.singletons().gate_site_info(raw)
            }
            Oracle::Rung2(o, memo) => {
                let ans = o.query(value, at);
                let raw = if ans.precise_for_keying() {
                    SiteInfo {
                        sites: ans.sites,
                        has_phi: ans.has_phi,
                        has_unknown: false,
                    }
                } else {
                    memo.resolve_with(o.module(), value)
                };
                o.singletons().gate_site_info(raw)
            }
        }
    }

    /// Borrow the active [`SingletonSiteClassifier`] (`D5`).
    #[must_use]
    pub fn singletons(&self) -> &SingletonSiteClassifier {
        match self {
            Oracle::Rung0(o) => o.singletons(),
            Oracle::Rung1(o, _) => o.singletons(),
            Oracle::Rung2(o, _) => o.singletons(),
        }
    }

    /// Whether `site` executes at most once in a concrete program run (`D5`).
    #[must_use]
    pub fn is_concrete_singleton_site(&self, site: InstId) -> bool {
        match self {
            Oracle::Rung0(o) => o.is_concrete_singleton_site(site),
            Oracle::Rung1(o, _) => o.is_concrete_singleton_site(site),
            Oracle::Rung2(o, _) => o.is_concrete_singleton_site(site),
        }
    }

    /// The MAY-direction site query (`CallGraph::refine_with_points_to`
    /// consumer discipline): the
    /// refined arms return the engine's answer when it is complete
    /// modulo the recorded call graph (`complete_for_resolution` —
    /// may-direction consumers accept what negative decisions must
    /// not); anything incomplete, and rung 0, falls back to the local
    /// def-chain walk (the sound floor, partial sites included).
    pub fn may_sites_at(&self, value: ValueId, at: InstId) -> AllocSiteSet {
        match self {
            Oracle::Rung0(o) => o.resolve(value).sites,
            Oracle::Rung1(o, _) => {
                let ans = o.query(value, at);
                if ans.complete_for_resolution() {
                    ans.sites
                } else {
                    self.resolve(value).sites
                }
            }
            Oracle::Rung2(o, _) => {
                let ans = o.query(value, at);
                if ans.complete_for_resolution() {
                    ans.sites
                } else {
                    self.resolve(value).sites
                }
            }
        }
    }

    /// Union of local def-chain allocation sites and any engine-recorded
    /// allocation sites for `value` (retaining known sites even when
    /// `has_unknown` is `true`).
    pub fn known_sites_at(&self, value: ValueId, at: InstId) -> AllocSiteSet {
        let mut out = self.resolve(value).sites;
        match self {
            Oracle::Rung0(_) => {}
            Oracle::Rung1(o, _) => out.union_with(&o.query(value, at).sites),
            Oracle::Rung2(o, _) => out.union_with(&o.query(value, at).sites),
        }
        out
    }

    /// Whether `site` is contained in `self.known_sites_at(value, at)`, evaluated
    /// without unioning or cloning `AllocSiteSet` on fallback-memo hits (`#99`).
    #[must_use]
    pub fn known_sites_contain(&self, value: ValueId, at: InstId, site: InstId) -> bool {
        match self {
            Oracle::Rung0(o) => o.resolve(value).sites.contains(site),
            Oracle::Rung1(o, memo) => {
                memo.resolve_contains(o.module(), value, site)
                    || o.query(value, at).sites.contains(site)
            }
            Oracle::Rung2(o, memo) => {
                memo.resolve_contains(o.module(), value, site)
                    || o.query(value, at).sites.contains(site)
            }
        }
    }

    /// Whether `target` intersects `self.known_sites_at(value, at)`, evaluated
    /// without unioning or cloning `AllocSiteSet` on fallback-memo hits (`#99`).
    #[must_use]
    pub fn known_sites_intersect(&self, value: ValueId, at: InstId, target: &AllocSiteSet) -> bool {
        if target.is_empty() {
            return false;
        }
        match self {
            Oracle::Rung0(o) => o.resolve(value).sites.intersects(target),
            Oracle::Rung1(o, memo) => {
                memo.resolve_intersects(o.module(), value, target)
                    || o.query(value, at).sites.intersects(target)
            }
            Oracle::Rung2(o, memo) => {
                memo.resolve_intersects(o.module(), value, target)
                    || o.query(value, at).sites.intersects(target)
            }
        }
    }

    #[inline]
    fn rung2_store_value_subsumed(
        pta: &Rung2AliasOracle<'_>,
        _memo: &ResolveMemo,
        u: InstId,
        key: FieldKey,
        value: ValueId,
        at: InstId,
    ) -> bool {
        if matches!(key, FieldKey::Named(sym) if !crate::problem::is_synthetic_slot_sym(sym))
            && let Some(pta_val) = pta.scanned_concrete_sites_at(value)
        {
            return pta_val.contains(u);
        }
        let val_ans = pta.query(value, at);
        val_ans.precise_for_keying() && val_ans.sites.contains(u)
    }

    /// Whether `self` is an uncapped whole-module [`Self::Rung2`] oracle whose
    /// [`Rung2AliasOracle::scanned_concrete_sites_at`] for `value` contains `u`
    /// whenever `u ∈ check_sites` (`#98`, `#99`).
    #[must_use]
    pub fn rung2_scanned_contains_site(
        &self,
        value: ValueId,
        check_sites: &AllocSiteSet,
        u: InstId,
    ) -> bool {
        if !check_sites.contains(u) {
            return true;
        }
        let Oracle::Rung2(pta, _) = self else {
            return false;
        };
        pta.scanned_concrete_sites_at(value)
            .is_some_and(|pv| pv.contains(u))
    }

    /// Whether re-rooting atomic `Heap(u).fields` onto `(object, key)` at `at` is
    /// already subsumed by surviving `Heap(u).fields` + Rung-2 PTA's recorded
    /// property edge when `object` resolves exclusively to `{u}` (`#98`, `#99`).
    #[must_use]
    pub fn rung2_store_self_subsumed(
        &self,
        u: InstId,
        object: ValueId,
        key: FieldKey,
        value: ValueId,
        at: InstId,
    ) -> bool {
        let Oracle::Rung2(pta, memo) = self else {
            return false;
        };
        let obj_ans = pta.query(object, at);
        if !obj_ans.precise_for_keying() || obj_ans.sites.len() != 1 || !obj_ans.sites.contains(u) {
            return false;
        }
        Self::rung2_store_value_subsumed(pta, memo, u, key, value, at)
    }

    /// Concrete Rung-2 object sites carried by `Local(value)` at store `object.key = value`
    /// (`at`) when `value`'s concrete provenance is tracked by whole-module Rung-2 PTA (`#98`, `#99`).
    #[must_use]
    pub fn rung2_local_store_sites(
        &self,
        value: ValueId,
        key: FieldKey,
        at: InstId,
        check_closed: Option<&AllocSiteSet>,
    ) -> Option<AllocSiteSet> {
        let Oracle::Rung2(pta, _) = self else {
            return None;
        };
        let sites = if matches!(key, FieldKey::Named(sym) if !crate::problem::is_synthetic_slot_sym(sym))
            && let Some(pta_val) = pta.scanned_concrete_sites_at(value)
        {
            pta_val
        } else {
            let val_ans = pta.query(value, at);
            if !val_ans.precise_for_keying() {
                return None;
            }
            val_ans.sites
        };
        if sites.is_empty() {
            return None;
        }
        if let Some(cs) = check_closed
            && !cs.iter().all(|s| sites.contains(s))
        {
            return None;
        }
        Some(sites)
    }

    /// Whether whole-module Rung-2 PTA recorded the concrete store edge from
    /// incoming site `u` onto target site `w` at `object.key = value` (`at`; `#98`, `#99`).
    #[must_use]
    pub fn rung2_store_site_subsumed(
        &self,
        u: InstId,
        w: InstId,
        object: ValueId,
        key: FieldKey,
        value: ValueId,
        at: InstId,
    ) -> bool {
        let Oracle::Rung2(pta, memo) = self else {
            return false;
        };
        let obj_ok = if let Some(pta_obj) = pta.scanned_concrete_sites_at(object) {
            pta_obj.contains(w)
        } else {
            let obj_ans = pta.query(object, at);
            obj_ans.precise_for_keying() && obj_ans.sites.contains(w)
        };
        obj_ok && Self::rung2_store_value_subsumed(pta, memo, u, key, value, at)
    }

    /// Whether whole-module Rung-2 PTA recorded the concrete constructor property
    /// store `this.key = value` (`at`) from incoming site `u` onto `CallKind::New`
    /// site `w` (`#98`, `#99`).
    #[must_use]
    pub fn rung2_ctor_store_subsumed(
        &self,
        module: &erek_ir::Module,
        u: InstId,
        w: InstId,
        key: FieldKey,
        value: ValueId,
        at: InstId,
    ) -> bool {
        let Oracle::Rung2(pta, memo) = self else {
            return false;
        };
        let Some(res_w) = module.inst(w).and_then(|i| i.result) else {
            return false;
        };
        let w_ok = if let Some(pta_w) = pta.scanned_concrete_sites_at(res_w) {
            pta_w.contains(w)
        } else {
            let w_ans = pta.query(res_w, w);
            w_ans.precise_for_keying() && w_ans.sites.contains(w)
        };
        w_ok && Self::rung2_store_value_subsumed(pta, memo, u, key, value, at)
    }

    /// Whether uncapped whole-module [`Self::Rung2`] PTA recorded concrete site `u`
    /// on `value` at `Op::PutLexVar` (`#98`, `#99`).
    #[must_use]
    pub fn rung2_lex_put_subsumed(
        &self,
        u: InstId,
        value: ValueId,
        check_closed: Option<&AllocSiteSet>,
    ) -> bool {
        let Oracle::Rung2(pta, _) = self else {
            return false;
        };
        if pta.closed_dispatch().is_none() {
            return false;
        }
        let Some(pv) = pta.scanned_concrete_sites_at(value) else {
            return false;
        };
        pv.contains(u) && check_closed.is_none_or(|cs| !cs.contains(u) || pv.contains(u))
    }

    /// The rung-2 environment-identity channel: the lexical environment
    /// a `GetLexVar`/`PutLexVar` at `at` with scope-chain `level`
    /// denotes. `None` on rungs 0/1 — the legacy `(level, slot)` keying
    /// stands there.
    pub fn lex_env_at(&self, at: InstId, level: u16) -> Option<EnvAnswer> {
        match self {
            Oracle::Rung2(o, _) => Some(o.lex_env_at(at, level)),
            _ => None,
        }
    }

    /// Whether `site` (`result`) was analyzed inside Rung-2 PTA (`#78`, `#84`).
    #[must_use]
    pub fn is_analyzed_alloc_site(&self, site: InstId, result: ValueId) -> bool {
        match self {
            Oracle::Rung2(o, _) => !o.query(result, site).sites.is_empty(),
            Oracle::Rung0(_) | Oracle::Rung1(..) => false,
        }
    }

    /// Whether `func` may be invoked from outside the recorded call graph (`#98`).
    /// Returns `true` conservatively on `Rung0` / `Rung1` (and whenever Rung-2 PTA
    /// was capped or root-sliced).
    #[must_use]
    #[inline]
    pub fn is_func_externally_invocable(&self, func: FuncId) -> bool {
        match self {
            Oracle::Rung2(o, _) => o.is_func_externally_invocable(func),
            Oracle::Rung0(_) | Oracle::Rung1(..) => true,
        }
    }

    /// Concrete keyed allocation sites recorded for `value` by uncapped whole-module
    /// [`Self::Rung2`] (`None` on `Rung0`/`Rung1` or sliced/capped PTA; `#98`, `#99`).
    #[must_use]
    #[inline]
    pub fn rung2_scanned_concrete_sites(&self, value: ValueId) -> Option<AllocSiteSet> {
        match self {
            Oracle::Rung2(pta, _) => pta.scanned_concrete_sites_at(value),
            Oracle::Rung0(_) | Oracle::Rung1(..) => None,
        }
    }

    /// Keying-precise allocation sites for `value` at `at` on [`Self::Rung2`]
    /// (`Some(ans.sites)` iff `ans.precise_for_keying()`).
    #[must_use]
    #[inline]
    pub fn rung2_precise_sites(&self, value: ValueId, at: InstId) -> Option<AllocSiteSet> {
        let Oracle::Rung2(pta, _) = self else {
            return None;
        };
        let ans = pta.query(value, at);
        ans.precise_for_keying().then_some(ans.sites)
    }

    /// Whether `self` is an uncapped whole-module [`Self::Rung2`] oracle carrying
    /// a precomputed [`ClosedDispatchIndex`] (`#98`).
    #[must_use]
    #[inline]
    pub fn has_rung2_closed_dispatch(&self) -> bool {
        matches!(self, Oracle::Rung2(o, _) if o.closed_dispatch().is_some())
    }

    /// Return the precomputed whole-module [`ClosedDispatchIndex`] cached inside
    /// [`Rung2AliasOracle`], when available (`#98`).
    #[must_use]
    #[inline]
    pub fn closed_dispatch(&self) -> Option<Arc<ClosedDispatchIndex>> {
        match self {
            Oracle::Rung2(o, _) => o.closed_dispatch().cloned(),
            Oracle::Rung0(_) | Oracle::Rung1(..) => None,
        }
    }

    /// Whether `site` is a lexical-environment allocation (the
    /// may-direction env fallback's fact filter; `false` on rungs 0/1).
    pub fn is_env_site(&self, site: InstId) -> bool {
        match self {
            Oracle::Rung2(o, _) => o.is_env_site(site),
            // unreachable: the only caller (problem.rs GetLexVar fallback)
            // is guarded by lex_env_at(...) -> Some, which fires only on
            // Oracle::Rung2, so `self` here always dispatches above.
            _ => false,
        }
    }

    /// Store-base alias re-keying: a taint on the store's VALUE, written
    /// through `object.key` at `store`. The refined arms return the taint
    /// re-keyed by the REFINED site set of `object` when the engine's
    /// answer is precise; the caller skips its baseline (rung-0) re-key
    /// then. Rung 0 injects nothing (aliasing is resolved at the fact key).
    pub fn aliases_of_store(
        &self,
        taint: &TaintFact,
        object: ValueId,
        key: FieldKey,
        store: InstId,
        cap: usize,
    ) -> Vec<TaintFact> {
        let ans = match self {
            Oracle::Rung0(_) => return Vec::new(),
            Oracle::Rung1(o, _) => o.query(object, store),
            Oracle::Rung2(o, _) => o.query(object, store),
        };
        if !ans.precise_for_keying() {
            return Vec::new();
        }
        let mut chain = FieldChain::new().pushed(key, cap);
        for &k in taint.fields.elements() {
            chain = chain.pushed(k, cap);
        }
        if ans.sites.len() == 1
            && let Some(site) = ans.sites.iter().next()
        {
            let weak = !self.is_concrete_singleton_site(site);
            return vec![TaintFact {
                base: TaintBase::Heap(HeapKey::Site { site, weak }),
                fields: chain,
            }];
        }
        ans.sites
            .iter()
            .map(|site| TaintFact {
                base: TaintBase::Heap(HeapKey::weak(site)),
                fields: chain.clone(),
            })
            .collect()
    }
}

/// Implement the [`AliasOracle`] policy marker seam (`design/analysis.md`) across
/// all precision-ladder arms (`Rung0`, `Rung1`, `Rung2`).
impl<F> AliasOracle<F> for Oracle<'_> {}

impl ClosedDispatchOracle for Oracle<'_> {
    fn precise_sites_at(&self, value: ValueId, at: InstId) -> Option<AllocSiteSet> {
        match self {
            Oracle::Rung0(o) => ClosedDispatchOracle::precise_sites_at(o, value, at),
            Oracle::Rung1(o, _) => ClosedDispatchOracle::precise_sites_at(o, value, at),
            Oracle::Rung2(o, _) => ClosedDispatchOracle::precise_sites_at(o, value, at),
        }
    }

    fn may_sites_at(&self, value: ValueId, at: InstId) -> Option<AllocSiteSet> {
        match self {
            Oracle::Rung0(o) => ClosedDispatchOracle::may_sites_at(o, value, at),
            Oracle::Rung1(o, _) => ClosedDispatchOracle::may_sites_at(o, value, at),
            Oracle::Rung2(o, _) => ClosedDispatchOracle::may_sites_at(o, value, at),
        }
    }

    fn site_may_escape_to_host(&self, site: InstId) -> Option<bool> {
        match self {
            Oracle::Rung0(o) => ClosedDispatchOracle::site_may_escape_to_host(o, site),
            Oracle::Rung1(o, _) => ClosedDispatchOracle::site_may_escape_to_host(o, site),
            Oracle::Rung2(o, _) => ClosedDispatchOracle::site_may_escape_to_host(o, site),
        }
    }

    fn known_sites_ignoring_unknown(&self, value: ValueId, at: InstId) -> Option<AllocSiteSet> {
        match self {
            Oracle::Rung0(o) => ClosedDispatchOracle::known_sites_ignoring_unknown(o, value, at),
            Oracle::Rung1(o, _) => ClosedDispatchOracle::known_sites_ignoring_unknown(o, value, at),
            Oracle::Rung2(o, _) => ClosedDispatchOracle::known_sites_ignoring_unknown(o, value, at),
        }
    }
}
