//! Call-site fallback-ladder classification, GAP scanning, local-liveness retention,
//! and caller return-observation pruning for [`TaintProblem`].

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;

use erek_analysis::dataflow::const_string_sym;
use erek_analysis::dataflow::heap::{FieldKey, SiteInfo};
use erek_analysis::dataflow::ifds::{CallGraphOracle, FactId, FlowSink};
use erek_analysis::module_link::ModuleLinkTable;
use erek_ir::{BlockId, Const, FuncId, InstId, Module, Op, ValueDef, ValueId};

use crate::fact::{Fact, TaintBase, TaintFact, UNCAUGHT_EXCEPTION_VALUE};
use crate::gap;
use crate::names::{
    ClassPropStores, call_base_value, call_method_leaf, callee_name_candidates_indexed_with_rules,
    normalize_specifier_with_rules, quick_callee_leaf_sym_with_rules,
};
use crate::oracle::Oracle;
use crate::prototype::PrototypeResolver;
use crate::summary::{CallbackGap, FallbackStep};

use super::lex_env::{extract_lex_slot, is_synthetic_slot_sym};
use super::liveness::FuncAliasLoads;
use super::{FuncBitSet, SiteClass, TaintProblem};

#[inline]
fn summary_flags(name: &str, s: &crate::summary::Summary) -> (bool, bool) {
    let json_stringify_like = name == "JSON.stringify" || s.json_stringify_like;
    let returns_primitive = erek_analysis::builtins::is_primitive_return_ecma_builtin(name)
        || s.returns_primitive
        || s.json_stringify_like;
    (returns_primitive, json_stringify_like)
}

impl<'m> TaintProblem<'m> {
    /// Borrow the cross-module linkage index.
    pub fn links(&self) -> &ModuleLinkTable {
        &self.links
    }

    /// Borrow the pre-indexed reactive taint tables.
    #[inline]
    pub fn reactive(&self) -> &crate::reactive::ReactiveTaintIndex {
        &self.reactive
    }

    /// Whether the module contains at least one dynamic global property store.
    #[inline]
    pub fn has_dyn_global_store(&self) -> bool {
        self.has_dyn_global_store
    }

    /// Borrow the prebuilt per-class property-store index.
    pub(crate) fn prop_stores(&self) -> &ClassPropStores {
        &self.prop_stores
    }

    /// Static callback-gap edges — the driver layers them onto
    /// the solver's call graph via [`crate::gap::GapCallGraph`].
    pub fn gap_edges(&self) -> &BTreeMap<InstId, Vec<FuncId>> {
        &self.gap_edges
    }

    /// The gap-wrapper counters: `(sites with resolved callbacks, sites
    /// with unresolved callbacks)` (the honest fallback count).
    pub fn gap_counts(&self) -> (usize, usize) {
        (self.gap_resolved, self.gap_unresolved)
    }

    /// The eager gap scan (`gap.rs`): for every call site whose
    /// winning summary declares a full callback gap, resolve the
    /// callback argument to user bodies. COUNTER-FREE by construction —
    /// classification peeks (`compute_class(call, true)`), so the
    /// fallback-ladder counters keep classifying only solver-processed
    /// sites.
    pub(super) fn scan_gap_edges(&self) -> (BTreeMap<InstId, Vec<FuncId>>, usize, usize) {
        let mut edges = BTreeMap::new();
        let mut resolved = 0usize;
        let mut unresolved = 0usize;
        for (call, edge) in self.callgraph.sites() {
            let Some(inst) = self.module.inst(call) else {
                continue;
            };
            let Op::Call { callee, args, .. } = &inst.op else {
                continue;
            };
            if let Some(leaf_sym) = quick_callee_leaf_sym_with_rules(
                self.module,
                &self.links,
                &self.prop_stores,
                self.name_rules(),
                edge.caller,
                *callee,
            ) {
                let direct_match = self
                    .module
                    .sym
                    .resolve(leaf_sym)
                    .map(|s| s.rsplit('.').next().unwrap_or(s))
                    .is_some_and(|l| self.registry.has_callback_leaf(l));
                let resolved_match = !direct_match
                    && self.callgraph.callees_of_call_at(call).iter().any(|f| {
                        self.module
                            .func(*f)
                            .and_then(|fd| self.module.sym.resolve(fd.name))
                            .map(|n| n.rsplit('.').next().unwrap_or(n))
                            .is_some_and(|l| self.registry.has_callback_leaf(l))
                    });
                if !direct_match && !resolved_match {
                    continue;
                }
            }
            let SiteClass::Summary { name, .. } = self.compute_class(call, true).0 else {
                continue;
            };
            let Some(summary) = self.registry.peek(&name, args.len()) else {
                continue;
            };
            let Some(cb_gap) = &summary.callback else {
                continue;
            };
            if cb_gap.enter.is_empty() && !cb_gap.spawn_always {
                continue; // mini-gap only — nothing to spawn
            }
            let mut funcs: Vec<FuncId> = match args.get(cb_gap.param as usize) {
                Some(&cbv) => {
                    gap::resolve_callback_funcs(self.module, &self.oracle.borrow(), cbv, call)
                }
                None => {
                    if !cb_gap.spawn_always {
                        unresolved += 1; // the callback argument is absent entirely
                    }
                    Vec::new()
                }
            };
            for (obj_idx, prop_name) in &cb_gap.prop_callbacks {
                if let Some(&param_v) = args.get(*obj_idx as usize) {
                    for f in self.resolve_local_object_prop_callbacks(
                        edge.caller,
                        param_v,
                        prop_name,
                        call,
                    ) {
                        if !funcs.contains(&f) {
                            funcs.push(f);
                        }
                    }
                    funcs.sort();
                }
            }
            if funcs.is_empty() {
                // Not-a-callback refinement: a slot filled
                // with a provably non-callable constant (the dual-form
                // `String.prototype.replace`'s string replacement) is
                // not a gap site at all — counting it as unresolved
                // would dilute the honest-fallback counter with sites
                // that have no user code to spawn into.
                if !cb_gap.spawn_always
                    && args
                        .get(cb_gap.param as usize)
                        .is_some_and(|&cbv| !gap::definitely_not_callable(self.module, cbv))
                {
                    unresolved += 1;
                }
            } else {
                if !cb_gap.spawn_always {
                    resolved += 1;
                }
                edges.insert(call, funcs);
            }
        }
        (edges, resolved, unresolved)
    }

    pub(crate) fn resolve_local_object_prop_callbacks(
        &self,
        caller: FuncId,
        obj_val: ValueId,
        prop_name: &str,
        call: InstId,
    ) -> Vec<FuncId> {
        let mut alloc_sites: Vec<InstId> = Vec::new();
        {
            let mut stack = vec![obj_val];
            let mut seen = Vec::new();
            while let Some(rv) = stack.pop() {
                let v = crate::names::peel_movs_fast(self.module, rv);
                if seen.contains(&v) || seen.len() >= 16 {
                    continue;
                }
                seen.push(v);
                if let Some(ValueDef::Inst(diid)) = self.module.value(v).map(|val| val.def) {
                    match self.module.inst(diid).map(|i| &i.op) {
                        Some(Op::AllocObject { .. })
                            if self.links.inst_func(self.module, diid) == Some(caller) =>
                        {
                            if !alloc_sites.contains(&diid) {
                                alloc_sites.push(diid);
                            }
                        }
                        Some(Op::Phi { entries }) => {
                            for (_, inc) in entries {
                                stack.push(*inc);
                            }
                        }
                        _ => {}
                    }
                }
            }
            for s in self.oracle.borrow().known_sites_at(obj_val, call).iter() {
                if self.links.inst_func(self.module, s) == Some(caller)
                    && matches!(
                        self.module.inst(s).map(|i| &i.op),
                        Some(Op::AllocObject { .. })
                    )
                    && !alloc_sites.contains(&s)
                {
                    alloc_sites.push(s);
                }
            }
        }
        if alloc_sites.is_empty() {
            return Vec::new();
        }

        let mut out: BTreeSet<FuncId> = BTreeSet::new();
        let is_valid = |f: FuncId| -> bool {
            self.module
                .func(f)
                .is_some_and(|fd| !fd.is_external && !fd.blocks.is_empty())
        };
        for &asite in &alloc_sites {
            if let Some(Op::AllocObject { shape }) = self.module.inst(asite).map(|i| &i.op) {
                let mut cstack = vec![*shape];
                let mut cseen = Vec::new();
                while let Some(cid) = cstack.pop() {
                    if cseen.contains(&cid) || cseen.len() >= 32 {
                        continue;
                    }
                    cseen.push(cid);
                    match self.module.consts.get(cid) {
                        Some(Const::ObjectLiteral { keys, values }) => {
                            for (&kc, &vc) in keys.iter().zip(values.iter()) {
                                if let (
                                    Some(Const::String(ks)),
                                    Some(Const::MethodRef { func, .. }),
                                ) = (self.module.consts.get(kc), self.module.consts.get(vc))
                                    && self.module.sym.resolve(*ks) == Some(prop_name)
                                    && is_valid(*func)
                                {
                                    out.insert(*func);
                                }
                            }
                        }
                        Some(Const::ArrayLiteral(items)) => {
                            let mut prev_match = false;
                            for &ic in items {
                                match self.module.consts.get(ic) {
                                    Some(Const::String(ks)) => {
                                        prev_match =
                                            self.module.sym.resolve(*ks) == Some(prop_name);
                                    }
                                    Some(Const::MethodRef { func, .. }) => {
                                        if prev_match && is_valid(*func) {
                                            out.insert(*func);
                                        }
                                        prev_match = false;
                                    }
                                    _ => {}
                                }
                            }
                        }
                        Some(Const::LiteralBufferRef(inner)) => cstack.push(*inner),
                        _ => {}
                    }
                }
            }
        }
        if let Some(cfd) = self.module.func(caller) {
            let oracle = self.oracle.borrow();
            for &b in &cfd.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &siid in &bb.insts {
                    let Some(sinst) = self.module.inst(siid) else {
                        continue;
                    };
                    let (sobj, sname_opt, sval) = match &sinst.op {
                        Op::StoreProp {
                            object,
                            name,
                            value,
                        }
                        | Op::StoreOwnPropName {
                            object,
                            name,
                            value,
                            ..
                        }
                        | Op::DefineMethod {
                            object,
                            name,
                            func: value,
                            ..
                        } => (*object, Some(*name), *value),
                        Op::StorePropDyn { object, key, value }
                        | Op::StoreOwnPropDyn {
                            object, key, value, ..
                        } => (*object, const_string_sym(self.module, *key), *value),
                        _ => continue,
                    };
                    let Some(sname) = sname_opt else {
                        continue;
                    };
                    if self.module.sym.resolve(sname) != Some(prop_name) {
                        continue;
                    }
                    let po = crate::names::peel_movs_fast(self.module, sobj);
                    let matches_site = matches!(
                        self.module.value(po).map(|v| v.def),
                        Some(ValueDef::Inst(di)) if alloc_sites.contains(&di)
                    ) || alloc_sites
                        .iter()
                        .any(|&asite| oracle.known_sites_at(sobj, siid).contains(asite));
                    if matches_site {
                        for f in gap::resolve_callback_funcs(self.module, &oracle, sval, call) {
                            out.insert(f);
                        }
                    }
                }
            }
        }
        out.into_iter().collect()
    }

    /// The gap spec when `(call, callee)` is a gap edge: the eager
    /// scan's map carries the edge; the site's winning summary carries
    /// the spec. Returns an owned copy (the registry borrow must not
    /// outlive the caller's flow-function borrows).
    pub(super) fn gap_at(&self, call: InstId, callee: FuncId) -> Option<CallbackGap> {
        if !self.gap_call_sites.contains(&call) {
            return None;
        }
        let funcs = self.gap_edges.get(&call)?;
        if !funcs.contains(&callee) {
            return None;
        }
        let SiteClass::Summary { name, .. } = self.classify(call) else {
            return None;
        };
        let argc = match self.module.inst(call).map(|i| &i.op) {
            Some(Op::Call { args, .. }) => args.len(),
            _ => return None,
        };
        self.registry
            .peek(&name, argc)
            .and_then(|s| s.callback.clone())
    }

    /// The applied-summary log (canonical `InstId` order; `N20`).
    pub fn applied_summaries(&self) -> Vec<(InstId, String)> {
        let mut out = self.applied.borrow().clone();
        out.sort_by_key(|(iid, _)| *iid);
        out
    }

    /// The k-limit for field chains.
    pub(super) fn cap(&self) -> usize {
        self.config.max_field_chain
    }

    /// Classify a call site on the fallback ladder (memoized; counters
    /// fire once per site).
    ///
    /// The lookup precedence (`design/analysis.md`):
    ///
    /// 1. **direct user summary** (`SummaryRegistry::register` /
    ///    `TaintConfig::extra_summaries`) — overrides both builtins and
    ///    resolved bodies (`exclusive` kills the callee-body edge);
    /// 2. **resolved user body** — a callee the call graph resolved to
    ///    a function with a body is stepped into (concrete user code
    ///    beats preloaded builtin summaries and prototype heuristics);
    /// 3. **direct builtin summary** (`SummaryRegistry::with_builtins`);
    /// 4. **prototype-resolution path** — the receiver's alloc-kind /
    ///    constant / global-provenance family qualifies the method
    ///    leaf (`a.pop` + Array ⇒ `Array.prototype.pop`);
    ///    prototype-applied summaries are ALWAYS applied
    ///    non-exclusively (additive: flows are added, incoming taint
    ///    is retained — a may-typed receiver must never kill);
    /// 5. **native keep** (named) / **unknown keep** (no name).
    pub(super) fn classify(&self, call: InstId) -> SiteClass {
        if let Some(c) = self.site_class.borrow().get(&call) {
            return c.clone();
        }
        // Non-call instructions keep the pre-refactor early-return
        // semantics: never memoized, never counted.
        let is_call = self
            .module
            .inst(call)
            .is_some_and(|i| matches!(i.op, Op::Call { .. } | Op::RequireModule { .. }));
        if !is_call {
            return SiteClass::UnknownKeep;
        }
        let (class, tried) = self.compute_class(call, false);
        // Counters fire once per site.
        if self.counted.borrow_mut().insert(call) {
            match &class {
                SiteClass::Summary { name, .. } => self.registry.record_hit(name),
                SiteClass::BodyStep => self.registry.record_fallback(FallbackStep::BodyStep),
                SiteClass::NativeKeep => self.registry.record_fallback(FallbackStep::NativeKeep),
                SiteClass::UnknownKeep => self.registry.record_fallback(FallbackStep::Unknown),
            }
            if !matches!(&class, SiteClass::Summary { .. }) {
                for n in &tried {
                    // es2abc-mangled internal names (`#*#…`) can never be
                    // builtin summaries — counting them would dilute the
                    // backlog log (rung 2 resolves many more internal
                    // callees, whose FunctionData names enter the
                    // candidate list).
                    if !n.starts_with('#') {
                        self.registry.record_miss(n);
                    }
                }
            }
        }
        self.site_class.borrow_mut().insert(call, class.clone());
        class
    }

    /// The classification computation (the precedence table of
    /// [`TaintProblem::classify`]) without memoization or counters.
    /// `peek = true` routes registry queries through
    /// [`SummaryRegistry::peek`] — the eager gap scan's discipline, so
    /// the scan never perturbs the per-site counters. Returns the class
    /// plus the candidate names that missed (the backlog log's input
    /// when nothing rescues the site).
    pub(super) fn compute_class(&self, call: InstId, peek: bool) -> (SiteClass, Vec<String>) {
        let Some(inst) = self.module.inst(call) else {
            return (SiteClass::UnknownKeep, Vec::new());
        };
        let caller = self
            .links
            .inst_func(self.module, call)
            .unwrap_or(FuncId::new(0));
        let name_rules = self.name_rules();
        let (argc, mut names, is_require) = match &inst.op {
            Op::Call { callee, args, .. } => (
                args.len(),
                callee_name_candidates_indexed_with_rules(
                    self.module,
                    &self.links,
                    Some(&self.prop_stores),
                    name_rules,
                    caller,
                    *callee,
                ),
                false,
            ),
            Op::RequireModule { specifier } => {
                let mut cands = Vec::new();
                if let Some(info) = self.require_module_info_at(call)
                    && let Some(spec_s) = info.spec_str
                {
                    let norm = normalize_specifier_with_rules(&spec_s, name_rules);
                    if norm.as_ref() != spec_s {
                        cands.push(norm.into_owned());
                    }
                    cands.push(spec_s);
                } else if let Some(sym) = const_string_sym(self.module, *specifier)
                    && let Some(s) = self.module.sym.resolve(sym)
                {
                    let norm = normalize_specifier_with_rules(s, name_rules);
                    if norm.as_ref() != s {
                        cands.push(norm.into_owned());
                    }
                    cands.push(s.to_owned());
                }
                cands.push("require".to_owned());
                (1usize, cands, true)
            }
            _ => return (SiteClass::UnknownKeep, Vec::new()),
        };
        let callees = self.callgraph.callees_of_call_at(call);
        let req_callees = if is_require {
            self.require_module_edges
                .get(&call)
                .map_or(&[][..], Vec::as_slice)
        } else {
            &[][..]
        };
        let has_body = callees.iter().chain(req_callees.iter()).any(|f| {
            self.module
                .func(*f)
                .is_some_and(|fd| !fd.is_external && !fd.blocks.is_empty())
        });
        // Resolved callees contribute their FunctionData names (directly
        // resolved internal functions named like a user-summarized callable
        // match too; preloaded builtins yield to concrete user bodies).
        for f in callees.iter().chain(req_callees.iter()) {
            if let Some(fd) = self.module.func(*f)
                && let Some(n) = self.module.sym.resolve(fd.name)
                && !names.iter().any(|x| x == n)
            {
                names.push(n.to_owned());
            }
        }
        // Candidate names that missed — the backlog log counts them
        // when NO candidate rescues the site (a rescued name is not
        // backlog: `a.pop` resolved through the Array family must not
        // stay in the miss log).
        let mut tried: Vec<String> = Vec::new();
        let mut found = None;
        for n in &names {
            if has_body && self.registry.is_builtin_hit(n, argc) {
                continue;
            }
            let hit = if peek {
                self.registry
                    .peek(n, argc)
                    .or_else(|| is_require.then(|| self.registry.peek(n, 0)).flatten())
            } else {
                self.registry
                    .lookup(n, argc)
                    .or_else(|| is_require.then(|| self.registry.lookup(n, 0)).flatten())
            };
            if let Some(s) = hit {
                let (returns_primitive, json_stringify_like) = summary_flags(n, s);
                found = Some((
                    n.clone(),
                    s.exclusive,
                    returns_primitive,
                    json_stringify_like,
                ));
                break;
            }
            tried.push(n.clone());
        }
        let class = match found {
            Some((name, exclusive, returns_primitive, json_stringify_like)) => {
                let effective_exclusive = if has_body {
                    exclusive
                        && !self.call_resolution_incomplete(call)
                        && callees.iter().chain(req_callees.iter()).all(|&f| {
                            (callees.len() + req_callees.len()) == 1
                                || self
                                    .module
                                    .func(f)
                                    .and_then(|fd| self.module.sym.resolve(fd.name))
                                    == Some(name.as_str())
                        })
                } else {
                    exclusive
                };
                SiteClass::Summary {
                    name: Rc::from(name),
                    exclusive: effective_exclusive,
                    returns_primitive,
                    json_stringify_like,
                }
            }
            None => {
                if has_body {
                    SiteClass::BodyStep
                } else if !is_require
                    && let Some((name, returns_primitive, json_stringify_like)) =
                        self.prototype_summary(inst, call, argc, &mut tried, peek)
                {
                    // Prototype-path applications are additive-only
                    // (exclusive: false) — see the precedence table.
                    SiteClass::Summary {
                        name: Rc::from(name),
                        exclusive: false,
                        returns_primitive,
                        json_stringify_like,
                    }
                } else if names.is_empty() {
                    SiteClass::UnknownKeep
                } else {
                    SiteClass::NativeKeep
                }
            }
        };
        (class, tried)
    }

    /// Whether a concrete body `callee` at `call` is suppressed by an `exclusive`
    /// user summary (either site-wide when all targets are covered, or specifically
    /// for `callee` when `callee`'s own function name matches the winning summary).
    pub(super) fn suppress_body_for_exclusive_summary(&self, call: InstId, callee: FuncId) -> bool {
        let idx = call.index();
        let word = idx >> 5;
        let shift = (idx & 31) * 2;
        let state = {
            let memo = self.excl_summary_memo.borrow();
            memo.get(word).map_or(0, |&w| ((w >> shift) & 3) as u8)
        };
        match state {
            1 => return false,
            2 => return true,
            3 => return self.callee_matches_exclusive_user_summary(call, callee),
            _ => {}
        }
        if self.reactive.is_specialized_thin_channel_call(call) {
            let mut memo = self.excl_summary_memo.borrow_mut();
            if let Some(w) = memo.get_mut(word) {
                *w = (*w & !(3u64 << shift)) | (2u64 << shift);
            }
            return true;
        }
        let cls = self
            .site_class
            .borrow()
            .get(&call)
            .cloned()
            .unwrap_or_else(|| self.compute_class(call, true).0);
        let computed_state: u8 = match cls {
            SiteClass::Summary {
                name, exclusive, ..
            } => {
                if exclusive {
                    2
                } else {
                    let argc = match self.module.inst(call).map(|i| &i.op) {
                        Some(Op::Call { args, .. }) => Some(args.len()),
                        Some(Op::RequireModule { .. }) => Some(1),
                        _ => None,
                    };
                    if let Some(argc) = argc
                        && !self.registry.is_builtin_hit(&name, argc)
                        && self.registry.peek(&name, argc).is_some_and(|s| s.exclusive)
                    {
                        3
                    } else {
                        1
                    }
                }
            }
            _ => 1,
        };
        {
            let mut memo = self.excl_summary_memo.borrow_mut();
            if let Some(w) = memo.get_mut(word) {
                *w = (*w & !(3u64 << shift)) | (u64::from(computed_state) << shift);
            }
        }
        match computed_state {
            2 => true,
            3 => self.callee_matches_exclusive_user_summary(call, callee),
            _ => false,
        }
    }

    /// Counter-free peek variant of [`Self::suppress_body_for_exclusive_summary`]
    /// for static pre-indexing (`ChannelObserverIndex`) so unvisited call sites
    /// never pollute `summary_hits` / `summary_misses` / `stats` (`#99`).
    pub(super) fn peek_suppress_body_for_exclusive_summary(
        &self,
        call: InstId,
        callee: FuncId,
    ) -> bool {
        if self.reactive.is_specialized_thin_channel_call(call) {
            return true;
        }
        let cls = self
            .site_class
            .borrow()
            .get(&call)
            .cloned()
            .unwrap_or_else(|| self.compute_class(call, true).0);
        match cls {
            SiteClass::Summary {
                name, exclusive, ..
            } => {
                if exclusive {
                    true
                } else {
                    let argc = match self.module.inst(call).map(|i| &i.op) {
                        Some(Op::Call { args, .. }) => Some(args.len()),
                        Some(Op::RequireModule { .. }) => Some(1),
                        _ => None,
                    };
                    argc.is_some_and(|n| {
                        !self.registry.is_builtin_hit(&name, n)
                            && self.registry.peek(&name, n).is_some_and(|s| s.exclusive)
                            && self
                                .module
                                .func(callee)
                                .and_then(|fd| self.module.sym.resolve(fd.name))
                                == Some(name.as_ref())
                    })
                }
            }
            _ => false,
        }
    }

    fn callee_matches_exclusive_user_summary(&self, call: InstId, callee: FuncId) -> bool {
        let cls = self
            .site_class
            .borrow()
            .get(&call)
            .cloned()
            .unwrap_or_else(|| self.compute_class(call, true).0);
        let SiteClass::Summary { name, .. } = cls else {
            return false;
        };
        self.module
            .func(callee)
            .and_then(|fd| self.module.sym.resolve(fd.name))
            == Some(name.as_ref())
    }

    /// Prototype-resolution path: `recv.m(...)` → the
    /// receiver's prototype families ([`crate::prototype`]) →
    /// `Family.prototype.m` candidates, in family order. Returns the
    /// first registered summary key and its cached flags; every miss appends its
    /// synthesized key to `tried` (counted into the backlog log by the
    /// caller when nothing rescues the site). An empty/unknown
    /// receiver typing produces NO candidate at all — the site falls
    /// through to the fallback ladder unchanged (never invent).
    pub(super) fn prototype_summary(
        &self,
        call_inst: &erek_ir::Inst,
        call: InstId,
        argc: usize,
        tried: &mut Vec<String>,
        peek: bool,
    ) -> Option<(String, bool, bool)> {
        let leaf = call_method_leaf(self.module, call_inst)?;
        let leaf = self.module.sym.resolve(leaf)?.to_owned();
        let base = call_base_value(self.module, call_inst)?;
        let oracle = self.oracle.borrow();
        let resolver = PrototypeResolver::with_indexes(
            self.module,
            &oracle,
            &self.proto_memo,
            &self.links,
            &self.prop_stores,
            &self.global_stores,
        )
        .with_callgraph(self.callgraph)
        .with_name_rules(self.name_rules());
        let answer = resolver.families_of(base, call);
        drop(oracle);
        let mut hit = None;
        for family in &answer.families {
            let key = format!("{}.{leaf}", family.key());
            let found = if peek {
                self.registry.peek(&key, argc)
            } else {
                self.registry.lookup(&key, argc)
            };
            if let Some(s) = found {
                let (returns_primitive, json_stringify_like) = summary_flags(&key, s);
                hit = Some((key, returns_primitive, json_stringify_like));
                break;
            }
            tried.push(key);
        }
        hit
    }

    /// Returns `Some(exc)` iff `return_site` is the first instruction of a catch
    /// handler block covering `call`'s block (`R4-H4` — normal continuations of
    /// calls inside a `catch` block are never mistaken for handler entries).
    pub(super) fn exceptional_handler_for_call(
        &self,
        call: InstId,
        return_site: InstId,
    ) -> Option<ValueId> {
        if !self.catch_entry_insts.get(return_site.index()) || self.func_handler_exc.is_empty() {
            return None;
        }
        let call_inst = self.module.inst(call)?;
        let rs_inst = self.module.inst(return_site)?;
        if !self
            .protected_handler_edges
            .contains(&(call_inst.block, rs_inst.block))
        {
            return None;
        }
        let rs_block = self.module.block(rs_inst.block)?;
        if rs_block.insts.first().copied() != Some(return_site) {
            return None;
        }
        self.handler_exception_for(call_inst.block, rs_inst.block)
    }

    /// The catch binding of the handler whose entry block is
    /// `succ_block`, restricted to try regions of the function owning
    /// `from_block` (intraprocedural throw dispatch; `O(1)` pre-indexed lookup).
    pub(super) fn handler_exception_for(
        &self,
        from_block: BlockId,
        succ_block: BlockId,
    ) -> Option<ValueId> {
        let fid = self.links.func_of_block(from_block)?;
        self.func_handler_exc.get(&(fid, succ_block)).copied()
    }

    #[inline]
    pub(super) fn site_is_concrete_singleton(&self, obj_info: &SiteInfo) -> Option<InstId> {
        match &self.singletons {
            Some(cls) => obj_info.as_concrete_singleton(cls),
            None => obj_info.as_concrete_singleton(self.oracle.borrow().singletons()),
        }
    }

    pub(super) fn can_skip_call_callee_this(&self, iid: InstId) -> bool {
        if self.module.inst(iid).is_none()
            || self.reactive.is_modeled_reactive_ctr_call(iid)
            || self.is_sink_call_site(iid)
            || self.source_cb_edges.contains_key(&iid)
        {
            return false;
        }
        let is_render = self.reactive.render_closure_at(iid).is_some();
        if !is_render
            && !self.reactive.is_bookkeeping_noop_call(iid)
            && !self.reactive.is_view_create_call(iid)
        {
            return false;
        }
        if !is_render && (self.gap_call_sites.contains(&iid) || self.call_has_body_callee(iid)) {
            return false;
        }
        let cls = self
            .site_class
            .borrow()
            .get(&iid)
            .cloned()
            .or_else(|| self.peek_site_class.borrow().get(&iid).cloned())
            .unwrap_or_else(|| {
                let c = self.compute_class(iid, true).0;
                self.peek_site_class.borrow_mut().insert(iid, c.clone());
                c
            });
        !matches!(cls, SiteClass::Summary { .. })
    }

    fn ensure_func_alias_loads(&self, fid: FuncId) {
        let func_idx = fid.index();
        let has_func_entry = self
            .func_alias_loads
            .borrow()
            .get(func_idx)
            .is_some_and(Option::is_some);
        if !has_func_entry {
            let coro_vals = self.incomplete_coro_suspend_vals(fid);
            let built = {
                let oracle = self.oracle.borrow();
                FuncAliasLoads::build(
                    self.module,
                    fid,
                    &oracle,
                    &self.reactive,
                    self.coroutine_idx.await_resume_map(),
                    coro_vals,
                    &|ciid| self.can_skip_call_callee_this(ciid),
                )
            };
            if let Some(slot) = self.func_alias_loads.borrow_mut().get_mut(func_idx) {
                *slot = Some(Box::new(built));
            }
        }
    }

    #[inline]
    pub(super) fn can_emit_any_local_at(&self, result: ValueId, succ: Option<InstId>) -> bool {
        if self.in_path_replay {
            return true;
        }
        let Some(s_iid) = succ else {
            return true;
        };
        matches!(self.module.inst(s_iid).map(|i| &i.op), Some(Op::Phi { .. }))
            || self.should_retain_local_at(result, s_iid)
    }

    pub(super) fn can_emit_local_fields(
        &self,
        result: ValueId,
        fields: &erek_analysis::dataflow::heap::FieldChain,
    ) -> bool {
        if self.in_path_replay {
            return true;
        }
        let Some(&FieldKey::Named(prop)) = fields.elements().first() else {
            return true;
        };
        let Some(ValueDef::Inst(def_iid)) = self.module.value(result).map(|v| v.def) else {
            return true;
        };
        let Some(fid) = self.links.inst_func(self.module, def_iid) else {
            return true;
        };
        self.ensure_func_alias_loads(fid);
        let fal_borrow = self.func_alias_loads.borrow();
        let Some(Some(fal)) = fal_borrow.get(fid.index()) else {
            return true;
        };
        fal.allowed_props_of(result)
            .is_none_or(|allowed| allowed.binary_search(&prop).is_ok())
    }

    #[inline]
    pub(super) fn can_emit_local_result(
        &self,
        result: ValueId,
        fields: &erek_analysis::dataflow::heap::FieldChain,
        succ: Option<InstId>,
    ) -> bool {
        self.can_emit_any_local_at(result, succ) && self.can_emit_local_fields(result, fields)
    }

    /// Whether `TaintBase::Local(v)` must survive pass-through onto `target_inst`.
    pub(super) fn should_retain_local_at(&self, v: ValueId, target_inst: InstId) -> bool {
        if v == UNCAUGHT_EXCEPTION_VALUE {
            return false;
        }
        if let Some(pop_iid) = self.reactive.synthetic_bridge_pop(v) {
            return target_inst.raw() <= pop_iid.raw();
        }
        let coro_vals: &[ValueId] = self
            .module
            .inst(target_inst)
            .and_then(|i| self.links.func_of_block(i.block))
            .map_or(&[], |fid| self.incomplete_coro_suspend_vals(fid));
        let Some((fid, loc, live)) = self.liveness.resolve_loc_and_live(
            self.module,
            self.links.block_func_slice(),
            self.coroutine_idx.await_resume_map(),
            self.reactive.lazy_pop_uses(),
            coro_vals,
            Some(&self.reactive),
            &|ciid| self.can_skip_call_callee_this(ciid),
            &|qv| {
                !self
                    .oracle
                    .borrow()
                    .site_info_at(qv, InstId::new(0))
                    .sites
                    .is_empty()
            },
            target_inst,
            v,
        ) else {
            return true;
        };
        if live || self.incomplete_coro_suspend_vals(fid).contains(&v) {
            return true;
        }
        match self.module.value(v).map(|val| val.def) {
            None | Some(ValueDef::Const(_)) => return true,
            Some(ValueDef::Param(_)) => {
                if self.variadic_ops.contains_key(&fid)
                    || self.func_has_super_forward_args.get(fid.index())
                {
                    return true;
                }
            }
            Some(ValueDef::Inst(_) | ValueDef::ExceptionParam(_)) => {}
        }
        let func_idx = fid.index();
        self.ensure_func_alias_loads(fid);
        let root = crate::names::peel_movs_fast(self.module, v);
        {
            let fal_borrow = self.func_alias_loads.borrow();
            let Some(Some(fal)) = fal_borrow.get(func_idx) else {
                return true;
            };
            if let Some(group) = fal.mov_group(root) {
                if self.liveness.any_live_at_loc(fid, loc, group) {
                    return true;
                }
            } else if root != v && self.liveness.any_live_at_loc(fid, loc, &[root]) {
                return true;
            }
        }
        let idx = v.index();
        let cached = self.value_keep_flag.borrow().get(idx).copied().unwrap_or(0);
        if cached == 1 {
            return false;
        }
        if cached == 2
            && let Some(entry) = self.value_alias_loads.borrow().get(&v)
            && entry.func == fid.raw()
        {
            let fal_borrow = self.func_alias_loads.borrow();
            let Some(Some(fal)) = fal_borrow.get(func_idx) else {
                return true;
            };
            return fal.any_reachable_at(loc, entry);
        }

        let v_sites = self.oracle.borrow().site_info_at(v, InstId::new(0)).sites;
        if v_sites.is_empty() {
            if let Some(slot) = self.value_keep_flag.borrow_mut().get_mut(idx) {
                *slot = 1;
            }
            return false;
        }

        let built_vl = {
            let fal_borrow = self.func_alias_loads.borrow();
            let Some(Some(fal)) = fal_borrow.get(func_idx) else {
                return true;
            };
            fal.build_value_loads(self.module, fid, v, &v_sites)
        };
        let Some(vl) = built_vl else {
            if let Some(slot) = self.value_keep_flag.borrow_mut().get_mut(idx) {
                *slot = 1;
            }
            return false;
        };
        let reachable = {
            let fal_borrow = self.func_alias_loads.borrow();
            let Some(Some(fal)) = fal_borrow.get(func_idx) else {
                return true;
            };
            fal.any_reachable_at(loc, &vl)
        };
        if let Some(slot) = self.value_keep_flag.borrow_mut().get_mut(idx) {
            *slot = 2;
        }
        self.value_alias_loads.borrow_mut().insert(v, vl);
        reachable
    }

    /// Whether `(curr -> succ)` is an intraprocedural `EdgeKind::Exceptional`
    /// edge into a `TryRegion` catch handler (`T1`).
    pub(super) fn is_exceptional_edge(&self, module: &Module, curr: InstId, succ: InstId) -> bool {
        if !self.catch_entry_insts.get(succ.index()) {
            return false;
        }
        let Some(curr_inst) = module.inst(curr) else {
            return false;
        };
        let Some(succ_inst) = module.inst(succ) else {
            return false;
        };
        if !self
            .protected_handler_edges
            .contains(&(curr_inst.block, succ_inst.block))
        {
            return false;
        }
        let Some(succ_bb) = module.block(succ_inst.block) else {
            return false;
        };
        if succ_bb.insts.first().copied() != Some(succ) {
            return false;
        }
        if let Some(curr_bb) = module.block(curr_inst.block)
            && curr_bb.insts.last().copied() == Some(curr)
            && erek_ir::cfg::normal_succs(&curr_inst.op).contains(&succ_inst.block)
        {
            return false;
        }
        true
    }

    /// Whether a field-bearing formal/receiver parameter `Local(v).fields` must
    /// survive unconditionally to its owning function's exits so side-effect
    /// mutations on `v` write back across `return_flow_out` (`#98`, `#99`).
    #[inline]
    pub(super) fn keep_param_field_to_exit(&self, v: ValueId, tf: &TaintFact) -> bool {
        if tf.fields.is_empty()
            || !matches!(
                self.module.value(v).map(|val| val.def),
                Some(ValueDef::Param(_))
            )
        {
            return false;
        }
        if self.in_path_replay {
            return true;
        }
        if let Some(&FieldKey::Named(prop)) = tf.fields.elements().first()
            && !is_synthetic_slot_sym(prop)
        {
            self.ensure_param_owner();
            if let Some(&(fid, _)) = self.param_owner.borrow().as_ref().and_then(|m| m.get(&v))
                && Some(fid) != self.harness.fid
                && self.ctor_this_of(fid) != Some(v)
                && !self.can_callee_emit_named_param_prop(prop, fid)
            {
                return false;
            }
        }
        true
    }

    /// Emit zero-copy pass-through survival of `source` into `target_inst` (`D6`),
    /// pruning dead non-aliased SSA local temporaries.
    #[inline]
    pub(super) fn pass_through_at_sink(
        &self,
        source: &Fact,
        target_inst: InstId,
        out: &mut FlowSink<Fact>,
    ) {
        if let Fact::Taint(tf) = source
            && let TaintBase::Local(v) = tf.base
        {
            if self.keep_param_field_to_exit(v, tf) {
                out.pass_through();
                return;
            }
            if !self.should_retain_local_at(v, target_inst) {
                return;
            }
        }
        out.pass_through();
    }

    /// Map incoming facts arriving at the first instruction of a block across
    /// **all** leading `Op::Phi` instructions in that block simultaneously
    /// (`R4-C1`), keyed by `from_block`, over a [`FlowSink`].
    pub(super) fn apply_block_entry_phis_sink(
        &self,
        from_block: BlockId,
        target_inst: InstId,
        source: &Fact,
        out: &mut FlowSink<Fact>,
    ) {
        if out.facts_mut().is_empty()
            && (!out.has_pass_through()
                || !matches!(source, Fact::Taint(tf) if tf.local_base().is_some()))
        {
            return;
        }
        let Some(target) = self.module.inst(target_inst) else {
            return;
        };
        if !matches!(target.op, Op::Phi { .. }) {
            return;
        }
        let Some(bb) = self.module.block(target.block) else {
            return;
        };
        if bb.insts.first().copied() != Some(target_inst) {
            return;
        }
        let has_pt = out.has_pass_through();
        let initial_len = out.facts_mut().len();
        if !has_pt && initial_len == 0 {
            return;
        }
        for &iid in &bb.insts {
            let Some(phi_inst) = self.module.inst(iid) else {
                break;
            };
            let Op::Phi { entries } = &phi_inst.op else {
                break;
            };
            let Some(phi_res) = phi_inst.result else {
                continue;
            };
            if has_pt
                && let Fact::Taint(tf) = source
                && let Some(v) = tf.local_base()
                && entries
                    .iter()
                    .any(|(edge, val)| *val == v && edge.from == from_block)
            {
                out.emit(Fact::of(tf.rebased(TaintBase::Local(phi_res))));
            }
            for idx in 0..initial_len {
                let rebased = match &out.facts_mut()[idx] {
                    Fact::Taint(tf) => match tf.local_base() {
                        Some(v)
                            if entries
                                .iter()
                                .any(|(edge, val)| *val == v && edge.from == from_block) =>
                        {
                            Some(Fact::of(tf.rebased(TaintBase::Local(phi_res))))
                        }
                        _ => None,
                    },
                    Fact::Zero => None,
                };
                if let Some(fact) = rebased {
                    out.emit(fact);
                }
            }
        }
    }

    #[inline]
    pub(super) fn suppress_empty_heap_wildcard(&self) -> bool {
        false
    }

    pub(super) fn ensure_caller_ancestors(&self, caller: FuncId) {
        if self.caller_ancestors.borrow().contains_key(&caller) {
            return;
        }
        let n_funcs = self.module.functions.len();
        let mut reach = FuncBitSet::new(n_funcs);
        let mut queue = VecDeque::new();
        let mut reaches_harness = Some(caller) == self.harness.fid;
        if caller.index() < n_funcs && Some(caller) != self.harness.fid && reach.set(caller.index())
        {
            queue.push_back(caller);
        }
        while let Some(curr) = queue.pop_front() {
            for &call_iid in self.callgraph.callers_of(curr) {
                if let Some(inst) = self.module.inst(call_iid)
                    && let Some(cf) = self.links.func_of_block(inst.block)
                {
                    if Some(cf) == self.harness.fid {
                        reaches_harness = true;
                    } else if cf.index() < n_funcs && reach.set(cf.index()) {
                        queue.push_back(cf);
                    }
                }
            }
            if let Some(gap_callers) = self.rev_gap_callers.get(&curr) {
                for &cf in gap_callers {
                    if Some(cf) == self.harness.fid {
                        reaches_harness = true;
                    } else if cf.index() < n_funcs && reach.set(cf.index()) {
                        queue.push_back(cf);
                    }
                }
            }
        }
        self.caller_ancestors
            .borrow_mut()
            .insert(caller, (reach, reaches_harness));
    }

    pub(super) fn state_leave_owner_blocks(
        &self,
        callee: FuncId,
        source_id: FactId,
        fact: &TaintFact,
    ) -> bool {
        if self.in_path_replay {
            return false;
        }
        let TaintBase::Heap(sites) = &fact.base else {
            return false;
        };
        if sites.is_empty() {
            return false;
        }
        if source_id.0 != 0
            && let Some(&cached) = self
                .state_leave_owner_memo
                .borrow()
                .get(&(callee, source_id.0))
        {
            return cached;
        }
        let lex_slot = extract_lex_slot(fact);
        let blocked = sites.iter().all(|s| {
            if self.links.inst_func(self.module, s) != Some(callee) {
                return false;
            }
            if !self.site_escapes_upward_from_owner(s) {
                return true;
            }
            if self.is_func_main_0_site(s) || Some(callee) == self.harness.fid {
                return false;
            }
            if self.is_env_alloc_site(s) {
                return self.owner_local_env_call_scope(callee).is_some()
                    || self.is_outside_env_slot_cone_empty(s, lex_slot);
            }
            !self.site_may_reach_unknown(s) && !self.site_can_exit_to_harness(s) && {
                self.ensure_outside_site_cone(s);
                self.outside_site_cone
                    .borrow()
                    .get(&s)
                    .is_some_and(FuncBitSet::is_empty)
            }
        });
        if source_id.0 != 0 {
            self.state_leave_owner_memo
                .borrow_mut()
                .insert((callee, source_id.0), blocked);
        }
        blocked
    }

    #[inline]
    pub(super) fn returned_state_owner_tag(&self, callee: FuncId, fact: &TaintFact) -> u32 {
        match &fact.base {
            TaintBase::Heap(sites)
                if sites
                    .iter()
                    .any(|s| self.links.inst_func(self.module, s) == Some(callee)) =>
            {
                callee.0
            }
            _ => u32::MAX,
        }
    }

    pub(super) fn state_can_leave_callee(
        &self,
        call: Option<InstId>,
        callee: FuncId,
        source_id: FactId,
        fact: &TaintFact,
    ) -> bool {
        if self.state_leave_owner_blocks(callee, source_id, fact) {
            return false;
        }
        call.is_none_or(|c| {
            if self.is_harness_call(c) {
                self.allow_state_across_harness(c, callee, fact, false)
            } else {
                self.can_caller_observe_returned_state(c, callee, source_id, fact)
            }
        })
    }

    /// Prune returned state facts at `call` (including unbalanced returns under
    /// `follow_returns_past_seeds`) when no function in `caller`'s upward ancestor
    /// cone (or across the lifecycle harness when reachable) can read `fact`.
    pub(super) fn can_caller_observe_returned_state(
        &self,
        call: InstId,
        callee: FuncId,
        source_id: FactId,
        fact: &TaintFact,
    ) -> bool {
        if self.in_path_replay {
            return true;
        }
        let Some(caller_fid) = self.links.inst_func(self.module, call) else {
            return true;
        };
        if Some(caller_fid) == self.harness.fid {
            return true;
        }
        let owner_tag = self.returned_state_owner_tag(callee, fact);
        if source_id.0 != 0
            && let Some(&cached) =
                self.caller_obs_memo
                    .borrow()
                    .get(&(caller_fid, owner_tag, source_id.0))
        {
            return cached;
        }
        let ans = self
            .can_caller_observe_returned_state_uncached(caller_fid, callee, source_id, fact, true);
        if source_id.0 != 0 {
            self.caller_obs_memo
                .borrow_mut()
                .insert((caller_fid, owner_tag, source_id.0), ans);
        }
        ans
    }

    pub(super) fn can_caller_observe_returned_state_uncached(
        &self,
        caller_fid: FuncId,
        callee: FuncId,
        source_id: FactId,
        fact: &TaintFact,
        allow_harness: bool,
    ) -> bool {
        self.ensure_caller_ancestors(caller_fid);
        let anc_borrow = self.caller_ancestors.borrow();
        let Some((anc, reaches_harness)) = anc_borrow.get(&caller_fid) else {
            return true;
        };
        let reaches_h = allow_harness && *reaches_harness;
        let h_callees = &self.harness.callee_set;
        match &fact.base {
            TaintBase::Local(_) => true,
            TaintBase::ModuleVar(src_cid, src_slot) => {
                let _ = self.can_callee_read_module_var(*src_cid, *src_slot, caller_fid);
                let readers = self.module_var_readers.borrow();
                let Some(reach) = readers.get(&(*src_cid, *src_slot)) else {
                    return true;
                };
                !reach.is_empty()
                    && (reach.intersects(anc) || (reaches_h && reach.intersects(h_callees)))
            }
            TaintBase::Global(sym) => {
                let _ = self.can_callee_read_global(*sym, caller_fid);
                let readers = self.global_readers.borrow();
                let Some(reach) = readers.get(sym) else {
                    return true;
                };
                !reach.is_empty()
                    && (reach.intersects(anc) || (reaches_h && reach.intersects(h_callees)))
            }
            TaintBase::LexVar(_, _) => {
                let _ = self.can_callee_read_lex_var(caller_fid);
                let readers = self.lex_var_readers.borrow();
                let Some(reach) = readers.as_ref() else {
                    return true;
                };
                !reach.is_empty() && reach.intersects(anc)
            }
            TaintBase::Heap(sites) => {
                if sites.is_empty() {
                    if self.suppress_empty_heap_wildcard() {
                        return false;
                    }
                    if !matches!(*self.oracle.borrow(), Oracle::Rung0(_)) {
                        return match fact.fields.elements().first() {
                            Some(&FieldKey::Named(prop)) => {
                                self.with_prop_unknown_cone(prop, |r| r.intersects(anc))
                            }
                            Some(&FieldKey::AnyIndex) => {
                                self.ensure_heap_site_index();
                                self.heap_site_index
                                    .borrow()
                                    .as_ref()
                                    .is_none_or(|idx| idx.unknown_index_deref_cone.intersects(anc))
                            }
                            None | Some(&FieldKey::AnyDynamic) => {
                                self.ensure_heap_site_index();
                                self.heap_site_index
                                    .borrow()
                                    .as_ref()
                                    .is_none_or(|idx| idx.unknown_deref_cone.intersects(anc))
                            }
                        };
                    }
                    if let Some(&FieldKey::Named(prop)) = fact.fields.elements().first()
                        && !self.with_prop_read_cone(prop, |r| r.intersects(anc))
                    {
                        return false;
                    }
                    return true;
                }
                self.ensure_heap_site_index();
                let first = fact.fields.elements().first().copied();
                let first_is_any_index = first == Some(FieldKey::AnyIndex);
                let has_env = sites.iter().any(|s| self.is_env_alloc_site(s));
                let named_non_env = if !has_env && let Some(FieldKey::Named(prop)) = first {
                    let _ = self.can_callee_read_prop(prop, caller_fid);
                    let _ = self.can_callee_unknown_read_named_prop(prop, caller_fid);
                    Some(prop)
                } else {
                    None
                };

                let lex_slot = extract_lex_slot(fact);
                let obs_in_anc = sites.iter().any(|s| {
                    if self.is_env_alloc_site(s) {
                        if self.outside_env_slot_cone_intersects(s, lex_slot, anc) {
                            return true;
                        }
                        if let Some(owner) = self.links.inst_func(self.module, s)
                            && owner != callee
                            && anc.get(owner.index())
                            && (self.func_directly_reads_env_site(owner, s, lex_slot)
                                || !self.is_outside_env_slot_cone_empty(s, lex_slot))
                        {
                            return true;
                        }
                        return false;
                    }
                    let may_unk = self.site_may_reach_unknown(s);
                    if may_unk {
                        if let Some(prop) = named_non_env {
                            if self.with_prop_unknown_cone(prop, |r| r.intersects(anc)) {
                                return true;
                            }
                        } else if let Some(idx) = self.heap_site_index.borrow().as_ref() {
                            let cone = if first_is_any_index {
                                &idx.unknown_index_deref_cone
                            } else {
                                &idx.unknown_deref_cone
                            };
                            if cone.intersects(anc) {
                                return true;
                            }
                        }
                    }

                    let exp_anc =
                        if self.links.inst_func(self.module, s) == Some(callee) && !may_unk {
                            self.ensure_outside_site_cone(s);
                            self.outside_site_cone
                                .borrow()
                                .get(&s)
                                .is_some_and(|r| r.intersects(anc))
                        } else {
                            let _ = self.explicit_callee_uses_heap_site(s, caller_fid);
                            self.heap_site_cone
                                .borrow()
                                .get(&s)
                                .is_some_and(|r| r.intersects(anc))
                        };

                    if let Some(prop) = named_non_env {
                        if !is_synthetic_slot_sym(prop) {
                            let _ = self.callee_passes_site_to_sink_or_summary(s, caller_fid);
                            if self
                                .sink_or_sum_site_cone
                                .borrow()
                                .get(&s)
                                .is_some_and(|r| r.intersects(anc))
                            {
                                return true;
                            }
                        }
                        exp_anc && self.with_prop_read_cone(prop, |pr| pr.intersects(anc))
                    } else {
                        exp_anc
                    }
                });
                drop(anc_borrow);
                obs_in_anc
                    || (reaches_h
                        && self.can_harness_observe_returned_heap(source_id, fact, *sites))
            }
        }
    }
}
