//! [`IfdsProblem`] implementation (`normal_flow`, `call_flow`, `return_flow`,
//! `call_to_return_flow`, `call_uncaught_exit_flow`) for [`TaintProblem`].

use erek_analysis::dataflow::heap::{AllocSiteSet, FieldChain, FieldKey};
use erek_analysis::dataflow::ifds::{CallGraphOracle, FactId, FlowSink, IfdsProblem};
use erek_ir::op::SuperKey;
use erek_ir::{CallKind, ClassId, FuncId, InstId, Module, Op};

use crate::fact::{Fact, TaintBase, TaintFact, UNCAUGHT_EXCEPTION_VALUE};
use crate::names::{call_base_value, resolve_namespace_classes_cached};
use crate::summary::Endpoint;

use super::indexes::{const_string_sym, is_global_object};
use super::lex_env::{
    LEX_ENV_WILDCARD_ID, is_synthetic_slot_sym, lex_slot_sym, normalize_lex_env_id,
};
use super::{ParamBinding, SiteClass, TaintProblem, param_binding};

impl IfdsProblem for TaintProblem<'_> {
    type Fact = Fact;

    fn zero(&self) -> Fact {
        Fact::Zero
    }

    fn initial_seeds(&self) -> Vec<(FuncId, Fact)> {
        let mut seeds = Vec::new();
        if self.config.seed_all_functions {
            for &fid in self.root_zero_seeds() {
                seeds.push((fid, Fact::Zero));
            }
        }
        for (func, params) in &self.param_seeds {
            for &p in params {
                seeds.push((*func, Fact::of(TaintFact::local(p))));
            }
        }
        seeds
    }

    fn normal_flow(
        &self,
        module: &Module,
        curr: InstId,
        succ: InstId,
        source: &Fact,
        out: &mut Vec<Fact>,
    ) {
        let mut sink = FlowSink::new();
        self.normal_flow_out(module, curr, succ, FactId(0), source, &mut sink);
        drain_sink_into_vec(source, &mut sink, out);
    }

    fn normal_flow_out(
        &self,
        module: &Module,
        curr: InstId,
        succ: InstId,
        source_id: FactId,
        source: &Fact,
        out: &mut FlowSink<Fact>,
    ) {
        let Some(curr_inst) = module.inst(curr) else {
            return;
        };
        let Some(succ_inst) = module.inst(succ) else {
            return;
        };

        // ── Unconditional IFDS `0 -> d` source generation fires ONLY on the
        // zero fact (`Λ`), anchoring every generated source fact at `(func, Zero)`
        // rather than cross-multiplying unrelated incoming procedure-entry facts.
        let Fact::Taint(fact) = source else {
            out.pass_through();
            let global_hit_name = match &curr_inst.op {
                Op::TryGetGlobal { name, .. } if self.global_sources.contains(name) => Some(*name),
                Op::LoadProp { object, name }
                    if self.global_sources.contains(name) && is_global_object(module, *object) =>
                {
                    Some(*name)
                }
                Op::LoadPropDyn { object, key } if is_global_object(module, *object) => {
                    const_string_sym(module, *key).filter(|s| self.global_sources.contains(s))
                }
                _ => None,
            };
            if let Some(name) = global_hit_name
                && let Some(result) = curr_inst.result
            {
                out.emit(Fact::of(TaintFact::local(result)));
                if self.config.ohos_lifecycle
                    && module.sym.resolve(name)
                        == Some(erek_analysis::ohos_lifecycle::OHOS_WANT_GLOBAL)
                {
                    let d1 = TaintFact::local(result).pushed(FieldKey::AnyDynamic, self.cap());
                    let d2 = d1.pushed(FieldKey::AnyDynamic, self.cap());
                    out.emit(Fact::of(d1));
                    out.emit(Fact::of(d2));
                }
            }
            if let Op::LoadModuleVar { index, kind } = &curr_inst.op
                && !kind.is_local()
                && let Some(cid) = self.links.inst_class(module, curr)
                && let Some(field_spec) = self.module_import_sources.get(&(cid, *index))
                && let Some(result) = curr_inst.result
            {
                match field_spec {
                    None => out.emit(Fact::of(TaintFact::local(result))),
                    Some(syms) => {
                        for &sym in syms {
                            out.emit(Fact::of(
                                TaintFact::local(result).pushed(FieldKey::Named(sym), self.cap()),
                            ));
                        }
                    }
                }
            }
            if let Op::GetModuleNamespace { index } = &curr_inst.op
                && let Some(cid) = self.links.inst_class(module, curr)
                && let Some(field_spec) = self.namespace_import_sources.get(&(cid, *index))
                && let Some(result) = curr_inst.result
            {
                match field_spec {
                    None => out.emit(Fact::of(TaintFact::local(result))),
                    Some(syms) => {
                        for &sym in syms {
                            out.emit(Fact::of(
                                TaintFact::local(result).pushed(FieldKey::Named(sym), self.cap()),
                            ));
                        }
                    }
                }
            }
            if matches!(curr_inst.op, Op::RequireModule { .. })
                && !self.is_exceptional_edge(module, curr, succ)
                && let Some(result) = curr_inst.result
            {
                if self.call_return_sources.contains(&curr) {
                    out.emit(Fact::of(TaintFact::local(result)));
                }
                if let Some(field_spec) = self.require_module_sources.get(&curr) {
                    match field_spec {
                        None => out.emit(Fact::of(TaintFact::local(result))),
                        Some(syms) => {
                            for &sym in syms {
                                out.emit(Fact::of(
                                    TaintFact::local(result)
                                        .pushed(FieldKey::Named(sym), self.cap()),
                                ));
                            }
                        }
                    }
                }
            }
            self.apply_block_entry_phis_sink(curr_inst.block, succ, source, out);
            return;
        };

        if !self.in_path_replay
            && curr_inst.block != succ_inst.block
            && !matches!(succ_inst.op, Op::Phi { .. })
            && let Some(sub_calls) = self.harness.branch_calls.get(&succ_inst.block)
            && !self.can_harness_branch_observe_fact(
                module,
                succ_inst.block,
                sub_calls,
                source_id,
                fact,
            )
        {
            return;
        }

        let is_exceptional = self.is_exceptional_edge(module, curr, succ);

        match &curr_inst.op {
            Op::Phi { .. } => {
                self.pass_through_at_sink(source, succ, out);
            }
            // ── Exception dispatch: `throw v` taints the catch binding (T5).
            Op::Throw { value } => {
                self.pass_through_at_sink(source, succ, out);
                if self.operand_matches_fact(*value, fact, curr)
                    && let Some(exc) = self.handler_exception_for(curr_inst.block, succ_inst.block)
                {
                    out.emit(Fact::of(fact.rebased(TaintBase::Local(exc))));
                }
            }
            // ── Global bindings ──────────────────────────────────────
            Op::TryGetGlobal { name, .. } => {
                if fact.base == TaintBase::Global(*name)
                    && let Some(result) = curr_inst.result
                {
                    out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
                }
                self.generic_propagate(curr_inst, fact, out);
                self.pass_through_at_sink(source, succ, out);
            }
            Op::StoreGlobal { name, value }
            | Op::StoreGlobalRecord { name, value, .. }
            | Op::TryStoreGlobal { name, value } => {
                if !is_exceptional && self.operand_matches_fact(*value, fact, curr) {
                    out.emit(Fact::of(fact.rebased(TaintBase::Global(*name))));
                }
                self.pass_through_at_sink(source, succ, out);
            }
            // ── Module variables (per-record + cross-module ES linking) ──
            Op::LoadModuleVar { index, kind } => {
                let cid = self
                    .links
                    .inst_class(module, curr)
                    .unwrap_or(ClassId::new(0));
                if let Some(result) = curr_inst.result {
                    if kind.is_local() {
                        if fact.base == TaintBase::ModuleVar(cid, *index) {
                            out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
                        }
                    } else if let Some(target) = self.links.external_load(cid, *index)
                        && target
                            .slots
                            .iter()
                            .any(|sr| fact.base == TaintBase::ModuleVar(sr.class_id, sr.slot))
                    {
                        out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
                    }
                }
                self.pass_through_at_sink(source, succ, out);
            }
            Op::StoreModuleVar { index, value } => {
                let cid = self
                    .links
                    .inst_class(module, curr)
                    .unwrap_or(ClassId::new(0));
                if !is_exceptional && self.operand_matches_fact(*value, fact, curr) {
                    out.emit(Fact::of(fact.rebased(TaintBase::ModuleVar(cid, *index))));
                }
                self.pass_through_at_sink(source, succ, out);
            }
            // ── Lexical environment slots (`R10`, `#107`) ────────────
            Op::NewLexEnv { .. } | Op::NewLexEnvWithName { .. } | Op::GetEnv { .. } => {
                self.pass_through_at_sink(source, succ, out);
            }
            Op::GetLexVar {
                env, level, slot, ..
            } => {
                if let Some(result) = curr_inst.result
                    && self.can_emit_any_local_at(result, Some(succ))
                {
                    if !self.explicit_lex_env.has_explicit_ssa() && env.as_value().is_none() {
                        if let TaintBase::LexVar(eid, f_slot) = fact.base
                            && f_slot == *slot
                            && self.can_emit_local_fields(result, &fact.fields)
                        {
                            let ids = self.static_lex_env.env_ids_at(curr);
                            if eid == LEX_ENV_WILDCARD_ID
                                || ids.is_empty()
                                || ids.iter().any(|&id| normalize_lex_env_id(id) == eid)
                            {
                                out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
                            }
                        }
                        if let TaintBase::Heap(hk) = fact.base
                            && let Some(env_info) = self.oracle.borrow().lex_env_at(curr, *level)
                        {
                            let hits = if !env_info.has_unknown && !env_info.sites.is_empty() {
                                hk.intersects(&env_info.sites)
                            } else {
                                let static_sites = self.static_lex_env.explicit_sites_at(curr);
                                if !static_sites.is_empty() {
                                    hk.site().is_some_and(|s| static_sites.contains(&s))
                                } else {
                                    let curr_cid = self.links.inst_class(module, curr);
                                    let curr_fid = self.links.inst_func(module, curr);
                                    hk.site().is_some_and(|s| {
                                        curr_fid.is_none_or(|f| self.func_may_hold_env_site(f, s))
                                            && (!self.links.has_multi_record_esm()
                                                || self.links.inst_class(module, s) == curr_cid)
                                    })
                                }
                            };
                            if hits
                                && let Some(rest) = self
                                    .cut_first(&fact.fields, FieldKey::Named(lex_slot_sym(*slot)))
                                && self.can_emit_local_fields(result, &rest)
                            {
                                out.emit(Fact::of(
                                    fact.with_fields(rest).rebased(TaintBase::Local(result)),
                                ));
                            }
                        }
                    } else {
                        let resolved = self.resolve_lex_env_sites(curr, *env, *level);
                        if let TaintBase::LexVar(eid, f_slot) = fact.base
                            && f_slot == *slot
                            && self.can_emit_local_fields(result, &fact.fields)
                        {
                            let ids = self.lex_env_ids_at(curr);
                            let matches_id = eid == LEX_ENV_WILDCARD_ID
                                || ids.is_empty()
                                || ids.iter().any(|&id| normalize_lex_env_id(id) == eid);
                            if matches_id {
                                out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
                            }
                        }
                        if let TaintBase::Heap(hk) = fact.base {
                            let hits = if !resolved.has_unknown && !resolved.sites.is_empty() {
                                hk.intersects(&resolved.sites)
                            } else if !resolved.sites.is_empty() {
                                hk.intersects(&resolved.sites)
                                    || (resolved.has_unknown && {
                                        let curr_cid = self.links.inst_class(module, curr);
                                        let curr_fid = self.links.inst_func(module, curr);
                                        hk.site().is_some_and(|s| {
                                            curr_fid
                                                .is_none_or(|f| self.func_may_hold_env_site(f, s))
                                                && (!self.links.has_multi_record_esm()
                                                    || self.links.inst_class(module, s) == curr_cid)
                                        })
                                    })
                            } else {
                                let curr_cid = self.links.inst_class(module, curr);
                                let curr_fid = self.links.inst_func(module, curr);
                                hk.site().is_some_and(|s| {
                                    curr_fid.is_none_or(|f| self.func_may_hold_env_site(f, s))
                                        && (!self.links.has_multi_record_esm()
                                            || self.links.inst_class(module, s) == curr_cid)
                                })
                            };
                            if hits
                                && let Some(rest) = self
                                    .cut_first(&fact.fields, FieldKey::Named(lex_slot_sym(*slot)))
                                && self.can_emit_local_fields(result, &rest)
                            {
                                out.emit(Fact::of(
                                    fact.with_fields(rest).rebased(TaintBase::Local(result)),
                                ));
                            }
                        }
                    }
                }
                self.pass_through_at_sink(source, succ, out);
            }
            Op::PutLexVar {
                env,
                level,
                slot,
                value,
                ..
            } => {
                if !is_exceptional && self.operand_matches_fact(*value, fact, curr) {
                    if !self.explicit_lex_env.has_explicit_ssa() && env.as_value().is_none() {
                        let keyed_env =
                            self.oracle
                                .borrow()
                                .lex_env_at(curr, *level)
                                .and_then(|env_info| {
                                    (!env_info.has_unknown && !env_info.sites.is_empty())
                                        .then_some(env_info.sites)
                                });
                        match keyed_env {
                            Some(sites) => {
                                let emit_sites = if !self.in_path_replay
                                    && !fact.fields.is_empty()
                                    && let TaintBase::Heap(hk) = fact.base
                                    && let Some(u) = hk.site()
                                    && !matches!(
                                        fact.fields.elements()[0],
                                        FieldKey::Named(sym) if is_synthetic_slot_sym(sym)
                                    )
                                    && self.fresh_result_site(*value).is_none()
                                    && {
                                        let cs = self.closed_param_sites(*value);
                                        self.oracle.borrow().rung2_lex_put_subsumed(
                                            u,
                                            *value,
                                            cs.as_ref(),
                                        )
                                    } {
                                    let mut kept = AllocSiteSet::new();
                                    for s in sites.iter() {
                                        if s != u && !self.is_lex_slot_rung2_clean(s, *slot) {
                                            kept.insert(s);
                                        }
                                    }
                                    kept
                                } else {
                                    sites
                                };
                                if !emit_sites.is_empty() {
                                    let mut chain = FieldChain::new()
                                        .pushed(FieldKey::Named(lex_slot_sym(*slot)), self.cap());
                                    for &k in fact.fields.elements() {
                                        chain = chain.pushed(k, self.cap());
                                    }
                                    self.emit_heap_sites(&emit_sites, false, &chain, out);
                                }
                            }
                            None => {
                                if matches!(*self.oracle.borrow(), crate::oracle::Oracle::Rung2(..))
                                {
                                    let static_sites = self.static_lex_env.explicit_sites_at(curr);
                                    if !static_sites.is_empty() {
                                        let mut env_sites = AllocSiteSet::new();
                                        for &s in static_sites {
                                            env_sites.insert(s);
                                        }
                                        let mut chain = FieldChain::new().pushed(
                                            FieldKey::Named(lex_slot_sym(*slot)),
                                            self.cap(),
                                        );
                                        for &k in fact.fields.elements() {
                                            chain = chain.pushed(k, self.cap());
                                        }
                                        self.emit_heap_sites(&env_sites, false, &chain, out);
                                    }
                                }
                                let ids = self.static_lex_env.env_ids_at(curr);
                                if ids.is_empty() {
                                    out.emit(Fact::of(
                                        fact.rebased(TaintBase::LexVar(LEX_ENV_WILDCARD_ID, *slot)),
                                    ));
                                } else {
                                    for &eid in ids {
                                        out.emit(Fact::of(fact.rebased(TaintBase::LexVar(
                                            normalize_lex_env_id(eid),
                                            *slot,
                                        ))));
                                    }
                                }
                            }
                        }
                    } else {
                        let is_rung2 =
                            matches!(*self.oracle.borrow(), crate::oracle::Oracle::Rung2(..));
                        let resolved = self.resolve_lex_env_sites(curr, *env, *level);
                        let emit_heap =
                            self.should_emit_heap_for_lex_put(*env, &resolved.sites, is_rung2);
                        if emit_heap {
                            let emit_sites = if is_rung2
                                && !resolved.has_unknown
                                && !self.in_path_replay
                                && !fact.fields.is_empty()
                                && let TaintBase::Heap(hk) = fact.base
                                && let Some(u) = hk.site()
                                && !matches!(
                                    fact.fields.elements()[0],
                                    FieldKey::Named(sym) if is_synthetic_slot_sym(sym)
                                )
                                && self.fresh_result_site(*value).is_none()
                                && {
                                    let cs = self.closed_param_sites(*value);
                                    self.oracle.borrow().rung2_lex_put_subsumed(
                                        u,
                                        *value,
                                        cs.as_ref(),
                                    )
                                } {
                                let mut kept = AllocSiteSet::new();
                                for s in resolved.sites.iter() {
                                    if s != u && !self.is_lex_slot_rung2_clean(s, *slot) {
                                        kept.insert(s);
                                    }
                                }
                                kept
                            } else {
                                resolved.sites.clone()
                            };
                            if !emit_sites.is_empty() {
                                let mut chain = FieldChain::new()
                                    .pushed(FieldKey::Named(lex_slot_sym(*slot)), self.cap());
                                for &k in fact.fields.elements() {
                                    chain = chain.pushed(k, self.cap());
                                }
                                self.emit_heap_sites(
                                    &emit_sites,
                                    resolved.has_unknown,
                                    &chain,
                                    out,
                                );
                            }
                        }
                        if resolved.has_unknown || !emit_heap {
                            let ids = self.lex_env_ids_at(curr);
                            if ids.is_empty() {
                                out.emit(Fact::of(
                                    fact.rebased(TaintBase::LexVar(LEX_ENV_WILDCARD_ID, *slot)),
                                ));
                            } else {
                                for &eid in ids {
                                    out.emit(Fact::of(fact.rebased(TaintBase::LexVar(
                                        normalize_lex_env_id(eid),
                                        *slot,
                                    ))));
                                }
                            }
                        }
                    }
                }
                self.pass_through_at_sink(source, succ, out);
            }
            Op::RequireModule { specifier } => {
                self.apply_require_module_ctr_or_normal(
                    module,
                    curr,
                    *specifier,
                    succ,
                    is_exceptional,
                    true,
                    source,
                    fact,
                    out,
                );
            }
            // ── Iterator protocol objects ───────────────────────────
            Op::GetIterator { obj } => {
                if let Some(result) = curr_inst.result
                    && let TaintBase::Heap(hk) = fact.base
                    && !fact.fields.elements().first().is_some_and(|fk| {
                        matches!(
                            fk,
                            FieldKey::Named(prop)
                                if is_synthetic_slot_sym(*prop)
                                    || module.sym.resolve(*prop).is_some_and(|s| {
                                        !s.is_empty() && !s.as_bytes()[0].is_ascii_digit()
                                    })
                        )
                    })
                    && self.heap_may_reach(hk, *obj, curr)
                {
                    out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
                }
                self.generic_propagate(curr_inst, fact, out);
                self.pass_through_at_sink(source, succ, out);
            }
            // ── Loads (access-path cut + namespace/globalThis/private lookup) ─
            Op::LoadProp { object, name } => {
                if !self.is_immutable_builtin_numeric_load(curr) {
                    self.load_rule(fact, *object, FieldKey::Named(*name), curr, Some(succ), out);
                    self.apply_arkui_load_prop(fact, *object, *name, curr, Some(succ), out);
                    if let Some(result) = curr_inst.result
                        && self.can_emit_local_result(result, &fact.fields, Some(succ))
                    {
                        if fact.base == TaintBase::Global(*name)
                            && is_global_object(module, *object)
                        {
                            out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
                        }
                        if matches!(fact.base, TaintBase::ModuleVar(_, _))
                            && let Some(caller_fid) = self.links.inst_func(module, curr)
                        {
                            let ns_classes = resolve_namespace_classes_cached(
                                module,
                                &self.links,
                                Some(&self.prop_stores),
                                caller_fid,
                                *object,
                            );
                            let matched_ns = ns_classes.iter().any(|&ns_cid| {
                                self.links
                                    .namespace_exports(ns_cid)
                                    .and_then(|m| m.get(name))
                                    .is_some_and(|slots| {
                                        slots.iter().any(|sr| {
                                            fact.base == TaintBase::ModuleVar(sr.class_id, sr.slot)
                                        })
                                    })
                            });
                            if matched_ns {
                                out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
                            }
                        }
                    }
                }
                self.pass_through_at_sink(source, succ, out);
            }
            Op::LoadPropIdx { object, .. } => {
                self.load_rule(fact, *object, FieldKey::AnyIndex, curr, Some(succ), out);
                if let Some(result) = curr_inst.result
                    && matches!(fact.base, TaintBase::Global(_))
                    && is_global_object(module, *object)
                    && self.can_emit_local_result(result, &fact.fields, Some(succ))
                {
                    out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
                }
                self.pass_through_at_sink(source, succ, out);
            }
            Op::LoadPropDyn { object, key } => {
                let fk = self.classify_dyn_prop_key_precise(*key);
                self.load_rule(fact, *object, fk, curr, Some(succ), out);
                if let Some(result) = curr_inst.result
                    && matches!(fact.base, TaintBase::Global(_))
                    && is_global_object(module, *object)
                    && self.can_emit_local_result(result, &fact.fields, Some(succ))
                {
                    let matched_global = match fk {
                        FieldKey::Named(k_sym) => fact.base == TaintBase::Global(k_sym),
                        FieldKey::AnyIndex | FieldKey::AnyDynamic => true,
                    };
                    if matched_global {
                        out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
                    }
                }
                self.pass_through_at_sink(source, succ, out);
            }
            Op::LoadPrivate { obj, .. } => {
                for &priv_sym in self.private_fields.syms_at(curr) {
                    self.load_rule(fact, *obj, FieldKey::Named(priv_sym), curr, Some(succ), out);
                }
                self.pass_through_at_sink(source, succ, out);
            }
            Op::LoadSuper { key, this_value } => {
                let fk = match key {
                    SuperKey::Name(s) => FieldKey::Named(*s),
                    SuperKey::Dynamic(_) => FieldKey::AnyDynamic,
                };
                self.load_rule(fact, *this_value, fk, curr, Some(succ), out);
                self.pass_through_at_sink(source, succ, out);
            }
            // ── Stores (heap re-keying + concrete-singleton strong kills) ─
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
            } => {
                if !is_exceptional
                    && is_global_object(module, *object)
                    && self.operand_matches_fact(*value, fact, curr)
                {
                    out.emit(Fact::of(fact.rebased(TaintBase::Global(*name))));
                }
                self.apply_arkui_store_prop(fact, *name, *value, curr, is_exceptional, out);
                self.apply_arkui_store_obj_field(
                    fact,
                    *object,
                    FieldKey::Named(*name),
                    *value,
                    curr,
                    is_exceptional,
                    out,
                );
                if self.store_rule(
                    fact,
                    *object,
                    FieldKey::Named(*name),
                    *value,
                    curr,
                    is_exceptional,
                    !is_exceptional,
                    out,
                ) {
                    self.pass_through_at_sink(source, succ, out);
                }
            }
            Op::StorePropIdx { object, value, .. } | Op::StoreOwnPropIdx { object, value, .. } => {
                self.apply_arkui_store_obj_field(
                    fact,
                    *object,
                    FieldKey::AnyIndex,
                    *value,
                    curr,
                    is_exceptional,
                    out,
                );
                if self.store_rule(
                    fact,
                    *object,
                    FieldKey::AnyIndex,
                    *value,
                    curr,
                    is_exceptional,
                    !is_exceptional,
                    out,
                ) {
                    self.pass_through_at_sink(source, succ, out);
                }
            }
            Op::StorePropDyn { object, key, value }
            | Op::StoreOwnPropDyn {
                object, key, value, ..
            } => {
                let fk = self.classify_dyn_prop_key_precise(*key);
                if !is_exceptional
                    && is_global_object(module, *object)
                    && let FieldKey::Named(k_sym) = fk
                    && self.operand_matches_fact(*value, fact, curr)
                {
                    out.emit(Fact::of(fact.rebased(TaintBase::Global(k_sym))));
                }
                self.apply_arkui_store_obj_field(
                    fact,
                    *object,
                    fk,
                    *value,
                    curr,
                    is_exceptional,
                    out,
                );
                if self.store_rule(
                    fact,
                    *object,
                    fk,
                    *value,
                    curr,
                    is_exceptional,
                    !is_exceptional,
                    out,
                ) {
                    self.pass_through_at_sink(source, succ, out);
                }
            }
            Op::StorePrivate { obj, value, .. } | Op::DefinePrivate { obj, value, .. } => {
                let syms = self.private_fields.syms_at(curr);
                if let [only_sym] = syms {
                    if self.store_rule(
                        fact,
                        *obj,
                        FieldKey::Named(*only_sym),
                        *value,
                        curr,
                        is_exceptional,
                        !is_exceptional,
                        out,
                    ) {
                        self.pass_through_at_sink(source, succ, out);
                    }
                } else {
                    for &psym in syms {
                        let _ = self.store_rule(
                            fact,
                            *obj,
                            FieldKey::Named(psym),
                            *value,
                            curr,
                            is_exceptional,
                            false,
                            out,
                        );
                    }
                    self.pass_through_at_sink(source, succ, out);
                }
            }
            Op::StoreSuper {
                key,
                this_value,
                value,
            } => {
                let fk = match key {
                    SuperKey::Name(s) => FieldKey::Named(*s),
                    SuperKey::Dynamic(_) => FieldKey::AnyDynamic,
                };
                if self.store_rule(
                    fact,
                    *this_value,
                    fk,
                    *value,
                    curr,
                    is_exceptional,
                    !is_exceptional,
                    out,
                ) {
                    self.pass_through_at_sink(source, succ, out);
                }
            }
            // ── Object / array / variadic-args bespoke ops ───────────
            Op::ArraySpread { dst, src, .. } => {
                let matches_src = match &fact.base {
                    TaintBase::Local(v) => self.local_alias_evidence(*v, *src, curr),
                    TaintBase::Heap(hk) => self.heap_may_reach(*hk, *src, curr),
                    _ => false,
                };
                if matches_src {
                    let elem_tail = if fact.fields.is_empty() {
                        Some(&[][..])
                    } else if matches!(
                        fact.fields.elements()[0],
                        FieldKey::AnyIndex | FieldKey::AnyDynamic
                    ) {
                        Some(&fact.fields.elements()[1..])
                    } else {
                        None
                    };
                    if let Some(tail) = elem_tail {
                        let mut dst_chain =
                            FieldChain::new().pushed(FieldKey::AnyIndex, self.cap());
                        for &k in tail {
                            dst_chain = dst_chain.pushed(k, self.cap());
                        }
                        let dst_info = self.oracle.borrow().site_info_at(*dst, curr);
                        out.emit(Fact::of(TaintFact {
                            base: TaintBase::Local(*dst),
                            fields: dst_chain.clone(),
                        }));
                        if !dst_info.sites.is_empty() || !self.suppress_empty_heap_wildcard() {
                            self.emit_heap_sites(
                                &dst_info.sites,
                                dst_info.has_unknown,
                                &dst_chain,
                                out,
                            );
                        }
                    }
                }
                self.pass_through_at_sink(source, succ, out);
            }
            Op::CopyDataProps { dst, src } => {
                let matches_src = match &fact.base {
                    TaintBase::Local(v) => self.local_alias_evidence(*v, *src, curr),
                    TaintBase::Heap(hk) => self.heap_may_reach(*hk, *src, curr),
                    _ => false,
                };
                if matches_src
                    && !fact.fields.elements().first().is_some_and(
                        |k| matches!(k, FieldKey::Named(s) if is_synthetic_slot_sym(*s)),
                    )
                {
                    let dst_info = self.oracle.borrow().site_info_at(*dst, curr);
                    if dst_info.sites.is_empty()
                        || dst_info.has_unknown
                        || fact.base == TaintBase::Local(*src)
                    {
                        out.emit(Fact::of(fact.rebased(TaintBase::Local(*dst))));
                    }
                    if !dst_info.sites.is_empty() || !self.suppress_empty_heap_wildcard() {
                        self.emit_heap_sites(
                            &dst_info.sites,
                            dst_info.has_unknown,
                            &fact.fields,
                            out,
                        );
                    }
                }
                self.pass_through_at_sink(source, succ, out);
            }
            Op::CreateObjectWithExcludedKeys { obj, keys } => {
                if let Some(result) = curr_inst.result {
                    let matches_obj = match &fact.base {
                        TaintBase::Local(v) => self.local_alias_evidence(*v, *obj, curr),
                        TaintBase::Heap(hk) => self.heap_may_reach(*hk, *obj, curr),
                        _ => false,
                    };
                    if matches_obj {
                        let excluded = match fact.fields.elements().first() {
                            Some(&FieldKey::Named(prop)) => {
                                is_synthetic_slot_sym(prop)
                                    || keys
                                        .iter()
                                        .any(|&kv| const_string_sym(module, kv) == Some(prop))
                            }
                            _ => false,
                        };
                        if !excluded {
                            out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
                            out.emit(Fact::of(fact.rebased(TaintBase::Heap(
                                self.heap_key_for_single_site(curr, false),
                            ))));
                        }
                    }
                }
                self.pass_through_at_sink(source, succ, out);
            }
            Op::GetUnmappedArgs | Op::CopyRestArgs { .. } => {
                let start_idx = match &curr_inst.op {
                    Op::CopyRestArgs { start_index } => *start_index as usize,
                    _ => 0,
                };
                if let Some(result) = curr_inst.result {
                    if let TaintBase::Heap(hk) = fact.base
                        && hk.contains(curr)
                    {
                        out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
                    } else if let Some(v) = fact.local_base()
                        && let Some(fid) = self.links.inst_func(module, curr)
                        && let Some(fd) = module.func(fid)
                    {
                        let matched_param = match param_binding(module, fid) {
                            ParamBinding::Precise { formal_base, .. } => fd
                                .params
                                .get(formal_base + start_idx..)
                                .is_some_and(|slice| slice.contains(&v)),
                            ParamBinding::OverApproxAll => fd.params.contains(&v),
                        };
                        if matched_param {
                            let mut chain =
                                FieldChain::new().pushed(FieldKey::AnyIndex, self.cap());
                            for &k in fact.fields.elements() {
                                chain = chain.pushed(k, self.cap());
                            }
                            out.emit(Fact::of(TaintFact {
                                base: TaintBase::Local(result),
                                fields: chain.clone(),
                            }));
                            out.emit(Fact::of(TaintFact {
                                base: TaintBase::Heap(self.heap_key_for_single_site(curr, false)),
                                fields: chain,
                            }));
                        }
                    }
                }
                self.pass_through_at_sink(source, succ, out);
            }
            Op::SetObjectWithProto { proto, obj } => {
                if fact.base == TaintBase::Local(*proto) {
                    out.emit(Fact::of(
                        TaintFact::local(*obj).pushed(FieldKey::AnyDynamic, self.cap()),
                    ));
                }
                self.pass_through_at_sink(source, succ, out);
            }
            Op::DefineMethod { object, func, .. } => {
                if fact.base == TaintBase::Local(*func) {
                    let (res, sites) = {
                        let oracle = self.oracle.borrow();
                        (
                            oracle.resolve(*object),
                            oracle.known_sites_at(*object, curr),
                        )
                    };
                    if sites.is_empty() && self.suppress_empty_heap_wildcard() {
                        out.emit(Fact::of(
                            TaintFact::local(*object).pushed(FieldKey::AnyDynamic, self.cap()),
                        ));
                    } else {
                        let chain = FieldChain::new().pushed(FieldKey::AnyDynamic, self.cap());
                        self.emit_heap_sites(&sites, res.has_unknown, &chain, out);
                    }
                }
                self.pass_through_at_sink(source, succ, out);
            }
            Op::DefineFunc { captures, .. } => {
                let is_capture = fact
                    .local_base()
                    .is_some_and(|v| captures.iter().any(|&(_, cv)| cv == v));
                if is_capture && let Some(result) = curr_inst.result {
                    out.emit(Fact::of(TaintFact::local(result)));
                }
                self.pass_through_at_sink(source, succ, out);
            }
            Op::ResumeGenerator { .. } => {
                let awaited_vals = self.coroutine_idx.awaited_values(curr);
                if let Some(v) = fact.local_base()
                    && let Some(result) = curr_inst.result
                {
                    let inc_match = self.coroutine_idx.is_pairing_incomplete(curr)
                        && self
                            .links
                            .inst_func(module, curr)
                            .is_some_and(|fid| self.incomplete_coro_suspend_vals(fid).contains(&v));
                    if awaited_vals.contains(&v) || inc_match {
                        out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
                    }
                }
                self.generic_propagate(curr_inst, fact, out);
                self.pass_through_at_sink(source, succ, out);
            }
            Op::GetResumeMode { .. } => {
                self.pass_through_at_sink(source, succ, out);
            }
            // ── Everything else: the generic operand→result rule ─────
            _ => {
                self.generic_propagate(curr_inst, fact, out);
                self.pass_through_at_sink(source, succ, out);
            }
        }
        self.apply_block_entry_phis_sink(curr_inst.block, succ, source, out);
    }

    fn call_flow(
        &self,
        module: &Module,
        call: InstId,
        callee: FuncId,
        source: &Fact,
        out: &mut Vec<Fact>,
    ) {
        let mut sink = FlowSink::new();
        self.call_flow_out(module, call, callee, FactId(0), source, &mut sink);
        drain_sink_into_vec(source, &mut sink, out);
    }

    fn call_flow_out(
        &self,
        module: &Module,
        call: InstId,
        callee: FuncId,
        source_id: FactId,
        source: &Fact,
        out: &mut FlowSink<Fact>,
    ) {
        let run = |out: &mut FlowSink<Fact>| {
            if !self.in_path_replay
                && Some(callee) != self.harness.fid
                && !self.in_sink_corridor(callee)
            {
                return;
            }
            let is_source_cb = self
                .source_cb_edges
                .get(&call)
                .is_some_and(|fs| fs.contains(&callee));
            if is_source_cb {
                if matches!(source, Fact::Zero)
                    && let Some(fd) = module.func(callee)
                {
                    match param_binding(module, callee) {
                        ParamBinding::Precise { formal_base, .. } => {
                            let formal_count = fd.params.len().saturating_sub(formal_base);
                            let data_idx = if formal_count >= 2 { 1 } else { 0 };
                            if let Some(&p) = fd.params.get(formal_base + data_idx) {
                                out.emit(Fact::of(TaintFact::local(p)));
                            }
                        }
                        ParamBinding::OverApproxAll => {
                            for &p in &fd.params {
                                out.emit(Fact::of(TaintFact::local(p)));
                            }
                        }
                    }
                    return;
                }
                if let Fact::Taint(fact) = source
                    && fact.is_state_base()
                    && self.allow_state_into_callee_id(call, callee, source_id, fact)
                {
                    out.pass_through();
                }
                return;
            }
            if self.try_arkui_view_call_flow(module, call, callee, source_id, source, out) {
                return;
            }
            let gap = self.gap_at(call, callee);
            if gap.is_none() && self.suppress_body_for_exclusive_summary(call, callee) {
                return;
            }
            let Fact::Taint(fact) = source else { return };
            let Some(call_inst) = module.inst(call) else {
                return;
            };
            if matches!(call_inst.op, Op::RequireModule { .. }) {
                if fact.is_state_base()
                    && self.allow_state_into_callee_id(call, callee, source_id, fact)
                {
                    out.pass_through();
                }
                return;
            }
            let Op::Call {
                callee: callee_val,
                this,
                args,
                kind,
            } = &call_inst.op
            else {
                return;
            };
            let Some(fd) = module.func(callee) else {
                return;
            };

            // ── Callback-gap edge ────────────────────────────────────────
            if let Some(gap) = &gap {
                if fact.is_state_base()
                    && self.allow_state_into_callee_id(call, callee, source_id, fact)
                {
                    out.pass_through();
                }
                let base = call_base_value(module, call_inst);
                self.gap_enter(call, callee, gap, fact, args, base, out);
                return;
            }

            match &fact.base {
                TaintBase::Local(v) => {
                    let allow_this_prop = if !matches!(kind, CallKind::New | CallKind::NewSpread)
                        && !args.contains(v)
                        && let Some(&FieldKey::Named(prop)) = fact.fields.elements().first()
                    {
                        self.can_callee_touch_this_prop(prop, callee)
                    } else {
                        true
                    };
                    let binding = param_binding(module, callee);
                    if binding == ParamBinding::OverApproxAll {
                        let on_operands = match kind {
                            CallKind::SuperForwardAllArgs => {
                                let in_caller_params = self
                                    .links
                                    .inst_func(module, call)
                                    .and_then(|cf| module.func(cf))
                                    .is_some_and(|cfd| cfd.params.contains(v));
                                (allow_this_prop
                                    && (this.is_some_and(|t| t == *v) || args.contains(v)))
                                    || in_caller_params
                            }
                            _ => {
                                (allow_this_prop && this.is_some_and(|t| t == *v))
                                    || args.contains(v)
                            }
                        };
                        if on_operands {
                            for &p in &fd.params {
                                out.emit(Fact::of(fact.rebased(TaintBase::Local(p))));
                            }
                            self.emit_spread_variadic_arg(callee, &fact.fields, out);
                        }
                    } else {
                        let (this_slot, formal_base) = match binding {
                            ParamBinding::Precise {
                                this_slot,
                                formal_base,
                            } => (this_slot, formal_base),
                            ParamBinding::OverApproxAll => unreachable!(),
                        };
                        if allow_this_prop
                            && let Some(slot) = this_slot
                            && let Some(&p) = fd.params.get(slot)
                        {
                            let matches_this = if *kind == CallKind::SuperForwardAllArgs {
                                let caller_this =
                                    self.links.inst_func(module, call).and_then(|cf| {
                                        let cfd = module.func(cf)?;
                                        match param_binding(module, cf) {
                                            ParamBinding::Precise {
                                                this_slot: Some(cs),
                                                ..
                                            } => cfd.params.get(cs).copied(),
                                            _ => None,
                                        }
                                    });
                                this.is_some_and(|t| t == *v)
                                    || args.first() == Some(v)
                                    || caller_this == Some(*v)
                            } else {
                                this.is_some_and(|t| t == *v)
                            };
                            if matches_this {
                                out.emit(Fact::of(fact.rebased(TaintBase::Local(p))));
                            }
                        }
                        match kind {
                            CallKind::Direct
                            | CallKind::Dynamic
                            | CallKind::New
                            | CallKind::Super
                            | CallKind::SuperArrow
                            | CallKind::ClassInit => {
                                for (i, &a) in args.iter().enumerate() {
                                    if a == *v {
                                        if let Some(&p) = fd.params.get(formal_base + i) {
                                            let allow_param_prop =
                                                match fact.fields.elements().first() {
                                                    Some(&FieldKey::Named(prop)) => self
                                                        .can_callee_touch_param_prop(
                                                            prop, callee, i,
                                                        ),
                                                    _ => true,
                                                };
                                            if allow_param_prop {
                                                out.emit(Fact::of(
                                                    fact.rebased(TaintBase::Local(p)),
                                                ));
                                            }
                                        }
                                        self.emit_excess_variadic_arg(callee, i, &fact.fields, out);
                                    }
                                }
                            }
                            CallKind::Apply | CallKind::SuperSpread | CallKind::NewSpread => {
                                if args.first() == Some(v) {
                                    let elem_fields = if fact.fields.is_empty() {
                                        Some(FieldChain::new())
                                    } else if matches!(
                                        fact.fields.elements()[0],
                                        FieldKey::AnyIndex | FieldKey::AnyDynamic
                                    ) {
                                        let mut rest = FieldChain::new();
                                        for &k in &fact.fields.elements()[1..] {
                                            rest = rest.pushed(k, self.cap());
                                        }
                                        Some(rest)
                                    } else {
                                        None
                                    };
                                    if let Some(ef) = elem_fields {
                                        for &p in fd.params.iter().skip(formal_base) {
                                            out.emit(Fact::of(TaintFact {
                                                base: TaintBase::Local(p),
                                                fields: ef.clone(),
                                            }));
                                        }
                                        self.emit_spread_variadic_arg(callee, &ef, out);
                                    }
                                }
                            }
                            CallKind::SuperForwardAllArgs => {
                                if let Some(caller_fid) = self.links.inst_func(module, call)
                                    && let Some(caller_fd) = module.func(caller_fid)
                                {
                                    match param_binding(module, caller_fid) {
                                        ParamBinding::Precise {
                                            formal_base: caller_fb,
                                            ..
                                        } => {
                                            for (i, &cp) in
                                                caller_fd.params.iter().skip(caller_fb).enumerate()
                                            {
                                                if cp == *v {
                                                    if let Some(&p) = fd.params.get(formal_base + i)
                                                    {
                                                        let allow_param_prop = match fact
                                                            .fields
                                                            .elements()
                                                            .first()
                                                        {
                                                            Some(&FieldKey::Named(prop)) => self
                                                                .can_callee_touch_param_prop(
                                                                    prop, callee, i,
                                                                ),
                                                            _ => true,
                                                        };
                                                        if allow_param_prop {
                                                            out.emit(Fact::of(
                                                                fact.rebased(TaintBase::Local(p)),
                                                            ));
                                                        }
                                                    }
                                                    self.emit_excess_variadic_arg(
                                                        callee,
                                                        i,
                                                        &fact.fields,
                                                        out,
                                                    );
                                                }
                                            }
                                        }
                                        ParamBinding::OverApproxAll => {
                                            if caller_fd.params.contains(v) {
                                                for &p in fd.params.iter().skip(formal_base) {
                                                    out.emit(Fact::of(
                                                        fact.rebased(TaintBase::Local(p)),
                                                    ));
                                                }
                                                self.emit_spread_variadic_arg(
                                                    callee,
                                                    &fact.fields,
                                                    out,
                                                );
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    // Mini-gap channel: `[AnyIndex, ...]` tag on direct callee calls.
                    if *v == *callee_val
                        && !fact.fields.is_empty()
                        && fact.fields.elements()[0] == FieldKey::AnyIndex
                    {
                        let mut rest = FieldChain::new();
                        for &k in &fact.fields.elements()[1..] {
                            rest = rest.pushed(k, self.cap());
                        }
                        match param_binding(module, callee) {
                            ParamBinding::Precise { formal_base, .. } => {
                                if let Some(&p1) = fd.params.get(formal_base) {
                                    out.emit(Fact::of(
                                        fact.with_fields(rest).rebased(TaintBase::Local(p1)),
                                    ));
                                }
                            }
                            ParamBinding::OverApproxAll => {
                                for &p in &fd.params {
                                    out.emit(Fact::of(
                                        fact.with_fields(rest.clone()).rebased(TaintBase::Local(p)),
                                    ));
                                }
                            }
                        }
                    }
                }
                TaintBase::Heap(hk) => {
                    if matches!(
                        kind,
                        CallKind::Apply | CallKind::SuperSpread | CallKind::NewSpread
                    ) && let Some(&arr) = args.first()
                        && self.heap_may_reach(*hk, arr, call)
                    {
                        let elem_fields = if fact.fields.is_empty() {
                            Some(FieldChain::new())
                        } else if matches!(
                            fact.fields.elements()[0],
                            FieldKey::AnyIndex | FieldKey::AnyDynamic
                        ) {
                            let mut rest = FieldChain::new();
                            for &k in &fact.fields.elements()[1..] {
                                rest = rest.pushed(k, self.cap());
                            }
                            Some(rest)
                        } else {
                            None
                        };
                        if let Some(ef) = elem_fields {
                            match param_binding(module, callee) {
                                ParamBinding::Precise { formal_base, .. } => {
                                    for &p in fd.params.iter().skip(formal_base) {
                                        out.emit(Fact::of(TaintFact {
                                            base: TaintBase::Local(p),
                                            fields: ef.clone(),
                                        }));
                                    }
                                }
                                ParamBinding::OverApproxAll => {
                                    for &p in &fd.params {
                                        out.emit(Fact::of(TaintFact {
                                            base: TaintBase::Local(p),
                                            fields: ef.clone(),
                                        }));
                                    }
                                }
                            }
                            self.emit_spread_variadic_arg(callee, &ef, out);
                        }
                    } else if matches!(
                        kind,
                        CallKind::Direct
                            | CallKind::Dynamic
                            | CallKind::New
                            | CallKind::Super
                            | CallKind::SuperArrow
                            | CallKind::ClassInit
                    ) && !hk.is_empty()
                        && self.variadic_ops.contains_key(&callee)
                    {
                        for (i, &a) in args.iter().enumerate() {
                            if self.operand_matches_fact(a, fact, call) {
                                self.emit_excess_variadic_arg(callee, i, &fact.fields, out);
                            }
                        }
                    }
                    if self.allow_state_into_callee_id(call, callee, source_id, fact) {
                        out.pass_through();
                    }
                }
                _ => {
                    if self.allow_state_into_callee_id(call, callee, source_id, fact) {
                        out.pass_through();
                    }
                }
            }
        };
        run(out);
        if !self.in_path_replay {
            let emitted_taint = match source {
                Fact::Zero => !out.facts_mut().is_empty(),
                Fact::Taint(_) => out.has_pass_through() || !out.facts_mut().is_empty(),
            };
            if emitted_taint {
                self.note_tainted_call_entry(call);
            }
        }
    }

    fn return_flow(
        &self,
        module: &Module,
        call_site: Option<InstId>,
        callee: FuncId,
        exit: InstId,
        return_site: Option<InstId>,
        source: &Fact,
        out: &mut Vec<Fact>,
    ) {
        let mut sink = FlowSink::new();
        self.return_flow_out(
            module,
            call_site,
            callee,
            exit,
            return_site,
            FactId(0),
            source,
            &mut sink,
        );
        drain_sink_into_vec(source, &mut sink, out);
    }

    fn return_flow_out(
        &self,
        module: &Module,
        call_site: Option<InstId>,
        callee: FuncId,
        exit: InstId,
        return_site: Option<InstId>,
        source_id: FactId,
        source: &Fact,
        out: &mut FlowSink<Fact>,
    ) {
        let Fact::Taint(fact) = source else { return };
        let Some(exit_inst) = module.inst(exit) else {
            return;
        };

        if fact.is_state_base() {
            let is_uncaught_exit = matches!(
                exit_inst.op,
                Op::Throw { .. } | Op::Call { .. } | Op::RequireModule { .. }
            );
            let handler_exc = match (call_site, return_site) {
                (Some(call), Some(rs)) => {
                    let exc = self.exceptional_handler_for_call(call, rs);
                    if is_uncaught_exit != exc.is_some() {
                        return;
                    }
                    exc
                }
                _ => None,
            };
            let gap = call_site.and_then(|c| self.gap_at(c, callee));
            if gap.is_none()
                && call_site.is_some_and(|c| self.suppress_body_for_exclusive_summary(c, callee))
            {
                return;
            }
            if self.state_can_leave_callee(call_site, callee, source_id, fact) {
                out.pass_through();
            }
            if !is_uncaught_exit
                && let Some(call) = call_site
                && let Some(call_inst) = module.inst(call)
                && matches!(call_inst.op, Op::RequireModule { .. })
                && let Some(result) = call_inst.result
            {
                self.emit_require_module_exports(module, call, fact, result, return_site, out);
            }
            if let (Op::Throw { value }, Some(exc)) = (&exit_inst.op, handler_exc)
                && self.operand_matches_fact(*value, fact, exit)
            {
                out.emit(Fact::of(fact.rebased(TaintBase::Local(exc))));
            }
            if !out.facts_mut().is_empty()
                && let (Some(call), Some(rs)) = (call_site, return_site)
                && let Some(call_inst) = module.inst(call)
            {
                self.apply_block_entry_phis_sink(call_inst.block, rs, source, out);
            }
            return;
        }

        let Some(v) = fact.local_base() else { return };
        let (Some(call), Some(rs)) = (call_site, return_site) else {
            return;
        };

        match &exit_inst.op {
            Op::Return { value } => {
                if value != &Some(v) && fact.fields.is_empty() {
                    return;
                }
                if self.exceptional_handler_for_call(call, rs).is_some() {
                    return;
                }
                if self.try_arkui_view_return_flow(
                    module, call, rs, callee, value, v, source, fact, out,
                ) {
                    return;
                }
                let gap = self.gap_at(call, callee);
                if gap.is_none() && self.suppress_body_for_exclusive_summary(call, callee) {
                    return;
                }
                let Some(call_inst) = module.inst(call) else {
                    return;
                };
                let is_new_ctor_this = !fact.fields.is_empty()
                    && self.ctor_this_of(callee) == Some(v)
                    && matches!(
                        call_inst.op,
                        Op::Call {
                            kind: CallKind::New | CallKind::NewSpread,
                            ..
                        }
                    );
                if is_new_ctor_this {
                    out.emit(Fact::of(TaintFact {
                        base: TaintBase::Heap(self.heap_key_for_single_site(call, false)),
                        fields: fact.fields.clone(),
                    }));
                    if let Some(result) = call_inst.result {
                        out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
                    }
                } else if let Some(gap) = &gap {
                    if value == &Some(v)
                        && let Some(chain) = &gap.return_to_result
                        && let Some(result) = call_inst.result
                    {
                        let mut fields = FieldChain::new();
                        for &k in chain.elements() {
                            fields = fields.pushed(k, self.cap());
                        }
                        for &k in fact.fields.elements() {
                            fields = fields.pushed(k, self.cap());
                        }
                        out.emit(Fact::of(TaintFact {
                            base: TaintBase::Local(result),
                            fields,
                        }));
                    }
                } else {
                    let allow_param_side_effect = self.in_path_replay
                        || match fact.fields.elements().first() {
                            Some(&FieldKey::Named(prop)) if !is_synthetic_slot_sym(prop) => {
                                self.can_callee_emit_named_param_prop(prop, callee)
                            }
                            _ => true,
                        };
                    if !fact.fields.is_empty()
                        && allow_param_side_effect
                        && let Op::Call {
                            this, args, kind, ..
                        } = &call_inst.op
                        && let Some(fd) = module.func(callee)
                    {
                        match param_binding(module, callee) {
                            ParamBinding::Precise {
                                this_slot,
                                formal_base,
                            } => {
                                if !matches!(kind, CallKind::New | CallKind::NewSpread)
                                    && let Some(slot) = this_slot
                                    && fd.params.get(slot) == Some(&v)
                                {
                                    if let Some(caller_this) = *this {
                                        out.emit(Fact::of(
                                            fact.rebased(TaintBase::Local(caller_this)),
                                        ));
                                    } else if *kind == CallKind::SuperForwardAllArgs
                                        && let Some(&v_this) = args.first()
                                    {
                                        out.emit(Fact::of(fact.rebased(TaintBase::Local(v_this))));
                                    }
                                }
                                for (i, &p) in fd.params.iter().skip(formal_base).enumerate() {
                                    if p != v {
                                        continue;
                                    }
                                    match kind {
                                        CallKind::Direct
                                        | CallKind::Dynamic
                                        | CallKind::New
                                        | CallKind::Super
                                        | CallKind::SuperArrow
                                        | CallKind::ClassInit => {
                                            if let Some(&caller_arg) = args.get(i) {
                                                out.emit(Fact::of(
                                                    fact.rebased(TaintBase::Local(caller_arg)),
                                                ));
                                            }
                                        }
                                        CallKind::SuperForwardAllArgs => {
                                            if let Some(cf) = self.links.inst_func(module, call)
                                                && let Some(cfd) = module.func(cf)
                                                && let ParamBinding::Precise {
                                                    formal_base: cfb,
                                                    ..
                                                } = param_binding(module, cf)
                                                && let Some(&cp) = cfd.params.get(cfb + i)
                                            {
                                                out.emit(Fact::of(
                                                    fact.rebased(TaintBase::Local(cp)),
                                                ));
                                            }
                                        }
                                        CallKind::Apply
                                        | CallKind::SuperSpread
                                        | CallKind::NewSpread => {}
                                    }
                                }
                            }
                            ParamBinding::OverApproxAll => {
                                if fd.params.contains(&v) {
                                    if !matches!(kind, CallKind::New | CallKind::NewSpread)
                                        && let Some(caller_this) = *this
                                    {
                                        out.emit(Fact::of(
                                            fact.rebased(TaintBase::Local(caller_this)),
                                        ));
                                    }
                                    for &a in args {
                                        out.emit(Fact::of(fact.rebased(TaintBase::Local(a))));
                                    }
                                }
                            }
                        }
                    }
                    if value == &Some(v)
                        && let Some(result) = call_inst.result
                    {
                        out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
                    } else if !fact.fields.is_empty()
                        && matches!(call_inst.op, Op::RequireModule { .. })
                        && let Some(result) = call_inst.result
                        && let Some(fd) = module.func(callee)
                        && fd.params.contains(&v)
                    {
                        if let Some(&FieldKey::Named(first_sym)) = fact.fields.elements().first()
                            && module.sym.resolve(first_sym) == Some("exports")
                        {
                            let mut rest = FieldChain::new();
                            for &k in &fact.fields.elements()[1..] {
                                rest = rest.pushed(k, self.cap());
                            }
                            out.emit(Fact::of(
                                fact.with_fields(rest).rebased(TaintBase::Local(result)),
                            ));
                        } else {
                            out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
                        }
                    }
                }
            }
            Op::Throw { value } => {
                if v != *value {
                    return;
                }
                let Some(exc) = self.exceptional_handler_for_call(call, rs) else {
                    return;
                };
                if self.gap_at(call, callee).is_none()
                    && self.suppress_body_for_exclusive_summary(call, callee)
                {
                    return;
                }
                out.emit(Fact::of(fact.rebased(TaintBase::Local(exc))));
            }
            Op::Call { .. } | Op::RequireModule { .. } => {
                if v != UNCAUGHT_EXCEPTION_VALUE {
                    return;
                }
                let Some(exc) = self.exceptional_handler_for_call(call, rs) else {
                    return;
                };
                if self.gap_at(call, callee).is_none()
                    && self.suppress_body_for_exclusive_summary(call, callee)
                {
                    return;
                }
                out.emit(Fact::of(fact.rebased(TaintBase::Local(exc))));
            }
            _ => return,
        }

        if !out.facts_mut().is_empty()
            && let Some(call_inst) = module.inst(call)
        {
            self.apply_block_entry_phis_sink(call_inst.block, rs, source, out);
        }
    }

    fn call_to_return_flow(
        &self,
        module: &Module,
        call: InstId,
        return_site: InstId,
        source: &Fact,
        out: &mut Vec<Fact>,
    ) {
        let mut sink = FlowSink::new();
        self.call_to_return_flow_out(module, call, return_site, FactId(0), source, &mut sink);
        drain_sink_into_vec(source, &mut sink, out);
    }

    fn call_to_return_flow_out(
        &self,
        module: &Module,
        call: InstId,
        return_site: InstId,
        _source_id: FactId,
        source: &Fact,
        out: &mut FlowSink<Fact>,
    ) {
        let Some(call_inst) = module.inst(call) else {
            return;
        };
        let Fact::Taint(fact) = source else {
            out.pass_through();
            if self
                .exceptional_handler_for_call(call, return_site)
                .is_none()
                && let Some(result) = call_inst.result
            {
                if self.call_return_sources.contains(&call) {
                    out.emit(Fact::of(TaintFact::local(result)));
                }
                if let Some(field_spec) = self.require_module_sources.get(&call) {
                    match field_spec {
                        None => out.emit(Fact::of(TaintFact::local(result))),
                        Some(syms) => {
                            for &sym in syms {
                                out.emit(Fact::of(
                                    TaintFact::local(result)
                                        .pushed(FieldKey::Named(sym), self.cap()),
                                ));
                            }
                        }
                    }
                }
            }
            self.apply_block_entry_phis_sink(call_inst.block, return_site, source, out);
            return;
        };
        let is_handler_site = self
            .exceptional_handler_for_call(call, return_site)
            .is_some();
        if let Op::RequireModule { specifier } = &call_inst.op {
            self.apply_require_module_ctr_or_normal(
                module,
                call,
                *specifier,
                return_site,
                is_handler_site,
                false,
                source,
                fact,
                out,
            );
            self.apply_block_entry_phis_sink(call_inst.block, return_site, source, out);
            return;
        }
        let Op::Call {
            this, args, kind, ..
        } = &call_inst.op
        else {
            return;
        };
        let on_operand = fact
            .local_base()
            .is_some_and(|v| call_inst.op.has_operand(v));
        let suppress_native_identity = self.arkui.suppresses_native_identity(call);

        match self.classify(call) {
            SiteClass::Summary { name, exclusive } => {
                let base = call_base_value(module, call_inst);
                let result = call_inst.result;
                let has_body = self.call_has_body_callee(call);
                let prim_return = !matches!(kind, CallKind::New | CallKind::NewSpread)
                    && Self::is_primitive_return_summary(&name);
                let is_iter_step = !matches!(kind, CallKind::New | CallKind::NewSpread)
                    && matches!(
                        name.as_ref(),
                        "Iterator.prototype.next" | "Iterator.prototype.return"
                    );
                if let Some(summary) = self.registry.lookup(&name, args.len()) {
                    let cleared = (!has_body || exclusive)
                        && summary
                            .clears
                            .iter()
                            .any(|c| self.match_endpoint(c, fact, args, base).is_some());
                    if !cleared {
                        for flow in &summary.flows {
                            if is_iter_step
                                && matches!(flow.from, Endpoint::Base)
                                && !fact.fields.is_empty()
                            {
                                continue;
                            }
                            if let Some((leftover, from_heap)) =
                                self.match_flow_endpoint(&flow.from, fact, args, base, call, false)
                            {
                                let wrapped_iter_leftover;
                                let eff_leftover = if is_iter_step
                                    && matches!(flow.from, Endpoint::Field(_))
                                    && matches!(flow.to, Endpoint::Return)
                                    && !leftover.is_empty()
                                    && let Some(val_sym) = self.iter_value_sym
                                {
                                    let mut w = FieldChain::new()
                                        .pushed(FieldKey::Named(val_sym), self.cap());
                                    for &k in leftover.elements() {
                                        w = w.pushed(k, self.cap());
                                    }
                                    wrapped_iter_leftover = w;
                                    &wrapped_iter_leftover
                                } else {
                                    &leftover
                                };
                                self.substitute(
                                    &flow.to,
                                    eff_leftover,
                                    args,
                                    base,
                                    *this,
                                    result,
                                    is_handler_site,
                                    from_heap,
                                    prim_return,
                                    call,
                                    out,
                                );
                            }
                        }
                        if let Some(cb_gap) = &summary.callback
                            && !self.arkui.has_custom_call_flow(call)
                            && self
                                .match_endpoint(&Endpoint::Base, fact, args, base)
                                .is_some()
                            && let Some(&cbv) = args.get(cb_gap.param as usize)
                        {
                            out.emit(Fact::of(
                                TaintFact::local(cbv).pushed(FieldKey::AnyIndex, self.cap()),
                            ));
                        }
                        if !exclusive
                            && has_body
                            && self.call_resolution_incomplete(call)
                            && self.config.native_identity
                            && !suppress_native_identity
                            && on_operand
                            && !is_handler_site
                            && let Some(res) = result
                        {
                            out.emit(Fact::of(TaintFact::local(res)));
                        }
                    }
                    // `exclusive` kills only the call edge into the callee body (plus
                    // explicit `summary.clears`), never dropping caller facts on
                    // read-only / excess / field-bearing operands unless cleared.
                    if !cleared {
                        if !is_handler_site {
                            self.apply_arkui_call_to_return(call, result, fact, out);
                        }
                        self.pass_through_at_sink(source, return_site, out);
                    }
                    if self.applied_seen.borrow_mut().insert(call) {
                        self.applied.borrow_mut().push((call, name.to_string()));
                    }
                }
            }
            SiteClass::BodyStep => {
                if !is_handler_site {
                    self.apply_arkui_call_to_return(call, call_inst.result, fact, out);
                }
                if self.call_resolution_incomplete(call) {
                    self.pass_through_at_sink(source, return_site, out);
                    if self.config.native_identity
                        && !suppress_native_identity
                        && on_operand
                        && !is_handler_site
                        && let Some(result) = call_inst.result
                    {
                        out.emit(Fact::of(TaintFact::local(result)));
                    }
                } else {
                    // Only defer a field-bearing caller `Local(v).[Named(prop), ...]`
                    // to the callee body when `return_site` is a normal continuation,
                    // `v` is bound to a mapped formal/this slot of every resolved
                    // returning callee, and every resolved callee can touch and write `prop`.
                    let defer_to_callee = if !is_handler_site
                        && !self.arkui.has_custom_call_flow(call)
                        && !self.arkui.is_specialized_thin_storage_call(call)
                        && on_operand
                        && let Some(v) = fact.local_base()
                        && let Some(&FieldKey::Named(prop)) = fact.fields.elements().first()
                    {
                        let callees = self.callgraph.callees_of_call_at(call);
                        !callees.is_empty()
                            && callees
                                .iter()
                                .all(|&c| self.is_return_mapped_body_arg(call, call_inst, c, v))
                            && callees
                                .iter()
                                .all(|&c| self.can_callee_touch_this_prop(prop, c))
                            && callees.iter().all(|&c| self.can_callee_write_prop(prop, c))
                    } else {
                        false
                    };
                    if !defer_to_callee {
                        self.pass_through_at_sink(source, return_site, out);
                    }
                }
            }
            SiteClass::NativeKeep | SiteClass::UnknownKeep => {
                if !is_handler_site {
                    self.apply_arkui_call_to_return(call, call_inst.result, fact, out);
                }
                self.pass_through_at_sink(source, return_site, out);
                if self.config.native_identity
                    && !suppress_native_identity
                    && on_operand
                    && !is_handler_site
                    && let Some(result) = call_inst.result
                {
                    out.emit(Fact::of(TaintFact::local(result)));
                }
            }
        }
        self.apply_block_entry_phis_sink(call_inst.block, return_site, source, out);
    }

    fn call_uncaught_exit_flow(
        &self,
        module: &Module,
        call_site: InstId,
        callee: FuncId,
        callee_exit: InstId,
        source: &Fact,
        out: &mut Vec<Fact>,
    ) {
        let mut sink = FlowSink::new();
        self.call_uncaught_exit_flow_out(
            module,
            call_site,
            callee,
            callee_exit,
            FactId(0),
            source,
            &mut sink,
        );
        drain_sink_into_vec(source, &mut sink, out);
    }

    fn call_uncaught_exit_flow_out(
        &self,
        module: &Module,
        call_site: InstId,
        callee: FuncId,
        callee_exit: InstId,
        source_id: FactId,
        source: &Fact,
        out: &mut FlowSink<Fact>,
    ) {
        let Fact::Taint(fact) = source else { return };
        if !self.in_path_replay
            && self
                .links
                .inst_func(module, call_site)
                .is_none_or(|cf| !self.has_uncaught_observers_for(cf))
        {
            return;
        }
        let Some(exit_inst) = module.inst(callee_exit) else {
            return;
        };
        if !matches!(
            exit_inst.op,
            Op::Throw { .. } | Op::Call { .. } | Op::RequireModule { .. }
        ) {
            return;
        }
        let is_state = fact.is_state_base();
        if !is_state
            && matches!(exit_inst.op, Op::Call { .. } | Op::RequireModule { .. })
            && fact.local_base() != Some(UNCAUGHT_EXCEPTION_VALUE)
        {
            return;
        }
        if self.gap_at(call_site, callee).is_none()
            && self.suppress_body_for_exclusive_summary(call_site, callee)
        {
            return;
        }
        if is_state && self.can_uncaught_unwind_observe_state(call_site, callee, source_id, fact) {
            out.pass_through();
        }
        match &exit_inst.op {
            Op::Throw { value } => {
                if self.operand_matches_fact(*value, fact, callee_exit) {
                    out.emit(Fact::of(
                        fact.rebased(TaintBase::Local(UNCAUGHT_EXCEPTION_VALUE)),
                    ));
                }
            }
            Op::Call { .. } | Op::RequireModule { .. }
                if fact.local_base() == Some(UNCAUGHT_EXCEPTION_VALUE) =>
            {
                out.pass_through();
            }
            _ => {}
        }
    }

    fn propagate_zero_to_callee(&self, call: InstId, callee: FuncId) -> bool {
        self.should_propagate_zero_to_callee(call, callee)
    }

    fn coalesce_uncaught_call_exits(&self) -> bool {
        true
    }

    fn uncaught_exit_requires_handler_or_observer(&self) -> bool {
        !self.in_path_replay
    }

    fn is_exit_invariant_return(
        &self,
        module: &Module,
        _callee: FuncId,
        exit: InstId,
        _fact_id: FactId,
        fact: &Fact,
    ) -> bool {
        !self.in_path_replay
            && matches!(fact, Fact::Taint(tf) if tf.is_state_base())
            && matches!(module.inst(exit).map(|i| &i.op), Some(Op::Return { .. }))
    }

    fn can_unbalanced_exit_return(
        &self,
        module: &Module,
        callee: FuncId,
        exit: InstId,
        source_id: FactId,
        source: &Fact,
    ) -> bool {
        self.can_unbalanced_exit_return_impl(module, callee, exit, source_id, source)
    }

    fn allow_unbalanced_return(
        &self,
        module: &Module,
        call_site: Option<InstId>,
        callee: FuncId,
        exit: InstId,
        source_id: FactId,
        source: &Fact,
    ) -> bool {
        self.allow_unbalanced_return_full(module, call_site, callee, exit, source_id, source)
    }

    fn retain_returned_fact(
        &self,
        _module: &Module,
        _call_site: InstId,
        _callee: FuncId,
        return_site: InstId,
        fact_id: FactId,
        fact: &Fact,
    ) -> bool {
        self.retain_returned_fact_impl(return_site, fact_id, fact)
    }

    fn is_identity_return_subsumed_by_ctr(
        &self,
        module: &Module,
        call_site: InstId,
        _callee: FuncId,
        exit: InstId,
        _fact_id: FactId,
        fact: &Fact,
    ) -> bool {
        let Some(exit_inst) = module.inst(exit) else {
            return false;
        };
        match fact {
            Fact::Zero => true,
            Fact::Taint(tf) => {
                if !tf.is_state_base()
                    || self.gap_call_sites.contains(&call_site)
                    || matches!(
                        module.inst(call_site).map(|i| &i.op),
                        Some(Op::RequireModule { .. })
                    )
                {
                    return false;
                }
                match &exit_inst.op {
                    Op::Return { .. } => true,
                    Op::Throw { .. } | Op::Call { .. } | Op::RequireModule { .. } => {
                        if self.in_path_replay {
                            return false;
                        }
                        let Some(call_inst) = module.inst(call_site) else {
                            return false;
                        };
                        let Some(caller_fid) = self.links.func_of_block(call_inst.block) else {
                            return false;
                        };
                        let b_idx = call_inst.block.index();
                        let no_uncaught_unwind = !self.has_uncaught_observers_for(caller_fid)
                            || self.catch_all_blocks.get(b_idx);
                        if !no_uncaught_unwind {
                            return false;
                        }
                        match &exit_inst.op {
                            Op::Call { .. } | Op::RequireModule { .. } => true,
                            Op::Throw { value } => {
                                !self.protected_blocks.get(b_idx)
                                    || !self.operand_matches_fact(*value, tf, exit)
                            }
                            _ => false,
                        }
                    }
                    _ => false,
                }
            }
        }
    }

    fn classify_identity_ctr_subsumption(
        &self,
        module: &Module,
        call_site: InstId,
        callee: FuncId,
        fact_id: FactId,
        fact: &Fact,
    ) -> (bool, bool) {
        self.classify_identity_ctr_subsumption_impl(module, call_site, callee, fact_id, fact)
    }

    fn sparse_enabled(&self) -> bool {
        self.sparse_enabled_impl()
    }

    fn sparse_fact_class(
        &self,
        module: &Module,
        func: FuncId,
        fact_id: FactId,
        fact: &Fact,
    ) -> Option<u64> {
        self.sparse_fact_class_impl(module, func, fact_id, fact)
    }

    fn is_sparse_relevant(
        &self,
        module: &Module,
        func: FuncId,
        inst: InstId,
        fact_id: FactId,
        fact: &Fact,
    ) -> bool {
        self.is_sparse_relevant_impl(module, func, inst, fact_id, fact)
    }

    fn is_global_channel_fact(&self, fact_id: FactId, fact: &Fact) -> bool {
        self.is_global_channel_fact_impl(fact_id, fact)
    }

    fn classify_global_publication(
        &self,
        module: &Module,
        publisher: InstId,
        fact_id: FactId,
        fact: &Fact,
    ) -> Option<u32> {
        self.classify_global_publication_impl(module, publisher, fact_id, fact)
    }

    fn collect_global_fact_readers(
        &self,
        module: &Module,
        publisher: InstId,
        scope_key: u32,
        fact_id: FactId,
        fact: &Fact,
        out: &mut Vec<InstId>,
    ) {
        self.collect_global_fact_readers_impl(module, publisher, scope_key, fact_id, fact, out);
    }

    fn collect_global_channel_projections(
        &self,
        module: &Module,
        publisher: InstId,
        scope_key: u32,
        fact_id: FactId,
        fact: &Fact,
        out: &mut Vec<(Fact, u32)>,
    ) {
        self.collect_global_channel_projections_impl(
            module, publisher, scope_key, fact_id, fact, out,
        );
    }

    fn can_global_fact_derive_callee_entry(
        &self,
        module: &Module,
        call_site: InstId,
        fact_id: FactId,
        fact: &Fact,
    ) -> bool {
        self.can_global_fact_derive_callee_entry_impl(module, call_site, fact_id, fact)
    }

    fn take_reopened_unbalanced_funcs(&self, out: &mut Vec<FuncId>) {
        if let Some(idx) = self.channel_observer_index.borrow().as_ref() {
            idx.drain_reopened_unbalanced(out);
        }
    }

    fn is_identity_uncaught_subsumed_by_ctr(
        &self,
        module: &Module,
        call_site: InstId,
        _callee: FuncId,
        exit: InstId,
        _fact_id: FactId,
        fact: &Fact,
    ) -> bool {
        let Some(exit_inst) = module.inst(exit) else {
            return false;
        };
        match fact {
            Fact::Zero => true,
            Fact::Taint(tf) => {
                tf.is_state_base()
                    && !self.gap_call_sites.contains(&call_site)
                    && match &exit_inst.op {
                        Op::Call { .. } | Op::RequireModule { .. } => true,
                        Op::Throw { value } => !self.operand_matches_fact(*value, tf, exit),
                        _ => false,
                    }
            }
        }
    }

    fn has_uncaught_exit_observers(&self, func: FuncId) -> bool {
        self.has_uncaught_observers_for(func)
    }

    fn can_exit_fact_affect_any_caller(
        &self,
        module: &Module,
        callee: FuncId,
        exit: InstId,
        fact_id: FactId,
        fact: &Fact,
    ) -> bool {
        if self.in_path_replay {
            return true;
        }
        let Fact::Taint(fact) = fact else {
            return false;
        };
        let Some(exit_inst) = module.inst(exit) else {
            return false;
        };
        if matches!(
            exit_inst.op,
            Op::Throw { .. } | Op::Call { .. } | Op::RequireModule { .. }
        ) && !self.has_uncaught_observers_for(callee)
        {
            return false;
        }
        if fact.is_state_base() {
            let leaves = self.state_can_leave_callee(None, callee, fact_id, fact);
            match &exit_inst.op {
                Op::Return { .. } | Op::Call { .. } | Op::RequireModule { .. } => leaves,
                Op::Throw { value } => leaves || self.operand_matches_fact(*value, fact, exit),
                _ => false,
            }
        } else if let Some(v) = fact.local_base() {
            match &exit_inst.op {
                Op::Return { value } => {
                    *value == Some(v)
                        || (!fact.fields.is_empty()
                            && (self.ctor_this_of(callee) == Some(v)
                                || (module.func(callee).is_some_and(|fd| fd.params.contains(&v))
                                    && fact.fields.elements().first().is_none_or(|fk| {
                                        !matches!(
                                            fk,
                                            FieldKey::Named(prop)
                                                if !is_synthetic_slot_sym(*prop)
                                                    && !self.can_callee_emit_named_param_prop(*prop, callee)
                                        )
                                    }))))
                }
                Op::Throw { value } => v == *value || self.operand_matches_fact(*value, fact, exit),
                Op::Call { .. } | Op::RequireModule { .. } => v == UNCAUGHT_EXCEPTION_VALUE,
                _ => false,
            }
        } else {
            false
        }
    }
}

impl<'m> TaintProblem<'m> {
    pub(super) fn emit_require_module_exports(
        &self,
        module: &Module,
        req_iid: InstId,
        fact: &TaintFact,
        result: erek_ir::ValueId,
        succ: Option<InstId>,
        out: &mut FlowSink<Fact>,
    ) {
        let TaintBase::ModuleVar(f_cid, f_slot) = fact.base else {
            return;
        };
        if !self.can_emit_any_local_at(result, succ) {
            return;
        }
        let Some(info) = self.require_module_info_at(req_iid) else {
            return;
        };
        for target_cid in info.owner_classes {
            if let Some(ns_map) = self.links.namespace_exports(target_cid)
                && !ns_map.is_empty()
            {
                for (exp_sym, slots) in ns_map {
                    if !slots
                        .iter()
                        .any(|sr| sr.class_id == f_cid && sr.slot == f_slot)
                    {
                        continue;
                    }
                    if module.sym.resolve(*exp_sym) == Some("default")
                        && self.can_emit_local_fields(result, &fact.fields)
                    {
                        out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
                    }
                    let mut chain = FieldChain::new().pushed(FieldKey::Named(*exp_sym), self.cap());
                    for &k in fact.fields.elements() {
                        chain = chain.pushed(k, self.cap());
                    }
                    if self.can_emit_local_fields(result, &chain) {
                        out.emit(Fact::of(TaintFact {
                            base: TaintBase::Local(result),
                            fields: chain,
                        }));
                    }
                }
            } else if target_cid == f_cid && self.can_emit_local_fields(result, &fact.fields) {
                out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "shared RequireModule transfer across normal_flow_out and call_to_return_flow_out"
    )]
    pub(super) fn apply_require_module_ctr_or_normal(
        &self,
        module: &Module,
        req_iid: InstId,
        specifier: erek_ir::ValueId,
        return_or_succ: InstId,
        is_handler_site: bool,
        check_callee_return_state: bool,
        source: &Fact,
        fact: &TaintFact,
        out: &mut FlowSink<Fact>,
    ) {
        let Some(req_inst) = module.inst(req_iid) else {
            return;
        };
        let result = req_inst.result;
        if !is_handler_site && let Some(res) = result {
            self.emit_require_module_exports(module, req_iid, fact, res, Some(return_or_succ), out);
            if check_callee_return_state
                && let Some(entry_funcs) = self.require_module_edges.get(&req_iid)
            {
                let matches_entry_return = match &fact.base {
                    TaintBase::Heap(hk) if !hk.is_empty() => entry_funcs.iter().any(|&ef| {
                        module.func(ef).is_some_and(|efd| {
                            efd.blocks.iter().any(|&b| {
                                module.block(b).is_some_and(|bb| {
                                    bb.insts.iter().any(|&riid| {
                                        matches!(
                                            module.inst(riid).map(|i| &i.op),
                                            Some(Op::Return { value: Some(rv) })
                                                if self.heap_may_reach(*hk, *rv, riid)
                                        )
                                    })
                                })
                            })
                        })
                    }),
                    TaintBase::Global(gsym) => entry_funcs.iter().any(|&ef| {
                        module.func(ef).is_some_and(|efd| {
                            efd.blocks.iter().any(|&b| {
                                module.block(b).is_some_and(|bb| {
                                    bb.insts.iter().any(|&riid| {
                                        if let Some(Op::Return { value: Some(rv) }) =
                                            module.inst(riid).map(|i| &i.op)
                                        {
                                            let pv = crate::names::peel_movs_fast(module, *rv);
                                            matches!(
                                                module.value(pv).and_then(|v| match v.def {
                                                    erek_ir::ValueDef::Inst(di) => {
                                                        module.inst(di).map(|i| &i.op)
                                                    }
                                                    _ => None,
                                                }),
                                                Some(Op::TryGetGlobal { name, .. }) if name == gsym
                                            )
                                        } else {
                                            false
                                        }
                                    })
                                })
                            })
                        })
                    }),
                    _ => false,
                };
                if matches_entry_return
                    && self.can_emit_local_result(res, &fact.fields, Some(return_or_succ))
                {
                    out.emit(Fact::of(fact.rebased(TaintBase::Local(res))));
                }
            }
        }

        let on_operand = self.operand_matches_fact(specifier, fact, req_iid);
        let args_slice = [specifier];

        match self.classify(req_iid) {
            SiteClass::Summary { name, exclusive } => {
                let has_body = self.call_has_body_callee(req_iid);
                let prim_return = Self::is_primitive_return_summary(&name);
                if let Some(summary) = self
                    .registry
                    .lookup(&name, 1)
                    .or_else(|| self.registry.lookup(&name, 0))
                {
                    let cleared = (!has_body || exclusive)
                        && summary
                            .clears
                            .iter()
                            .any(|c| self.match_endpoint(c, fact, &args_slice, None).is_some());
                    if !cleared {
                        for flow in &summary.flows {
                            if let Some((leftover, from_heap)) = self.match_flow_endpoint(
                                &flow.from,
                                fact,
                                &args_slice,
                                None,
                                req_iid,
                                false,
                            ) {
                                self.substitute(
                                    &flow.to,
                                    &leftover,
                                    &args_slice,
                                    None,
                                    None,
                                    result,
                                    is_handler_site,
                                    from_heap,
                                    prim_return,
                                    req_iid,
                                    out,
                                );
                            }
                        }
                        if !exclusive
                            && has_body
                            && self.call_resolution_incomplete(req_iid)
                            && self.config.native_identity
                            && on_operand
                            && !is_handler_site
                            && let Some(res) = result
                        {
                            out.emit(Fact::of(TaintFact::local(res)));
                        }
                        self.pass_through_at_sink(source, return_or_succ, out);
                    }
                    if self.applied_seen.borrow_mut().insert(req_iid) {
                        self.applied.borrow_mut().push((req_iid, name.to_string()));
                    }
                } else {
                    self.pass_through_at_sink(source, return_or_succ, out);
                }
            }
            SiteClass::BodyStep => {
                self.pass_through_at_sink(source, return_or_succ, out);
                if self.call_resolution_incomplete(req_iid)
                    && self.config.native_identity
                    && on_operand
                    && !is_handler_site
                    && let Some(res) = result
                {
                    out.emit(Fact::of(TaintFact::local(res)));
                }
            }
            SiteClass::NativeKeep | SiteClass::UnknownKeep => {
                self.pass_through_at_sink(source, return_or_succ, out);
                if self.config.native_identity
                    && on_operand
                    && !is_handler_site
                    && let Some(res) = result
                {
                    out.emit(Fact::of(TaintFact::local(res)));
                }
            }
        }
    }
}

#[inline]
fn drain_sink_into_vec(source: &Fact, sink: &mut FlowSink<Fact>, out: &mut Vec<Fact>) {
    if sink.has_pass_through() && !matches!(source, Fact::Zero) {
        out.push(source.clone());
    }
    out.append(sink.facts_mut());
}
