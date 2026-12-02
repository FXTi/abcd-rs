//! Engine-neutral IFDS transfer, escape-cone, and sparse-relevance helpers
//! driven by pre-indexed [`crate::reactive::ReactiveTaintIndex`] tables (`ADR-26` §3).

use std::collections::{HashMap, HashSet, VecDeque};

use erek_analysis::dataflow::heap::{AllocSiteSet, FieldChain, FieldKey, peel_movs};
use erek_analysis::dataflow::ifds::{CallGraphOracle, FactId, FlowSink};
use erek_analysis::dataflow::{ParamBinding, param_binding};
use erek_ir::{FuncId, FunctionKind, InstId, Module, Op, Sym, ValueDef, ValueId};

use crate::fact::{Fact, HeapKey, TaintBase, TaintFact};
use crate::names::{call_base_value, peel_movs_fast};
use crate::reactive::{
    CONTEXT_ANY_SYM, DOMAIN_0_ANY_SYM, DOMAIN_1_ANY_SYM, channel_any_sym, channel_sym,
    is_context_sym, is_domain_0_sym, is_domain_1_sym, matches_channel_sym,
};

use super::TaintProblem;
use super::lex_env::is_synthetic_slot_sym;

impl<'m> TaintProblem<'m> {
    /// Lazily pre-index all candidate heap allocation sites written to channel `want`
    /// (including dynamic-writer fallbacks) so [`Self::channel_fact_matches`] runs in
    /// `O(1)` hash lookup + binary search on cache hits.
    pub(super) fn channel_write_heap_sites_match(&self, want: Sym, hk: HeapKey) -> bool {
        let Some(site) = hk.site() else {
            return false;
        };
        if let Some(slice) = self.channel_write_sites_memo.borrow().get(&want) {
            return Self::site_in_sorted_slice(site, slice);
        }
        let built = self.build_channel_write_heap_sites(want);
        let matched = Self::site_in_sorted_slice(site, &built);
        self.channel_write_sites_memo
            .borrow_mut()
            .insert(want, built);
        matched
    }

    pub(super) fn for_each_channel_write_heap_site(&self, want: Sym, mut f: impl FnMut(InstId)) {
        if let Some(slice) = self.channel_write_sites_memo.borrow().get(&want) {
            for &s in slice.iter() {
                f(s);
            }
            return;
        }
        let built = self.build_channel_write_heap_sites(want);
        for &s in built.iter() {
            f(s);
        }
        self.channel_write_sites_memo
            .borrow_mut()
            .insert(want, built);
    }

    #[inline]
    fn site_in_sorted_slice(site: InstId, slice: &[InstId]) -> bool {
        if slice.len() <= 8 {
            slice.contains(&site)
        } else {
            slice.binary_search(&site).is_ok()
        }
    }

    fn collect_raw_channel_write_sites(&self, csym: Sym, out: &mut Vec<InstId>) {
        let Some(writes) = self.reactive.channel_writes_by_sym.get(&csym) else {
            return;
        };
        for &(wiid, wval) in writes {
            if self.cannot_be_user_heap_site(wval) {
                continue;
            }
            if let Some(cached) = self.throw_replay_sites.get(&(wiid, wval)) {
                out.extend(cached.iter());
                continue;
            }
            out.extend(self.oracle.borrow().known_sites_at(wval, wiid).iter());
            if let Some(fs) = self.fresh_result_site(wval) {
                out.push(fs);
            }
            if let Some(cs) = self.closed_param_sites(wval) {
                out.extend(cs.iter());
            }
        }
    }

    fn build_channel_write_heap_sites(&self, want: Sym) -> Box<[InstId]> {
        let mut out: Vec<InstId> = Vec::new();
        if want == CONTEXT_ANY_SYM {
            for &s in self.reactive.channel_writes_by_sym.keys() {
                if is_context_sym(s) {
                    self.collect_raw_channel_write_sites(s, &mut out);
                }
            }
        } else if want == DOMAIN_0_ANY_SYM {
            for &s in self.reactive.channel_writes_by_sym.keys() {
                if is_domain_0_sym(s) {
                    self.collect_raw_channel_write_sites(s, &mut out);
                }
            }
        } else if want == DOMAIN_1_ANY_SYM {
            for &s in self.reactive.channel_writes_by_sym.keys() {
                if is_domain_1_sym(s) {
                    self.collect_raw_channel_write_sites(s, &mut out);
                }
            }
        } else {
            self.collect_raw_channel_write_sites(want, &mut out);
            if is_context_sym(want) && self.reactive.has_dynamic_context_writer {
                self.collect_raw_channel_write_sites(CONTEXT_ANY_SYM, &mut out);
            }
            if is_domain_0_sym(want) && self.reactive.has_dynamic_domain_0_writer {
                self.collect_raw_channel_write_sites(DOMAIN_0_ANY_SYM, &mut out);
            }
            if is_domain_1_sym(want) && self.reactive.has_dynamic_domain_1_writer {
                self.collect_raw_channel_write_sites(DOMAIN_1_ANY_SYM, &mut out);
            }
        }
        out.sort_unstable();
        out.dedup();
        out.into_boxed_slice()
    }

    pub(super) fn channel_fact_matches(&self, want: Sym, fact: &TaintFact) -> bool {
        match &fact.base {
            TaintBase::Global(gsym) => matches_channel_sym(want, *gsym),
            TaintBase::Heap(sites) if !sites.is_empty() => {
                if !self.in_path_replay {
                    return self.channel_write_heap_sites_match(want, *sites);
                }
                let check_sym = |csym: Sym| -> bool {
                    self.reactive
                        .channel_writes_by_sym
                        .get(&csym)
                        .is_some_and(|writes| {
                            writes
                                .iter()
                                .any(|&(wiid, wval)| self.operand_matches_fact(wval, fact, wiid))
                        })
                };
                if want == CONTEXT_ANY_SYM {
                    self.reactive
                        .channel_writes_by_sym
                        .keys()
                        .copied()
                        .filter(|&s| is_context_sym(s))
                        .any(check_sym)
                } else if want == DOMAIN_0_ANY_SYM {
                    self.reactive
                        .channel_writes_by_sym
                        .keys()
                        .copied()
                        .filter(|&s| is_domain_0_sym(s))
                        .any(check_sym)
                } else if want == DOMAIN_1_ANY_SYM {
                    self.reactive
                        .channel_writes_by_sym
                        .keys()
                        .copied()
                        .filter(|&s| is_domain_1_sym(s))
                        .any(check_sym)
                } else {
                    check_sym(want)
                        || (is_context_sym(want)
                            && self.reactive.has_dynamic_context_writer
                            && check_sym(CONTEXT_ANY_SYM))
                        || (is_domain_0_sym(want)
                            && self.reactive.has_dynamic_domain_0_writer
                            && check_sym(DOMAIN_0_ANY_SYM))
                        || (is_domain_1_sym(want)
                            && self.reactive.has_dynamic_domain_1_writer
                            && check_sym(DOMAIN_1_ANY_SYM))
                }
            }
            _ => false,
        }
    }

    fn propagate_synched_two_way_write(
        &self,
        child_w_site: InstId,
        init_v: ValueId,
        fact: &TaintFact,
        out: &mut FlowSink<Fact>,
    ) {
        let parent_w_sites = self.oracle.borrow().known_sites_at(init_v, child_w_site);
        if parent_w_sites.is_empty() {
            return;
        }
        self.emit_heap_sites(&parent_w_sites, false, &fact.fields, out);
        for pw in parent_w_sites.iter() {
            let Some(owners) = self.reactive.wrapper_owner_props_of(pw) else {
                continue;
            };
            for &(store_iid, parent_obj, p_prop) in owners {
                let p_sites = self.oracle.borrow().known_sites_at(parent_obj, store_iid);
                if p_sites.is_empty() {
                    continue;
                }
                let mut chain = FieldChain::new().pushed(FieldKey::Named(p_prop), self.cap());
                for &k in fact.fields.elements() {
                    chain = chain.pushed(k, self.cap());
                }
                self.emit_heap_sites(&p_sites, false, &chain, out);
            }
        }
    }

    /// Apply `prop <-> backing_prop` reactive bridge cuts and channel reads at `Op::LoadProp`.
    pub(super) fn apply_reactive_load_prop(
        &self,
        fact: &TaintFact,
        object: ValueId,
        name: Sym,
        curr: InstId,
        succ: Option<InstId>,
        out: &mut FlowSink<Fact>,
    ) {
        for &peer in self.reactive.bridged_peers_of(name) {
            self.load_rule(fact, object, FieldKey::Named(peer), curr, succ, out);
        }
        if matches!(fact.base, TaintBase::Global(_) | TaintBase::Heap(_))
            && let Some(result) = self.module.inst(curr).and_then(|i| i.result)
            && self.can_emit_local_result(result, &fact.fields, succ)
            && let Some(fid) = self.links.inst_func(self.module, curr)
            && let Some(cid) = self
                .links
                .func_class(fid)
                .or_else(|| self.module.func(fid).map(|f| f.class_id))
            && let Some(syms) = self.reactive.readable_channel_props.get(&(
                cid,
                self.reactive.func_class_site(fid),
                name,
            ))
            && syms.iter().any(|&sym| self.channel_fact_matches(sym, fact))
        {
            out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
        }
    }

    /// Apply synthetic channel emissions and two-way wrapper reverse sync at
    /// `Op::StoreProp` / `Op::StoreOwnPropName`.
    pub(super) fn apply_reactive_store_prop(
        &self,
        fact: &TaintFact,
        name: Sym,
        value: ValueId,
        curr: InstId,
        is_exceptional: bool,
        out: &mut FlowSink<Fact>,
    ) {
        if is_exceptional {
            return;
        }
        let Some(fid) = self.links.inst_func(self.module, curr) else {
            return;
        };
        let Some(cid) = self
            .links
            .func_class(fid)
            .or_else(|| self.module.func(fid).map(|f| f.class_id))
        else {
            return;
        };
        if self.reactive.is_wrapper_val(self.module, value)
            || !self.operand_matches_fact(value, fact, curr)
        {
            return;
        }
        let key = (cid, self.reactive.func_class_site(fid), name);
        if let Some(syms) = self.reactive.writable_channel_props.get(&key) {
            for &sym in syms {
                out.emit(Fact::of(fact.rebased(TaintBase::Global(sym))));
            }
        }
        if let Some(links) = self.reactive.synched_two_way_props.get(&key) {
            for &(child_w_site, init_v) in links {
                self.propagate_synched_two_way_write(child_w_site, init_v, fact, out);
            }
        }
    }

    /// Propagate post-read field mutations (`const p = chan.get("k"); p.f = v` and
    /// `const p = handle.get(); p.f = v`) back into the backing channel or handle.
    #[expect(
        clippy::too_many_arguments,
        reason = "mirrors IFDS StoreProp* context parameters"
    )]
    pub(super) fn apply_reactive_store_obj_field(
        &self,
        fact: &TaintFact,
        object: ValueId,
        key: FieldKey,
        value: ValueId,
        curr: InstId,
        is_exceptional: bool,
        out: &mut FlowSink<Fact>,
    ) {
        if is_exceptional || !self.operand_matches_fact(value, fact, curr) {
            return;
        }
        let peeled_obj = peel_movs(self.module, object);
        let Some(ValueDef::Inst(load_iid)) = self.module.value(peeled_obj).map(|v| v.def) else {
            return;
        };
        let build_chain = || {
            let mut chain = FieldChain::new().pushed(key, self.cap());
            for &k in fact.fields.elements() {
                chain = chain.pushed(k, self.cap());
            }
            chain
        };
        if let Some(csym) = self.reactive.channel_read_sym_at(load_iid) {
            out.emit(Fact::of(TaintFact {
                base: TaintBase::Global(csym),
                fields: build_chain(),
            }));
        }
        if let Some(h_sites) = self.reactive.handle_get_sites_at(load_iid) {
            let chain = build_chain();
            let mut hs_set = AllocSiteSet::new();
            for &hs in h_sites {
                hs_set.insert(hs);
                if let Some(info) = self.reactive.channel_handle_info(hs)
                    && info.is_two_way
                {
                    out.emit(Fact::of(TaintFact {
                        base: TaintBase::Global(info.channel_sym),
                        fields: chain.clone(),
                    }));
                }
            }
            if !hs_set.is_empty() {
                self.emit_heap_sites(&hs_set, false, &chain, out);
            }
        }
    }

    /// Apply reactive wrapper constructor, proxy-unwrap, `w.get()` / `w.set(v)`,
    /// and channel read/write taint transfers on normal call-to-return edges.
    pub(super) fn apply_reactive_call_to_return(
        &self,
        call: InstId,
        result: Option<ValueId>,
        fact: &TaintFact,
        out: &mut FlowSink<Fact>,
    ) {
        if !self.reactive.is_modeled_reactive_ctr_call(call) {
            return;
        }
        if let Some(&Some(own_this)) = self.reactive.sdk_super_ctor_calls.get(&call)
            && let Some(res) = result
            && self.operand_matches_fact(own_this, fact, call)
        {
            out.emit(Fact::of(fact.rebased(TaintBase::Local(res))));
        }

        if let Some(&(domain, init_obj)) = self.reactive.handle_new_inits.get(&call)
            && self.operand_matches_fact(init_obj, fact, call)
        {
            if fact.fields.is_empty() {
                out.emit(Fact::of(TaintFact {
                    base: TaintBase::Global(channel_any_sym(domain)),
                    fields: FieldChain::new(),
                }));
            } else {
                let elems = fact.fields.elements();
                let target_sym = match elems[0] {
                    FieldKey::Named(k_sym) if !is_synthetic_slot_sym(k_sym) => {
                        Some(channel_sym(domain, k_sym))
                    }
                    FieldKey::AnyDynamic | FieldKey::AnyIndex => Some(channel_any_sym(domain)),
                    FieldKey::Named(_) => None,
                };
                if let Some(gsym) = target_sym {
                    let mut rest = FieldChain::new();
                    for &k in &elems[1..] {
                        rest = rest.pushed(k, self.cap());
                    }
                    out.emit(Fact::of(TaintFact {
                        base: TaintBase::Global(gsym),
                        fields: rest,
                    }));
                }
            }
        }

        if let Some(h_sites) = self.reactive.handle_get_sites_at(call)
            && let Some(res) = result
        {
            let heap_hit = matches!(
                &fact.base,
                TaintBase::Heap(sites) if h_sites.iter().any(|&hs| sites.contains(hs))
            );
            let chan_hit = h_sites.iter().any(|&hs| {
                self.reactive
                    .channel_handle_info(hs)
                    .is_some_and(|info| self.channel_fact_matches(info.channel_sym, fact))
            });
            if heap_hit || chan_hit {
                out.emit(Fact::of(fact.rebased(TaintBase::Local(res))));
            }
        }

        if let Some((h_sites, val_v)) = self.reactive.handle_set_call(call)
            && self.operand_matches_fact(val_v, fact, call)
        {
            let mut hs_set = AllocSiteSet::new();
            for &hs in h_sites {
                hs_set.insert(hs);
                if let Some(info) = self.reactive.channel_handle_info(hs)
                    && info.is_two_way
                {
                    out.emit(Fact::of(fact.rebased(TaintBase::Global(info.channel_sym))));
                }
            }
            if !hs_set.is_empty() {
                self.emit_heap_sites(&hs_set, false, &fact.fields, out);
            }
        }

        if let Some(init_v) = self
            .reactive
            .wrapper_init_arg(call)
            .or_else(|| self.reactive.get_raw_object_calls.get(&call).copied())
            .or_else(|| self.reactive.wrapper_get_calls.get(&call).copied())
            && let Some(res) = result
            && self.operand_matches_fact(init_v, fact, call)
        {
            out.emit(Fact::of(fact.rebased(TaintBase::Local(res))));
        }

        if let Some(&rsym) = self.reactive.channel_read_calls.get(&call)
            && let Some(res) = result
            && self.channel_fact_matches(rsym, fact)
        {
            out.emit(Fact::of(fact.rebased(TaintBase::Local(res))));
        }

        if let Some(&recv_w) = self.reactive.wrapper_get_calls.get(&call)
            && let Some(res) = result
            && matches!(fact.base, TaintBase::Global(_) | TaintBase::Heap(_))
        {
            let mut matched = self
                .reactive
                .readable_wrapper_vals
                .get(&recv_w)
                .is_some_and(|syms| syms.iter().any(|&s| self.channel_fact_matches(s, fact)));
            if !matched
                && let Some(ValueDef::Inst(liid)) = self.module.value(recv_w).map(|v| v.def)
                && let Some(Op::LoadProp { name, .. }) = self.module.inst(liid).map(|i| &i.op)
                && let Some(fid) = self.links.inst_func(self.module, call)
                && let Some(cid) = self
                    .links
                    .func_class(fid)
                    .or_else(|| self.module.func(fid).map(|f| f.class_id))
                && let Some(syms) = self.reactive.readable_channel_props.get(&(
                    cid,
                    self.reactive.func_class_site(fid),
                    *name,
                ))
            {
                matched = syms.iter().any(|&s| self.channel_fact_matches(s, fact));
            }
            if matched {
                out.emit(Fact::of(fact.rebased(TaintBase::Local(res))));
            }
        }

        if let Some(writes) = self.reactive.channel_write_calls.get(&call) {
            for &(csym, val_v) in writes {
                if self.operand_matches_fact(val_v, fact, call) {
                    out.emit(Fact::of(fact.rebased(TaintBase::Global(csym))));
                } else if is_context_sym(csym) {
                    let pv = peel_movs(self.module, val_v);
                    if let Some(ValueDef::Inst(liid)) = self.module.value(pv).map(|v| v.def)
                        && let Some(Op::LoadProp { object, name }) =
                            self.module.inst(liid).map(|i| &i.op)
                    {
                        let matches_obj = match &fact.base {
                            TaintBase::Local(lv) => self.local_alias_evidence(*lv, *object, call),
                            TaintBase::Heap(sites) => self.heap_may_reach(*sites, *object, call),
                            _ => false,
                        };
                        if matches_obj {
                            if let Some(rest) = self.cut_first(&fact.fields, FieldKey::Named(*name))
                            {
                                out.emit(Fact::of(TaintFact {
                                    base: TaintBase::Global(csym),
                                    fields: rest,
                                }));
                            }
                            for &peer in self.reactive.bridged_peers_of(*name) {
                                if let Some(rest) =
                                    self.cut_first(&fact.fields, FieldKey::Named(peer))
                                {
                                    out.emit(Fact::of(TaintFact {
                                        base: TaintBase::Global(csym),
                                        fields: rest,
                                    }));
                                }
                            }
                        }
                    }
                }
            }
        }

        if let Some((recv_w, val_v)) = self.reactive.wrapper_set_call(call)
            && self.operand_matches_fact(val_v, fact, call)
        {
            out.emit(Fact::of(fact.rebased(TaintBase::Local(recv_w))));
            let recv_known: AllocSiteSet = self
                .throw_replay_sites
                .get(&(call, recv_w))
                .cloned()
                .unwrap_or_else(|| self.oracle.borrow().known_sites_at(recv_w, call));
            if !recv_known.is_empty() {
                self.emit_heap_sites(&recv_known, false, &fact.fields, out);
            }
            if let Some(syms) = self.reactive.writable_wrapper_vals.get(&recv_w) {
                for &sym in syms {
                    out.emit(Fact::of(fact.rebased(TaintBase::Global(sym))));
                }
            }
            for ws in recv_known.iter() {
                if let Some(&init_v) = self.reactive.synched_two_way_by_site.get(&ws) {
                    self.propagate_synched_two_way_write(ws, init_v, fact, out);
                }
            }
            if let Some(ValueDef::Inst(liid)) = self.module.value(recv_w).map(|v| v.def) {
                if recv_known.is_empty()
                    && let Some(&init_v) = self.reactive.synched_two_way_by_site.get(&liid)
                {
                    self.propagate_synched_two_way_write(liid, init_v, fact, out);
                }
                if let Some(Op::LoadProp { object, name }) = self.module.inst(liid).map(|i| &i.op) {
                    let _ = self.store_rule(
                        fact,
                        *object,
                        FieldKey::Named(*name),
                        val_v,
                        call,
                        false,
                        false,
                        out,
                    );
                    if let Some(fid) = self.links.inst_func(self.module, call)
                        && let Some(cid) = self
                            .links
                            .func_class(fid)
                            .or_else(|| self.module.func(fid).map(|f| f.class_id))
                    {
                        let key = (cid, self.reactive.func_class_site(fid), *name);
                        if let Some(syms) = self.reactive.writable_channel_props.get(&key) {
                            for &sym in syms {
                                out.emit(Fact::of(fact.rebased(TaintBase::Global(sym))));
                            }
                        }
                        if recv_known.is_empty()
                            && let Some(links) = self.reactive.synched_two_way_props.get(&key)
                        {
                            for &(child_w_site, init_v) in links {
                                self.propagate_synched_two_way_write(
                                    child_w_site,
                                    init_v,
                                    fact,
                                    out,
                                );
                            }
                        }
                    }
                }
            }
        }

        if let Some(ps) = self.reactive.param_sync_call(call) {
            let _ = self.store_rule(fact, ps.recv_this, ps.key, ps.val, call, false, false, out);
            if let FieldKey::Named(sym) = ps.key {
                self.apply_reactive_store_prop(fact, sym, ps.val, call, false, out);
                for &peer in self.reactive.bridged_peers_of(sym) {
                    let _ = self.store_rule(
                        fact,
                        ps.recv_this,
                        FieldKey::Named(peer),
                        ps.val,
                        call,
                        false,
                        false,
                        out,
                    );
                }
            }
        }
    }

    pub(super) fn reactive_call_this_esc_mask(
        &self,
        iid: InstId,
        inst: &erek_ir::Inst,
        val_mask: &HashMap<ValueId, u16>,
        func_esc_mask: &[u16],
    ) -> Option<u16> {
        let mask_of = |v: ValueId| -> u16 { val_mask.get(&v).copied().unwrap_or(0) };
        if self.reactive.is_specialized_thin_channel_call(iid) {
            let mut m = 0u16;
            for &(_, val_v) in self.reactive.channel_write_calls_at(iid) {
                m |= mask_of(val_v);
            }
            return Some(m);
        }
        if !self.reactive.is_non_escaping_view_call(iid) {
            return None;
        }
        if let Some(ps) = self.reactive.param_sync_call(iid) {
            return Some(mask_of(ps.val));
        }
        if let Some(dw) = self.reactive.declare_watch_at(iid) {
            let mut m = 0u16;
            for &wf in &dw.watch_funcs {
                let se = func_esc_mask.get(wf.index()).copied().unwrap_or(u16::MAX);
                if (se & 1) != 0 {
                    m |= mask_of(dw.recv_this);
                    if let Some(bv) = call_base_value(self.module, inst) {
                        m |= mask_of(bv);
                    }
                }
                if (se & 2) != 0 {
                    m |= mask_of(dw.prop_arg);
                }
            }
            return Some(m);
        }
        if let Some(fe) = self.reactive.foreach_update_at(iid) {
            let any_esc_item = fe
                .gen_funcs
                .iter()
                .any(|&gf| (func_esc_mask.get(gf.index()).copied().unwrap_or(u16::MAX) & 2) != 0);
            return Some(if any_esc_item { mask_of(fe.arr) } else { 0 });
        }
        if let Some(lf) = self.reactive.lazy_create_at(iid) {
            let any_esc_ds = lf
                .get_data_funcs
                .iter()
                .any(|&gf| (func_esc_mask.get(gf.index()).copied().unwrap_or(u16::MAX) & 1) != 0);
            return Some(if any_esc_ds {
                mask_of(lf.data_source)
            } else {
                0
            });
        }
        Some(0)
    }

    pub(super) fn record_reactive_call_store_edges(
        &self,
        iid: InstId,
        store_edges: &mut HashMap<InstId, Vec<InstId>>,
        escaped_sites: &mut HashSet<InstId>,
        esc_queue: &mut VecDeque<InstId>,
    ) {
        if let Some(init_v) = self.reactive.wrapper_init_arg(iid) {
            let val_known = self.oracle.borrow().known_sites_at(init_v, iid);
            let list = store_edges.entry(iid).or_default();
            for vs in val_known.iter() {
                if list.last() != Some(&vs) {
                    list.push(vs);
                }
            }
        }
        if let Some((recv_w, val_v)) = self.reactive.wrapper_set_call(iid) {
            let (dst_known, val_known) = {
                let oracle = self.oracle.borrow();
                (
                    oracle.known_sites_at(recv_w, iid),
                    oracle.known_sites_at(val_v, iid),
                )
            };
            for cs in dst_known.iter() {
                let list = store_edges.entry(cs).or_default();
                for vs in val_known.iter() {
                    if list.last() != Some(&vs) {
                        list.push(vs);
                    }
                }
            }
        }
        if let Some((h_sites, val_v)) = self.reactive.handle_set_call(iid) {
            let val_known = self.oracle.borrow().known_sites_at(val_v, iid);
            for &hs in h_sites {
                let list = store_edges.entry(hs).or_default();
                for vs in val_known.iter() {
                    if list.last() != Some(&vs) {
                        list.push(vs);
                    }
                }
            }
        }
        if let Some(ps) = self.reactive.param_sync_call(iid) {
            let (dst_known, dst_info, val_known) = {
                let oracle = self.oracle.borrow();
                (
                    oracle.known_sites_at(ps.recv_this, iid),
                    oracle.site_info_at(ps.recv_this, iid),
                    oracle.known_sites_at(ps.val, iid),
                )
            };
            for cs in dst_known.iter() {
                let list = store_edges.entry(cs).or_default();
                for vs in val_known.iter() {
                    if list.last() != Some(&vs) {
                        list.push(vs);
                    }
                }
            }
            if dst_info.has_unknown
                && !self.cannot_be_user_heap_site(ps.recv_this)
                && self.fresh_result_site(ps.recv_this).is_none()
            {
                for vs in val_known.iter() {
                    if escaped_sites.insert(vs) {
                        esc_queue.push_back(vs);
                    }
                }
            }
        }
    }

    pub(super) fn record_reactive_handle_prop_store_edges(
        &self,
        store_edges: &mut HashMap<InstId, Vec<InstId>>,
    ) {
        for &(store_iid, owner_obj, ref hs_list) in self.reactive.handle_prop_stores() {
            let owner_known = self.oracle.borrow().known_sites_at(owner_obj, store_iid);
            for cs in owner_known.iter() {
                let list = store_edges.entry(cs).or_default();
                for &hs in hs_list {
                    if list.last() != Some(&hs) {
                        list.push(hs);
                    }
                }
            }
        }
    }

    pub(super) fn finalize_reactive_tables(&mut self) {
        self.reactive.rebuild_derived_channel_tables();
        for (&pop_iid, pop_info) in &self.reactive.lazy_pops {
            let uses = self.reactive.lazy_pop_uses.entry(pop_iid).or_default();
            if pop_info.bridge_val.raw() < crate::reactive::LAZY_BRIDGE_VAL_TAG
                && !uses.contains(&pop_info.bridge_val)
            {
                uses.push(pop_info.bridge_val);
            }
            if !pop_info.has_resolved_get_data && !uses.contains(&pop_info.data_source) {
                uses.push(pop_info.data_source);
            }
        }
        for (&super_iid, &own_this_opt) in &self.reactive.sdk_super_ctor_calls {
            if let Some(ot) = own_this_opt {
                let uses = self.reactive.lazy_pop_uses.entry(super_iid).or_default();
                if !uses.contains(&ot) {
                    uses.push(ot);
                }
            }
        }
        for (&call_iid, writes) in &self.reactive.channel_write_calls {
            let uses = self.reactive.lazy_pop_uses.entry(call_iid).or_default();
            for &(csym, val_v) in writes {
                if !uses.contains(&val_v) {
                    uses.push(val_v);
                }
                if is_context_sym(csym) {
                    let pv = peel_movs_fast(self.module, val_v);
                    if let Some(ValueDef::Inst(liid)) = self.module.value(pv).map(|v| v.def)
                        && let Some(Op::LoadProp { object, .. }) =
                            self.module.inst(liid).map(|i| &i.op)
                        && !uses.contains(object)
                    {
                        uses.push(*object);
                    }
                }
            }
        }
        for uses in self.reactive.lazy_pop_uses.values_mut() {
            uses.sort_by_key(|v| v.raw());
            uses.dedup();
        }
        self.reactive.rebuild_call_bits(self.module.insts.len());
    }

    pub(super) fn is_reactive_call_relevant_for_non_operand_local(
        &self,
        module: &Module,
        call: InstId,
        v: ValueId,
        pv: ValueId,
    ) -> bool {
        self.reactive
            .sdk_super_ctor_this(call)
            .is_some_and(|ot| ot == v || peel_movs_fast(module, ot) == pv)
            || self.reactive.declare_watch_at(call).is_some_and(|dw| {
                peel_movs_fast(module, dw.recv_this) == pv
                    || peel_movs_fast(module, dw.prop_arg) == pv
                    || self.local_alias_evidence(v, dw.recv_this, call)
            })
            || self.reactive.foreach_update_at(call).is_some_and(|fe| {
                peel_movs_fast(module, fe.arr) == pv || self.local_alias_evidence(v, fe.arr, call)
            })
            || self.reactive.lazy_pop_at(call).is_some_and(|lp| {
                lp.bridge_val == v
                    || (!lp.has_resolved_get_data
                        && (lp.data_source == v || peel_movs_fast(module, lp.data_source) == pv))
            })
            || self.reactive.lazy_create_at(call).is_some_and(|lc| {
                lc.data_source == v || peel_movs_fast(module, lc.data_source) == pv
            })
            || self.reactive.param_sync_call(call).is_some_and(|ps| {
                ps.val == v
                    || peel_movs_fast(module, ps.val) == pv
                    || ps.recv_this == v
                    || peel_movs_fast(module, ps.recv_this) == pv
            })
            || self
                .reactive
                .channel_write_calls
                .get(&call)
                .is_some_and(|writes| {
                    writes.iter().any(|&(csym, val_v)| {
                        let pval = peel_movs_fast(module, val_v);
                        val_v == v
                            || pval == pv
                            || (is_context_sym(csym)
                                && matches!(
                                    module.value(pval).map(|val| val.def),
                                    Some(ValueDef::Inst(liid))
                                        if matches!(
                                            module.inst(liid).map(|i| &i.op),
                                            Some(Op::LoadProp { object, .. })
                                                if self.local_alias_evidence(v, *object, call)
                                        )
                                ))
                    })
                })
    }

    pub(super) fn try_reactive_view_call_flow(
        &self,
        module: &Module,
        call: InstId,
        callee: FuncId,
        source_id: FactId,
        source: &Fact,
        out: &mut FlowSink<Fact>,
    ) -> bool {
        let emit_formal_zero = |fd: &erek_ir::FunctionData,
                                binding: ParamBinding,
                                tf: TaintFact,
                                out: &mut FlowSink<Fact>| {
            match binding {
                ParamBinding::Precise { formal_base, .. } => {
                    if let Some(&p0) = fd.params.get(formal_base) {
                        out.emit(Fact::of(tf.rebased(TaintBase::Local(p0))));
                    }
                }
                ParamBinding::OverApproxAll => {
                    for &p in &fd.params {
                        out.emit(Fact::of(tf.rebased(TaintBase::Local(p))));
                    }
                }
            }
        };

        if let Some(dw) = self.reactive.declare_watch_at(call) {
            let Fact::Taint(fact) = source else {
                return true;
            };
            if !dw.watch_funcs.contains(&callee) {
                return true;
            }
            let Some(fd) = module.func(callee) else {
                return true;
            };
            let binding = param_binding(module, callee);
            if fact.is_state_base() {
                if self.allow_state_into_callee_id(call, callee, source_id, fact) {
                    out.pass_through();
                }
                if let TaintBase::Heap(sites) = fact.base
                    && !fact.fields.is_empty()
                    && self.heap_may_reach(sites, dw.recv_this, call)
                {
                    let allow_prop = match fact.fields.elements().first() {
                        Some(&FieldKey::Named(prop)) => {
                            self.can_callee_touch_this_prop(prop, callee)
                        }
                        _ => true,
                    };
                    if allow_prop {
                        match binding {
                            ParamBinding::Precise {
                                this_slot: Some(ts),
                                ..
                            } => {
                                if let Some(&tp) = fd.params.get(ts) {
                                    out.emit(Fact::of(fact.rebased(TaintBase::Local(tp))));
                                }
                            }
                            ParamBinding::OverApproxAll => {
                                for &p in &fd.params {
                                    out.emit(Fact::of(fact.rebased(TaintBase::Local(p))));
                                }
                            }
                            ParamBinding::Precise {
                                this_slot: None, ..
                            } => {}
                        }
                    }
                }
                if self.operand_matches_fact(dw.prop_arg, fact, call) {
                    emit_formal_zero(fd, binding, fact.clone(), out);
                }
                return true;
            }
            if let Some(lv) = fact.local_base() {
                let matches_this = lv == dw.recv_this
                    || peel_movs(module, lv) == peel_movs(module, dw.recv_this)
                    || self.local_alias_evidence(lv, dw.recv_this, call);
                if matches_this {
                    let allow_prop = match fact.fields.elements().first() {
                        Some(&FieldKey::Named(prop)) => {
                            self.can_callee_touch_this_prop(prop, callee)
                        }
                        _ => true,
                    };
                    if allow_prop {
                        match binding {
                            ParamBinding::Precise {
                                this_slot: Some(ts),
                                ..
                            } if !matches!(
                                fd.kind,
                                FunctionKind::Arrow | FunctionKind::AsyncArrow
                            ) =>
                            {
                                if let Some(&tp) = fd.params.get(ts) {
                                    out.emit(Fact::of(fact.rebased(TaintBase::Local(tp))));
                                }
                            }
                            ParamBinding::OverApproxAll => {
                                for &p in &fd.params {
                                    out.emit(Fact::of(fact.rebased(TaintBase::Local(p))));
                                }
                            }
                            _ => {
                                // Arrow watch closure inside `ctor` reading captured `this`:
                                // materialize `new_ctor_this_param` local fields onto `Heap(new_sites)`.
                                if !fact.fields.is_empty()
                                    && self.new_ctor_this_param(lv, call).is_some()
                                    && let Some(caller_fid) = self.links.inst_func(module, call)
                                {
                                    let mut new_sites = AllocSiteSet::new();
                                    for &nc in self.callgraph.callers_of(caller_fid) {
                                        new_sites.insert(nc);
                                    }
                                    if !new_sites.is_empty() {
                                        self.emit_heap_sites(&new_sites, false, &fact.fields, out);
                                    }
                                }
                            }
                        }
                    }
                }
                if lv == dw.prop_arg || peel_movs(module, lv) == peel_movs(module, dw.prop_arg) {
                    emit_formal_zero(fd, binding, fact.clone(), out);
                }
            }
            return true;
        }

        if let Some(rc) = self.reactive.render_closure_at(call) {
            let Fact::Taint(fact) = source else {
                return true;
            };
            if rc.cb_funcs.contains(&callee)
                && fact.is_state_base()
                && self.allow_state_into_callee_id(call, callee, source_id, fact)
            {
                out.pass_through();
            }
            return true;
        }

        if let Some(fe) = self.reactive.foreach_update_at(call) {
            let Fact::Taint(fact) = source else {
                return true;
            };
            if !fe.gen_funcs.contains(&callee) {
                return true;
            }
            let Some(fd) = module.func(callee) else {
                return true;
            };
            let binding = param_binding(module, callee);
            if fact.is_state_base() {
                if self.allow_state_into_callee_id(call, callee, source_id, fact) {
                    out.pass_through();
                }
                if let TaintBase::Heap(sites) = fact.base {
                    if self.heap_may_reach(sites, fe.arr, call) {
                        if let Some(rest) = self.cut_first(&fact.fields, FieldKey::AnyIndex) {
                            emit_formal_zero(fd, binding, fact.with_fields(rest), out);
                        }
                    } else if let Some(elem_s) = sites.site()
                        && self.summary_container_reaches(elem_s, fe.arr, call, true)
                    {
                        emit_formal_zero(fd, binding, fact.clone(), out);
                    }
                }
                return true;
            }
            if let TaintBase::Local(lv) = &fact.base
                && self.local_alias_evidence(*lv, fe.arr, call)
                && let Some(rest) = self.cut_first(&fact.fields, FieldKey::AnyIndex)
            {
                emit_formal_zero(fd, binding, fact.with_fields(rest), out);
            }
            return true;
        }

        if let Some(anim_cbs) = self.reactive.animate_to_callbacks(call) {
            let Fact::Taint(fact) = source else {
                return true;
            };
            if anim_cbs.contains(&callee)
                && fact.is_state_base()
                && self.allow_state_into_callee_id(call, callee, source_id, fact)
            {
                out.pass_through();
            }
            return true;
        }

        if let Some(lf_pop) = self.reactive.lazy_pops.get(&call) {
            let Fact::Taint(fact) = source else {
                return true;
            };
            if !lf_pop.gen_funcs.contains(&callee) {
                return true;
            }
            let Some(fd) = module.func(callee) else {
                return true;
            };
            if fact.is_state_base() {
                if self.allow_state_into_callee_id(call, callee, source_id, fact) {
                    out.pass_through();
                }
                return true;
            }
            if fact.local_base() == Some(lf_pop.bridge_val)
                || (!lf_pop.has_resolved_get_data
                    && fact.local_base() == Some(lf_pop.data_source)
                    && fact.fields.is_empty())
            {
                emit_formal_zero(fd, param_binding(module, callee), fact.clone(), out);
            }
            return true;
        }

        let Some(lf_create) = self.reactive.lazy_creates.get(&call) else {
            return false;
        };
        let Fact::Taint(fact) = source else {
            return true;
        };
        let Some(fd) = module.func(callee) else {
            return true;
        };
        let binding = param_binding(module, callee);
        if lf_create.get_data_funcs.contains(&callee) {
            if fact.is_state_base() {
                if self.allow_state_into_callee_id(call, callee, source_id, fact) {
                    out.pass_through();
                }
                return true;
            }
            if fact.local_base() == Some(lf_create.data_source) {
                match binding {
                    ParamBinding::Precise {
                        this_slot: Some(ts),
                        ..
                    } => {
                        if let Some(&tp) = fd.params.get(ts) {
                            out.emit(Fact::of(fact.rebased(TaintBase::Local(tp))));
                        }
                    }
                    ParamBinding::OverApproxAll => {
                        for &p in &fd.params {
                            out.emit(Fact::of(fact.rebased(TaintBase::Local(p))));
                        }
                    }
                    ParamBinding::Precise {
                        this_slot: None, ..
                    } => {}
                }
            }
            return true;
        }
        if lf_create.unpaired_gen_funcs.contains(&callee) {
            if fact.is_state_base() {
                if self.allow_state_into_callee_id(call, callee, source_id, fact) {
                    out.pass_through();
                }
                if let TaintBase::Heap(sites) = fact.base
                    && sites.intersects(&lf_create.get_data_ret_sites)
                {
                    emit_formal_zero(fd, binding, fact.clone(), out);
                }
                return true;
            }
            if lf_create.get_data_funcs.is_empty()
                && self.operand_matches_fact(lf_create.data_source, fact, call)
            {
                emit_formal_zero(fd, binding, fact.clone(), out);
            }
        }
        true
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "mirrors IFDS return_flow_out context parameters"
    )]
    pub(super) fn try_reactive_view_return_flow(
        &self,
        module: &Module,
        call: InstId,
        return_site: InstId,
        callee: FuncId,
        ret_value: &Option<ValueId>,
        local_v: ValueId,
        source: &Fact,
        fact: &TaintFact,
        out: &mut FlowSink<Fact>,
    ) -> bool {
        if let Some(dw) = self.reactive.declare_watch_at(call) {
            if dw.watch_funcs.contains(&callee)
                && !fact.fields.is_empty()
                && let Some(fd) = module.func(callee)
            {
                let mut emitted = false;
                match param_binding(module, callee) {
                    ParamBinding::Precise {
                        this_slot,
                        formal_base,
                    } => {
                        if this_slot.and_then(|ts| fd.params.get(ts)) == Some(&local_v) {
                            out.emit(Fact::of(fact.rebased(TaintBase::Local(dw.recv_this))));
                            emitted = true;
                        }
                        if fd.params.get(formal_base) == Some(&local_v) {
                            out.emit(Fact::of(fact.rebased(TaintBase::Local(dw.prop_arg))));
                            emitted = true;
                        }
                    }
                    ParamBinding::OverApproxAll => {
                        if fd.params.contains(&local_v) {
                            out.emit(Fact::of(fact.rebased(TaintBase::Local(dw.recv_this))));
                            out.emit(Fact::of(fact.rebased(TaintBase::Local(dw.prop_arg))));
                            emitted = true;
                        }
                    }
                }
                if emitted && let Some(call_inst) = module.inst(call) {
                    self.apply_block_entry_phis_sink(call_inst.block, return_site, source, out);
                }
            }
            return true;
        }
        if self.reactive.render_closure_calls.contains_key(&call)
            || self.reactive.foreach_update_calls.contains_key(&call)
            || self.reactive.is_animate_to_call(call)
            || self.reactive.lazy_pops.contains_key(&call)
        {
            return true;
        }
        let Some(lf_create) = self.reactive.lazy_creates.get(&call) else {
            return false;
        };
        if lf_create.get_data_funcs.contains(&callee)
            && ret_value == &Some(local_v)
            && let Some(bridge_v) = lf_create.bridge_val
        {
            out.emit(Fact::of(fact.rebased(TaintBase::Local(bridge_v))));
            if let Some(call_inst) = module.inst(call) {
                self.apply_block_entry_phis_sink(call_inst.block, return_site, source, out);
            }
        }
        true
    }
}
