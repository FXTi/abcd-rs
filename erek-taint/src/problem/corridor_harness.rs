//! Inductive fixed-point cross-harness `SinkCorridor` expansion (`#99`, `Claude C1`, `Gemini S4`).
//!
//! When `harness_reaches_sink` holds, iteratively expands `down` across the
//! synthetic lifecycle harness by tracking the exact cross-harness channels (`Global`,
//! `ModuleVar`, reactive context/storage/two-way channels, escaping `Heap` / `NewLexEnv`
//! sites, and shared `harness.alloc_sites` component instances) observable inside
//! `t_cone = forward_closure(&down)`.

use std::collections::{HashSet, VecDeque};

use erek_analysis::dataflow::call_base_value;
use erek_analysis::dataflow::ifds::CallGraphOracle;
use erek_ir::{ClassId, FuncId, InstId, Op, Sym, ValueDef, ValueId};

use crate::names::resolve_namespace_classes_cached;
use crate::oracle::Oracle;
use crate::reactive::{
    CONTEXT_ANY_SYM, DOMAIN_0_ANY_SYM, DOMAIN_1_ANY_SYM, is_context_sym, is_domain_0_sym,
    is_domain_1_sym,
};
use crate::summary::Endpoint;

use super::indexes::is_global_object;
use super::lex_env::DYN_GLOBAL_ANY_SYM;
use super::{FuncBitSet, SiteClass, TaintProblem};

impl<'m> TaintProblem<'m> {
    /// Inductive fixed-point expansion of `down` across the synthetic lifecycle harness
    /// (`#99`, `Claude C1`, `Gemini S4`): iteratively includes only entry /
    /// harness-callee roots whose downward cone can mutate a cross-harness channel
    /// observable inside `t_cone = forward_closure(&down)`.
    pub(super) fn expand_corridor_across_harness(
        &self,
        down: &mut FuncBitSet,
        forward_closure: &impl Fn(&FuncBitSet) -> FuncBitSet,
    ) -> FuncBitSet {
        self.ensure_heap_site_index();
        self.ensure_harness_heap_escape();
        let n_funcs = self.module.functions.len();
        let is_r2 = matches!(*self.oracle.borrow(), Oracle::Rung2(..));
        let mut ctx = CorridorIterCtx::new(self, is_r2, n_funcs);
        let mut back_q = VecDeque::new();
        let mut seed_q = VecDeque::new();

        loop {
            let t_cone = forward_closure(down);
            ctx.update_for_t_cone(down, &t_cone);

            let mut reach = FuncBitSet::new(n_funcs);
            back_q.clear();
            for (fi, fd) in self.module.functions.iter().enumerate() {
                let fid = FuncId::new(fi as u32);
                if Some(fid) == self.harness.fid
                    || fd.is_external
                    || fd.blocks.is_empty()
                    || !self.active_funcs.get(fi)
                    || down.get(fi)
                {
                    continue;
                }
                let f_cid = self.links.func_class(fid).unwrap_or(fd.class_id);
                let mut hit = false;
                'scan_fn: for &b in &fd.blocks {
                    let Some(bb) = self.module.block(b) else {
                        continue;
                    };
                    for &iid in &bb.insts {
                        let Some(inst) = self.module.inst(iid) else {
                            continue;
                        };
                        if ctx.inst_reaches_t(fid, f_cid, iid, inst) {
                            hit = true;
                            break 'scan_fn;
                        }
                    }
                }
                if hit && reach.set(fi) {
                    back_q.push_back(fid);
                }
            }
            self.expand_backward_callers(&mut reach, &mut back_q);

            seed_q.clear();
            for (fi, fd) in self.module.functions.iter().enumerate() {
                if down.get(fi) || !reach.get(fi) {
                    continue;
                }
                let fid = FuncId::new(fi as u32);
                let is_entry_or_harness_callee = self.harness.callee_set.get(fi)
                    || (Some(fid) != self.harness.fid
                        && !fd.is_external
                        && !fd.blocks.is_empty()
                        && (fd.role.is_singleton_init()
                            || (fd.role == erek_ir::FuncRole::Normal
                                && matches!(
                                    self.module.sym.resolve(fd.name),
                                    Some("func_main_0" | "<cctor>")
                                ))));
                if is_entry_or_harness_callee && down.set(fi) {
                    seed_q.push_back(fid);
                }
            }
            if seed_q.is_empty() {
                return t_cone;
            }
            self.expand_backward_callers(down, &mut seed_q);
        }
    }
}

struct CorridorIterCtx<'a, 'm> {
    problem: &'a TaintProblem<'m>,
    is_r2: bool,
    t_cone: FuncBitSet,
    scanned_t_funcs: FuncBitSet,
    t_classes: HashSet<ClassId>,
    t_imprecise_lex_classes: HashSet<ClassId>,
    t_module_slots: HashSet<(ClassId, u32)>,
    t_globals: HashSet<Sym>,
    t_has_dyn_global_read: bool,
    t_has_any_regular_global_read: bool,
    t_has_context_read: bool,
    t_has_domain_0_read: bool,
    t_has_domain_1_read: bool,
    t_harness_alloc_sites: HashSet<InstId>,
    t_has_imprecise_lex: bool,
    t_has_unk_deref: bool,
    site_memo: Vec<u8>,
}

impl<'a, 'm> CorridorIterCtx<'a, 'm> {
    fn new(problem: &'a TaintProblem<'m>, is_r2: bool, n_funcs: usize) -> Self {
        Self {
            problem,
            is_r2,
            t_cone: FuncBitSet::new(n_funcs),
            scanned_t_funcs: FuncBitSet::new(n_funcs),
            t_classes: HashSet::new(),
            t_imprecise_lex_classes: HashSet::new(),
            t_module_slots: HashSet::new(),
            t_globals: HashSet::new(),
            t_has_dyn_global_read: false,
            t_has_any_regular_global_read: false,
            t_has_context_read: false,
            t_has_domain_0_read: false,
            t_has_domain_1_read: false,
            t_harness_alloc_sites: HashSet::new(),
            t_has_imprecise_lex: false,
            t_has_unk_deref: false,
            site_memo: vec![0u8; problem.module.insts.len()],
        }
    }

    fn update_for_t_cone(&mut self, down: &FuncBitSet, next_t_cone: &FuncBitSet) {
        let p = self.problem;
        let n_funcs = p.module.functions.len();
        self.t_cone = next_t_cone.clone();
        self.site_memo.fill(0);

        for fi in 0..n_funcs {
            if !self.t_cone.get(fi) || !self.scanned_t_funcs.set(fi) {
                continue;
            }
            let fid = FuncId::new(fi as u32);
            let Some(fd) = p.module.func(fid) else {
                continue;
            };
            let f_cid = p.links.func_class(fid).unwrap_or(fd.class_id);
            self.t_classes.insert(f_cid);

            for &b in &fd.blocks {
                let Some(bb) = p.module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    let Some(inst) = p.module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::GetLexVar { env, level, .. } => {
                            if p.is_get_lex_var_imprecise(iid, *env, *level, self.is_r2) {
                                self.t_imprecise_lex_classes.insert(f_cid);
                            }
                        }
                        Op::RequireModule { .. } => {
                            if let Some(info) = p.require_module_info_at(iid) {
                                for &ns_cid in &info.owner_classes {
                                    if let Some(ns_map) = p.links.namespace_exports(ns_cid)
                                        && !ns_map.is_empty()
                                    {
                                        for slots in ns_map.values() {
                                            for sr in slots {
                                                self.t_module_slots.insert((sr.class_id, sr.slot));
                                            }
                                        }
                                    } else {
                                        if let Some(esm) = p.module.class_es_module(ns_cid) {
                                            for slot in 0..esm.exports.len() {
                                                self.t_module_slots.insert((ns_cid, slot as u32));
                                            }
                                        }
                                        if let Some(cls) = p.module.class(ns_cid) {
                                            for &mfid in &cls.methods {
                                                if let Some(mfd) = p.module.func(mfid) {
                                                    for &mb in &mfd.blocks {
                                                        if let Some(mbb) = p.module.block(mb) {
                                                            for &miid in &mbb.insts {
                                                                if let Some(Op::StoreModuleVar {
                                                                    index,
                                                                    ..
                                                                }) = p
                                                                    .module
                                                                    .inst(miid)
                                                                    .map(|i| &i.op)
                                                                {
                                                                    self.t_module_slots
                                                                        .insert((ns_cid, *index));
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        Op::LoadModuleVar { index, kind } => {
                            if kind.is_local() {
                                self.t_module_slots.insert((f_cid, *index));
                            } else if let Some(ext) = p.links.external_load(f_cid, *index) {
                                for sr in &ext.slots {
                                    self.t_module_slots.insert((sr.class_id, sr.slot));
                                }
                            }
                        }
                        Op::LoadProp { object, name } => {
                            if is_global_object(p.module, *object) {
                                self.t_globals.insert(*name);
                                self.t_has_any_regular_global_read = true;
                            }
                            for &ns_cid in resolve_namespace_classes_cached(
                                p.module,
                                &p.links,
                                Some(&p.prop_stores),
                                fid,
                                *object,
                            )
                            .iter()
                            {
                                if let Some(slots) =
                                    p.links.namespace_exports(ns_cid).and_then(|m| m.get(name))
                                {
                                    for sr in slots {
                                        self.t_module_slots.insert((sr.class_id, sr.slot));
                                    }
                                }
                            }
                        }
                        Op::GetModuleNamespace { index } => {
                            if let Some(ns_cid) = p.links.namespace_target(f_cid, *index)
                                && let Some(ns_map) = p.links.namespace_exports(ns_cid)
                            {
                                for slots in ns_map.values() {
                                    for sr in slots {
                                        self.t_module_slots.insert((sr.class_id, sr.slot));
                                    }
                                }
                            }
                        }
                        Op::TryGetGlobal { name, .. } => {
                            self.t_globals.insert(*name);
                            self.t_has_any_regular_global_read = true;
                        }
                        Op::LoadPropDyn { object, .. }
                        | Op::LoadPropIdx { object, .. }
                        | Op::CopyDataProps { src: object, .. }
                        | Op::CreateObjectWithExcludedKeys { obj: object, .. }
                            if is_global_object(p.module, *object) =>
                        {
                            self.t_has_dyn_global_read = true;
                        }
                        _ => {}
                    }
                }
            }
        }

        for &(psym, rfid) in p.reactive.channel_global_readers() {
            if self.t_cone.get(rfid.index()) {
                self.t_globals.insert(psym);
                if is_context_sym(psym) {
                    self.t_has_context_read = true;
                } else if is_domain_0_sym(psym) {
                    self.t_has_domain_0_read = true;
                } else if is_domain_1_sym(psym) {
                    self.t_has_domain_1_read = true;
                }
            }
        }
        for &rfid in p.reactive.dynamic_context_reader_funcs() {
            if self.t_cone.get(rfid.index()) {
                self.t_globals.insert(CONTEXT_ANY_SYM);
                self.t_has_context_read = true;
            }
        }
        for &rfid in p.reactive.dynamic_domain_0_reader_funcs() {
            if self.t_cone.get(rfid.index()) {
                self.t_globals.insert(DOMAIN_0_ANY_SYM);
                self.t_has_domain_0_read = true;
            }
        }
        for &rfid in p.reactive.dynamic_domain_1_reader_funcs() {
            if self.t_cone.get(rfid.index()) {
                self.t_globals.insert(DOMAIN_1_ANY_SYM);
                self.t_has_domain_1_read = true;
            }
        }

        for &hr in &p.harness.alloc_sites {
            if self.t_harness_alloc_sites.contains(&hr) {
                continue;
            }
            let reaches_t = p.harness.site_to_calls.get(&hr).is_some_and(|calls| {
                calls.iter().any(|&hc| {
                    p.harness.empty_callee_calls.binary_search(&hc).is_ok()
                        || p.callgraph
                            .callees_of_call_at(hc)
                            .iter()
                            .any(|&c| down.get(c.index()))
                        || p.gap_edges
                            .get(&hc)
                            .is_some_and(|cbs| cbs.iter().any(|&cb| down.get(cb.index())))
                })
            });
            if reaches_t {
                self.t_harness_alloc_sites.insert(hr);
            }
        }

        let idx_borrow = p.heap_site_index.borrow();
        self.t_has_imprecise_lex = idx_borrow
            .as_ref()
            .is_none_or(|idx| idx.imprecise_lex_cone.intersects(&self.t_cone));
        self.t_has_unk_deref = idx_borrow
            .as_ref()
            .is_none_or(|idx| idx.unknown_deref_cone.intersects(&self.t_cone));
    }

    #[inline]
    fn global_sym_read_by_t(&self, sym: Sym) -> bool {
        if is_context_sym(sym) {
            self.t_globals.contains(&sym)
                || self.t_globals.contains(&CONTEXT_ANY_SYM)
                || (sym == CONTEXT_ANY_SYM && self.t_has_context_read)
        } else if is_domain_0_sym(sym) {
            self.t_globals.contains(&sym)
                || self.t_globals.contains(&DOMAIN_0_ANY_SYM)
                || (sym == DOMAIN_0_ANY_SYM && self.t_has_domain_0_read)
        } else if is_domain_1_sym(sym) {
            self.t_globals.contains(&sym)
                || self.t_globals.contains(&DOMAIN_1_ANY_SYM)
                || (sym == DOMAIN_1_ANY_SYM && self.t_has_domain_1_read)
        } else if sym == DYN_GLOBAL_ANY_SYM {
            self.t_has_any_regular_global_read || self.t_has_dyn_global_read
        } else {
            self.t_globals.contains(&sym) || self.t_has_dyn_global_read
        }
    }

    #[inline]
    fn env_site_reaches_t(&self, s: InstId, slot: Option<u16>) -> bool {
        let p = self.problem;
        p.site_can_exit_to_harness(s)
            && (p.outside_env_slot_cone_intersects(s, slot, &self.t_cone)
                || !p.harness.empty_callee_calls.is_empty())
    }

    fn site_reaches_t(&mut self, s: InstId) -> bool {
        let si = s.index();
        if let Some(&m) = self.site_memo.get(si)
            && m != 0
        {
            return m == 2;
        }
        let p = self.problem;
        if p.is_env_alloc_site(s) {
            let ans = self.env_site_reaches_t(s, None);
            if si >= self.site_memo.len() {
                self.site_memo.resize(si + 1, 0);
            }
            self.site_memo[si] = if ans { 2 } else { 1 };
            return ans;
        }
        let may_unk = p.site_may_reach_unknown(s);
        let idx_borrow = p.heap_site_index.borrow();
        let idx_opt = idx_borrow.as_ref();
        let esc_borrow = p.harness_heap_escape.borrow();
        let esc_opt = esc_borrow.as_ref();

        let site_in_t_by_site = idx_opt.is_some_and(|idx| {
            idx.by_site
                .get(&s)
                .is_some_and(|fs| fs.iter().any(|f| self.t_cone.get(f.index())))
        });

        let crosses = if p.harness.alloc_sites.contains(&s) {
            self.t_harness_alloc_sites.contains(&s)
        } else if !p.site_can_exit_to_harness(s) {
            false
        } else if let Some(esc) = esc_opt
            && esc.is_rung2
        {
            let labels = esc.labels_for(s);
            (esc.has_hr(s)
                && labels
                    .hr_roots
                    .iter()
                    .any(|hr| self.t_harness_alloc_sites.contains(hr)))
                || (esc.has_ms(s)
                    && labels
                        .module_slots
                        .iter()
                        .any(|ms| self.t_module_slots.contains(ms)))
                || (esc.has_gl(s) && labels.globals.iter().any(|&g| self.global_sym_read_by_t(g)))
                || (esc.has_mc(s)
                    && (labels
                        .main_classes
                        .iter()
                        .any(|c| self.t_classes.contains(c))
                        || site_in_t_by_site))
                || (may_unk
                    && p.links.inst_class(p.module, s).is_some_and(|cid| {
                        esc.class_container_slots.get(&cid).is_some_and(|slots| {
                            slots
                                .iter()
                                .any(|&sl| self.t_module_slots.contains(&(cid, sl)))
                        })
                    }))
        } else {
            true
        };

        let ans = crosses
            && match idx_opt {
                None => true,
                Some(idx) => {
                    site_in_t_by_site
                        || idx
                            .sink_or_sum_by_site
                            .get(&s)
                            .is_some_and(|fs| fs.iter().any(|f| self.t_cone.get(f.index())))
                        || (may_unk && self.t_has_unk_deref)
                        || !p.harness.empty_callee_calls.is_empty()
                }
            };

        drop(esc_borrow);
        drop(idx_borrow);
        if si >= self.site_memo.len() {
            self.site_memo.resize(si + 1, 0);
        }
        self.site_memo[si] = if ans { 2 } else { 1 };
        ans
    }

    fn dst_reaches_t(&mut self, fid: FuncId, dst: ValueId, at: InstId) -> bool {
        let p = self.problem;
        if is_global_object(p.module, dst) {
            return self.global_sym_read_by_t(DYN_GLOBAL_ANY_SYM);
        }
        if p.new_ctor_this_param(dst, at).is_some()
            && p.callgraph
                .callers_of(fid)
                .iter()
                .any(|&nc| self.site_reaches_t(nc))
        {
            return true;
        }
        let (info, known, resolved) = {
            let oracle = p.oracle.borrow();
            (
                oracle.site_info_at(dst, at),
                oracle.known_sites_at(dst, at),
                oracle.resolve(dst),
            )
        };
        if known.iter().any(|s| self.site_reaches_t(s))
            || info.sites.iter().any(|s| self.site_reaches_t(s))
            || resolved.sites.iter().any(|s| self.site_reaches_t(s))
        {
            return true;
        }
        if !self.is_r2 {
            let may = p.oracle.borrow().may_sites_at(dst, at);
            if may.iter().any(|s| self.site_reaches_t(s)) {
                return true;
            }
        }
        if resolved.sites.is_empty() || resolved.has_unknown {
            let peeled_obj = crate::names::peel_movs_fast(p.module, dst);
            if let Some(ValueDef::Inst(load_iid)) = p.module.value(peeled_obj).map(|v| v.def) {
                if let Some(csym) = p.reactive.channel_read_sym_at(load_iid)
                    && self.global_sym_read_by_t(csym)
                {
                    return true;
                }
                if let Some(h_sites) = p.reactive.handle_get_sites_at(load_iid) {
                    let hs_vec: Vec<InstId> = h_sites.to_vec();
                    for hs in hs_vec {
                        if self.site_reaches_t(hs) {
                            return true;
                        }
                        if let Some(info) = p.reactive.channel_handle_info(hs)
                            && info.is_two_way
                            && self.global_sym_read_by_t(info.channel_sym)
                        {
                            return true;
                        }
                    }
                }
                match p.module.inst(load_iid).map(|i| &i.op) {
                    Some(Op::TryGetGlobal { name, .. }) => {
                        if self.global_sym_read_by_t(*name) {
                            return true;
                        }
                    }
                    Some(Op::LoadModuleVar { index, kind }) => {
                        let cid = p
                            .links
                            .inst_class(p.module, load_iid)
                            .unwrap_or(ClassId::new(0));
                        if kind.is_local() {
                            if self.t_module_slots.contains(&(cid, *index)) {
                                return true;
                            }
                        } else if let Some(target) = p.links.external_load(cid, *index)
                            && target
                                .slots
                                .iter()
                                .any(|sr| self.t_module_slots.contains(&(sr.class_id, sr.slot)))
                        {
                            return true;
                        }
                    }
                    Some(Op::LoadProp {
                        object: parent,
                        name: parent_prop,
                    }) => {
                        if is_global_object(p.module, *parent) {
                            if self.global_sym_read_by_t(*parent_prop) {
                                return true;
                            }
                        } else {
                            let (p_known, p_res) = {
                                let oracle = p.oracle.borrow();
                                (oracle.known_sites_at(*parent, at), oracle.resolve(*parent))
                            };
                            if p_known.iter().any(|s| self.site_reaches_t(s))
                                || p_res.sites.iter().any(|s| self.site_reaches_t(s))
                            {
                                return true;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        if !self.is_r2 {
            return (info.has_unknown || resolved.has_unknown) && !p.cannot_be_user_heap_site(dst);
        }
        false
    }

    fn synched_two_way_reaches_t(&mut self, child_w_site: InstId, init_v: ValueId) -> bool {
        let p = self.problem;
        let parent_w_sites = p.oracle.borrow().known_sites_at(init_v, child_w_site);
        if parent_w_sites.is_empty() {
            return !self.is_r2;
        }
        for pw in parent_w_sites.iter() {
            if self.site_reaches_t(pw) {
                return true;
            }
            if let Some(owners) = p.reactive.wrapper_owner_props_of(pw) {
                for &(store_iid, parent_obj, _) in owners {
                    let store_fid = p
                        .links
                        .inst_func(p.module, store_iid)
                        .unwrap_or(FuncId::new(0));
                    if self.dst_reaches_t(store_fid, parent_obj, store_iid) {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn inst_reaches_t(
        &mut self,
        fid: FuncId,
        f_cid: ClassId,
        iid: InstId,
        inst: &erek_ir::Inst,
    ) -> bool {
        let p = self.problem;
        match &inst.op {
            Op::StoreGlobal { name, .. }
            | Op::StoreGlobalRecord { name, .. }
            | Op::TryStoreGlobal { name, .. } => self.global_sym_read_by_t(*name),
            Op::StoreModuleVar { index, .. } => self.t_module_slots.contains(&(f_cid, *index)),
            Op::PutLexVar {
                env, level, slot, ..
            } => {
                let mut has_explicit = false;
                if p.explicit_lex_env.has_explicit_ssa() || env.as_value().is_some() {
                    let resolved = p.resolve_lex_env_sites(iid, *env, *level);
                    if !resolved.sites.is_empty() {
                        has_explicit = !resolved.has_unknown;
                        if resolved
                            .sites
                            .iter()
                            .any(|s| self.env_site_reaches_t(s, Some(*slot)))
                        {
                            return true;
                        }
                    }
                } else {
                    let env_opt = p.oracle.borrow().lex_env_at(iid, *level);
                    let static_sites = p.static_lex_env.explicit_sites_at(iid);
                    if let Some(env_info) = &env_opt
                        && !env_info.sites.is_empty()
                    {
                        has_explicit = true;
                        if env_info
                            .sites
                            .iter()
                            .any(|s| self.env_site_reaches_t(s, Some(*slot)))
                        {
                            return true;
                        }
                    }
                    if !static_sites.is_empty() {
                        has_explicit = true;
                        if static_sites
                            .iter()
                            .any(|&s| self.env_site_reaches_t(s, Some(*slot)))
                        {
                            return true;
                        }
                    }
                }
                !self.is_r2
                    && !has_explicit
                    && if p.links.has_multi_record_esm() {
                        self.t_imprecise_lex_classes.contains(&f_cid)
                    } else {
                        self.t_has_imprecise_lex
                    }
            }
            Op::Throw { .. } => p.uncaught_state.harness_has_try_regions,
            Op::StoreProp {
                object: dst,
                name,
                value,
            }
            | Op::StoreOwnPropName {
                object: dst,
                name,
                value,
                ..
            } => {
                if is_global_object(p.module, *dst) {
                    return self.global_sym_read_by_t(*name);
                }
                if !p.reactive.is_wrapper_val(p.module, *value) {
                    if p.reactive
                        .writable_channel_props_of(fid, f_cid, *name)
                        .iter()
                        .any(|&sym| self.global_sym_read_by_t(sym))
                    {
                        return true;
                    }
                    let two_way: Vec<(InstId, ValueId)> = p
                        .reactive
                        .synched_two_way_props_of(fid, f_cid, *name)
                        .to_vec();
                    if two_way
                        .into_iter()
                        .any(|(cw, iv)| self.synched_two_way_reaches_t(cw, iv))
                    {
                        return true;
                    }
                }
                self.dst_reaches_t(fid, *dst, iid)
            }
            Op::StorePropIdx { object: dst, .. }
            | Op::StoreOwnPropIdx { object: dst, .. }
            | Op::StorePropDyn { object: dst, .. }
            | Op::StoreOwnPropDyn { object: dst, .. }
            | Op::StorePrivate { obj: dst, .. }
            | Op::DefinePrivate { obj: dst, .. }
            | Op::StoreSuper {
                this_value: dst, ..
            }
            | Op::SetObjectWithProto { obj: dst, .. }
            | Op::DefineGetterSetterByValue { obj: dst, .. }
            | Op::CopyDataProps { dst, .. }
            | Op::ArraySpread { dst, .. }
            | Op::DefineMethod { object: dst, .. } => self.dst_reaches_t(fid, *dst, iid),
            Op::Call { this, args, .. } => {
                if let Some((dom, _)) = p.reactive.handle_new_init_at(iid) {
                    let has_read = match dom {
                        crate::reactive::ChannelDomain::Domain0 => self.t_has_domain_0_read,
                        crate::reactive::ChannelDomain::Domain1 => self.t_has_domain_1_read,
                    };
                    if has_read {
                        return true;
                    }
                }
                if p.reactive
                    .channel_write_calls_at(iid)
                    .iter()
                    .any(|&(csym, _)| self.global_sym_read_by_t(csym))
                {
                    return true;
                }
                if let Some((h_sites, _)) = p.reactive.handle_set_call(iid) {
                    let hs_vec: Vec<InstId> = h_sites.to_vec();
                    for hs in hs_vec {
                        if self.site_reaches_t(hs) {
                            return true;
                        }
                        if let Some(info) = p.reactive.channel_handle_info(hs)
                            && info.is_two_way
                            && self.global_sym_read_by_t(info.channel_sym)
                        {
                            return true;
                        }
                    }
                }
                if let Some((recv_w, _)) = p.reactive.wrapper_set_call(iid) {
                    if p.reactive
                        .writable_wrapper_vals_of(recv_w)
                        .iter()
                        .any(|&sym| self.global_sym_read_by_t(sym))
                    {
                        return true;
                    }
                    let recv_known = p.oracle.borrow().known_sites_at(recv_w, iid);
                    for ws in recv_known.iter() {
                        if self.site_reaches_t(ws) {
                            return true;
                        }
                        if let Some(iv) = p.reactive.synched_two_way_init_of(ws)
                            && self.synched_two_way_reaches_t(ws, iv)
                        {
                            return true;
                        }
                    }
                    if let Some(ValueDef::Inst(liid)) = p.module.value(recv_w).map(|v| v.def) {
                        if recv_known.is_empty()
                            && let Some(iv) = p.reactive.synched_two_way_init_of(liid)
                            && self.synched_two_way_reaches_t(liid, iv)
                        {
                            return true;
                        }
                        if let Some(Op::LoadProp { object, name }) =
                            p.module.inst(liid).map(|i| &i.op)
                        {
                            if self.dst_reaches_t(fid, *object, iid) {
                                return true;
                            }
                            if p.reactive
                                .writable_channel_props_of(fid, f_cid, *name)
                                .iter()
                                .any(|&sym| self.global_sym_read_by_t(sym))
                            {
                                return true;
                            }
                            if recv_known.is_empty() {
                                let two_way: Vec<(InstId, ValueId)> = p
                                    .reactive
                                    .synched_two_way_props_of(fid, f_cid, *name)
                                    .to_vec();
                                if two_way
                                    .into_iter()
                                    .any(|(cw, iv)| self.synched_two_way_reaches_t(cw, iv))
                                {
                                    return true;
                                }
                            }
                        }
                    }
                    if self.dst_reaches_t(fid, recv_w, iid) {
                        return true;
                    }
                    if !p.call_has_body_callee(iid) {
                        return false;
                    }
                }
                if let Some(ps) = p.reactive.param_sync_call(iid) {
                    return self.dst_reaches_t(fid, ps.recv_this, iid);
                }
                if p.reactive.is_non_storing_view_call(iid)
                    || p.reactive.is_specialized_thin_channel_call(iid)
                    || ((p.reactive.is_modeled_reactive_call(iid)
                        || p.reactive.is_domain_1_handle_new_call(iid))
                        && !p.call_has_body_callee(iid))
                {
                    return false;
                }
                match p.compute_class(iid, true).0 {
                    SiteClass::Summary { name, .. } => {
                        let leaf = name.rsplit('.').next().unwrap_or(&name);
                        let sum_opt = p.registry.peek(&name, args.len());
                        let mutates_base =
                            matches!(leaf, "push" | "unshift" | "splice" | "fill" | "set" | "add")
                                || sum_opt.is_some_and(|s| {
                                    s.flows.iter().any(|fl| {
                                        fl.is_alias
                                            || matches!(fl.to, Endpoint::Base | Endpoint::Field(_))
                                    })
                                });
                        if mutates_base {
                            if let Some(t) = this
                                && self.dst_reaches_t(fid, *t, iid)
                            {
                                return true;
                            }
                            if let Some(bv) = call_base_value(p.module, inst)
                                && Some(bv) != *this
                                && self.dst_reaches_t(fid, bv, iid)
                            {
                                return true;
                            }
                        }
                        if let Some(s) = sum_opt {
                            for fl in &s.flows {
                                if let Endpoint::Param(pi) = fl.to
                                    && let Some(&pv) = args.get(pi as usize)
                                    && self.dst_reaches_t(fid, pv, iid)
                                {
                                    return true;
                                }
                            }
                        }
                        if name.as_ref() == "Object.assign"
                            && let Some(&a0) = args.first()
                            && self.dst_reaches_t(fid, a0, iid)
                        {
                            return true;
                        }
                        false
                    }
                    SiteClass::BodyStep | SiteClass::NativeKeep | SiteClass::UnknownKeep => {
                        if p.call_has_body_callee(iid) && !p.call_resolution_incomplete(iid) {
                            return false;
                        }
                        let mut any_op_reaches = false;
                        if let Some(t) = this
                            && !p.cannot_be_user_heap_site(*t)
                            && self.dst_reaches_t(fid, *t, iid)
                        {
                            any_op_reaches = true;
                        }
                        if !any_op_reaches
                            && let Some(bv) = call_base_value(p.module, inst)
                            && Some(bv) != *this
                            && !p.cannot_be_user_heap_site(bv)
                            && self.dst_reaches_t(fid, bv, iid)
                        {
                            any_op_reaches = true;
                        }
                        if !any_op_reaches {
                            for &av in args {
                                if !p.cannot_be_user_heap_site(av)
                                    && self.dst_reaches_t(av_fid(fid), av, iid)
                                {
                                    any_op_reaches = true;
                                    break;
                                }
                            }
                        }
                        any_op_reaches && !p.is_known_non_escaping_void_call(fid, iid, inst)
                    }
                }
            }
            _ => false,
        }
    }
}

#[inline]
fn av_fid(fid: FuncId) -> FuncId {
    fid
}
