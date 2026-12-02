//! Lifecycle harness heap-escape condensation (`O(|V_esc| + |E_esc|)` iterative Tarjan SCC
//! + dense per-instruction bitflags) and cross-harness state gating (`#99`).

use std::collections::{HashMap, VecDeque};
use std::rc::Rc;

use erek_analysis::dataflow::heap::{FieldKey, is_keyed_alloc};
use erek_analysis::dataflow::ifds::{CallGraphOracle, FactId};
use erek_ir::{CallKind, ClassId, Const, FuncId, InstId, Op, Sym, ValueDef, ValueId};

use crate::fact::{HeapKey, TaintBase, TaintFact};
use crate::oracle::Oracle;

use super::TaintProblem;
use super::escape::LocalSiteEscape;
use super::indexes::is_global_object;
use super::lex_env::{DYN_GLOBAL_ANY_SYM, extract_lex_slot, is_synthetic_slot_sym};

const ESC_HR: u8 = 1 << 0;
const ESC_MS: u8 = 1 << 1;
const ESC_GL: u8 = 1 << 2;
const ESC_MC: u8 = 1 << 3;

pub(super) struct SiteHarnessLabels {
    pub(super) hr_roots: Box<[InstId]>,
    pub(super) hr_callees: Box<[FuncId]>,
    pub(super) module_slots: Box<[(ClassId, u32)]>,
    pub(super) globals: Box<[Sym]>,
    pub(super) main_classes: Box<[ClassId]>,
}

impl SiteHarnessLabels {
    fn empty() -> Self {
        Self {
            hr_roots: Box::new([]),
            hr_callees: Box::new([]),
            module_slots: Box::new([]),
            globals: Box::new([]),
            main_classes: Box::new([]),
        }
    }
}

pub(super) struct HarnessHeapEscape {
    esc_flags: Box<[u8]>,
    site_to_scc: Box<[u32]>,
    scc_labels: Box<[Rc<SiteHarnessLabels>]>,
    scc_ms_gl_cone: std::cell::RefCell<super::DetHashMap<u32, Rc<super::FuncBitSet>>>,
    empty_labels: SiteHarnessLabels,
    pub(super) class_container_slots: HashMap<ClassId, Box<[u32]>>,
    pub(super) is_rung2: bool,
}

impl HarnessHeapEscape {
    #[inline]
    fn flags_of(&self, s: InstId) -> u8 {
        self.esc_flags.get(s.index()).copied().unwrap_or(0)
    }

    #[inline]
    pub(super) fn has_any(&self, s: InstId) -> bool {
        self.flags_of(s) != 0
    }

    #[inline]
    pub(super) fn has_hr(&self, s: InstId) -> bool {
        (self.flags_of(s) & ESC_HR) != 0
    }

    #[inline]
    pub(super) fn has_ms(&self, s: InstId) -> bool {
        (self.flags_of(s) & ESC_MS) != 0
    }

    #[inline]
    pub(super) fn has_gl(&self, s: InstId) -> bool {
        (self.flags_of(s) & ESC_GL) != 0
    }

    #[inline]
    pub(super) fn has_mc(&self, s: InstId) -> bool {
        (self.flags_of(s) & ESC_MC) != 0
    }

    #[inline]
    pub(super) fn labels_for(&self, site: InstId) -> &SiteHarnessLabels {
        let Some(&cid) = self.site_to_scc.get(site.index()) else {
            return &self.empty_labels;
        };
        if cid == u32::MAX {
            return &self.empty_labels;
        }
        self.scc_labels
            .get(cid as usize)
            .map_or(&self.empty_labels, Rc::as_ref)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "internal condensation builder over pre-scanned harness escape seed tables"
    )]
    fn build_condensed(
        n_insts: usize,
        is_rung2: bool,
        harness_alloc_sites: &std::collections::HashSet<InstId>,
        hr_root_callees: &HashMap<InstId, Box<[FuncId]>>,
        raw_module_slots: &HashMap<InstId, Vec<(ClassId, u32)>>,
        raw_globals: &HashMap<InstId, Vec<Sym>>,
        raw_main_classes: &HashMap<InstId, Vec<ClassId>>,
        class_container_slots: HashMap<ClassId, Box<[u32]>>,
        active_edges: Option<&HashMap<InstId, Vec<InstId>>>,
    ) -> Self {
        let mut esc_flags = vec![0u8; n_insts];
        let mut queue: VecDeque<InstId> = VecDeque::new();
        let mut mark_forward = |seeds: &mut dyn Iterator<Item = InstId>, bit: u8| {
            queue.clear();
            for s in seeds {
                let si = s.index();
                if si >= esc_flags.len() {
                    esc_flags.resize(si + 1, 0);
                }
                if (esc_flags[si] & bit) == 0 {
                    esc_flags[si] |= bit;
                    queue.push_back(s);
                }
            }
            if let Some(edges) = active_edges {
                while let Some(cur) = queue.pop_front() {
                    if let Some(children) = edges.get(&cur) {
                        for &ch in children {
                            let ci = ch.index();
                            if ci >= esc_flags.len() {
                                esc_flags.resize(ci + 1, 0);
                            }
                            if (esc_flags[ci] & bit) == 0 {
                                esc_flags[ci] |= bit;
                                queue.push_back(ch);
                            }
                        }
                    }
                }
            }
        };

        if is_rung2 {
            mark_forward(&mut harness_alloc_sites.iter().copied(), ESC_HR);
        }
        mark_forward(&mut raw_module_slots.keys().copied(), ESC_MS);
        mark_forward(&mut raw_globals.keys().copied(), ESC_GL);
        if is_rung2 {
            mark_forward(&mut raw_main_classes.keys().copied(), ESC_MC);
        }

        let mut esc_nodes: Vec<InstId> = Vec::new();
        let mut site_to_node: Vec<u32> = vec![u32::MAX; esc_flags.len()];
        for (si, &fl) in esc_flags.iter().enumerate() {
            if fl != 0 {
                site_to_node[si] = esc_nodes.len() as u32;
                esc_nodes.push(InstId::new(si as u32));
            }
        }
        let k = esc_nodes.len();

        // Iterative Tarjan's SCC over `0..k` along forward `active_edges` (`zero recursion`).
        // Tarjan emits SCC IDs `0..num_sccs` in reverse topological order (`u -> v` with
        // `comp[u] != comp[v]` guarantees `comp[u] > comp[v]`).
        let (num_sccs, comp_of) = if is_rung2
            && k > 0
            && let Some(edges) = active_edges
        {
            let mut timer = 0u32;
            let mut dfn = vec![0u32; k];
            let mut low = vec![0u32; k];
            let mut on_stack = vec![false; k];
            let mut comp = vec![u32::MAX; k];
            let mut tarjan_stack: Vec<usize> = Vec::new();
            let mut work_stack: Vec<(usize, usize)> = Vec::new();
            let mut scc_count = 0u32;

            for start in 0..k {
                if dfn[start] != 0 {
                    continue;
                }
                timer += 1;
                dfn[start] = timer;
                low[start] = timer;
                on_stack[start] = true;
                tarjan_stack.push(start);
                work_stack.push((start, 0));

                while let Some((u, pos)) = work_stack.last_mut() {
                    let u_idx = *u;
                    let children = edges.get(&esc_nodes[u_idx]).map_or(&[][..], Vec::as_slice);
                    if *pos < children.len() {
                        let ch_site = children[*pos];
                        *pos += 1;
                        let Some(&w_u32) = site_to_node.get(ch_site.index()) else {
                            continue;
                        };
                        if w_u32 == u32::MAX {
                            continue;
                        }
                        let w = w_u32 as usize;
                        if dfn[w] == 0 {
                            timer += 1;
                            dfn[w] = timer;
                            low[w] = timer;
                            on_stack[w] = true;
                            tarjan_stack.push(w);
                            work_stack.push((w, 0));
                        } else if on_stack[w] && dfn[w] < low[u_idx] {
                            low[u_idx] = dfn[w];
                        }
                    } else {
                        let _ = work_stack.pop();
                        if let Some(&(parent, _)) = work_stack.last()
                            && low[u_idx] < low[parent]
                        {
                            low[parent] = low[u_idx];
                        }
                        if low[u_idx] == dfn[u_idx] {
                            let cid = scc_count;
                            scc_count += 1;
                            while let Some(popped) = tarjan_stack.pop() {
                                on_stack[popped] = false;
                                comp[popped] = cid;
                                if popped == u_idx {
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            (scc_count as usize, comp)
        } else {
            let comp: Vec<u32> = (0..k as u32).collect();
            (k, comp)
        };

        let mut rev_scc_parents: Vec<Vec<u32>> = vec![Vec::new(); num_sccs];
        if is_rung2
            && k > 0
            && let Some(edges) = active_edges
        {
            for (u_idx, &u_site) in esc_nodes.iter().enumerate() {
                let cu = comp_of[u_idx];
                if let Some(children) = edges.get(&u_site) {
                    for &ch_site in children {
                        if let Some(&v_u32) = site_to_node.get(ch_site.index())
                            && v_u32 != u32::MAX
                        {
                            let cv = comp_of[v_u32 as usize];
                            if cu != cv {
                                debug_assert!(cu > cv);
                                rev_scc_parents[cv as usize].push(cu);
                            }
                        }
                    }
                }
            }
            for parents in &mut rev_scc_parents {
                if parents.len() > 1 {
                    parents.sort_unstable();
                    parents.dedup();
                }
            }
        }

        let mut local_hr: Vec<Vec<InstId>> = vec![Vec::new(); num_sccs];
        let mut local_hc: Vec<Vec<FuncId>> = vec![Vec::new(); num_sccs];
        let mut local_ms: Vec<Vec<(ClassId, u32)>> = vec![Vec::new(); num_sccs];
        let mut local_gl: Vec<Vec<Sym>> = vec![Vec::new(); num_sccs];
        let mut local_mc: Vec<Vec<ClassId>> = vec![Vec::new(); num_sccs];

        for (u_idx, &s) in esc_nodes.iter().enumerate() {
            let cid = comp_of[u_idx] as usize;
            if is_rung2 && harness_alloc_sites.contains(&s) {
                local_hr[cid].push(s);
                if let Some(cals) = hr_root_callees.get(&s) {
                    local_hc[cid].extend_from_slice(cals);
                }
            }
            if let Some(ms) = raw_module_slots.get(&s) {
                local_ms[cid].extend_from_slice(ms);
            }
            if let Some(gl) = raw_globals.get(&s) {
                local_gl[cid].extend_from_slice(gl);
            }
            if is_rung2 && let Some(mc) = raw_main_classes.get(&s) {
                local_mc[cid].extend_from_slice(mc);
            }
        }

        let empty_rc = Rc::new(SiteHarnessLabels::empty());
        let mut scc_labels: Vec<Rc<SiteHarnessLabels>> = vec![Rc::clone(&empty_rc); num_sccs];

        for cid in (0..num_sccs).rev() {
            let has_local = !local_hr[cid].is_empty()
                || !local_ms[cid].is_empty()
                || !local_gl[cid].is_empty()
                || !local_mc[cid].is_empty();
            let parents = &rev_scc_parents[cid];
            if !has_local {
                if parents.is_empty() {
                    continue;
                }
                if parents.len() == 1 {
                    let p_cid = parents[0] as usize;
                    scc_labels[cid] = Rc::clone(&scc_labels[p_cid]);
                    continue;
                }
            }

            let mut hr = std::mem::take(&mut local_hr[cid]);
            let mut hc = std::mem::take(&mut local_hc[cid]);
            let mut ms = std::mem::take(&mut local_ms[cid]);
            let mut gl = std::mem::take(&mut local_gl[cid]);
            let mut mc = std::mem::take(&mut local_mc[cid]);
            for &p_u32 in parents {
                let p_lbl = &scc_labels[p_u32 as usize];
                hr.extend_from_slice(&p_lbl.hr_roots);
                hc.extend_from_slice(&p_lbl.hr_callees);
                ms.extend_from_slice(&p_lbl.module_slots);
                gl.extend_from_slice(&p_lbl.globals);
                mc.extend_from_slice(&p_lbl.main_classes);
            }
            hr.sort_unstable();
            hr.dedup();
            hc.sort_unstable();
            hc.dedup();
            ms.sort_unstable();
            ms.dedup();
            gl.sort_unstable();
            gl.dedup();
            mc.sort_unstable();
            mc.dedup();

            scc_labels[cid] = Rc::new(SiteHarnessLabels {
                hr_roots: hr.into_boxed_slice(),
                hr_callees: hc.into_boxed_slice(),
                module_slots: ms.into_boxed_slice(),
                globals: gl.into_boxed_slice(),
                main_classes: mc.into_boxed_slice(),
            });
        }

        for slot in &mut site_to_node {
            if *slot != u32::MAX {
                *slot = comp_of[*slot as usize];
            }
        }

        Self {
            esc_flags: esc_flags.into_boxed_slice(),
            site_to_scc: site_to_node.into_boxed_slice(),
            scc_labels: scc_labels.into_boxed_slice(),
            scc_ms_gl_cone: std::cell::RefCell::new(super::DetHashMap::default()),
            empty_labels: SiteHarnessLabels::empty(),
            class_container_slots,
            is_rung2,
        }
    }
}

impl<'m> TaintProblem<'m> {
    pub(super) fn ensure_harness_heap_escape(&self) {
        if self.harness_heap_escape.borrow().is_some() {
            return;
        }
        self.ensure_heap_site_index();
        let is_non_container_const = |cid: erek_ir::ConstId| -> bool {
            self.module.consts.get(cid).is_some_and(|c| {
                !matches!(
                    c,
                    Const::ArrayLiteral(_)
                        | Const::TypedArrayLiteral { .. }
                        | Const::ObjectLiteral { .. }
                        | Const::LiteralBufferRef(_)
                )
            })
        };
        let is_non_container_export_val = |value: ValueId| -> bool {
            let peeled = crate::names::peel_movs_fast(self.module, value);
            let Some(val) = self.module.value(peeled) else {
                return false;
            };
            match val.def {
                ValueDef::Const(c) => is_non_container_const(c),
                ValueDef::Inst(iid) => match self.module.inst(iid).map(|i| &i.op) {
                    Some(Op::LoadConst(c)) => is_non_container_const(*c),
                    Some(
                        Op::DefineFunc { .. } | Op::DefineClass(_) | Op::DefineSendableClass(_),
                    ) => true,
                    _ => false,
                },
                ValueDef::Param(_) | ValueDef::ExceptionParam(_) => false,
            }
        };

        let mut raw_module_slots: HashMap<InstId, Vec<(ClassId, u32)>> = HashMap::new();
        let mut raw_globals: HashMap<InstId, Vec<Sym>> = HashMap::new();
        let mut raw_main_classes: HashMap<InstId, Vec<ClassId>> = HashMap::new();
        let mut raw_container_slots: HashMap<ClassId, Vec<u32>> = HashMap::new();
        let is_rung2 = matches!(*self.oracle.borrow(), Oracle::Rung2(..));

        let idx_borrow = self.heap_site_index.borrow();
        let store_edges = idx_borrow.as_ref().map(|idx| &idx.harness_store_edges);
        let class_def_sites = idx_borrow.as_ref().map(|idx| &idx.class_def_sites);

        if is_rung2 {
            for (fi, f) in self.module.functions.iter().enumerate() {
                let fid = FuncId::new(fi as u32);
                if Some(fid) == self.harness.fid || f.blocks.is_empty() {
                    continue;
                }
                let is_main = self.func_is_main_0.get(fi);
                for &b in &f.blocks {
                    let Some(bb) = self.module.block(b) else {
                        continue;
                    };
                    for &iid in &bb.insts {
                        let Some(inst) = self.module.inst(iid) else {
                            continue;
                        };
                        let is_seed = if is_main {
                            is_keyed_alloc(&inst.op)
                                || self.reactive.is_channel_handle_site(iid)
                                || matches!(
                                    inst.op,
                                    Op::NewLexEnv { .. }
                                        | Op::NewLexEnvWithName { .. }
                                        | Op::DefineClass(_)
                                        | Op::DefineSendableClass(_)
                                        | Op::Call {
                                            kind: CallKind::New | CallKind::NewSpread,
                                            ..
                                        }
                                        | Op::CreateObjectWithExcludedKeys { .. }
                                )
                        } else {
                            matches!(inst.op, Op::DefineClass(_) | Op::DefineSendableClass(_))
                                || (self.reactive.is_channel_handle_site(iid)
                                    && self.classify_local_site_escape(iid)
                                        != LocalSiteEscape::DirectOnly)
                                || inst.result.is_some_and(|res_v| {
                                    (is_keyed_alloc(&inst.op)
                                        || matches!(
                                            inst.op,
                                            Op::DefineClass(_)
                                                | Op::DefineSendableClass(_)
                                                | Op::Call {
                                                    kind: CallKind::New | CallKind::NewSpread,
                                                    ..
                                                }
                                                | Op::CreateObjectWithExcludedKeys { .. }
                                        ))
                                        && !self.oracle.borrow().is_analyzed_alloc_site(iid, res_v)
                                        && self.classify_local_site_escape(iid)
                                            != LocalSiteEscape::DirectOnly
                                })
                        };
                        if is_seed {
                            let list = raw_main_classes.entry(iid).or_default();
                            if list.last() != Some(&f.class_id) {
                                list.push(f.class_id);
                            }
                        }
                    }
                }
            }
        }

        let resolve_export_seed_sites = |val: ValueId, at: InstId, cid: ClassId| -> Vec<InstId> {
            let mut out: Vec<InstId> = self
                .oracle
                .borrow()
                .known_sites_at(val, at)
                .iter()
                .collect();
            let peeled = crate::names::peel_movs_fast(self.module, val);
            if let Some(ValueDef::Inst(diid)) = self.module.value(peeled).map(|v| v.def) {
                if self.reactive.is_channel_handle_site(diid) {
                    out.push(diid);
                }
                match self.module.inst(diid).map(|i| &i.op) {
                    Some(
                        Op::DefineClass(_)
                        | Op::DefineSendableClass(_)
                        | Op::Call {
                            kind: CallKind::New | CallKind::NewSpread,
                            ..
                        },
                    ) => {
                        out.push(diid);
                    }
                    Some(Op::GetLexVar { .. } | Op::LoadModuleVar { .. }) if out.is_empty() => {
                        if let Some(csites) = class_def_sites.and_then(|m| m.get(&cid)) {
                            out.extend_from_slice(csites);
                        }
                    }
                    _ => {}
                }
            }
            out.sort_unstable();
            out.dedup();
            out
        };

        for (fi, f) in self.module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == self.harness.fid || f.blocks.is_empty() {
                continue;
            }
            for &b in &f.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    let Some(Op::StoreModuleVar { index, value }) =
                        self.module.inst(iid).map(|i| &i.op)
                    else {
                        continue;
                    };
                    let seeds = resolve_export_seed_sites(*value, iid, f.class_id);
                    let pair = (f.class_id, *index);
                    for s in &seeds {
                        let list = raw_module_slots.entry(*s).or_default();
                        if list.last() != Some(&pair) {
                            list.push(pair);
                        }
                    }
                    if (!is_rung2
                        || (seeds.is_empty()
                            && self.oracle.borrow().site_info_at(*value, iid).has_unknown))
                        && !is_non_container_export_val(*value)
                    {
                        let list = raw_container_slots.entry(f.class_id).or_default();
                        if list.last() != Some(index) {
                            list.push(*index);
                        }
                    }
                }
            }
        }

        let mut global_syms: Vec<Sym> = self.global_stores.keys().copied().collect();
        global_syms.sort();
        for sym in global_syms {
            let Some(vals) = self.global_stores.get(&sym) else {
                continue;
            };
            for &v in vals {
                let known = self.oracle.borrow().known_sites_at(v, InstId::new(0));
                for s in known.iter() {
                    let list = raw_globals.entry(s).or_default();
                    if list.last() != Some(&sym) {
                        list.push(sym);
                    }
                }
            }
        }

        for &(csym, ciid, cval) in self.reactive.channel_value_operands() {
            let mut c_sites = {
                let oracle = self.oracle.borrow();
                let mut s = oracle.known_sites_at(cval, ciid);
                s.union_with(&oracle.site_info_at(cval, ciid).sites);
                s
            };
            if let Some(fs) = self.fresh_result_site(cval) {
                c_sites.insert(fs);
            }
            for s in c_sites.iter() {
                let list = raw_globals.entry(s).or_default();
                if list.last() != Some(&csym) {
                    list.push(csym);
                }
            }
        }
        if self.has_dyn_global_store {
            for (fi, f) in self.module.functions.iter().enumerate() {
                if Some(FuncId::new(fi as u32)) == self.harness.fid || f.blocks.is_empty() {
                    continue;
                }
                for &b in &f.blocks {
                    let Some(bb) = self.module.block(b) else {
                        continue;
                    };
                    for &iid in &bb.insts {
                        let Some(inst) = self.module.inst(iid) else {
                            continue;
                        };
                        let (gsym, val_v) = match &inst.op {
                            Op::StorePropDyn { object, key, value }
                            | Op::StoreOwnPropDyn {
                                object, key, value, ..
                            } if is_global_object(self.module, *object) => {
                                let sym = match self.classify_dyn_prop_key_precise(*key) {
                                    FieldKey::Named(n) => n,
                                    FieldKey::AnyIndex | FieldKey::AnyDynamic => DYN_GLOBAL_ANY_SYM,
                                };
                                (sym, *value)
                            }
                            Op::StorePropIdx { object, value, .. }
                            | Op::StoreOwnPropIdx { object, value, .. }
                            | Op::CopyDataProps {
                                dst: object,
                                src: value,
                            }
                            | Op::ArraySpread {
                                dst: object,
                                src: value,
                                ..
                            } if is_global_object(self.module, *object) => {
                                (DYN_GLOBAL_ANY_SYM, *value)
                            }
                            _ => continue,
                        };
                        let known = self.oracle.borrow().known_sites_at(val_v, iid);
                        for s in known.iter() {
                            let list = raw_globals.entry(s).or_default();
                            if list.last() != Some(&gsym) {
                                list.push(gsym);
                            }
                        }
                    }
                }
            }
        }

        let class_container_slots: HashMap<ClassId, Box<[u32]>> = raw_container_slots
            .into_iter()
            .map(|(k, mut v)| {
                v.sort_unstable();
                v.dedup();
                (k, v.into_boxed_slice())
            })
            .collect();

        let mut hr_root_callees: HashMap<InstId, Box<[FuncId]>> = HashMap::new();
        if is_rung2 {
            for (&hr, calls) in &self.harness.site_to_calls {
                if !self.harness.alloc_sites.contains(&hr) {
                    continue;
                }
                let mut cals: Vec<FuncId> = Vec::new();
                for &hc in calls {
                    cals.extend_from_slice(self.callgraph.callees_of_call_at(hc));
                }
                if !cals.is_empty() {
                    cals.sort_unstable();
                    cals.dedup();
                    hr_root_callees.insert(hr, cals.into_boxed_slice());
                }
            }
        }

        let active_edges = if is_rung2 { store_edges } else { None };
        let built = HarnessHeapEscape::build_condensed(
            self.module.insts.len(),
            is_rung2,
            &self.harness.alloc_sites,
            &hr_root_callees,
            &raw_module_slots,
            &raw_globals,
            &raw_main_classes,
            class_container_slots,
            active_edges,
        );
        drop(idx_borrow);

        *self.harness_heap_escape.borrow_mut() = Some(built);
    }

    pub(super) fn site_can_exit_to_harness(&self, site: InstId) -> bool {
        if super::channel::is_escaped_wildcard_site(site) {
            return false;
        }
        if !self.in_path_replay {
            let idx = site.index();
            let cached = self
                .site_exit_harness_memo
                .borrow()
                .get(idx)
                .copied()
                .unwrap_or(0);
            if cached != 0 {
                return cached == 2;
            }
            let ans = self.site_can_exit_to_harness_uncached(site);
            let mut memo = self.site_exit_harness_memo.borrow_mut();
            if memo.len() <= idx {
                memo.resize(self.module.insts.len().max(idx + 1), 0);
            }
            memo[idx] = if ans { 2 } else { 1 };
            return ans;
        }
        self.site_can_exit_to_harness_uncached(site)
    }

    fn site_can_exit_to_harness_uncached(&self, site: InstId) -> bool {
        if self.harness.alloc_sites.contains(&site) {
            return true;
        }
        if self.classify_local_site_escape(site) != LocalSiteEscape::Escapes {
            return false;
        }
        if self.is_env_alloc_site(site) {
            if self.is_func_main_0_site(site) {
                return true;
            }
            if let Some(owner) = self.links.inst_func(self.module, site)
                && self.owner_local_env_call_scope(owner).is_some()
            {
                return false;
            }
            return self.outside_env_slot_cone_intersects(site, None, &self.harness.callee_set);
        }
        self.ensure_harness_heap_escape();
        let esc_borrow = self.harness_heap_escape.borrow();
        let Some(esc) = esc_borrow.as_ref() else {
            return true;
        };
        if !esc.is_rung2 {
            return true;
        }
        if esc.has_any(site) {
            return true;
        }
        self.site_may_reach_unknown(site)
            && self
                .links
                .inst_class(self.module, site)
                .is_some_and(|cid| esc.class_container_slots.contains_key(&cid))
    }

    pub(super) fn site_escapes_across_harness_to(&self, site: InstId, callee: FuncId) -> bool {
        self.ensure_harness_heap_escape();
        let esc_borrow = self.harness_heap_escape.borrow();
        let Some(esc) = esc_borrow.as_ref() else {
            return true;
        };
        let has_ms = esc.has_ms(site);
        let has_gl = esc.has_gl(site);
        let has_mc = esc.is_rung2 && esc.has_mc(site);
        let has_hr = esc.is_rung2 && esc.has_hr(site);
        if has_ms || has_gl || has_mc || has_hr {
            let labels = esc.labels_for(site);
            if has_ms || has_gl {
                let scc = esc
                    .site_to_scc
                    .get(site.index())
                    .copied()
                    .unwrap_or(u32::MAX);
                let cached = (scc != u32::MAX)
                    .then(|| esc.scc_ms_gl_cone.borrow().get(&scc).cloned())
                    .flatten();
                let cone = if let Some(rc) = cached {
                    rc
                } else {
                    let mut union = super::FuncBitSet::new(self.module.functions.len());
                    for &(cid, slot) in labels.module_slots.iter() {
                        let _ = self.can_callee_read_module_var(cid, slot, FuncId::new(0));
                        if let Some(r) = self.module_var_readers.borrow().get(&(cid, slot)) {
                            union.or_with(r);
                        }
                    }
                    for &sym in labels.globals.iter() {
                        let _ = self.can_callee_read_global(sym, FuncId::new(0));
                        if let Some(r) = self.global_readers.borrow().get(&sym) {
                            union.or_with(r);
                        }
                    }
                    let rc = Rc::new(union);
                    if scc != u32::MAX {
                        esc.scc_ms_gl_cone.borrow_mut().insert(scc, Rc::clone(&rc));
                    }
                    rc
                };
                if cone.get(callee.index()) {
                    return true;
                }
            }
            if has_mc
                && !labels.main_classes.is_empty()
                && (self
                    .links
                    .func_class(callee)
                    .is_some_and(|fc| labels.main_classes.binary_search(&fc).is_ok())
                    || self.explicit_callee_uses_heap_site(site, callee))
            {
                return true;
            }
            if has_hr
                && self.site_may_reach_unknown(site)
                && labels.hr_callees.binary_search(&callee).is_ok()
            {
                return true;
            }
        }
        if esc.is_rung2 {
            if self.site_may_reach_unknown(site)
                && let Some(src_cid) = self.links.inst_class(self.module, site)
                && let Some(slots) = esc.class_container_slots.get(&src_cid)
                && slots
                    .iter()
                    .any(|&slot| self.can_callee_read_module_var(src_cid, slot, callee))
            {
                return true;
            }
            return false;
        }
        if !self.links.has_multi_record_esm() {
            return true;
        }
        if !self.global_stores.is_empty()
            && self
                .global_stores
                .keys()
                .any(|&sym| self.can_callee_read_global(sym, callee))
        {
            return true;
        }
        if self.can_callee_read_lex_var(callee) {
            return true;
        }
        esc.class_container_slots.iter().any(|(&cid, slots)| {
            slots
                .iter()
                .any(|&slot| self.can_callee_read_module_var(cid, slot, callee))
        })
    }

    pub(super) fn harness_call_accepts_state(
        &self,
        h_call: InstId,
        source_id: FactId,
        tf: &TaintFact,
    ) -> bool {
        let callees = self.callgraph.callees_of_call_at(h_call);
        if callees.is_empty() && !self.gap_edges.contains_key(&h_call) {
            return self.module.inst(h_call).is_some_and(|i| {
                let mut matched = false;
                i.op.for_each_operand(|v| {
                    if self.operand_matches_fact(v, tf, h_call) {
                        matched = true;
                    }
                });
                matched
            });
        }
        let cg_ok = callees.iter().any(|&sub| {
            self.in_sink_corridor(sub)
                && self
                    .module
                    .func(sub)
                    .is_some_and(|sfd| !sfd.is_external && !sfd.blocks.is_empty())
                && (self.gap_at(h_call, sub).is_some()
                    || !self.suppress_body_for_exclusive_summary(h_call, sub))
                && self.allow_state_into_callee_id(h_call, sub, source_id, tf)
        });
        cg_ok
            || self.gap_edges.get(&h_call).is_some_and(|cbs| {
                cbs.iter().any(|&sub| {
                    self.in_sink_corridor(sub)
                        && self.allow_state_into_callee_id(h_call, sub, source_id, tf)
                })
            })
    }

    /// Prune returned `Heap(sites)` facts entering the synthetic lifecycle harness when no
    /// harness-dispatched component method (or cross-component cone) can read them (`#99`).
    pub(super) fn can_harness_observe_returned_heap(
        &self,
        fact_id: FactId,
        tf: &TaintFact,
        sites: HeapKey,
    ) -> bool {
        if self.in_path_replay || self.harness.calls.is_empty() {
            return true;
        }
        let cone_key = self.heap_cone_key(tf, sites);
        if let Some(&cached) = self.corridor_state.harness_obs_memo.borrow().get(&cone_key) {
            return cached;
        }
        let record_ans = |ans: bool| -> bool {
            self.corridor_state
                .harness_obs_memo
                .borrow_mut()
                .insert(cone_key, ans);
            ans
        };

        let rc = self.heap_fact_reader_cone(fact_id, tf, sites);
        if self.harness.empty_callee_calls.is_empty() && !rc.intersects(&self.harness.callee_set) {
            return record_ans(false);
        }
        let reader_cone_opt = Some(rc);

        self.ensure_harness_heap_escape();
        let is_rung2 = self
            .harness_heap_escape
            .borrow()
            .as_ref()
            .is_some_and(|e| e.is_rung2);
        let exiting_sites: Vec<InstId> = sites
            .iter()
            .filter(|&s| self.site_can_exit_to_harness(s))
            .collect();
        if exiting_sites.is_empty() {
            return record_ans(false);
        }

        let ans = if is_rung2 {
            exiting_sites.into_iter().any(|s| {
                self.site_allowed_harness_calls_rung2(s)
                    .iter()
                    .any(|&h_call| {
                        self.rung2_allowed_harness_call_accepts(
                            h_call,
                            fact_id,
                            tf,
                            reader_cone_opt.as_deref(),
                        )
                    })
            })
        } else {
            self.ensure_heap_site_index();
            let h_callees = &self.harness.callee_set;
            let probe_fid = FuncId::new(0);
            let lex_slot = extract_lex_slot(tf);
            let first = tf.fields.elements().first().copied();
            let first_is_any_index = first == Some(FieldKey::AnyIndex);
            let has_env = exiting_sites.iter().any(|&s| self.is_env_alloc_site(s));
            let named_non_env = if !has_env && let Some(FieldKey::Named(prop)) = first {
                let _ = self.can_callee_read_prop(prop, probe_fid);
                let _ = self.can_callee_unknown_read_named_prop(prop, probe_fid);
                Some(prop)
            } else {
                None
            };

            exiting_sites.into_iter().any(|s| {
                if self.is_env_alloc_site(s) {
                    return self.outside_env_slot_cone_intersects(s, lex_slot, h_callees);
                }
                let may_unk = self.site_may_reach_unknown(s);
                if may_unk {
                    if let Some(prop) = named_non_env {
                        if self.with_prop_unknown_cone(prop, |r| r.intersects(h_callees)) {
                            return true;
                        }
                    } else if let Some(idx) = self.heap_site_index.borrow().as_ref() {
                        let cone = if first_is_any_index {
                            &idx.unknown_index_deref_cone
                        } else {
                            &idx.unknown_deref_cone
                        };
                        if cone.intersects(h_callees) {
                            return true;
                        }
                    }
                }

                let _ = self.explicit_callee_uses_heap_site(s, probe_fid);
                let exp_h = self
                    .heap_site_cone
                    .borrow()
                    .get(&s)
                    .is_some_and(|r| r.intersects(h_callees));
                if let Some(prop) = named_non_env {
                    if !is_synthetic_slot_sym(prop) {
                        let _ = self.callee_passes_site_to_sink_or_summary(s, probe_fid);
                        if self
                            .sink_or_sum_site_cone
                            .borrow()
                            .get(&s)
                            .is_some_and(|r| r.intersects(h_callees))
                        {
                            return true;
                        }
                    }
                    exp_h && self.with_prop_read_cone(prop, |pr| pr.intersects(h_callees))
                } else {
                    exp_h
                }
            })
        };

        record_ans(ans)
    }

    pub(super) fn can_state_exit_to_harness(&self, fact: &TaintFact) -> bool {
        match &fact.base {
            TaintBase::Local(_) => true,
            TaintBase::Global(sym) => {
                let _ = self.can_callee_read_global(*sym, FuncId::new(0));
                self.global_readers
                    .borrow()
                    .get(sym)
                    .is_none_or(|r| r.intersects(&self.harness.callee_set))
            }
            TaintBase::LexVar(_, _) => false,
            TaintBase::Heap(sites) => {
                !sites.is_empty() && sites.iter().any(|s| self.site_can_exit_to_harness(s))
            }
            TaintBase::ModuleVar(src_cid, src_slot) => {
                let _ = self.can_callee_read_module_var(*src_cid, *src_slot, FuncId::new(0));
                self.module_var_readers
                    .borrow()
                    .get(&(*src_cid, *src_slot))
                    .is_none_or(|r| r.intersects(&self.harness.callee_set))
            }
        }
    }

    /// Gate state-base facts crossing synthetic lifecycle harness call
    /// and return edges so component-local `this`/context properties, `LexVar`,
    /// `NewLexEnv`, `Heap(EMPTY)` wildcards, component-local heap allocations,
    /// and scoped `ModuleVar` exports do not cross-pollute unrelated modules or
    /// UI components.
    pub(super) fn allow_state_across_harness(
        &self,
        call: InstId,
        callee: FuncId,
        fact: &TaintFact,
        is_enter: bool,
    ) -> bool {
        if !is_enter {
            return self.can_state_exit_to_harness(fact);
        }
        match &fact.base {
            TaintBase::Local(_) => true,
            TaintBase::Global(sym) => self.can_callee_read_global(*sym, callee),
            TaintBase::LexVar(_, _) => false,
            TaintBase::Heap(sites) => {
                if sites.is_empty() {
                    return false;
                }
                self.ensure_harness_heap_escape();
                let lex_slot = extract_lex_slot(fact);
                let is_rung2 = self
                    .harness_heap_escape
                    .borrow()
                    .as_ref()
                    .is_some_and(|e| e.is_rung2);
                sites.iter().any(|s| {
                    if self.harness.alloc_sites.contains(&s) {
                        return self
                            .harness
                            .call_allowed_sites
                            .get(&call)
                            .is_some_and(|allowed| allowed.contains(&s));
                    }
                    if self.is_env_alloc_site(s) {
                        return self.site_can_exit_to_harness(s)
                            && self.can_callee_read_env_site(s, lex_slot, callee);
                    }
                    if let Some(allowed) = self.harness.call_allowed_sites.get(&call) {
                        let matches_h_root = {
                            let esc_borrow = self.harness_heap_escape.borrow();
                            esc_borrow.as_ref().is_some_and(|e| {
                                e.has_hr(s)
                                    && e.labels_for(s)
                                        .hr_roots
                                        .iter()
                                        .any(|hr| allowed.contains(hr))
                            })
                        };
                        if matches_h_root {
                            return true;
                        }
                    }
                    if !self.site_can_exit_to_harness(s) {
                        return false;
                    }
                    if is_rung2 {
                        self.site_escapes_across_harness_to(s, callee)
                    } else {
                        self.explicit_callee_uses_heap_site(s, callee)
                            || self.links.inst_class(self.module, s)
                                == self.links.func_class(callee)
                            || self.site_escapes_across_harness_to(s, callee)
                    }
                })
            }
            TaintBase::ModuleVar(src_cid, src_slot) => {
                self.can_callee_read_module_var(*src_cid, *src_slot, callee)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::{HashMap, HashSet};
    use std::rc::Rc;

    use erek_ir::{ClassId, FuncId, InstId, Sym};

    use super::HarnessHeapEscape;

    #[test]
    fn condensed_tarjan_scc_handles_cycles_diamonds_and_single_parent_rc_sharing() {
        // Graph over 8 sites (`0..8`, site 7 unflagged):
        // - Site 0 (`hr_root`) -> 1 -> 2 -> 1 (2-cycle `{1, 2}` with single parent SCC `{0}`)
        // - Site 3 (`ms=(0, 7)`) -> 5, and 2 -> 5 (diamond join at 5 -> 6, single-parent chain 5 -> 6)
        // - Site 1 also carries `gl = Sym::new(9)` inside the cycle `{1, 2}`!
        let mut harness_alloc = HashSet::new();
        harness_alloc.insert(InstId::new(0));
        let mut hr_root_callees: HashMap<InstId, Box<[FuncId]>> = HashMap::new();
        hr_root_callees.insert(InstId::new(0), Box::from([FuncId::new(4), FuncId::new(11)]));

        let mut raw_ms = HashMap::new();
        raw_ms.insert(InstId::new(3), vec![(ClassId::new(0), 7)]);

        let mut raw_gl = HashMap::new();
        raw_gl.insert(InstId::new(1), vec![Sym::new(9)]);

        let mut raw_mc = HashMap::new();
        raw_mc.insert(InstId::new(4), vec![ClassId::new(2)]);

        let mut edges: HashMap<InstId, Vec<InstId>> = HashMap::new();
        edges.insert(InstId::new(0), vec![InstId::new(1)]);
        edges.insert(InstId::new(1), vec![InstId::new(2)]);
        edges.insert(InstId::new(2), vec![InstId::new(1), InstId::new(5)]);
        edges.insert(InstId::new(3), vec![InstId::new(5)]);
        edges.insert(InstId::new(5), vec![InstId::new(6)]);

        let esc = HarnessHeapEscape::build_condensed(
            8,
            true,
            &harness_alloc,
            &hr_root_callees,
            &raw_ms,
            &raw_gl,
            &raw_mc,
            HashMap::new(),
            Some(&edges),
        );

        // Cycle `{1, 2}` shares identical SCC ID and inherits `hr_root = 0` + cycle-local `gl = 9`.
        assert_eq!(esc.site_to_scc[1], esc.site_to_scc[2]);
        for s in [InstId::new(1), InstId::new(2)] {
            assert!(esc.has_hr(s) && esc.has_gl(s) && !esc.has_ms(s) && !esc.has_mc(s));
            let lbl = esc.labels_for(s);
            assert_eq!(&*lbl.hr_roots, &[InstId::new(0)]);
            assert_eq!(&*lbl.hr_callees, &[FuncId::new(4), FuncId::new(11)]);
            assert_eq!(&*lbl.globals, &[Sym::new(9)]);
            assert!(lbl.module_slots.is_empty());
        }

        // Diamond join `5` and single-parent child `6` merge `{1,2}` and `{3}` AND share one `Rc`!
        for s in [InstId::new(5), InstId::new(6)] {
            assert!(esc.has_hr(s) && esc.has_gl(s) && esc.has_ms(s) && !esc.has_mc(s));
            let lbl = esc.labels_for(s);
            assert_eq!(&*lbl.hr_roots, &[InstId::new(0)]);
            assert_eq!(&*lbl.globals, &[Sym::new(9)]);
            assert_eq!(&*lbl.module_slots, &[(ClassId::new(0), 7)]);
        }
        let scc5 = esc.site_to_scc[5] as usize;
        let scc6 = esc.site_to_scc[6] as usize;
        assert!(Rc::ptr_eq(&esc.scc_labels[scc5], &esc.scc_labels[scc6]));

        // Unflagged site `7` and out-of-bounds site `99` return empty labels cleanly.
        assert!(!esc.has_any(InstId::new(7)));
        assert!(esc.labels_for(InstId::new(7)).hr_roots.is_empty());
        assert!(esc.labels_for(InstId::new(99)).globals.is_empty());
    }
}
