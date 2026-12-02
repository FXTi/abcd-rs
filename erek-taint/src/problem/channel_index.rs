//! One-time `ChannelObserverIndex` builder (entry-root Tarjan SCC discovery,
//! top-level `FuncInstCfg` decomposition, and inverted observer postings) for
//! [`super::channel::ChannelObserverIndex`] (`#99`, `N20`).

use std::collections::{HashSet, VecDeque};

use erek_analysis::control::block_succs;
use erek_analysis::dataflow::heap::{AllocSiteSet, FieldKey};
use erek_analysis::dataflow::ifds::CallGraphOracle;
use erek_ir::op::SuperKey;
use erek_ir::{BlockId, ClassId, FuncId, InstId, Module, Op, Sym, ValueDef, ValueId};

use crate::fact::{HeapKey, TaintBase, TaintFact};
use crate::names::{call_base_value, peel_movs_fast};
use crate::oracle::Oracle;
use crate::reactive::{is_context_sym, is_domain_0_sym, is_domain_1_sym};

use super::channel::{
    ACTIVE_USER_CALL_ROOT_TAG, CandInst, ChannelObserverIndex, DYNAMIC_USER_CALL_PUB_TAG,
    DecodedScopeKey, EnterRootsSlice, EntryRoot, FuncInstCfg, HARNESS_PUB_TAG,
    HARNESS_ROOT_ENTER_TAG, HARNESS_ROOT_MASK, LEX_CLASS_PUB_TAG, MultiSourceCfgReach,
    OVERFLOW_CASE3_PUB_TAG, POST_ENTRY_POS, PROJ_CASE3_BASE_TAG, PROJ_ROOT_BATCH_TAG,
    PUB_INST_MASK, PidGroupedPostings, ProjKey, SiteObserverPostings, USER_ROOT_PUB_TAG,
    UserCallRootMap,
};
use super::channel_subsumption::CandUcSet;
use super::indexes::is_any_index_compatible_prop_str;
use super::lex_env::{extract_lex_slot, is_synthetic_slot_sym, lex_slot_sym};
use super::sparse::{CALL_REACTIVE, CALL_SPREAD, CallDirectObsSpec};
use super::{DetHashMap, DetHashSet, FuncBitSet, TaintProblem};

const MAX_USER_ROOT_BLOCKS: usize = 512;

pub(super) type AllowedIdBySliceMemo = std::cell::RefCell<DetHashMap<Box<[(u32, u32)]>, u32>>;
pub(super) type Batch3cMemo =
    std::cell::RefCell<DetHashMap<(u32, u32, Option<FuncId>), Option<u32>>>;
pub(super) type BatchHpubMemo =
    std::cell::RefCell<DetHashMap<(InstId, u32, Option<FuncId>), Option<u32>>>;

/// Precomputed reachability & entry-order payload for an interned non-empty
/// subset of `EntryRoot::Harness` roots (`PROJ_ROOT_BATCH_TAG`; `#99`, `N20`).
pub(super) struct ProjRootBatch {
    pub(super) root_bits: FuncBitSet,
    pub(super) pids_bits: FuncBitSet,
    pub(super) min_pos: u32,
    pub(super) max_pos: u32,
}

#[derive(Clone, Copy)]
enum SiteBucket<'a> {
    Prop(Sym),
    Props(&'a [Sym]),
    PropWithPeers(Sym, &'a [Sym]),
    DynWildcard,
    Unfiltered,
}

#[derive(Default)]
struct RawSiteObserverPostings {
    by_prop: DetHashMap<Sym, Vec<CandInst>>,
    dyn_wildcards: Vec<CandInst>,
    unfiltered: Vec<CandInst>,
}

impl RawSiteObserverPostings {
    #[inline]
    fn push(&mut self, bucket: SiteBucket<'_>, cand: CandInst) {
        match bucket {
            SiteBucket::Prop(s) => self.by_prop.entry(s).or_default().push(cand),
            SiteBucket::Props(syms) => {
                for &s in syms {
                    self.by_prop.entry(s).or_default().push(cand);
                }
            }
            SiteBucket::PropWithPeers(s, peers) => {
                self.by_prop.entry(s).or_default().push(cand);
                for &p in peers {
                    self.by_prop.entry(p).or_default().push(cand);
                }
            }
            SiteBucket::DynWildcard => self.dyn_wildcards.push(cand),
            SiteBucket::Unfiltered => self.unfiltered.push(cand),
        }
    }
}

fn finalize_postings<K: Eq + std::hash::Hash>(
    raw: DetHashMap<K, Vec<CandInst>>,
) -> DetHashMap<K, Box<[CandInst]>> {
    let mut out = DetHashMap::with_capacity_and_hasher(raw.len(), Default::default());
    for (k, mut v) in raw {
        v.sort_unstable();
        v.dedup();
        out.insert(k, v.into_boxed_slice());
    }
    out
}

fn finalize_grouped_postings<K: Eq + std::hash::Hash>(
    raw: DetHashMap<K, Vec<CandInst>>,
) -> DetHashMap<K, PidGroupedPostings> {
    let mut out = DetHashMap::with_capacity_and_hasher(raw.len(), Default::default());
    for (k, v) in raw {
        out.insert(k, PidGroupedPostings::from_vec(v));
    }
    out
}

fn finalize_site_postings(
    raw: DetHashMap<InstId, RawSiteObserverPostings>,
    is_any_index_prop: impl Fn(Sym) -> bool,
) -> DetHashMap<InstId, SiteObserverPostings> {
    let mut out = DetHashMap::with_capacity_and_hasher(raw.len(), Default::default());
    for (site, mut rp) in raw {
        rp.dyn_wildcards.sort_unstable();
        rp.dyn_wildcards.dedup();
        rp.unfiltered.sort_unstable();
        rp.unfiltered.dedup();

        let base_cap = rp.dyn_wildcards.len() + rp.unfiltered.len();
        let mut any_idx_raw: Vec<CandInst> = Vec::with_capacity(base_cap);
        any_idx_raw.extend_from_slice(&rp.dyn_wildcards);
        any_idx_raw.extend_from_slice(&rp.unfiltered);

        let mut all_raw: Vec<CandInst> = Vec::with_capacity(base_cap);
        all_raw.extend_from_slice(&rp.dyn_wildcards);
        all_raw.extend_from_slice(&rp.unfiltered);

        let mut by_prop =
            DetHashMap::with_capacity_and_hasher(rp.by_prop.len(), Default::default());
        for (sym, mut v) in rp.by_prop {
            v.sort_unstable();
            v.dedup();
            all_raw.extend_from_slice(&v);
            if is_any_index_prop(sym) {
                any_idx_raw.extend_from_slice(&v);
            }
            by_prop.insert(sym, PidGroupedPostings::from_vec(v));
        }

        let all_readers = PidGroupedPostings::from_vec(all_raw);
        #[cfg(debug_assertions)]
        let all_iids = {
            let mut iids: Vec<InstId> = all_readers.items.iter().map(|&(_, iid)| iid).collect();
            iids.sort_unstable();
            iids.dedup();
            iids.into_boxed_slice()
        };

        out.insert(
            site,
            SiteObserverPostings {
                by_prop,
                dyn_wildcards: PidGroupedPostings::from_vec(rp.dyn_wildcards),
                any_index_readers: PidGroupedPostings::from_vec(any_idx_raw),
                unfiltered: PidGroupedPostings::from_vec(rp.unfiltered),
                all_readers,
                #[cfg(debug_assertions)]
                all_iids,
            },
        );
    }
    out
}

impl<'m> TaintProblem<'m> {
    fn collect_active_call_targets(
        &self,
        module: &Module,
        call_iid: InstId,
        n_funcs: usize,
        out: &mut Vec<FuncId>,
    ) {
        let is_valid = |v: FuncId| -> bool {
            v.index() < n_funcs
                && Some(v) != self.harness.fid
                && self.active_funcs.get(v.index())
                && self.in_sink_corridor(v)
                && module
                    .func(v)
                    .is_some_and(|cfd| !cfd.is_external && !cfd.blocks.is_empty())
        };
        if !self.reactive.is_specialized_thin_channel_call(call_iid) {
            for &v in self.callgraph.callees_of_call_at(call_iid) {
                if is_valid(v) && !self.peek_suppress_body_for_exclusive_summary(call_iid, v) {
                    out.push(v);
                }
            }
            if let Some(r_cals) = self.require_module_edges.get(&call_iid) {
                for &v in r_cals {
                    if is_valid(v) && !self.peek_suppress_body_for_exclusive_summary(call_iid, v) {
                        out.push(v);
                    }
                }
            }
        }
        if let Some(g_cals) = self.gap_edges.get(&call_iid) {
            for &v in g_cals {
                if is_valid(v) {
                    out.push(v);
                }
            }
        }
        if let Some(s_cals) = self.source_cb_edges.get(&call_iid) {
            for &v in s_cals {
                if is_valid(v) {
                    out.push(v);
                }
            }
        }
    }

    pub(super) fn build_channel_observer_index(&self, module: &Module) -> ChannelObserverIndex {
        let n_funcs = module.functions.len();
        let n_blocks = module.blocks.len();
        let mut reachable_blocks = FuncBitSet::new(n_blocks);
        let mut active_user_funcs: Vec<FuncId> = Vec::new();
        let mut bq: VecDeque<BlockId> = VecDeque::new();

        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == self.harness.fid || fd.is_external || fd.blocks.is_empty() {
                continue;
            }
            if !self.active_funcs.get(fi) {
                continue;
            }
            active_user_funcs.push(fid);
            if let Some(entry_b) = fd.entry()
                && reachable_blocks.set(entry_b.index())
            {
                bq.push_back(entry_b);
            }
            while let Some(b) = bq.pop_front() {
                for sb in block_succs(module, b) {
                    if reachable_blocks.set(sb.index()) {
                        bq.push_back(sb);
                    }
                }
                let has_throw_op = module.block(b).is_some_and(|bb| {
                    bb.insts.iter().any(|&iid| {
                        module
                            .inst(iid)
                            .is_some_and(|i| i.op.effects_in(module).may_throw)
                    })
                });
                if has_throw_op {
                    for tr in &fd.try_regions {
                        if tr.protected.contains(&b) {
                            for ch in &tr.catches {
                                if reachable_blocks.set(ch.handler.index()) {
                                    bq.push_back(ch.handler);
                                }
                            }
                        }
                    }
                }
            }
        }

        // Build `G_user` call adjacency over `active_user_funcs` (excluding `harness.fid`).
        let mut g_user_adj: Vec<Box<[FuncId]>> = vec![Box::new([]); n_funcs];
        for &fid in &active_user_funcs {
            let Some(fd) = module.func(fid) else {
                continue;
            };
            let mut cals: Vec<FuncId> = Vec::new();
            for &b in &fd.blocks {
                if !reachable_blocks.get(b.index()) {
                    continue;
                }
                let Some(bb) = module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    if matches!(
                        module.inst(iid).map(|i| &i.op),
                        Some(Op::Call { .. } | Op::RequireModule { .. })
                    ) {
                        self.collect_active_call_targets(module, iid, n_funcs, &mut cals);
                    }
                }
            }
            cals.sort_unstable();
            cals.dedup();
            g_user_adj[fid.index()] = cals.into_boxed_slice();
        }

        let mut roots: Vec<EntryRoot> = Vec::new();
        let mut root_start_funcs: Vec<Vec<FuncId>> = Vec::new();
        let mut covered_by_harness = FuncBitSet::new(n_funcs);
        let harness_cfg = self.harness.fid.map(|hfid| {
            let hcfg = FuncInstCfg::build(module, hfid, true);
            if let Some(hfd) = module.func(hfid) {
                for &b in &hfd.blocks {
                    let Some(bb) = module.block(b) else {
                        continue;
                    };
                    for &hc in &bb.insts {
                        if !matches!(module.inst(hc).map(|i| &i.op), Some(Op::Call { .. })) {
                            continue;
                        }
                        let h_idx = hcfg.inst_idx(hc).unwrap_or(u32::MAX);
                        let mut hc_cals: Vec<FuncId> = Vec::new();
                        for &v in self.callgraph.callees_of_call_at(hc) {
                            hc_cals.push(v);
                        }
                        if let Some(gs) = self.gap_edges.get(&hc) {
                            hc_cals.extend_from_slice(gs);
                        }
                        if let Some(ss) = self.source_cb_edges.get(&hc) {
                            hc_cals.extend_from_slice(ss);
                        }
                        hc_cals.sort_unstable();
                        hc_cals.dedup();
                        for v in hc_cals {
                            if v.index() < n_funcs
                                && Some(v) != self.harness.fid
                                && self.active_funcs.get(v.index())
                                && self.in_sink_corridor(v)
                                && module
                                    .func(v)
                                    .is_some_and(|cfd| !cfd.is_external && !cfd.blocks.is_empty())
                            {
                                roots.push(EntryRoot::Harness {
                                    h_call: hc,
                                    h_idx,
                                    callee: v,
                                });
                                root_start_funcs.push(vec![v]);
                            }
                        }
                    }
                }
            }
            let mut fq: VecDeque<FuncId> = VecDeque::new();
            for sf_list in &root_start_funcs {
                for &sf in sf_list {
                    if covered_by_harness.set(sf.index()) {
                        fq.push_back(sf);
                    }
                }
            }
            while let Some(u) = fq.pop_front() {
                for &w in g_user_adj[u.index()].iter() {
                    if covered_by_harness.set(w.index()) {
                        fq.push_back(w);
                    }
                }
            }
            hcfg
        });

        let mut user_root_cfgs: DetHashMap<FuncId, FuncInstCfg> = DetHashMap::default();
        let mut is_user_root_func = FuncBitSet::new(n_funcs);
        let n_act = active_user_funcs.len();
        if n_act > 0 {
            let mut func_to_act = vec![u32::MAX; n_funcs];
            for (ai, &f) in active_user_funcs.iter().enumerate() {
                func_to_act[f.index()] = ai as u32;
            }
            let mut dfn = vec![0u32; n_act];
            let mut low = vec![0u32; n_act];
            let mut on_stack = vec![false; n_act];
            let mut scc_of = vec![u32::MAX; n_act];
            let mut sccs: Vec<Vec<FuncId>> = Vec::new();
            let mut t_stack: Vec<usize> = Vec::new();
            let mut w_stack: Vec<(usize, usize)> = Vec::new();
            let mut timer = 0u32;

            for start in 0..n_act {
                if dfn[start] != 0 {
                    continue;
                }
                timer += 1;
                dfn[start] = timer;
                low[start] = timer;
                on_stack[start] = true;
                t_stack.push(start);
                w_stack.push((start, 0));

                while let Some((u, pos)) = w_stack.last_mut() {
                    let u_ai = *u;
                    let u_fid = active_user_funcs[u_ai];
                    let children = &g_user_adj[u_fid.index()];
                    if *pos < children.len() {
                        let w_fid = children[*pos];
                        *pos += 1;
                        let w_ai = func_to_act[w_fid.index()] as usize;
                        if w_ai >= n_act {
                            continue;
                        }
                        if dfn[w_ai] == 0 {
                            timer += 1;
                            dfn[w_ai] = timer;
                            low[w_ai] = timer;
                            on_stack[w_ai] = true;
                            t_stack.push(w_ai);
                            w_stack.push((w_ai, 0));
                        } else if on_stack[w_ai] && dfn[w_ai] < low[u_ai] {
                            low[u_ai] = dfn[w_ai];
                        }
                    } else {
                        let _ = w_stack.pop();
                        if let Some(&(parent, _)) = w_stack.last()
                            && low[u_ai] < low[parent]
                        {
                            low[parent] = low[u_ai];
                        }
                        if low[u_ai] == dfn[u_ai] {
                            let cid = sccs.len() as u32;
                            let mut members = Vec::new();
                            while let Some(popped) = t_stack.pop() {
                                on_stack[popped] = false;
                                scc_of[popped] = cid;
                                members.push(active_user_funcs[popped]);
                                if popped == u_ai {
                                    break;
                                }
                            }
                            members.sort_unstable();
                            sccs.push(members);
                        }
                    }
                }
            }

            let mut scc_has_pred = vec![false; sccs.len()];
            for (u_ai, &u_fid) in active_user_funcs.iter().enumerate() {
                let cu = scc_of[u_ai];
                for &w_fid in g_user_adj[u_fid.index()].iter() {
                    let w_ai = func_to_act[w_fid.index()] as usize;
                    if w_ai < n_act && scc_of[w_ai] != cu {
                        scc_has_pred[scc_of[w_ai] as usize] = true;
                    }
                }
            }
            for (cid, members) in sccs.into_iter().enumerate() {
                if scc_has_pred[cid] || !members.iter().any(|&f| !covered_by_harness.get(f.index()))
                {
                    continue;
                }
                if members.len() == 1 {
                    let rf = members[0];
                    let self_rec = g_user_adj[rf.index()].binary_search(&rf).is_ok();
                    let small_cfg = module
                        .func(rf)
                        .is_some_and(|fd| fd.blocks.len() <= MAX_USER_ROOT_BLOCKS);
                    if !self_rec && small_cfg {
                        let rcfg = FuncInstCfg::build(module, rf, false);
                        roots.push(EntryRoot::UserSelf { root_func: rf });
                        root_start_funcs.push(Vec::new());
                        if let Some(rfd) = module.func(rf) {
                            let mut call_cals: Vec<FuncId> = Vec::new();
                            for &b in &rfd.blocks {
                                if !reachable_blocks.get(b.index()) {
                                    continue;
                                }
                                let Some(bb) = module.block(b) else {
                                    continue;
                                };
                                for &rc in &bb.insts {
                                    if !matches!(
                                        module.inst(rc).map(|i| &i.op),
                                        Some(Op::Call { .. } | Op::RequireModule { .. })
                                    ) {
                                        continue;
                                    }
                                    call_cals.clear();
                                    self.collect_active_call_targets(
                                        module,
                                        rc,
                                        n_funcs,
                                        &mut call_cals,
                                    );
                                    call_cals.sort_unstable();
                                    call_cals.dedup();
                                    if !call_cals.is_empty() {
                                        let r_idx = rcfg.inst_idx(rc).unwrap_or(u32::MAX);
                                        roots.push(EntryRoot::UserCall {
                                            root_func: rf,
                                            r_call: rc,
                                            r_idx,
                                        });
                                        root_start_funcs.push(call_cals.clone());
                                    }
                                }
                            }
                        }
                        let _ = is_user_root_func.set(rf.index());
                        user_root_cfgs.insert(rf, rcfg);
                        continue;
                    }
                }
                roots.push(EntryRoot::Direct);
                root_start_funcs.push(members);
            }
        }

        let mut roots_of_func: Vec<Vec<u32>> = vec![Vec::new(); n_funcs];
        let mut user_call_root_by_inst: DetHashMap<InstId, u32> = DetHashMap::default();
        for (r_idx, root) in roots.iter().enumerate() {
            match *root {
                EntryRoot::UserSelf { root_func } => {
                    roots_of_func[root_func.index()].push(r_idx as u32);
                }
                EntryRoot::UserCall { r_call, .. } => {
                    user_call_root_by_inst.insert(r_call, r_idx as u32);
                }
                EntryRoot::Harness { .. } | EntryRoot::Direct => {}
            }
        }
        let mut fq: VecDeque<FuncId> = VecDeque::new();
        for (r_idx, starts) in root_start_funcs.iter().enumerate() {
            if starts.is_empty() {
                continue;
            }
            let mut vis_func = FuncBitSet::new(n_funcs);
            for &sf in starts {
                if vis_func.set(sf.index()) {
                    fq.push_back(sf);
                }
            }
            while let Some(u) = fq.pop_front() {
                roots_of_func[u.index()].push(r_idx as u32);
                for &w in g_user_adj[u.index()].iter() {
                    if vis_func.set(w.index()) {
                        fq.push_back(w);
                    }
                }
            }
        }

        let mut tainted_user_roots = FuncBitSet::new(roots.len());
        if !user_root_cfgs.is_empty() {
            for (fi, rf_roots) in roots_of_func.iter().enumerate() {
                if self.direct_zero_sources.get(fi) {
                    for &r_idx in rf_roots {
                        let _ = tainted_user_roots.set(r_idx as usize);
                    }
                }
            }
            for &(sf, _) in &self.param_seeds {
                if let Some(rf_roots) = roots_of_func.get(sf.index()) {
                    for &r_idx in rf_roots {
                        let _ = tainted_user_roots.set(r_idx as usize);
                    }
                }
            }
            for &call_iid in self.pending_user_call_insts.borrow().iter() {
                if let Some(&r_idx) = user_call_root_by_inst.get(&call_iid) {
                    let _ = tainted_user_roots.set(r_idx as usize);
                }
            }
        }
        let mut max_func_pos = vec![0u32; n_funcs];
        let mut min_seeded_pos = vec![u32::MAX; n_funcs];
        if self.harness.has_entry_order {
            let mut sq: VecDeque<FuncId> = VecDeque::new();
            for (fi, slot) in min_seeded_pos.iter_mut().enumerate() {
                if self.direct_zero_sources.get(fi) {
                    *slot = 0;
                    sq.push_back(FuncId::new(fi as u32));
                }
            }
            for &(sf, _) in &self.param_seeds {
                if sf.index() < n_funcs && min_seeded_pos[sf.index()] != 0 {
                    min_seeded_pos[sf.index()] = 0;
                    sq.push_back(sf);
                }
            }
            while let Some(curr) = sq.pop_front() {
                for &call_iid in self.callgraph.callers_of(curr) {
                    if let Some(inst) = module.inst(call_iid)
                        && let Some(cf) = self.links.func_of_block(inst.block)
                        && Some(cf) != self.harness.fid
                        && cf.index() < n_funcs
                        && min_seeded_pos[cf.index()] != 0
                    {
                        min_seeded_pos[cf.index()] = 0;
                        sq.push_back(cf);
                    }
                }
                if let Some(gap_callers) = self.rev_gap_callers.get(&curr) {
                    for &cf in gap_callers {
                        if Some(cf) != self.harness.fid
                            && cf.index() < n_funcs
                            && min_seeded_pos[cf.index()] != 0
                        {
                            min_seeded_pos[cf.index()] = 0;
                            sq.push_back(cf);
                        }
                    }
                }
            }
        }
        let root_entry_pos: Box<[u32]> = roots
            .iter()
            .map(|&r| match r {
                EntryRoot::Harness { h_call, .. } => self
                    .harness
                    .entry_call_pos
                    .get(&h_call)
                    .map_or(POST_ENTRY_POS, |&p| p as u32),
                EntryRoot::UserCall { .. } | EntryRoot::UserSelf { .. } | EntryRoot::Direct => {
                    POST_ENTRY_POS
                }
            })
            .collect::<Vec<_>>()
            .into_boxed_slice();
        let mut profile_of_func = vec![u32::MAX; n_funcs];
        let mut profile_interner: DetHashMap<Box<[u32]>, u32> = DetHashMap::default();
        let mut profile_roots: Vec<Box<[u32]>> = Vec::new();
        let mut raw_funcs_of_profile: Vec<Vec<FuncId>> = Vec::new();
        for &fid in &active_user_funcs {
            if self.harness.has_entry_order {
                max_func_pos[fid.index()] = roots_of_func[fid.index()]
                    .iter()
                    .map(|&r_idx| root_entry_pos[r_idx as usize])
                    .max()
                    .unwrap_or(0);
            }
            let r_slice: Box<[u32]> = roots_of_func[fid.index()].clone().into_boxed_slice();
            let pid = if let Some(&existing) = profile_interner.get(&r_slice) {
                existing
            } else {
                let next_id = profile_roots.len() as u32;
                profile_roots.push(r_slice.clone());
                raw_funcs_of_profile.push(Vec::new());
                profile_interner.insert(r_slice, next_id);
                next_id
            };
            profile_of_func[fid.index()] = pid;
            raw_funcs_of_profile[pid as usize].push(fid);
        }
        let funcs_of_profile: Box<[Box<[FuncId]>]> = raw_funcs_of_profile
            .into_iter()
            .map(Vec::into_boxed_slice)
            .collect::<Vec<_>>()
            .into_boxed_slice();

        let num_profiles = profile_roots.len();
        let mut is_user_root_pid = FuncBitSet::new(num_profiles);
        is_user_root_func.for_each_set(|fi| {
            if let Some(&pid) = profile_of_func.get(fi)
                && (pid as usize) < num_profiles
            {
                let _ = is_user_root_pid.set(pid as usize);
            }
        });
        let mut pids_of_root_bits_vec: Vec<FuncBitSet> =
            vec![FuncBitSet::new(num_profiles); roots.len()];
        let mut pid_harness_h_indices_vec: Vec<Box<[u32]>> = Vec::with_capacity(num_profiles);
        let mut pid_user_call_roots: DetHashMap<u32, Box<[u32]>> = DetHashMap::default();
        for (pid_idx, rs) in profile_roots.iter().enumerate() {
            let pid = pid_idx as u32;
            let mut h_indices: Vec<u32> = Vec::new();
            let mut uc_roots: Vec<u32> = Vec::new();
            for &r_idx in rs.iter() {
                let _ = pids_of_root_bits_vec[r_idx as usize].set(pid_idx);
                match roots[r_idx as usize] {
                    EntryRoot::Harness { h_idx, .. } => h_indices.push(h_idx),
                    EntryRoot::UserCall { .. } => uc_roots.push(r_idx),
                    EntryRoot::UserSelf { .. } | EntryRoot::Direct => {}
                }
            }
            h_indices.sort_unstable();
            h_indices.dedup();
            pid_harness_h_indices_vec.push(h_indices.into_boxed_slice());
            if !uc_roots.is_empty() {
                pid_user_call_roots.insert(pid, uc_roots.into_boxed_slice());
            }
        }
        let pids_of_root_bits = pids_of_root_bits_vec.into_boxed_slice();
        let pid_harness_h_indices = pid_harness_h_indices_vec.into_boxed_slice();

        let mut harness_roots: Vec<(u32, InstId, u32, FuncId)> = Vec::new();
        let mut uc_by_func_raw: DetHashMap<FuncId, Vec<(u32, InstId, u32)>> = DetHashMap::default();
        for (r_idx, &root) in roots.iter().enumerate() {
            let ri = r_idx as u32;
            match root {
                EntryRoot::Harness {
                    h_call,
                    h_idx,
                    callee,
                } => harness_roots.push((ri, h_call, h_idx, callee)),
                EntryRoot::UserCall {
                    root_func,
                    r_call,
                    r_idx: cfg_idx,
                } => uc_by_func_raw
                    .entry(root_func)
                    .or_default()
                    .push((ri, r_call, cfg_idx)),
                EntryRoot::UserSelf { .. } | EntryRoot::Direct => {}
            }
        }
        let user_call_roots_of_func: UserCallRootMap = uc_by_func_raw
            .into_iter()
            .map(|(k, v)| (k, v.into_boxed_slice()))
            .collect();

        let is_r2 = matches!(*self.oracle.borrow(), Oracle::Rung2(..));
        if is_r2 {
            self.ensure_heap_site_index();
        }
        let mut raw_global_by_sym: DetHashMap<Sym, Vec<CandInst>> = DetHashMap::default();
        let mut raw_dyn_global: Vec<CandInst> = Vec::new();
        let mut raw_reactive_context: Vec<CandInst> = Vec::new();
        let mut raw_reactive_domain_0: Vec<CandInst> = Vec::new();
        let mut raw_reactive_domain_1: Vec<CandInst> = Vec::new();
        let mut raw_modvar_by_slot: DetHashMap<(ClassId, u32), Vec<CandInst>> =
            DetHashMap::default();
        let mut raw_lexvar_by_slot: DetHashMap<u16, Vec<CandInst>> = DetHashMap::default();
        let mut raw_heap_by_site: DetHashMap<InstId, RawSiteObserverPostings> =
            DetHashMap::default();
        let mut raw_unk_empty_by_prop: DetHashMap<Sym, Vec<CandInst>> = DetHashMap::default();
        let mut raw_unk_empty_dyn_wildcards: Vec<CandInst> = Vec::new();
        let mut raw_unk_empty_unfiltered: Vec<CandInst> = Vec::new();
        let mut raw_unk_empty_any_index: Vec<CandInst> = Vec::new();
        let mut raw_all_unk_empty: Vec<CandInst> = Vec::new();
        let mut raw_unk_esc_by_prop: DetHashMap<Sym, Vec<CandInst>> = DetHashMap::default();
        let mut raw_unk_esc_dyn_wildcards: Vec<CandInst> = Vec::new();
        let mut raw_unk_esc_unfiltered: Vec<CandInst> = Vec::new();
        let mut raw_unk_esc_any_index: Vec<CandInst> = Vec::new();
        let mut raw_all_unk_esc: Vec<CandInst> = Vec::new();
        let mut raw_unk_lex_by_class_slot: DetHashMap<(Option<ClassId>, u16), Vec<CandInst>> =
            DetHashMap::default();
        let mut raw_unk_lex_by_class_any: DetHashMap<Option<ClassId>, Vec<CandInst>> =
            DetHashMap::default();

        let is_any_index_prop = |sym: Sym| -> bool {
            !is_synthetic_slot_sym(sym)
                && module
                    .sym
                    .resolve(sym)
                    .is_none_or(is_any_index_compatible_prop_str)
        };

        let record_operand_sites =
            |val: ValueId, at: CandInst, map: &mut DetHashMap<InstId, RawSiteObserverPostings>| {
                if self.cannot_be_user_heap_site(val) {
                    return;
                }
                if let Some(cached) = self.throw_replay_sites.get(&(at.iid, val)) {
                    for s in cached.iter() {
                        map.entry(s).or_default().unfiltered.push(at);
                    }
                    return;
                }
                let known = self.oracle.borrow().known_sites_at(val, at.iid);
                for s in known.iter() {
                    map.entry(s).or_default().unfiltered.push(at);
                }
                if let Some(fs) = self.fresh_result_site(val) {
                    map.entry(fs).or_default().unfiltered.push(at);
                }
                if let Some(cs) = self.closed_param_sites(val) {
                    for s in cs.iter() {
                        map.entry(s).or_default().unfiltered.push(at);
                    }
                }
            };

        let record_deref_sites = |obj: ValueId,
                                  at: CandInst,
                                  bucket: SiteBucket<'_>,
                                  map: &mut DetHashMap<InstId, RawSiteObserverPostings>|
         -> (bool, bool) {
            let unk_empty = self.heap_may_reach(HeapKey::Unknown, obj, at.iid);
            let obj_info = self.oracle.borrow().site_info_at(obj, at.iid);
            for s in obj_info.sites.iter() {
                map.entry(s).or_default().push(bucket, at);
            }
            if let Some(fs) = self.fresh_result_site(obj) {
                map.entry(fs).or_default().push(bucket, at);
            }
            if let Some(closed) = self.closed_param_sites(obj) {
                for s in closed.iter() {
                    map.entry(s).or_default().push(bucket, at);
                }
            }
            let open_unk = if obj_info.has_unknown {
                let known = self.oracle.borrow().known_sites_at(obj, at.iid);
                for s in known.iter() {
                    map.entry(s).or_default().push(bucket, at);
                }
                !self.cannot_be_user_heap_site(obj)
                    && self.fresh_result_site(obj).is_none()
                    && self.closed_param_sites(obj).is_none()
            } else {
                false
            };
            (unk_empty, open_unk)
        };

        let record_container_elem_sites =
            |container: ValueId,
             at: CandInst,
             may: bool,
             map: &mut DetHashMap<InstId, RawSiteObserverPostings>| {
                if !is_r2 {
                    return;
                }
                let idx_borrow = self.heap_site_index.borrow();
                let Some(idx) = idx_borrow.as_ref() else {
                    return;
                };
                if idx.summary_elem_edges.is_empty() {
                    return;
                }
                let pts = if may {
                    self.oracle.borrow().may_sites_at(container, at.iid)
                } else {
                    self.oracle.borrow().known_sites_at(container, at.iid)
                };
                for cs in pts.iter() {
                    if !idx.summary_elem_edges.contains_key(&cs) {
                        continue;
                    }
                    if let Some(cached) = idx.summary_elem_reach_memo.borrow().get(&cs) {
                        for es in cached.iter() {
                            map.entry(es).or_default().unfiltered.push(at);
                        }
                        continue;
                    }
                    let mut visited: HashSet<InstId> = HashSet::new();
                    let mut queue: VecDeque<InstId> = VecDeque::new();
                    if let Some(init) = idx.summary_elem_edges.get(&cs) {
                        for &s in init.iter() {
                            if s != cs && visited.insert(s) {
                                queue.push_back(s);
                            }
                        }
                    }
                    while let Some(cur) = queue.pop_front() {
                        if let Some(kids) = idx.summary_elem_edges.get(&cur) {
                            for &k in kids.iter() {
                                if k != cs && visited.insert(k) {
                                    queue.push_back(k);
                                }
                            }
                        }
                    }
                    let reach = AllocSiteSet::from_iter(visited);
                    for es in reach.iter() {
                        map.entry(es).or_default().unfiltered.push(at);
                    }
                    idx.summary_elem_reach_memo.borrow_mut().insert(cs, reach);
                }
            };

        for &fid in &active_user_funcs {
            let pid = profile_of_func[fid.index()];
            if pid == u32::MAX || Some(fid) == self.harness.fid {
                continue;
            }
            let mk_cand = |iid: InstId| CandInst {
                pid,
                func: fid,
                iid,
            };
            self.ensure_func_sparse_index(module, fid);
            let (func_cid, func_csite) = {
                let b = self.func_sparse_index.borrow();
                let Some(Some(fidx)) = b.get(fid.index()) else {
                    continue;
                };
                for (&gsym, insts) in &fidx.global_by_sym {
                    raw_global_by_sym.entry(gsym).or_default().extend(
                        insts
                            .iter()
                            .copied()
                            .filter(|&iid| {
                                module
                                    .inst(iid)
                                    .is_some_and(|i| reachable_blocks.get(i.block.index()))
                            })
                            .map(mk_cand),
                    );
                }
                for &iid in fidx.dyn_global_insts.iter() {
                    if module
                        .inst(iid)
                        .is_some_and(|i| reachable_blocks.get(i.block.index()))
                    {
                        raw_dyn_global.push(mk_cand(iid));
                    }
                }
                for &(iid, want) in fidx.reactive_channel_insts.iter() {
                    if !module
                        .inst(iid)
                        .is_some_and(|i| reachable_blocks.get(i.block.index()))
                    {
                        continue;
                    }
                    let c = mk_cand(iid);
                    if is_context_sym(want) {
                        raw_reactive_context.push(c);
                    } else if is_domain_0_sym(want) {
                        raw_reactive_domain_0.push(c);
                    } else if is_domain_1_sym(want) {
                        raw_reactive_domain_1.push(c);
                    }
                }
                for (&slot_key, insts) in &fidx.modvar_by_slot {
                    raw_modvar_by_slot.entry(slot_key).or_default().extend(
                        insts
                            .iter()
                            .copied()
                            .filter(|&iid| {
                                module
                                    .inst(iid)
                                    .is_some_and(|i| reachable_blocks.get(i.block.index()))
                            })
                            .map(mk_cand),
                    );
                }
                for (&lslot, insts) in &fidx.lexvar_by_slot {
                    raw_lexvar_by_slot.entry(lslot).or_default().extend(
                        insts
                            .iter()
                            .copied()
                            .filter(|&iid| {
                                module
                                    .inst(iid)
                                    .is_some_and(|i| reachable_blocks.get(i.block.index()))
                            })
                            .map(mk_cand),
                    );
                }
                (fidx.func_cid, fidx.func_csite)
            };

            let Some(fd) = module.func(fid) else {
                continue;
            };
            for &b in &fd.blocks {
                if !reachable_blocks.get(b.index()) {
                    continue;
                }
                let Some(bb) = module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    let cand = mk_cand(iid);
                    let has_res = inst.result.is_some();
                    match &inst.op {
                        Op::LoadProp { object, name } => {
                            if !has_res || self.is_immutable_builtin_numeric_load(iid) {
                                continue;
                            }
                            let peers = self.reactive.bridged_peers_of(*name);
                            let (unk_empty, open_unk) = record_deref_sites(
                                *object,
                                cand,
                                SiteBucket::PropWithPeers(*name, peers),
                                &mut raw_heap_by_site,
                            );
                            if unk_empty || open_unk {
                                let any_idx = is_any_index_prop(*name)
                                    || peers.iter().any(|&p| is_any_index_prop(p));
                                if unk_empty {
                                    raw_all_unk_empty.push(cand);
                                    raw_unk_empty_by_prop.entry(*name).or_default().push(cand);
                                    for &peer in peers {
                                        raw_unk_empty_by_prop.entry(peer).or_default().push(cand);
                                    }
                                    if any_idx {
                                        raw_unk_empty_any_index.push(cand);
                                    }
                                }
                                if open_unk {
                                    raw_all_unk_esc.push(cand);
                                    raw_unk_esc_by_prop.entry(*name).or_default().push(cand);
                                    for &peer in peers {
                                        raw_unk_esc_by_prop.entry(peer).or_default().push(cand);
                                    }
                                    if any_idx {
                                        raw_unk_esc_any_index.push(cand);
                                    }
                                }
                            }
                            if let Some(syms) = self
                                .reactive
                                .readable_channel_props
                                .get(&(func_cid, func_csite, *name))
                            {
                                for &want in syms {
                                    self.for_each_channel_write_heap_site(want, |ws| {
                                        raw_heap_by_site
                                            .entry(ws)
                                            .or_default()
                                            .unfiltered
                                            .push(cand);
                                    });
                                }
                            }
                        }
                        Op::LoadPropIdx { object, .. } => {
                            if !has_res {
                                continue;
                            }
                            let (unk_empty, open_unk) = record_deref_sites(
                                *object,
                                cand,
                                SiteBucket::DynWildcard,
                                &mut raw_heap_by_site,
                            );
                            if unk_empty {
                                raw_all_unk_empty.push(cand);
                                raw_unk_empty_dyn_wildcards.push(cand);
                            }
                            if open_unk {
                                raw_all_unk_esc.push(cand);
                                raw_unk_esc_dyn_wildcards.push(cand);
                            }
                            record_container_elem_sites(
                                *object,
                                cand,
                                false,
                                &mut raw_heap_by_site,
                            );
                        }
                        Op::LoadPropDyn { object, key } => {
                            if !has_res {
                                continue;
                            }
                            let fk = self.classify_dyn_prop_key_precise(*key);
                            let site_bucket = match fk {
                                FieldKey::Named(k_sym) => SiteBucket::Prop(k_sym),
                                FieldKey::AnyIndex | FieldKey::AnyDynamic => {
                                    SiteBucket::DynWildcard
                                }
                            };
                            let (unk_empty, open_unk) = record_deref_sites(
                                *object,
                                cand,
                                site_bucket,
                                &mut raw_heap_by_site,
                            );
                            if unk_empty {
                                raw_all_unk_empty.push(cand);
                                match fk {
                                    FieldKey::Named(k_sym) => {
                                        raw_unk_empty_by_prop.entry(k_sym).or_default().push(cand);
                                        if is_any_index_prop(k_sym) {
                                            raw_unk_empty_any_index.push(cand);
                                        }
                                    }
                                    FieldKey::AnyIndex | FieldKey::AnyDynamic => {
                                        raw_unk_empty_dyn_wildcards.push(cand);
                                    }
                                }
                            }
                            if open_unk {
                                raw_all_unk_esc.push(cand);
                                match fk {
                                    FieldKey::Named(k_sym) => {
                                        raw_unk_esc_by_prop.entry(k_sym).or_default().push(cand);
                                        if is_any_index_prop(k_sym) {
                                            raw_unk_esc_any_index.push(cand);
                                        }
                                    }
                                    FieldKey::AnyIndex | FieldKey::AnyDynamic => {
                                        raw_unk_esc_dyn_wildcards.push(cand);
                                    }
                                }
                            }
                            if matches!(fk, FieldKey::AnyIndex | FieldKey::AnyDynamic) {
                                record_container_elem_sites(
                                    *object,
                                    cand,
                                    false,
                                    &mut raw_heap_by_site,
                                );
                            }
                        }
                        Op::LoadPrivate { obj, .. } => {
                            if !has_res {
                                continue;
                            }
                            let syms = self.private_fields.syms_at(iid);
                            if !syms.is_empty() {
                                let (unk_empty, open_unk) = record_deref_sites(
                                    *obj,
                                    cand,
                                    SiteBucket::Props(syms),
                                    &mut raw_heap_by_site,
                                );
                                if unk_empty {
                                    raw_all_unk_empty.push(cand);
                                    for &psym in syms {
                                        raw_unk_empty_by_prop.entry(psym).or_default().push(cand);
                                    }
                                }
                                if open_unk {
                                    raw_all_unk_esc.push(cand);
                                    for &psym in syms {
                                        raw_unk_esc_by_prop.entry(psym).or_default().push(cand);
                                    }
                                }
                            }
                        }
                        Op::LoadSuper { key, this_value } => {
                            if !has_res {
                                continue;
                            }
                            let site_bucket = match key {
                                SuperKey::Name(s) => SiteBucket::Prop(*s),
                                SuperKey::Dynamic(_) => SiteBucket::DynWildcard,
                            };
                            let (unk_empty, open_unk) = record_deref_sites(
                                *this_value,
                                cand,
                                site_bucket,
                                &mut raw_heap_by_site,
                            );
                            if unk_empty {
                                raw_all_unk_empty.push(cand);
                                match key {
                                    SuperKey::Name(s) => {
                                        raw_unk_empty_by_prop.entry(*s).or_default().push(cand);
                                        if is_any_index_prop(*s) {
                                            raw_unk_empty_any_index.push(cand);
                                        }
                                    }
                                    SuperKey::Dynamic(_) => {
                                        raw_unk_empty_dyn_wildcards.push(cand);
                                    }
                                }
                            }
                            if open_unk {
                                raw_all_unk_esc.push(cand);
                                match key {
                                    SuperKey::Name(s) => {
                                        raw_unk_esc_by_prop.entry(*s).or_default().push(cand);
                                        if is_any_index_prop(*s) {
                                            raw_unk_esc_any_index.push(cand);
                                        }
                                    }
                                    SuperKey::Dynamic(_) => {
                                        raw_unk_esc_dyn_wildcards.push(cand);
                                    }
                                }
                            }
                            if matches!(key, SuperKey::Dynamic(_)) {
                                record_container_elem_sites(
                                    *this_value,
                                    cand,
                                    false,
                                    &mut raw_heap_by_site,
                                );
                            }
                        }
                        Op::StoreProp { value, .. }
                        | Op::StoreOwnPropName { value, .. }
                        | Op::StorePropIdx { value, .. }
                        | Op::StoreOwnPropIdx { value, .. }
                        | Op::StorePropDyn { value, .. }
                        | Op::StoreOwnPropDyn { value, .. }
                        | Op::StorePrivate { value, .. }
                        | Op::DefinePrivate { value, .. }
                        | Op::StoreSuper { value, .. }
                        | Op::StoreGlobal { value, .. }
                        | Op::StoreGlobalRecord { value, .. }
                        | Op::TryStoreGlobal { value, .. }
                        | Op::StoreModuleVar { value, .. }
                        | Op::PutLexVar { value, .. }
                        | Op::Throw { value } => {
                            record_operand_sites(*value, cand, &mut raw_heap_by_site);
                        }
                        Op::RequireModule { specifier } => {
                            record_operand_sites(*specifier, cand, &mut raw_heap_by_site);
                            if has_res && let Some(efs) = self.require_module_edges.get(&iid) {
                                for &ef in efs {
                                    if let Some(efd) = module.func(ef) {
                                        for &eb in &efd.blocks {
                                            if let Some(ebb) = module.block(eb) {
                                                for &eiid in &ebb.insts {
                                                    if let Some(Op::Return { value: Some(rv) }) =
                                                        module.inst(eiid).map(|i| &i.op)
                                                    {
                                                        let (unk_empty, open_unk) =
                                                            record_deref_sites(
                                                                *rv,
                                                                cand,
                                                                SiteBucket::Unfiltered,
                                                                &mut raw_heap_by_site,
                                                            );
                                                        if unk_empty {
                                                            raw_all_unk_empty.push(cand);
                                                            raw_unk_empty_unfiltered.push(cand);
                                                        }
                                                        if open_unk {
                                                            raw_all_unk_esc.push(cand);
                                                            raw_unk_esc_unfiltered.push(cand);
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        Op::GetLexVar {
                            env, level, slot, ..
                        } => {
                            if !has_res {
                                continue;
                            }
                            let slot_sym = lex_slot_sym(*slot);
                            if !self.explicit_lex_env.has_explicit_ssa() && env.as_value().is_none()
                            {
                                if let Some(env_info) = self.oracle.borrow().lex_env_at(iid, *level)
                                {
                                    if !env_info.has_unknown && !env_info.sites.is_empty() {
                                        for es in env_info.sites.iter() {
                                            raw_heap_by_site
                                                .entry(es)
                                                .or_default()
                                                .push(SiteBucket::Prop(slot_sym), cand);
                                        }
                                    } else {
                                        let static_sites =
                                            self.static_lex_env.explicit_sites_at(iid);
                                        if !static_sites.is_empty() {
                                            for &es in static_sites {
                                                raw_heap_by_site
                                                    .entry(es)
                                                    .or_default()
                                                    .push(SiteBucket::Prop(slot_sym), cand);
                                            }
                                        } else {
                                            let cls_key = if self.links.has_multi_record_esm() {
                                                self.links.func_class(fid)
                                            } else {
                                                None
                                            };
                                            raw_unk_lex_by_class_slot
                                                .entry((cls_key, *slot))
                                                .or_default()
                                                .push(cand);
                                            raw_unk_lex_by_class_any
                                                .entry(cls_key)
                                                .or_default()
                                                .push(cand);
                                        }
                                    }
                                }
                            } else {
                                let resolved = self.resolve_lex_env_sites(iid, *env, *level);
                                for es in resolved.sites.iter() {
                                    raw_heap_by_site
                                        .entry(es)
                                        .or_default()
                                        .push(SiteBucket::Prop(slot_sym), cand);
                                }
                                if resolved.has_unknown {
                                    let cls_key = if self.links.has_multi_record_esm() {
                                        self.links.func_class(fid)
                                    } else {
                                        None
                                    };
                                    raw_unk_lex_by_class_slot
                                        .entry((cls_key, *slot))
                                        .or_default()
                                        .push(cand);
                                    raw_unk_lex_by_class_any
                                        .entry(cls_key)
                                        .or_default()
                                        .push(cand);
                                }
                            }
                        }
                        Op::GetIterator { obj } | Op::CreateObjectWithExcludedKeys { obj, .. }
                            if has_res =>
                        {
                            let (unk_empty, open_unk) = record_deref_sites(
                                *obj,
                                cand,
                                SiteBucket::Unfiltered,
                                &mut raw_heap_by_site,
                            );
                            if unk_empty {
                                raw_all_unk_empty.push(cand);
                                raw_unk_empty_unfiltered.push(cand);
                            }
                            if open_unk {
                                raw_all_unk_esc.push(cand);
                                raw_unk_esc_unfiltered.push(cand);
                            }
                        }
                        Op::ArraySpread { src, .. } | Op::CopyDataProps { src, .. } => {
                            let (unk_empty, open_unk) = record_deref_sites(
                                *src,
                                cand,
                                SiteBucket::Unfiltered,
                                &mut raw_heap_by_site,
                            );
                            if unk_empty {
                                raw_all_unk_empty.push(cand);
                                raw_unk_empty_unfiltered.push(cand);
                            }
                            if open_unk {
                                raw_all_unk_esc.push(cand);
                                raw_unk_esc_unfiltered.push(cand);
                            }
                        }
                        Op::GetUnmappedArgs | Op::CopyRestArgs { .. } if has_res => {
                            raw_heap_by_site
                                .entry(iid)
                                .or_default()
                                .unfiltered
                                .push(cand);
                        }
                        Op::Call {
                            callee, this, args, ..
                        } => {
                            let (flags, spec) = {
                                let b = self.func_sparse_index.borrow();
                                b.get(fid.index())
                                    .and_then(Option::as_deref)
                                    .and_then(|fidx| fidx.call_info.get(&iid))
                                    .map_or((0, CallDirectObsSpec::NONE), |ci| {
                                        (ci.flags, ci.direct_obs)
                                    })
                            };
                            if flags == 0 {
                                continue;
                            }
                            if (flags & CALL_SPREAD) != 0
                                && let Some(&arr) = args.first()
                            {
                                let (unk_empty, open_unk) = record_deref_sites(
                                    arr,
                                    cand,
                                    SiteBucket::Unfiltered,
                                    &mut raw_heap_by_site,
                                );
                                if unk_empty {
                                    raw_all_unk_empty.push(cand);
                                    raw_unk_empty_unfiltered.push(cand);
                                }
                                if open_unk {
                                    raw_all_unk_esc.push(cand);
                                    raw_unk_esc_unfiltered.push(cand);
                                }
                            }
                            if (flags & CALL_REACTIVE) != 0 {
                                if let Some(dw) = self.reactive.declare_watch_at(iid) {
                                    let (unk_empty, open_unk) = record_deref_sites(
                                        dw.recv_this,
                                        cand,
                                        SiteBucket::Unfiltered,
                                        &mut raw_heap_by_site,
                                    );
                                    if unk_empty {
                                        raw_all_unk_empty.push(cand);
                                        raw_unk_empty_unfiltered.push(cand);
                                    }
                                    if open_unk {
                                        raw_all_unk_esc.push(cand);
                                        raw_unk_esc_unfiltered.push(cand);
                                    }
                                    record_operand_sites(dw.prop_arg, cand, &mut raw_heap_by_site);
                                }
                                if let Some(fe) = self.reactive.foreach_update_at(iid) {
                                    let (unk_empty, open_unk) = record_deref_sites(
                                        fe.arr,
                                        cand,
                                        SiteBucket::Unfiltered,
                                        &mut raw_heap_by_site,
                                    );
                                    if unk_empty {
                                        raw_all_unk_empty.push(cand);
                                        raw_unk_empty_dyn_wildcards.push(cand);
                                    }
                                    if open_unk {
                                        raw_all_unk_esc.push(cand);
                                        raw_unk_esc_dyn_wildcards.push(cand);
                                    }
                                    record_container_elem_sites(
                                        fe.arr,
                                        cand,
                                        true,
                                        &mut raw_heap_by_site,
                                    );
                                }
                                if let Some(lf_create) = self.reactive.lazy_create_at(iid)
                                    && !lf_create.unpaired_gen_funcs.is_empty()
                                {
                                    for rs in lf_create.get_data_ret_sites.iter() {
                                        raw_heap_by_site
                                            .entry(rs)
                                            .or_default()
                                            .unfiltered
                                            .push(cand);
                                    }
                                    if lf_create.get_data_funcs.is_empty() {
                                        record_operand_sites(
                                            lf_create.data_source,
                                            cand,
                                            &mut raw_heap_by_site,
                                        );
                                    }
                                }
                                if let Some(own_this) = self.reactive.sdk_super_ctor_this(iid)
                                    && has_res
                                {
                                    record_operand_sites(own_this, cand, &mut raw_heap_by_site);
                                }
                                if let Some((_, init_obj)) = self.reactive.handle_new_init_at(iid) {
                                    record_operand_sites(init_obj, cand, &mut raw_heap_by_site);
                                }
                                if let Some(h_sites) = self.reactive.handle_get_sites_at(iid)
                                    && has_res
                                {
                                    for &hs in h_sites {
                                        raw_heap_by_site
                                            .entry(hs)
                                            .or_default()
                                            .unfiltered
                                            .push(cand);
                                        if let Some(info) = self.reactive.channel_handle_info(hs) {
                                            self.for_each_channel_write_heap_site(
                                                info.channel_sym,
                                                |ws| {
                                                    raw_heap_by_site
                                                        .entry(ws)
                                                        .or_default()
                                                        .unfiltered
                                                        .push(cand);
                                                },
                                            );
                                        }
                                    }
                                }
                                if let Some((_, val_v)) = self.reactive.handle_set_call(iid) {
                                    record_operand_sites(val_v, cand, &mut raw_heap_by_site);
                                }
                                if has_res
                                    && let Some(init_v) = self
                                        .reactive
                                        .wrapper_init_arg(iid)
                                        .or_else(|| {
                                            self.reactive.get_raw_object_calls.get(&iid).copied()
                                        })
                                        .or_else(|| {
                                            self.reactive.wrapper_get_calls.get(&iid).copied()
                                        })
                                {
                                    record_operand_sites(init_v, cand, &mut raw_heap_by_site);
                                }
                                if has_res
                                    && let Some(&rsym) = self.reactive.channel_read_calls.get(&iid)
                                {
                                    self.for_each_channel_write_heap_site(rsym, |ws| {
                                        raw_heap_by_site
                                            .entry(ws)
                                            .or_default()
                                            .unfiltered
                                            .push(cand);
                                    });
                                }
                                if has_res
                                    && let Some(&recv_w) = self.reactive.wrapper_get_calls.get(&iid)
                                {
                                    if let Some(syms) =
                                        self.reactive.readable_wrapper_vals.get(&recv_w)
                                    {
                                        for &want in syms {
                                            self.for_each_channel_write_heap_site(want, |ws| {
                                                raw_heap_by_site
                                                    .entry(ws)
                                                    .or_default()
                                                    .unfiltered
                                                    .push(cand);
                                            });
                                        }
                                    }
                                    if let Some(ValueDef::Inst(liid)) =
                                        module.value(recv_w).map(|v| v.def)
                                        && let Some(Op::LoadProp { name, .. }) =
                                            module.inst(liid).map(|i| &i.op)
                                        && let Some(syms) = self
                                            .reactive
                                            .readable_channel_props
                                            .get(&(func_cid, func_csite, *name))
                                    {
                                        for &want in syms {
                                            self.for_each_channel_write_heap_site(want, |ws| {
                                                raw_heap_by_site
                                                    .entry(ws)
                                                    .or_default()
                                                    .unfiltered
                                                    .push(cand);
                                            });
                                        }
                                    }
                                }
                                if let Some(writes) = self.reactive.channel_write_calls.get(&iid) {
                                    for &(csym, val_v) in writes {
                                        record_operand_sites(val_v, cand, &mut raw_heap_by_site);
                                        if is_context_sym(csym) {
                                            let pv = peel_movs_fast(module, val_v);
                                            if let Some(ValueDef::Inst(liid)) =
                                                module.value(pv).map(|v| v.def)
                                                && let Some(Op::LoadProp { object, .. }) =
                                                    module.inst(liid).map(|i| &i.op)
                                            {
                                                let (unk_empty, open_unk) = record_deref_sites(
                                                    *object,
                                                    cand,
                                                    SiteBucket::Unfiltered,
                                                    &mut raw_heap_by_site,
                                                );
                                                if unk_empty {
                                                    raw_all_unk_empty.push(cand);
                                                    raw_unk_empty_unfiltered.push(cand);
                                                }
                                                if open_unk {
                                                    raw_all_unk_esc.push(cand);
                                                    raw_unk_esc_unfiltered.push(cand);
                                                }
                                            }
                                        }
                                    }
                                }
                                if let Some((_, val_v)) = self.reactive.wrapper_set_call(iid) {
                                    record_operand_sites(val_v, cand, &mut raw_heap_by_site);
                                }
                                if let Some(ps) = self.reactive.param_sync_call(iid) {
                                    record_operand_sites(ps.val, cand, &mut raw_heap_by_site);
                                }
                            }
                            if spec.has_direct_call_obs {
                                if spec.check_callee {
                                    record_operand_sites(*callee, cand, &mut raw_heap_by_site);
                                }
                                if spec.check_base {
                                    if let Some(t) = *this {
                                        record_operand_sites(t, cand, &mut raw_heap_by_site);
                                    }
                                    if let Some(base) = call_base_value(module, inst) {
                                        record_operand_sites(base, cand, &mut raw_heap_by_site);
                                        record_container_elem_sites(
                                            base,
                                            cand,
                                            spec.check_base_container_may,
                                            &mut raw_heap_by_site,
                                        );
                                    }
                                }
                                if spec.uses_any_arg(args.len()) {
                                    for (idx, &a) in args.iter().enumerate() {
                                        if spec.uses_arg(idx) {
                                            record_operand_sites(a, cand, &mut raw_heap_by_site);
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        raw_unk_empty_any_index.extend_from_slice(&raw_unk_empty_dyn_wildcards);
        raw_unk_empty_any_index.extend_from_slice(&raw_unk_empty_unfiltered);
        raw_unk_esc_any_index.extend_from_slice(&raw_unk_esc_dyn_wildcards);
        raw_unk_esc_any_index.extend_from_slice(&raw_unk_esc_unfiltered);

        ChannelObserverIndex {
            #[cfg(debug_assertions)]
            active_funcs_count: active_user_funcs.len(),
            #[cfg(debug_assertions)]
            reachable_blocks,
            roots: roots.into_boxed_slice(),
            root_entry_pos,
            num_profiles,
            profile_of_func: profile_of_func.into_boxed_slice(),
            funcs_of_profile,
            profile_roots: profile_roots.into_boxed_slice(),
            pids_of_root_bits,
            harness_roots: harness_roots.into_boxed_slice(),
            pid_harness_h_indices,
            user_call_roots_of_func,
            pid_user_call_roots,
            is_user_root_func,
            is_user_root_pid,
            max_func_pos: max_func_pos.into_boxed_slice(),
            min_seeded_pos: std::cell::RefCell::new(min_seeded_pos.into_boxed_slice()),
            user_call_root_by_inst,
            tainted_user_roots: std::cell::RefCell::new(tainted_user_roots),
            tainted_uc_epoch: std::cell::Cell::new(0),
            pid_pub_scope_memo: std::cell::RefCell::new(vec![(u32::MAX, None); num_profiles]),
            all_pids_bits: FuncBitSet::new_all_set(num_profiles),
            pid_subset_scratch: std::cell::RefCell::new(FuncBitSet::new(num_profiles)),
            cand_uc_memo: std::cell::RefCell::new(DetHashMap::default()),
            reopened_unbalanced: std::cell::RefCell::new(Vec::new()),
            reopened_bits: std::cell::RefCell::new(FuncBitSet::new(n_funcs)),
            overflow_case3_pubs: std::cell::RefCell::new(Vec::new()),
            overflow_case3_by_key: std::cell::RefCell::new(DetHashMap::default()),
            harness_cfg,
            user_root_cfgs,
            g_user_adj: g_user_adj.into_boxed_slice(),
            downward_memo: std::cell::RefCell::new(DetHashMap::default()),
            downward_pids_bits_memo: std::cell::RefCell::new(DetHashMap::default()),
            fact_delivery: std::cell::RefCell::new(DetHashMap::default()),
            sticky_bases: std::cell::RefCell::new(DetHashSet::default()),
            sticky_delivery: std::cell::RefCell::new(DetHashMap::default()),
            enter_roots_by_site: std::cell::RefCell::new(DetHashMap::default()),
            enter_roots_by_env_site: std::cell::RefCell::new(DetHashMap::default()),
            enter_roots_by_global: std::cell::RefCell::new(DetHashMap::default()),
            enter_roots_by_modvar: std::cell::RefCell::new(DetHashMap::default()),
            pid_reach3c_memo: std::cell::RefCell::new(DetHashMap::default()),
            case3_base_pids_memo: std::cell::RefCell::new(DetHashMap::default()),
            allowed_slice_by_id: std::cell::RefCell::new(Vec::new()),
            allowed_id_by_slice: std::cell::RefCell::new(DetHashMap::default()),
            allowed_id_by_site: std::cell::RefCell::new(DetHashMap::default()),
            allowed_id_by_env_site: std::cell::RefCell::new(DetHashMap::default()),
            allowed_id_by_global: std::cell::RefCell::new(DetHashMap::default()),
            allowed_id_by_modvar: std::cell::RefCell::new(DetHashMap::default()),
            proj_root_batches: std::cell::RefCell::new(Vec::new()),
            batch_id_by_roots: std::cell::RefCell::new(DetHashMap::default()),
            batch_3c_memo: std::cell::RefCell::new(DetHashMap::default()),
            batch_hpub_memo: std::cell::RefCell::new(DetHashMap::default()),
            proj_emitted_scopes: std::cell::RefCell::new(DetHashSet::default()),
            proj_emitted_roots: std::cell::RefCell::new(DetHashMap::default()),
            global_by_sym: finalize_grouped_postings(raw_global_by_sym),
            dyn_global_insts: PidGroupedPostings::from_vec(raw_dyn_global),
            reactive_context_insts: PidGroupedPostings::from_vec(raw_reactive_context),
            reactive_domain_0_insts: PidGroupedPostings::from_vec(raw_reactive_domain_0),
            reactive_domain_1_insts: PidGroupedPostings::from_vec(raw_reactive_domain_1),
            modvar_by_slot: finalize_grouped_postings(raw_modvar_by_slot),
            lexvar_by_slot: finalize_grouped_postings(raw_lexvar_by_slot),
            heap_by_site: finalize_site_postings(raw_heap_by_site, is_any_index_prop),
            unknown_empty_by_prop: finalize_grouped_postings(raw_unk_empty_by_prop),
            unknown_empty_dyn_wildcards: PidGroupedPostings::from_vec(raw_unk_empty_dyn_wildcards),
            unknown_empty_unfiltered: PidGroupedPostings::from_vec(raw_unk_empty_unfiltered),
            unknown_empty_any_index_readers: PidGroupedPostings::from_vec(raw_unk_empty_any_index),
            all_unknown_empty_readers: PidGroupedPostings::from_vec(raw_all_unk_empty),
            unknown_escaped_by_prop: finalize_grouped_postings(raw_unk_esc_by_prop),
            unknown_escaped_dyn_wildcards: PidGroupedPostings::from_vec(raw_unk_esc_dyn_wildcards),
            unknown_escaped_unfiltered: PidGroupedPostings::from_vec(raw_unk_esc_unfiltered),
            unknown_escaped_any_index_readers: PidGroupedPostings::from_vec(raw_unk_esc_any_index),
            all_unknown_escaped_readers: PidGroupedPostings::from_vec(raw_all_unk_esc),
            unknown_lex_env_by_class_slot: finalize_postings(raw_unk_lex_by_class_slot),
            unknown_lex_env_by_class_any: finalize_postings(raw_unk_lex_by_class_any),
        }
    }

    pub(super) fn note_tainted_call_entry(&self, call: InstId) {
        if !self.pending_user_call_insts.borrow_mut().insert(call) {
            return;
        }
        if let Some(idx) = self.channel_observer_index.borrow().as_ref()
            && let Some(&r_idx) = idx.user_call_root_by_inst.get(&call)
        {
            let newly_set = idx.tainted_user_roots.borrow_mut().set(r_idx as usize);
            if newly_set {
                idx.bump_tainted_uc_epoch();
                idx.mark_reopened_for_user_root(r_idx);
            }
        }
    }

    pub(super) fn propagate_seeded_reader_order(
        &self,
        module: &Module,
        idx: &ChannelObserverIndex,
        mut entry_seeded_new: Vec<(FuncId, u32)>,
        cand_uc: Option<&CandUcSet>,
        user_seeded_readers: Vec<FuncId>,
        already_obs_uc_pids: &[u32],
    ) {
        if !entry_seeded_new.is_empty() {
            entry_seeded_new.sort_unstable_by_key(|&(rf, pos)| (pos, rf));
            let mut q: VecDeque<(FuncId, u32)> = VecDeque::new();
            let mut min_pos = idx.min_seeded_pos.borrow_mut();
            for (rf, eff_pos) in entry_seeded_new {
                if let Some(slot) = min_pos.get_mut(rf.index())
                    && eff_pos < *slot
                {
                    *slot = eff_pos;
                    idx.mark_reopened_func(rf);
                    q.push_back((rf, eff_pos));
                }
            }
            while let Some((curr, curr_pos)) = q.pop_front() {
                if min_pos.get(curr.index()).is_some_and(|&s| s < curr_pos) {
                    continue;
                }
                for &call_iid in self.callgraph.callers_of(curr) {
                    if let Some(inst) = module.inst(call_iid)
                        && let Some(cf) = self.links.func_of_block(inst.block)
                        && Some(cf) != self.harness.fid
                        && let Some(slot) = min_pos.get_mut(cf.index())
                        && curr_pos < *slot
                    {
                        *slot = curr_pos;
                        idx.mark_reopened_func(cf);
                        q.push_back((cf, curr_pos));
                    }
                }
                if let Some(gap_callers) = self.rev_gap_callers.get(&curr) {
                    for &cf in gap_callers {
                        if Some(cf) != self.harness.fid
                            && let Some(slot) = min_pos.get_mut(cf.index())
                            && curr_pos < *slot
                        {
                            *slot = curr_pos;
                            idx.mark_reopened_func(cf);
                            q.push_back((cf, curr_pos));
                        }
                    }
                }
            }
        }

        if let Some(c_uc) = cand_uc
            && c_uc.count > 0
            && (!user_seeded_readers.is_empty() || !already_obs_uc_pids.is_empty())
        {
            let mut newly_tainted: Vec<u32> = Vec::new();
            {
                let mut tainted = idx.tainted_user_roots.borrow_mut();
                let mut rem = c_uc.count;
                let mut mark_pid_uc = |rpid: u32| -> bool {
                    let Some(uc_roots) = idx.pid_user_call_roots.get(&rpid) else {
                        return false;
                    };
                    for &r2 in uc_roots.iter() {
                        if !tainted.get(r2 as usize) && c_uc.bits.get(r2 as usize) {
                            let _ = tainted.set(r2 as usize);
                            newly_tainted.push(r2);
                            rem = rem.saturating_sub(1);
                            if rem == 0 {
                                return true;
                            }
                        }
                    }
                    false
                };
                let mut done = false;
                for rf in user_seeded_readers {
                    if let Some(&rpid) = idx.profile_of_func.get(rf.index())
                        && mark_pid_uc(rpid)
                    {
                        done = true;
                        break;
                    }
                }
                if !done {
                    for &rpid in already_obs_uc_pids {
                        if mark_pid_uc(rpid) {
                            break;
                        }
                    }
                }
            }
            if !newly_tainted.is_empty() {
                idx.bump_tainted_uc_epoch();
                for r2 in newly_tainted {
                    idx.mark_reopened_for_user_root(r2);
                }
            }
        }
    }

    pub(super) fn fact_allowed_enter_roots_id(
        &self,
        idx: &ChannelObserverIndex,
        tf: &TaintFact,
    ) -> u32 {
        match &tf.base {
            TaintBase::Heap(HeapKey::Site { site, .. }) => {
                if self.is_env_alloc_site(*site) {
                    let key = (*site, extract_lex_slot(tf));
                    if let Some(&id) = idx.allowed_id_by_env_site.borrow().get(&key) {
                        return id;
                    }
                    let slice = self.idx_allowed_enter_harness_roots(idx, tf);
                    let id = idx.intern_allowed_enter_roots(slice);
                    idx.allowed_id_by_env_site.borrow_mut().insert(key, id);
                    id
                } else {
                    if let Some(&id) = idx.allowed_id_by_site.borrow().get(site) {
                        return id;
                    }
                    let slice = self.idx_allowed_enter_harness_roots(idx, tf);
                    let id = idx.intern_allowed_enter_roots(slice);
                    idx.allowed_id_by_site.borrow_mut().insert(*site, id);
                    id
                }
            }
            TaintBase::Global(sym) => {
                if let Some(&id) = idx.allowed_id_by_global.borrow().get(sym) {
                    return id;
                }
                let slice = self.idx_allowed_enter_harness_roots(idx, tf);
                let id = idx.intern_allowed_enter_roots(slice);
                idx.allowed_id_by_global.borrow_mut().insert(*sym, id);
                id
            }
            TaintBase::ModuleVar(cid, slot) => {
                let key = (*cid, *slot);
                if let Some(&id) = idx.allowed_id_by_modvar.borrow().get(&key) {
                    return id;
                }
                let slice = self.idx_allowed_enter_harness_roots(idx, tf);
                let id = idx.intern_allowed_enter_roots(slice);
                idx.allowed_id_by_modvar.borrow_mut().insert(key, id);
                id
            }
            TaintBase::LexVar(_, _) | TaintBase::Heap(HeapKey::Unknown) | TaintBase::Local(_) => {
                let slice = self.idx_allowed_enter_harness_roots(idx, tf);
                idx.intern_allowed_enter_roots(slice)
            }
        }
    }

    pub(super) fn resolve_hpub_proj_batch(
        &self,
        idx: &ChannelObserverIndex,
        hcfg: &FuncInstCfg,
        hc_pub: InstId,
        allowed_id: u32,
        owner_opt: Option<FuncId>,
        n_funcs: usize,
    ) -> Option<u32> {
        let key = (hc_pub, allowed_id, owner_opt);
        if let Some(&cached) = idx.batch_hpub_memo.borrow().get(&key) {
            return cached;
        }
        let hc_pub_idx = hcfg.inst_idx(hc_pub);
        let allowed_slice = idx.allowed_slice(allowed_id);
        let owner_down = owner_opt.map(|o| (o, idx.downward_pids_bits_of(o, n_funcs)));
        let mut roots_vec: Vec<u32> = Vec::new();
        for &(r2, h_idx) in allowed_slice.iter() {
            let reaches_h = hc_pub_idx == Some(h_idx)
                || hc_pub_idx.is_none_or(|i1| hcfg.inst_reaches_idx(i1, h_idx));
            if reaches_h && idx.root_reaches_owner(r2, owner_down.as_ref(), n_funcs) {
                roots_vec.push(r2);
            }
        }
        let built = idx.intern_proj_root_batch(roots_vec, &self.harness.entry_call_pos);
        idx.batch_hpub_memo.borrow_mut().insert(key, built);
        built
    }

    pub(super) fn resolve_3c_proj_batch(
        &self,
        idx: &ChannelObserverIndex,
        hcfg: &FuncInstCfg,
        allowed_id: u32,
        non_root_pub_pid: u32,
        owner_opt: Option<FuncId>,
        n_funcs: usize,
    ) -> Option<u32> {
        let key = (allowed_id, non_root_pub_pid, owner_opt);
        if let Some(&cached) = idx.batch_3c_memo.borrow().get(&key) {
            return cached;
        }
        let built = idx.pid_reach3c(hcfg, non_root_pub_pid).and_then(|reach3c| {
            let allowed_slice = idx.allowed_slice(allowed_id);
            let owner_down = owner_opt.map(|o| (o, idx.downward_pids_bits_of(o, n_funcs)));
            let mut roots_vec: Vec<u32> = Vec::new();
            for &(r2, hi2) in allowed_slice.iter() {
                if reach3c.reaches_idx(hi2, hcfg)
                    && idx.root_reaches_owner(r2, owner_down.as_ref(), n_funcs)
                {
                    roots_vec.push(r2);
                }
            }
            idx.intern_proj_root_batch(roots_vec, &self.harness.entry_call_pos)
        });
        idx.batch_3c_memo.borrow_mut().insert(key, built);
        built
    }
}

impl ChannelObserverIndex {
    #[inline]
    pub(super) fn mark_reopened_func(&self, fid: FuncId) {
        if self.reopened_bits.borrow_mut().set(fid.index()) {
            self.reopened_unbalanced.borrow_mut().push(fid);
        }
    }

    pub(super) fn mark_reopened_for_user_root(&self, r_idx: u32) {
        if let Some(&EntryRoot::UserCall { root_func, .. }) = self.roots.get(r_idx as usize) {
            self.mark_reopened_func(root_func);
        }
        if let Some(pid_bits) = self.pids_of_root_bits.get(r_idx as usize) {
            pid_bits.for_each_set(|pid| {
                if let Some(funcs) = self.funcs_of_profile.get(pid) {
                    for &f in funcs.iter() {
                        self.mark_reopened_func(f);
                    }
                }
            });
        }
    }

    pub(super) fn drain_reopened_unbalanced(&self, out: &mut Vec<FuncId>) {
        let mut list = self.reopened_unbalanced.borrow_mut();
        if list.is_empty() {
            return;
        }
        *self.reopened_bits.borrow_mut() = FuncBitSet::new(self.profile_of_func.len());
        list.sort_unstable();
        list.dedup();
        out.append(&mut list);
    }

    pub(super) fn intern_overflow_case3_pub(
        &self,
        pid: u32,
        req_cid: Option<ClassId>,
        active_cnt: u32,
        is_proj_case3_base: bool,
    ) -> Option<u32> {
        let key = (pid, req_cid, active_cnt, is_proj_case3_base);
        if let Some(&id) = self.overflow_case3_by_key.borrow().get(&key) {
            return Some(OVERFLOW_CASE3_PUB_TAG | id);
        }
        let mut vec = self.overflow_case3_pubs.borrow_mut();
        let id = vec.len() as u32;
        if id > HARNESS_ROOT_MASK {
            return None;
        }
        vec.push((pid, req_cid, is_proj_case3_base));
        self.overflow_case3_by_key.borrow_mut().insert(key, id);
        Some(OVERFLOW_CASE3_PUB_TAG | id)
    }

    #[inline]
    pub(super) fn decode_scope_key(&self, scope_key: u32) -> Option<DecodedScopeKey> {
        match scope_key & 0xF000_0000 {
            HARNESS_ROOT_ENTER_TAG => Some(DecodedScopeKey::HarnessRootEnter {
                enter_root_idx: scope_key & HARNESS_ROOT_MASK,
            }),
            ACTIVE_USER_CALL_ROOT_TAG => Some(DecodedScopeKey::ActiveUserCallRoot {
                uc_root_idx: scope_key & HARNESS_ROOT_MASK,
            }),
            PROJ_CASE3_BASE_TAG => Some(DecodedScopeKey::ProjCase3Base {
                pub_pid: (scope_key & 0x0FFF_FFFF) >> 8,
            }),
            PROJ_ROOT_BATCH_TAG => Some(DecodedScopeKey::ProjRootBatch {
                batch_id: (scope_key & 0x0FFF_FFFF) as usize,
            }),
            OVERFLOW_CASE3_PUB_TAG => {
                let id = (scope_key & HARNESS_ROOT_MASK) as usize;
                let &(pub_pid, req_cid, is_proj_case3_base) =
                    self.overflow_case3_pubs.borrow().get(id)?;
                if is_proj_case3_base {
                    Some(DecodedScopeKey::ProjCase3Base { pub_pid })
                } else {
                    Some(DecodedScopeKey::Case3Profile { pub_pid, req_cid })
                }
            }
            HARNESS_PUB_TAG => Some(DecodedScopeKey::HarnessPub {
                hc_pub: InstId::new(scope_key & PUB_INST_MASK),
            }),
            LEX_CLASS_PUB_TAG => Some(DecodedScopeKey::Case3Profile {
                pub_pid: (scope_key & 0x0FFF_FFFF) >> 14,
                req_cid: Some(ClassId::new(scope_key & 0x3FFF)),
            }),
            USER_ROOT_PUB_TAG => Some(DecodedScopeKey::UserRootPub {
                pub_iid: InstId::new(scope_key & PUB_INST_MASK),
            }),
            DYNAMIC_USER_CALL_PUB_TAG => Some(DecodedScopeKey::Case3Profile {
                pub_pid: (scope_key & 0x0FFF_FFFF) >> 8,
                req_cid: None,
            }),
            0x0000_0000 => Some(DecodedScopeKey::Case3Profile {
                pub_pid: scope_key,
                req_cid: None,
            }),
            _ => None,
        }
    }

    #[inline]
    pub(super) fn batch_eff_pos_for_pid(&self, batch_id: usize, rpid: u32) -> u32 {
        let batches = self.proj_root_batches.borrow();
        let Some(batch) = batches.get(batch_id) else {
            return POST_ENTRY_POS;
        };
        if batch.min_pos == batch.max_pos {
            return batch.min_pos;
        }
        let Some(rs) = self.profile_roots.get(rpid as usize) else {
            return batch.min_pos;
        };
        if rs.is_empty() {
            return batch.min_pos;
        }
        rs.iter()
            .filter(|&&r| batch.root_bits.get(r as usize))
            .map(|&r| self.root_entry_pos[r as usize])
            .min()
            .unwrap_or(batch.min_pos)
    }

    #[inline]
    pub(super) fn is_root_active(&self, r_idx: u32) -> bool {
        match self.roots.get(r_idx as usize).copied() {
            Some(EntryRoot::UserCall { .. }) => {
                self.tainted_user_roots.borrow().get(r_idx as usize)
            }
            Some(EntryRoot::Harness { .. } | EntryRoot::UserSelf { .. } | EntryRoot::Direct) => {
                true
            }
            None => false,
        }
    }

    #[inline]
    pub(super) fn is_user_call_inst_active(&self, call_iid: InstId) -> bool {
        self.user_call_root_by_inst
            .get(&call_iid)
            .is_some_and(|&r_idx| self.tainted_user_roots.borrow().get(r_idx as usize))
    }

    pub(super) fn func_in_downward_cone(
        &self,
        owner: FuncId,
        target: FuncId,
        n_funcs: usize,
    ) -> bool {
        if owner == target {
            return true;
        }
        if let Some(bs) = self.downward_memo.borrow().get(&owner) {
            return bs.get(target.index());
        }
        let mut vis = FuncBitSet::new(n_funcs);
        let mut q: VecDeque<FuncId> = VecDeque::new();
        if owner.index() < n_funcs && vis.set(owner.index()) {
            q.push_back(owner);
        }
        while let Some(u) = q.pop_front() {
            if let Some(cals) = self.g_user_adj.get(u.index()) {
                for &w in cals.iter() {
                    if vis.set(w.index()) {
                        q.push_back(w);
                    }
                }
            }
        }
        let hit = vis.get(target.index());
        self.downward_memo.borrow_mut().insert(owner, vis);
        hit
    }

    pub(super) fn downward_pids_bits_of(
        &self,
        owner: FuncId,
        n_funcs: usize,
    ) -> std::rc::Rc<FuncBitSet> {
        if let Some(rc) = self.downward_pids_bits_memo.borrow().get(&owner) {
            return std::rc::Rc::clone(rc);
        }
        let mut vis = FuncBitSet::new(n_funcs);
        let mut q: VecDeque<FuncId> = VecDeque::new();
        let mut pids = FuncBitSet::new(self.num_profiles);
        if owner.index() < n_funcs && vis.set(owner.index()) {
            q.push_back(owner);
        }
        while let Some(u) = q.pop_front() {
            if let Some(&p) = self.profile_of_func.get(u.index())
                && (p as usize) < self.num_profiles
            {
                let _ = pids.set(p as usize);
            }
            if let Some(cals) = self.g_user_adj.get(u.index()) {
                for &w in cals.iter() {
                    if vis.set(w.index()) {
                        q.push_back(w);
                    }
                }
            }
        }
        let rc = std::rc::Rc::new(pids);
        self.downward_memo.borrow_mut().entry(owner).or_insert(vis);
        self.downward_pids_bits_memo
            .borrow_mut()
            .insert(owner, std::rc::Rc::clone(&rc));
        rc
    }

    #[inline]
    pub(super) fn is_proj_scope_emitted(&self, key: &ProjKey, scope: u32) -> bool {
        self.proj_emitted_scopes
            .borrow()
            .contains(&(key.clone(), scope))
    }

    #[inline]
    pub(super) fn mark_proj_scope(&self, key: ProjKey, scope: u32) -> bool {
        self.proj_emitted_scopes.borrow_mut().insert((key, scope))
    }

    #[inline]
    pub(super) fn is_proj_root_emitted(&self, key: &ProjKey, r_idx: u32) -> bool {
        self.proj_emitted_roots
            .borrow()
            .get(key)
            .is_some_and(|bs| bs.get(r_idx as usize))
    }

    #[inline]
    pub(super) fn mark_proj_root(&self, key: &ProjKey, r_idx: u32) -> bool {
        let mut map = self.proj_emitted_roots.borrow_mut();
        if let Some(bs) = map.get_mut(key) {
            return bs.set(r_idx as usize);
        }
        let mut bs = FuncBitSet::new(self.roots.len());
        let added = bs.set(r_idx as usize);
        map.insert(key.clone(), bs);
        added
    }

    #[inline]
    pub(super) fn root_reaches_owner(
        &self,
        r_idx: u32,
        owner_down: Option<&(FuncId, std::rc::Rc<FuncBitSet>)>,
        n_funcs: usize,
    ) -> bool {
        let Some(&(owner, ref down_pids)) = owner_down else {
            return true;
        };
        self.pids_of_root_bits
            .get(r_idx as usize)
            .is_some_and(|rb| down_pids.intersects(rb))
            || matches!(
                self.roots.get(r_idx as usize),
                Some(&EntryRoot::UserCall { root_func, .. })
                    if root_func == owner || self.func_in_downward_cone(owner, root_func, n_funcs)
            )
    }

    pub(super) fn intern_allowed_enter_roots(&self, slice: EnterRootsSlice) -> u32 {
        if let Some(&id) = self.allowed_id_by_slice.borrow().get(slice.as_ref()) {
            return id;
        }
        let mut by_id = self.allowed_slice_by_id.borrow_mut();
        let id = by_id.len() as u32;
        let key: Box<[(u32, u32)]> = Box::from(slice.as_ref());
        by_id.push(slice);
        self.allowed_id_by_slice.borrow_mut().insert(key, id);
        id
    }

    #[inline]
    pub(super) fn allowed_slice(&self, allowed_id: u32) -> EnterRootsSlice {
        self.allowed_slice_by_id
            .borrow()
            .get(allowed_id as usize)
            .cloned()
            .unwrap_or_else(|| std::rc::Rc::from([]))
    }

    pub(super) fn intern_proj_root_batch(
        &self,
        mut roots: Vec<u32>,
        entry_call_pos: &std::collections::HashMap<InstId, usize>,
    ) -> Option<u32> {
        if roots.is_empty() {
            return None;
        }
        roots.sort_unstable();
        roots.dedup();
        if let Some(&id) = self.batch_id_by_roots.borrow().get(roots.as_slice()) {
            return Some(id);
        }
        let mut root_bits = FuncBitSet::new(self.roots.len());
        let mut pids_bits = FuncBitSet::new(self.num_profiles);
        let mut min_pos = POST_ENTRY_POS;
        let mut max_pos = 0u32;
        for &r2 in &roots {
            let _ = root_bits.set(r2 as usize);
            if let Some(rb) = self.pids_of_root_bits.get(r2 as usize) {
                pids_bits.or_with(rb);
            }
            let r_pos = match self.roots.get(r2 as usize).copied() {
                Some(EntryRoot::Harness { h_call, .. }) => entry_call_pos
                    .get(&h_call)
                    .map_or(POST_ENTRY_POS, |&p| p as u32),
                Some(
                    EntryRoot::UserCall { .. } | EntryRoot::UserSelf { .. } | EntryRoot::Direct,
                )
                | None => POST_ENTRY_POS,
            };
            if r_pos < min_pos {
                min_pos = r_pos;
            }
            if r_pos > max_pos {
                max_pos = r_pos;
            }
        }
        let mut batches = self.proj_root_batches.borrow_mut();
        let id = batches.len() as u32;
        batches.push(ProjRootBatch {
            root_bits,
            pids_bits,
            min_pos,
            max_pos,
        });
        self.batch_id_by_roots
            .borrow_mut()
            .insert(roots.into_boxed_slice(), id);
        Some(id)
    }

    #[inline]
    pub(super) fn or_batch_pids_into(&self, batch_id: usize, dst: &mut FuncBitSet) {
        if let Some(batch) = self.proj_root_batches.borrow().get(batch_id) {
            dst.or_with(&batch.pids_bits);
        }
    }

    #[inline]
    pub(super) fn batch_contains_any_root(&self, batch_id: usize, read_roots: &[u32]) -> bool {
        let batches = self.proj_root_batches.borrow();
        let Some(batch) = batches.get(batch_id) else {
            return false;
        };
        read_roots.iter().any(|&r| batch.root_bits.get(r as usize))
    }

    #[inline]
    pub(super) fn batch_min_pos(&self, batch_id: usize) -> u32 {
        self.proj_root_batches
            .borrow()
            .get(batch_id)
            .map_or(POST_ENTRY_POS, |b| b.min_pos)
    }

    #[inline]
    pub(super) fn batch_pids_bits(&self, batch_id: usize) -> FuncBitSet {
        self.proj_root_batches.borrow().get(batch_id).map_or_else(
            || FuncBitSet::new(self.num_profiles),
            |b| b.pids_bits.clone(),
        )
    }

    #[inline]
    pub(super) fn case3_proj_scope_for_pid(
        &self,
        non_root_pub_pid: u32,
        has_user_roots: bool,
    ) -> Option<u32> {
        let (active_cnt, uc_overflow) =
            if let Some(uc_roots) = self.pid_user_call_roots.get(&non_root_pub_pid) {
                let cnt = if !has_user_roots {
                    0
                } else {
                    let tainted = self.tainted_user_roots.borrow();
                    uc_roots
                        .iter()
                        .filter(|&&ri| tainted.get(ri as usize))
                        .count() as u32
                };
                (cnt, uc_roots.len() > 255)
            } else {
                (0, false)
            };
        if non_root_pub_pid >= (1 << 20) || uc_overflow {
            return self.intern_overflow_case3_pub(non_root_pub_pid, None, active_cnt, true);
        }
        Some(PROJ_CASE3_BASE_TAG | (non_root_pub_pid << 8) | active_cnt)
    }

    #[inline]
    pub(super) fn case3_base_reaches_owner(
        &self,
        base_pids: &FuncBitSet,
        owner: FuncId,
        down_pids: &FuncBitSet,
    ) -> bool {
        base_pids.intersects(down_pids)
            || self
                .profile_of_func
                .get(owner.index())
                .is_some_and(|&op| (op as usize) < self.num_profiles && base_pids.get(op as usize))
    }

    pub(super) fn pid_reach3c(
        &self,
        hcfg: &FuncInstCfg,
        pid: u32,
    ) -> Option<std::rc::Rc<MultiSourceCfgReach>> {
        if let Some(cached) = self.pid_reach3c_memo.borrow().get(&pid) {
            return cached.clone();
        }
        let built = self
            .pid_harness_h_indices
            .get(pid as usize)
            .filter(|s| !s.is_empty())
            .map(|s| std::rc::Rc::new(hcfg.build_multi_reach(s)));
        self.pid_reach3c_memo
            .borrow_mut()
            .insert(pid, built.clone());
        built
    }

    pub(super) fn case3_base_pids(&self, non_root_pub_pid: u32) -> Option<std::rc::Rc<FuncBitSet>> {
        let pub_roots = self.profile_roots.get(non_root_pub_pid as usize)?;
        let has_user_roots = !self.user_root_cfgs.is_empty();
        let active_cnt: u32 = if has_user_roots
            && let Some(uc_roots) = self.pid_user_call_roots.get(&non_root_pub_pid)
        {
            let tainted = self.tainted_user_roots.borrow();
            uc_roots
                .iter()
                .filter(|&&ri| tainted.get(ri as usize))
                .count() as u32
        } else {
            0
        };
        let memo_key = (non_root_pub_pid, active_cnt);
        if let Some(rc) = self.case3_base_pids_memo.borrow().get(&memo_key) {
            return Some(std::rc::Rc::clone(rc));
        }
        let mut pids = FuncBitSet::new(self.num_profiles);
        let mut marked_roots = FuncBitSet::new(self.roots.len());
        for &r1 in pub_roots.iter() {
            if (!has_user_roots || self.is_root_active(r1))
                && marked_roots.set(r1 as usize)
                && let Some(rb) = self.pids_of_root_bits.get(r1 as usize)
            {
                pids.or_with(rb);
            }
        }
        if let Some(uc_roots) = self.pid_user_call_roots.get(&non_root_pub_pid) {
            for &r1 in uc_roots.iter() {
                if self.is_root_active(r1)
                    && let EntryRoot::UserCall {
                        root_func: rf1,
                        r_idx: ri1,
                        ..
                    } = self.roots[r1 as usize]
                {
                    if let Some(&rf_pid) = self.profile_of_func.get(rf1.index())
                        && (rf_pid as usize) < self.num_profiles
                    {
                        let _ = pids.set(rf_pid as usize);
                    }
                    if let Some(rcfg) = self.user_root_cfgs.get(&rf1)
                        && let Some(sibs) = self.user_call_roots_of_func.get(&rf1)
                    {
                        for &(r2, _, ri2) in sibs.iter() {
                            if !marked_roots.get(r2 as usize)
                                && rcfg.inst_reaches_idx(ri1, ri2)
                                && marked_roots.set(r2 as usize)
                                && let Some(rb) = self.pids_of_root_bits.get(r2 as usize)
                            {
                                pids.or_with(rb);
                            }
                        }
                    }
                }
            }
        }
        let rc = std::rc::Rc::new(pids);
        self.case3_base_pids_memo
            .borrow_mut()
            .insert(memo_key, std::rc::Rc::clone(&rc));
        Some(rc)
    }
}
