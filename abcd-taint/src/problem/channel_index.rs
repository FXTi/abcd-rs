//! One-time `ChannelObserverIndex` builder (entry-root Tarjan SCC discovery,
//! top-level `FuncInstCfg` decomposition, and inverted observer postings) for
//! [`super::channel::ChannelObserverIndex`] (`#99`, `N20`).

use std::collections::{HashSet, VecDeque};

use abcd_analysis::control::block_succs;
use abcd_analysis::dataflow::heap::{AllocSiteSet, FieldKey};
use abcd_analysis::dataflow::ifds::CallGraphOracle;
use abcd_ir::op::SuperKey;
use abcd_ir::{BlockId, ClassId, FuncId, InstId, Module, Op, Sym, ValueDef, ValueId};

use crate::fact::HeapKey;
use crate::names::{call_base_value, peel_movs_fast};
use crate::oracle::Oracle;

use super::arkui::{is_app_storage_sym, is_local_storage_sym, is_provide_sym};
use super::channel::{
    CandInst, ChannelObserverIndex, EntryRoot, FuncInstCfg, POST_ENTRY_POS, PidGroupedPostings,
    UserCallRootMap,
};
use super::indexes::is_any_index_compatible_prop_str;
use super::lex_env::is_synthetic_slot_sym;
use super::sparse::{CALL_ARKUI, CALL_GAP, CALL_SINK, CALL_SPREAD, CALL_SUMMARY, CALL_VARIADIC};
use super::{DetHashMap, FuncBitSet, TaintProblem};

const MAX_USER_ROOT_BLOCKS: usize = 512;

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
        if !self.arkui.is_specialized_thin_storage_call(call_iid) {
            for &v in self.callgraph.callees_of_call_at(call_iid) {
                if is_valid(v) && !self.peek_suppress_body_for_exclusive_summary(call_iid, v) {
                    out.push(v);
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
                    if matches!(module.inst(iid).map(|i| &i.op), Some(Op::Call { .. })) {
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
                                        Some(Op::Call { .. })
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
        let mut profile_of_func = vec![u32::MAX; n_funcs];
        let mut profile_interner: DetHashMap<Box<[u32]>, u32> = DetHashMap::default();
        let mut profile_roots: Vec<Box<[u32]>> = Vec::new();
        for &fid in &active_user_funcs {
            if self.harness.has_entry_order {
                max_func_pos[fid.index()] = roots_of_func[fid.index()]
                    .iter()
                    .map(|&r_idx| match roots[r_idx as usize] {
                        EntryRoot::Harness { h_call, .. } => self
                            .harness
                            .entry_call_pos
                            .get(&h_call)
                            .map_or(POST_ENTRY_POS, |&p| p as u32),
                        EntryRoot::UserCall { .. }
                        | EntryRoot::UserSelf { .. }
                        | EntryRoot::Direct => POST_ENTRY_POS,
                    })
                    .max()
                    .unwrap_or(0);
            }
            let r_slice: Box<[u32]> = roots_of_func[fid.index()].clone().into_boxed_slice();
            let pid = if let Some(&existing) = profile_interner.get(&r_slice) {
                existing
            } else {
                let next_id = profile_roots.len() as u32;
                profile_roots.push(r_slice.clone());
                profile_interner.insert(r_slice, next_id);
                next_id
            };
            profile_of_func[fid.index()] = pid;
        }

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
        let mut raw_arkui_provide: Vec<CandInst> = Vec::new();
        let mut raw_arkui_app_storage: Vec<CandInst> = Vec::new();
        let mut raw_arkui_local_storage: Vec<CandInst> = Vec::new();
        let mut raw_modvar_by_slot: DetHashMap<(ClassId, u32), Vec<CandInst>> =
            DetHashMap::default();
        let mut raw_lexvar_by_slot: DetHashMap<u16, Vec<CandInst>> = DetHashMap::default();
        let mut raw_heap_by_site: DetHashMap<InstId, Vec<CandInst>> = DetHashMap::default();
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
            |val: ValueId, at: CandInst, map: &mut DetHashMap<InstId, Vec<CandInst>>| {
                if self.cannot_be_user_heap_site(val) {
                    return;
                }
                if let Some(cached) = self.throw_replay_sites.get(&(at.iid, val)) {
                    for s in cached.iter() {
                        map.entry(s).or_default().push(at);
                    }
                    return;
                }
                let known = self.oracle.borrow().known_sites_at(val, at.iid);
                for s in known.iter() {
                    map.entry(s).or_default().push(at);
                }
                if let Some(fs) = self.fresh_result_site(val) {
                    map.entry(fs).or_default().push(at);
                }
                if let Some(cs) = self.closed_param_sites(val) {
                    for s in cs.iter() {
                        map.entry(s).or_default().push(at);
                    }
                }
            };

        let record_deref_sites = |obj: ValueId,
                                  at: CandInst,
                                  map: &mut DetHashMap<InstId, Vec<CandInst>>|
         -> (bool, bool) {
            let unk_empty = self.heap_may_reach(HeapKey::Unknown, obj, at.iid);
            let obj_info = self.oracle.borrow().site_info_at(obj, at.iid);
            for s in obj_info.sites.iter() {
                map.entry(s).or_default().push(at);
            }
            if let Some(fs) = self.fresh_result_site(obj) {
                map.entry(fs).or_default().push(at);
            }
            if let Some(closed) = self.closed_param_sites(obj) {
                for s in closed.iter() {
                    map.entry(s).or_default().push(at);
                }
            }
            let open_unk = if obj_info.has_unknown {
                let known = self.oracle.borrow().known_sites_at(obj, at.iid);
                for s in known.iter() {
                    map.entry(s).or_default().push(at);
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
             map: &mut DetHashMap<InstId, Vec<CandInst>>| {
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
                            map.entry(es).or_default().push(at);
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
                        map.entry(es).or_default().push(at);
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
                for &(iid, want) in fidx.arkui_channel_insts.iter() {
                    if !module
                        .inst(iid)
                        .is_some_and(|i| reachable_blocks.get(i.block.index()))
                    {
                        continue;
                    }
                    let c = mk_cand(iid);
                    if is_provide_sym(want) {
                        raw_arkui_provide.push(c);
                    } else if is_app_storage_sym(want) {
                        raw_arkui_app_storage.push(c);
                    } else if is_local_storage_sym(want) {
                        raw_arkui_local_storage.push(c);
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
                            let (unk_empty, open_unk) =
                                record_deref_sites(*object, cand, &mut raw_heap_by_site);
                            if unk_empty || open_unk {
                                let peers = self.arkui.bridged_peers_of(*name);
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
                                .arkui
                                .readable_channel_props
                                .get(&(func_cid, func_csite, *name))
                            {
                                for &want in syms {
                                    self.for_each_channel_write_heap_site(want, |ws| {
                                        raw_heap_by_site.entry(ws).or_default().push(cand);
                                    });
                                }
                            }
                        }
                        Op::LoadPropIdx { object, .. } => {
                            if !has_res {
                                continue;
                            }
                            let (unk_empty, open_unk) =
                                record_deref_sites(*object, cand, &mut raw_heap_by_site);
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
                            let (unk_empty, open_unk) =
                                record_deref_sites(*object, cand, &mut raw_heap_by_site);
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
                                let (unk_empty, open_unk) =
                                    record_deref_sites(*obj, cand, &mut raw_heap_by_site);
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
                            let (unk_empty, open_unk) =
                                record_deref_sites(*this_value, cand, &mut raw_heap_by_site);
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
                        Op::GetLexVar { level, slot, .. } => {
                            if !has_res {
                                continue;
                            }
                            if let Some(env) = self.oracle.borrow().lex_env_at(iid, *level) {
                                if !env.has_unknown && !env.sites.is_empty() {
                                    for es in env.sites.iter() {
                                        raw_heap_by_site.entry(es).or_default().push(cand);
                                    }
                                } else {
                                    let static_sites = self.static_lex_env.explicit_sites_at(iid);
                                    if !static_sites.is_empty() {
                                        for &es in static_sites {
                                            raw_heap_by_site.entry(es).or_default().push(cand);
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
                        }
                        Op::GetIterator { obj } | Op::CreateObjectWithExcludedKeys { obj, .. } => {
                            if has_res {
                                let (unk_empty, open_unk) =
                                    record_deref_sites(*obj, cand, &mut raw_heap_by_site);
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
                        Op::ArraySpread { src, .. } | Op::CopyDataProps { src, .. } => {
                            let (unk_empty, open_unk) =
                                record_deref_sites(*src, cand, &mut raw_heap_by_site);
                            if unk_empty {
                                raw_all_unk_empty.push(cand);
                                raw_unk_empty_unfiltered.push(cand);
                            }
                            if open_unk {
                                raw_all_unk_esc.push(cand);
                                raw_unk_esc_unfiltered.push(cand);
                            }
                        }
                        Op::GetUnmappedArgs | Op::CopyRestArgs { .. } => {
                            if has_res {
                                raw_heap_by_site.entry(iid).or_default().push(cand);
                            }
                        }
                        Op::Call {
                            callee, this, args, ..
                        } => {
                            let flags = {
                                let b = self.func_sparse_index.borrow();
                                b.get(fid.index())
                                    .and_then(Option::as_deref)
                                    .and_then(|fidx| fidx.call_info.get(&iid))
                                    .map_or(0, |ci| ci.flags)
                            };
                            if flags == 0 {
                                continue;
                            }
                            if (flags & CALL_SPREAD) != 0
                                && let Some(&arr) = args.first()
                            {
                                let (unk_empty, open_unk) =
                                    record_deref_sites(arr, cand, &mut raw_heap_by_site);
                                if unk_empty {
                                    raw_all_unk_empty.push(cand);
                                    raw_unk_empty_unfiltered.push(cand);
                                }
                                if open_unk {
                                    raw_all_unk_esc.push(cand);
                                    raw_unk_esc_unfiltered.push(cand);
                                }
                            }
                            if (flags & CALL_ARKUI) != 0 {
                                if let Some(dw) = self.arkui.declare_watch_at(iid) {
                                    let (unk_empty, open_unk) = record_deref_sites(
                                        dw.recv_this,
                                        cand,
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
                                if let Some(fe) = self.arkui.foreach_update_at(iid) {
                                    let (unk_empty, open_unk) =
                                        record_deref_sites(fe.arr, cand, &mut raw_heap_by_site);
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
                                if let Some(lf_create) = self.arkui.lazy_create_at(iid)
                                    && !lf_create.unpaired_gen_funcs.is_empty()
                                {
                                    for rs in lf_create.get_data_ret_sites.iter() {
                                        raw_heap_by_site.entry(rs).or_default().push(cand);
                                    }
                                    if lf_create.get_data_funcs.is_empty() {
                                        record_operand_sites(
                                            lf_create.data_source,
                                            cand,
                                            &mut raw_heap_by_site,
                                        );
                                    }
                                }
                                if let Some(own_this) = self.arkui.sdk_super_ctor_this(iid)
                                    && has_res
                                {
                                    record_operand_sites(own_this, cand, &mut raw_heap_by_site);
                                }
                                if let Some(init_obj) = self.arkui.local_storage_new_init_at(iid) {
                                    record_operand_sites(init_obj, cand, &mut raw_heap_by_site);
                                }
                                if let Some(h_sites) = self.arkui.handle_get_sites_at(iid)
                                    && has_res
                                {
                                    for &hs in h_sites {
                                        raw_heap_by_site.entry(hs).or_default().push(cand);
                                        if let Some(info) = self.arkui.storage_handle_info(hs) {
                                            self.for_each_channel_write_heap_site(
                                                info.channel_sym,
                                                |ws| {
                                                    raw_heap_by_site
                                                        .entry(ws)
                                                        .or_default()
                                                        .push(cand);
                                                },
                                            );
                                        }
                                    }
                                }
                                if let Some((_, val_v)) = self.arkui.handle_set_call(iid) {
                                    record_operand_sites(val_v, cand, &mut raw_heap_by_site);
                                }
                                if has_res
                                    && let Some(init_v) = self
                                        .arkui
                                        .wrapper_init_arg(iid)
                                        .or_else(|| {
                                            self.arkui.get_raw_object_calls.get(&iid).copied()
                                        })
                                        .or_else(|| self.arkui.wrapper_get_calls.get(&iid).copied())
                                {
                                    record_operand_sites(init_v, cand, &mut raw_heap_by_site);
                                }
                                if has_res
                                    && let Some(&rsym) = self.arkui.channel_read_calls.get(&iid)
                                {
                                    self.for_each_channel_write_heap_site(rsym, |ws| {
                                        raw_heap_by_site.entry(ws).or_default().push(cand);
                                    });
                                }
                                if has_res
                                    && let Some(&recv_w) = self.arkui.wrapper_get_calls.get(&iid)
                                {
                                    if let Some(syms) =
                                        self.arkui.readable_wrapper_vals.get(&recv_w)
                                    {
                                        for &want in syms {
                                            self.for_each_channel_write_heap_site(want, |ws| {
                                                raw_heap_by_site.entry(ws).or_default().push(cand);
                                            });
                                        }
                                    }
                                    if let Some(ValueDef::Inst(liid)) =
                                        module.value(recv_w).map(|v| v.def)
                                        && let Some(Op::LoadProp { name, .. }) =
                                            module.inst(liid).map(|i| &i.op)
                                        && let Some(syms) = self
                                            .arkui
                                            .readable_channel_props
                                            .get(&(func_cid, func_csite, *name))
                                    {
                                        for &want in syms {
                                            self.for_each_channel_write_heap_site(want, |ws| {
                                                raw_heap_by_site.entry(ws).or_default().push(cand);
                                            });
                                        }
                                    }
                                }
                                if let Some(writes) = self.arkui.channel_write_calls.get(&iid) {
                                    for &(csym, val_v) in writes {
                                        record_operand_sites(val_v, cand, &mut raw_heap_by_site);
                                        if is_provide_sym(csym) {
                                            let pv = peel_movs_fast(module, val_v);
                                            if let Some(ValueDef::Inst(liid)) =
                                                module.value(pv).map(|v| v.def)
                                                && let Some(Op::LoadProp { object, .. }) =
                                                    module.inst(liid).map(|i| &i.op)
                                            {
                                                let (unk_empty, open_unk) = record_deref_sites(
                                                    *object,
                                                    cand,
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
                                if let Some((_, val_v)) = self.arkui.wrapper_set_call(iid) {
                                    record_operand_sites(val_v, cand, &mut raw_heap_by_site);
                                }
                                if let Some(ps) = self.arkui.param_sync_call(iid) {
                                    record_operand_sites(ps.val, cand, &mut raw_heap_by_site);
                                }
                            }
                            if (flags & (CALL_SUMMARY | CALL_GAP | CALL_SINK | CALL_VARIADIC)) != 0
                            {
                                if (flags & (CALL_SUMMARY | CALL_GAP | CALL_SINK)) != 0 {
                                    record_operand_sites(*callee, cand, &mut raw_heap_by_site);
                                    if let Some(t) = *this {
                                        record_operand_sites(t, cand, &mut raw_heap_by_site);
                                    }
                                    if let Some(base) = call_base_value(module, inst) {
                                        record_operand_sites(base, cand, &mut raw_heap_by_site);
                                        record_container_elem_sites(
                                            base,
                                            cand,
                                            (flags & CALL_GAP) != 0,
                                            &mut raw_heap_by_site,
                                        );
                                    }
                                }
                                for &a in args {
                                    record_operand_sites(a, cand, &mut raw_heap_by_site);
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
            num_profiles,
            profile_of_func: profile_of_func.into_boxed_slice(),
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
            harness_cfg,
            user_root_cfgs,
            g_user_adj: g_user_adj.into_boxed_slice(),
            downward_memo: std::cell::RefCell::new(DetHashMap::default()),
            downward_pids_bits_memo: std::cell::RefCell::new(DetHashMap::default()),
            fact_delivery: std::cell::RefCell::new(DetHashMap::default()),
            enter_roots_by_site: std::cell::RefCell::new(DetHashMap::default()),
            enter_roots_by_env_site: std::cell::RefCell::new(DetHashMap::default()),
            enter_roots_by_global: std::cell::RefCell::new(DetHashMap::default()),
            enter_roots_by_modvar: std::cell::RefCell::new(DetHashMap::default()),
            pid_reach3c_memo: std::cell::RefCell::new(DetHashMap::default()),
            global_by_sym: finalize_postings(raw_global_by_sym),
            dyn_global_insts: PidGroupedPostings::from_vec(raw_dyn_global),
            arkui_provide_insts: PidGroupedPostings::from_vec(raw_arkui_provide),
            arkui_app_storage_insts: PidGroupedPostings::from_vec(raw_arkui_app_storage),
            arkui_local_storage_insts: PidGroupedPostings::from_vec(raw_arkui_local_storage),
            modvar_by_slot: finalize_postings(raw_modvar_by_slot),
            lexvar_by_slot: finalize_postings(raw_lexvar_by_slot),
            heap_by_site: finalize_postings(raw_heap_by_site),
            unknown_empty_by_prop: finalize_postings(raw_unk_empty_by_prop),
            unknown_empty_dyn_wildcards: PidGroupedPostings::from_vec(raw_unk_empty_dyn_wildcards),
            unknown_empty_unfiltered: PidGroupedPostings::from_vec(raw_unk_empty_unfiltered),
            unknown_empty_any_index_readers: PidGroupedPostings::from_vec(raw_unk_empty_any_index),
            all_unknown_empty_readers: PidGroupedPostings::from_vec(raw_all_unk_empty),
            unknown_escaped_by_prop: finalize_postings(raw_unk_esc_by_prop),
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
            let _ = idx.tainted_user_roots.borrow_mut().set(r_idx as usize);
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "internal helper propagating entry-order and UserCall activation across newly and previously observed profiles"
    )]
    pub(super) fn propagate_seeded_reader_order(
        &self,
        module: &Module,
        idx: &ChannelObserverIndex,
        pub_min_pos: u32,
        entry_seeded_new: Vec<FuncId>,
        cand_uc_roots: &[u32],
        user_seeded_readers: Vec<FuncId>,
        already_obs_uc_pids: &[u32],
    ) {
        if !entry_seeded_new.is_empty() {
            let mut q: VecDeque<FuncId> = VecDeque::new();
            let mut min_pos = idx.min_seeded_pos.borrow_mut();
            for rf in entry_seeded_new {
                if let Some(slot) = min_pos.get_mut(rf.index())
                    && pub_min_pos < *slot
                {
                    *slot = pub_min_pos;
                    q.push_back(rf);
                }
            }
            while let Some(curr) = q.pop_front() {
                for &call_iid in self.callgraph.callers_of(curr) {
                    if let Some(inst) = module.inst(call_iid)
                        && let Some(cf) = self.links.func_of_block(inst.block)
                        && Some(cf) != self.harness.fid
                        && let Some(slot) = min_pos.get_mut(cf.index())
                        && pub_min_pos < *slot
                    {
                        *slot = pub_min_pos;
                        q.push_back(cf);
                    }
                }
                if let Some(gap_callers) = self.rev_gap_callers.get(&curr) {
                    for &cf in gap_callers {
                        if Some(cf) != self.harness.fid
                            && let Some(slot) = min_pos.get_mut(cf.index())
                            && pub_min_pos < *slot
                        {
                            *slot = pub_min_pos;
                            q.push_back(cf);
                        }
                    }
                }
            }
        }

        if !cand_uc_roots.is_empty()
            && (!user_seeded_readers.is_empty() || !already_obs_uc_pids.is_empty())
        {
            let mut tainted = idx.tainted_user_roots.borrow_mut();
            let mut rem = cand_uc_roots.len();
            let mut mark_pid_uc = |rpid: u32| -> bool {
                let Some(uc_roots) = idx.pid_user_call_roots.get(&rpid) else {
                    return false;
                };
                for &r2 in uc_roots.iter() {
                    if !tainted.get(r2 as usize) && cand_uc_roots.contains(&r2) {
                        let _ = tainted.set(r2 as usize);
                        rem = rem.saturating_sub(1);
                        if rem == 0 {
                            return true;
                        }
                    }
                }
                false
            };
            for rf in user_seeded_readers {
                if let Some(&rpid) = idx.profile_of_func.get(rf.index())
                    && mark_pid_uc(rpid)
                {
                    return;
                }
            }
            for &rpid in already_obs_uc_pids {
                if mark_pid_uc(rpid) {
                    return;
                }
            }
        }
    }
}

impl ChannelObserverIndex {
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
}
