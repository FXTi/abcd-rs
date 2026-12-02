//! Single-graph `G_store_all` iterative Tarjan SCC condensation for Rung-2 concrete
//! property stores (`#98`, `#99`, `N20`):
//! - **`G_store_all` connectivity**: includes named, computed-key (`StorePropDyn` /
//!   `StoreOwnPropDyn`), and indexed (`StorePropIdx` / `StoreOwnPropIdx`) concrete
//!   stores so cross-property and dynamic map/array return paths (`AlbumInfo` ->
//!   `.albums` / `map[k]` -> `PhotoAlbum`) unite into one cyclic SCC `c_all`, while
//!   one-way upward DAG container stores (`PhotoBrowserView.album = album`,
//!   `Page.view = view`) stay in distinct SCCs (`None`);
//! - **Atomic cyclic chain cut**: [`TaintProblem::in_same_store_cycle`] lets
//!   `transfer.rs::store_rule` collapse cyclic field-chain growth (`len >= 2`) onto
//!   `[key, FieldKey::AnyDynamic]` without `AllocSiteSet` target-union buckets.

use erek_analysis::dataflow::heap::AllocSiteSet;
use erek_analysis::dataflow::ifds::CallGraphOracle;
use erek_ir::{FuncId, InstId, Op};

use super::indexes::const_string_sym;
use super::lex_env::is_synthetic_slot_sym;
use super::{DetHashMap, TaintProblem};

struct CandidateStore {
    iid: InstId,
    pta_val: AllocSiteSet,
    target_sites: AllocSiteSet,
}

/// Condensed `G_store_all` cyclic-SCC table built once on demand per [`TaintProblem`].
pub(super) struct StoreWidenIndex {
    /// Maps each allocation `site` in a cyclic SCC of `G_store_all` (`size >= 2`)
    /// to its dense component ID `0..num_cyclic`.
    site_cyclic_comp: DetHashMap<InstId, u32>,
    /// Sorted cyclic component IDs touched by `target_sites` of each `CandidateStore`.
    store_target_comps: DetHashMap<InstId, Box<[u32]>>,
}

impl StoreWidenIndex {
    fn empty() -> Self {
        Self {
            site_cyclic_comp: DetHashMap::default(),
            store_target_comps: DetHashMap::default(),
        }
    }
}

impl<'m> TaintProblem<'m> {
    fn ensure_store_widen_index(&self) {
        if self.store_widen_index.borrow().is_some() {
            return;
        }
        let built = self.build_store_widen_index();
        *self.store_widen_index.borrow_mut() = Some(built);
    }

    fn build_store_widen_index(&self) -> StoreWidenIndex {
        if self.in_path_replay || !self.oracle.borrow().has_rung2_closed_dispatch() {
            return StoreWidenIndex::empty();
        }

        let mut stores: Vec<CandidateStore> = Vec::new();
        for (fi, f) in self.module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == self.harness.fid || f.blocks.is_empty() || !self.active_funcs.get(fi) {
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
                    let push_obj_val_store =
                        |stores: &mut Vec<CandidateStore>,
                         object: erek_ir::ValueId,
                         value: erek_ir::ValueId| {
                            if self.fresh_result_site(value).is_some() {
                                return;
                            }
                            let (pta_val, scanned_obj) = {
                                let oracle = self.oracle.borrow();
                                let val_s = oracle
                                    .rung2_scanned_concrete_sites(value)
                                    .filter(|s| !s.is_empty())
                                    .unwrap_or_else(|| oracle.known_sites_at(value, iid));
                                let obj_s = oracle
                                    .rung2_scanned_concrete_sites(object)
                                    .filter(|s| !s.is_empty());
                                (val_s, obj_s)
                            };
                            if pta_val.is_empty() {
                                return;
                            }
                            let target_sites = if self.new_ctor_this_param(object, iid).is_some() {
                                let callers = self.callgraph.callers_of(fid);
                                let ctor_sites = AllocSiteSet::from_iter(callers.iter().copied());
                                if !ctor_sites.is_empty()
                                    && scanned_obj
                                        .as_ref()
                                        .is_none_or(|po| ctor_sites.iter().all(|s| po.contains(s)))
                                {
                                    ctor_sites
                                } else {
                                    self.oracle.borrow().known_sites_at(object, iid)
                                }
                            } else {
                                let oracle = self.oracle.borrow();
                                oracle
                                    .rung2_precise_sites(object, iid)
                                    .unwrap_or_else(|| oracle.known_sites_at(object, iid))
                            };
                            if target_sites.is_empty() {
                                return;
                            }
                            stores.push(CandidateStore {
                                iid,
                                pta_val,
                                target_sites,
                            });
                        };

                    match &inst.op {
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
                            if !is_synthetic_slot_sym(*name) {
                                push_obj_val_store(&mut stores, *object, *value);
                            }
                        }
                        Op::StorePropDyn { object, key, value }
                        | Op::StoreOwnPropDyn {
                            object, key, value, ..
                        } => {
                            if !const_string_sym(self.module, *key)
                                .is_some_and(is_synthetic_slot_sym)
                            {
                                push_obj_val_store(&mut stores, *object, *value);
                            }
                        }
                        Op::StorePropIdx { object, value, .. }
                        | Op::StoreOwnPropIdx { object, value, .. } => {
                            push_obj_val_store(&mut stores, *object, *value);
                        }
                        Op::PutLexVar {
                            env, level, value, ..
                        } => {
                            if self.fresh_result_site(*value).is_none() {
                                let pta_val = {
                                    let oracle = self.oracle.borrow();
                                    oracle
                                        .rung2_scanned_concrete_sites(*value)
                                        .filter(|s| !s.is_empty())
                                        .unwrap_or_else(|| oracle.known_sites_at(*value, iid))
                                };
                                if !pta_val.is_empty() {
                                    let target_sites = if self.explicit_lex_env.has_explicit_ssa()
                                        || env.as_value().is_some()
                                    {
                                        let resolved =
                                            self.resolve_lex_env_sites(iid, *env, *level);
                                        if !resolved.has_unknown {
                                            resolved.sites
                                        } else {
                                            AllocSiteSet::new()
                                        }
                                    } else {
                                        self.oracle
                                            .borrow()
                                            .lex_env_at(iid, *level)
                                            .and_then(|env_info| {
                                                (!env_info.has_unknown
                                                    && !env_info.sites.is_empty())
                                                .then_some(env_info.sites)
                                            })
                                            .unwrap_or_else(|| {
                                                AllocSiteSet::from_iter(
                                                    self.static_lex_env
                                                        .explicit_sites_at(iid)
                                                        .iter()
                                                        .copied(),
                                                )
                                            })
                                    };
                                    if !target_sites.is_empty() {
                                        stores.push(CandidateStore {
                                            iid,
                                            pta_val,
                                            target_sites,
                                        });
                                    }
                                }
                            }
                        }
                        Op::Call { .. } => {
                            if let Some(init_v) = self
                                .reactive
                                .wrapper_init_arg(iid)
                                .or_else(|| self.reactive.synched_two_way_init_of(iid))
                                && self.fresh_result_site(init_v).is_none()
                            {
                                let pta_val = {
                                    let oracle = self.oracle.borrow();
                                    oracle
                                        .rung2_scanned_concrete_sites(init_v)
                                        .filter(|s| !s.is_empty())
                                        .unwrap_or_else(|| oracle.known_sites_at(init_v, iid))
                                };
                                if !pta_val.is_empty() {
                                    let mut target_sites = AllocSiteSet::new();
                                    target_sites.insert(iid);
                                    stores.push(CandidateStore {
                                        iid,
                                        pta_val,
                                        target_sites,
                                    });
                                }
                            }
                            if let Some(ps) = self.reactive.param_sync_call(iid) {
                                push_obj_val_store(&mut stores, ps.recv_this, ps.val);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        if stores.is_empty() {
            return StoreWidenIndex::empty();
        }

        let mut sites_vec: Vec<InstId> = Vec::new();
        for st in &stores {
            sites_vec.extend(st.pta_val.iter());
            sites_vec.extend(st.target_sites.iter());
        }
        sites_vec.sort_unstable();
        sites_vec.dedup();
        let n_sites = sites_vec.len();
        let n_stores = stores.len();
        let total_nodes = n_sites + n_stores;

        let mut site_to_dense: DetHashMap<InstId, u32> =
            DetHashMap::with_capacity_and_hasher(n_sites, Default::default());
        for (idx, &site) in sites_vec.iter().enumerate() {
            site_to_dense.insert(site, idx as u32);
        }

        // Bipartite store-node factoring (`u_site -> store_k -> v_site`) over `G_store_all`:
        let mut adj: Vec<Vec<u32>> = vec![Vec::new(); total_nodes];
        for (k, st) in stores.iter().enumerate() {
            let store_node = (n_sites + k) as u32;
            let store_adj = &mut adj[n_sites + k];
            store_adj.reserve(st.target_sites.len());
            for v_site in st.target_sites.iter() {
                if let Some(&v_idx) = site_to_dense.get(&v_site) {
                    store_adj.push(v_idx);
                }
            }
            for u_site in st.pta_val.iter() {
                if let Some(&u_idx) = site_to_dense.get(&u_site) {
                    adj[u_idx as usize].push(store_node);
                }
            }
        }

        // Strictly iterative (zero-recursion) Tarjan SCC over `0..total_nodes`:
        let mut dfn = vec![0u32; total_nodes];
        let mut low = vec![0u32; total_nodes];
        let mut on_stack = vec![false; total_nodes];
        let mut raw_comp = vec![u32::MAX; total_nodes];
        let mut raw_scc_size: Vec<u32> = Vec::new();
        let mut tarjan_stack: Vec<usize> = Vec::new();
        let mut work_stack: Vec<(usize, usize)> = Vec::new();
        let mut timer = 0u32;

        for start in 0..total_nodes {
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
                let children = &adj[u_idx];
                if *pos < children.len() {
                    let w = children[*pos] as usize;
                    *pos += 1;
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
                        let cid = raw_scc_size.len() as u32;
                        let mut sz = 0u32;
                        while let Some(popped) = tarjan_stack.pop() {
                            on_stack[popped] = false;
                            raw_comp[popped] = cid;
                            sz += 1;
                            if popped == u_idx {
                                break;
                            }
                        }
                        raw_scc_size.push(sz);
                    }
                }
            }
        }

        let mut raw_to_cyclic = vec![u32::MAX; raw_scc_size.len()];
        let mut site_cyclic_comp: DetHashMap<InstId, u32> = DetHashMap::default();
        let mut num_cyclic = 0u32;
        for (dense_idx, &site) in sites_vec.iter().enumerate() {
            let rc = raw_comp[dense_idx] as usize;
            if raw_scc_size[rc] >= 2 {
                let cyc_id = if raw_to_cyclic[rc] == u32::MAX {
                    let assigned = num_cyclic;
                    num_cyclic += 1;
                    raw_to_cyclic[rc] = assigned;
                    assigned
                } else {
                    raw_to_cyclic[rc]
                };
                site_cyclic_comp.insert(site, cyc_id);
            }
        }

        if num_cyclic == 0 {
            return StoreWidenIndex::empty();
        }

        let mut store_target_comps: DetHashMap<InstId, Box<[u32]>> = DetHashMap::default();
        for st in &stores {
            let mut comps: Vec<u32> = st
                .target_sites
                .iter()
                .filter_map(|t| site_cyclic_comp.get(&t).copied())
                .collect();
            if !comps.is_empty() {
                if let Some(existing) = store_target_comps.get(&st.iid) {
                    comps.extend_from_slice(existing);
                }
                comps.sort_unstable();
                comps.dedup();
                store_target_comps.insert(st.iid, comps.into_boxed_slice());
            }
        }

        StoreWidenIndex {
            site_cyclic_comp,
            store_target_comps,
        }
    }

    /// Whether allocation sites `u` and `w` belong to the same cyclic SCC (`size >= 2`)
    /// of the whole-module concrete store graph `G_store_all` (`#98`, `#99`).
    #[cfg(test)]
    #[must_use]
    pub(super) fn in_same_store_cycle(&self, u: InstId, w: InstId) -> bool {
        if self.in_path_replay {
            return false;
        }
        self.ensure_store_widen_index();
        let idx_borrow = self.store_widen_index.borrow();
        let Some(idx) = idx_borrow.as_ref() else {
            return false;
        };
        match (idx.site_cyclic_comp.get(&u), idx.site_cyclic_comp.get(&w)) {
            (Some(cu), Some(cw)) => cu == cw,
            _ => false,
        }
    }

    /// Whether store `store_iid` re-roots cyclic site `u` onto target `w` inside (or
    /// via a shared method/ctor store of) `u`'s cyclic SCC in `G_store_all` (`#98`, `#99`).
    #[must_use]
    pub(super) fn is_cyclic_store_from(&self, store_iid: InstId, u: InstId, w: InstId) -> bool {
        if self.in_path_replay {
            return false;
        }
        self.ensure_store_widen_index();
        let idx_borrow = self.store_widen_index.borrow();
        let Some(idx) = idx_borrow.as_ref() else {
            return false;
        };
        let Some(&cu) = idx.site_cyclic_comp.get(&u) else {
            return false;
        };
        if idx.site_cyclic_comp.get(&w) == Some(&cu) {
            return true;
        }
        idx.store_target_comps
            .get(&store_iid)
            .is_some_and(|cs| cs.binary_search(&cu).is_ok())
    }
}
