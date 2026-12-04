//! Thresholded canary engine for mega-scale storage channel
//! buckets (`All(Domain0..Domain3)`, `Dyn(Domain0..Domain3)` — `8` groups,
//! `16` `(group, is_recorded)` views packed in a 2-byte `u16` membership mask).
//!
//! Avoids bipartite `M × K` points-to blowups on both `ObjLoc::ChannelCatchAll`
//! (`> 64` write sites) and `ObjLoc::WildcardChannel` (`> 8` dynamic-key write
//! pressure) while preserving 100% soundness via exact `Read::Named` /
//! `Read::Index` field projection, `O(1)` `JSON.stringify` hook activation, and
//! group-scoped escape/mutation propagation (`Dyn(ch)` escapes never taint
//! unrelated constant-key `All(ch)` entries).

use std::collections::BTreeSet;

use erek_ir::Sym;

use crate::callgraph::reactive::ChannelDomain;

use super::scan::is_numeric_prop_sym;
use super::solver::{FireStep, Pta};
use super::{Handler, Obj, ObjLoc, Ptr, Read, Slot};

/// Canary group identity for thresholded storage buckets (`8` groups total).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct StorageCanaryGroup {
    pub(super) ch: ChannelDomain,
    /// `false` = `All(ch)` (all writes on `ch`), `true` = `Dyn(ch)` (`key: None` writes only).
    pub(super) is_dyn_only: bool,
}

impl StorageCanaryGroup {
    /// Total number of `(ChannelDomain, is_dyn_only)` canary groups (`8`).
    pub(super) const COUNT: usize = ChannelDomain::COUNT * 2;

    /// Total number of `(StorageCanaryGroup, is_recorded)` canary views (`16`).
    pub(super) const VIEW_COUNT: usize = Self::COUNT * 2;

    pub(super) const ALL: [Self; Self::COUNT] = [
        Self {
            ch: ChannelDomain::DOMAIN_0,
            is_dyn_only: false,
        },
        Self {
            ch: ChannelDomain::DOMAIN_1,
            is_dyn_only: false,
        },
        Self {
            ch: ChannelDomain::DOMAIN_2,
            is_dyn_only: false,
        },
        Self {
            ch: ChannelDomain::DOMAIN_3,
            is_dyn_only: false,
        },
        Self {
            ch: ChannelDomain::DOMAIN_0,
            is_dyn_only: true,
        },
        Self {
            ch: ChannelDomain::DOMAIN_1,
            is_dyn_only: true,
        },
        Self {
            ch: ChannelDomain::DOMAIN_2,
            is_dyn_only: true,
        },
        Self {
            ch: ChannelDomain::DOMAIN_3,
            is_dyn_only: true,
        },
    ];

    #[inline]
    pub(super) const fn all_group(ch: ChannelDomain) -> Self {
        Self {
            ch,
            is_dyn_only: false,
        }
    }

    #[inline]
    pub(super) const fn dyn_group(ch: ChannelDomain) -> Self {
        Self {
            ch,
            is_dyn_only: true,
        }
    }

    #[inline]
    pub(super) const fn idx(self) -> usize {
        (self.is_dyn_only as usize) * ChannelDomain::COUNT + self.ch.idx()
    }

    #[inline]
    pub(super) const fn view_idx(self, is_recorded: bool) -> usize {
        self.idx() * 2 + (is_recorded as usize)
    }

    #[inline]
    pub(super) const fn top_loc(self, is_recorded: bool) -> ObjLoc {
        if self.is_dyn_only {
            ObjLoc::WildcardChannel(self.ch, is_recorded)
        } else {
            ObjLoc::ChannelCatchAll(self.ch, is_recorded)
        }
    }

    #[inline]
    pub(super) const fn deep_loc(self) -> ObjLoc {
        if self.is_dyn_only {
            ObjLoc::WildcardChannelDeep(self.ch)
        } else {
            ObjLoc::ChannelCatchAllDeep(self.ch)
        }
    }
}

impl<'m> Pta<'m> {
    #[inline]
    pub(super) fn is_mega_storage_channel(&self, ch: ChannelDomain) -> bool {
        self.reactive.channel_write_site_count(ch)
            > self.config.canary_policy.max_exact_catchall_writes
    }

    #[inline]
    pub(super) fn is_mega_dyn_storage_channel(&self, ch: ChannelDomain) -> bool {
        self.mega_dyn_storage_channel[ch.idx()]
    }

    #[inline]
    pub(super) fn mega_canary_view(
        &self,
        loc: ObjLoc,
    ) -> Option<Result<(StorageCanaryGroup, bool), StorageCanaryGroup>> {
        match loc {
            ObjLoc::ChannelCatchAll(ch, is_rec) if self.is_mega_storage_channel(ch) => {
                Some(Ok((StorageCanaryGroup::all_group(ch), is_rec)))
            }
            ObjLoc::WildcardChannel(ch, is_rec) if self.is_mega_dyn_storage_channel(ch) => {
                Some(Ok((StorageCanaryGroup::dyn_group(ch), is_rec)))
            }
            ObjLoc::ChannelCatchAllDeep(ch) => Some(Err(StorageCanaryGroup::all_group(ch))),
            ObjLoc::WildcardChannelDeep(ch) => Some(Err(StorageCanaryGroup::dyn_group(ch))),
            _ => None,
        }
    }

    #[inline]
    pub(super) fn mega_canary_group(&self, loc: ObjLoc) -> Option<StorageCanaryGroup> {
        self.mega_canary_view(loc).map(|res| match res {
            Ok((grp, _)) | Err(grp) => grp,
        })
    }

    #[inline]
    pub(super) fn is_mega_storage_canary_loc(&self, loc: ObjLoc) -> bool {
        self.mega_canary_view(loc).is_some()
    }

    /// Lazily seed `{ Obj::Unknown, Obj::Proto(ObjLoc::WildcardChannel(ch, _)) }`
    /// into `Ptr::Field(ObjLoc::WildcardChannel(ch, _), Slot::ReactiveCellVal)`
    /// ONLY when at least one `key: None` write actually executes on `ch`.
    pub(super) fn seed_mega_dyn_canary(&mut self, ch: ChannelDomain, is_recorded: bool) {
        let ci = ch.idx();
        if !self.mega_dyn_canary_seeded[ci][0] {
            self.mega_dyn_canary_seeded[ci][0] = true;
            let dst = Ptr::Field(ObjLoc::WildcardChannel(ch, false), Slot::ReactiveCellVal);
            self.add_fact(dst, Obj::Unknown);
            self.add_fact(dst, Obj::Proto(ObjLoc::WildcardChannel(ch, false)));
        }
        if is_recorded && !self.mega_dyn_canary_seeded[ci][1] {
            self.mega_dyn_canary_seeded[ci][1] = true;
            let dst = Ptr::Field(ObjLoc::WildcardChannel(ch, true), Slot::ReactiveCellVal);
            self.add_fact(dst, Obj::Unknown);
            self.add_fact(dst, Obj::Proto(ObjLoc::WildcardChannel(ch, true)));
        }
    }

    /// Record a pointer-backed write into mega canary `group` (`scan` entry point).
    pub(super) fn record_mega_canary_write_ptr(
        &mut self,
        val_ptr: Ptr,
        group: StorageCanaryGroup,
        is_recorded: bool,
    ) {
        self.record_mega_canary_write_ptr_deferred(val_ptr, group, is_recorded);
        self.drain_fires();
    }

    /// Record a pointer-backed write into mega canary `group` inside `drain_fires`.
    pub(super) fn record_mega_canary_write_ptr_deferred(
        &mut self,
        val_ptr: Ptr,
        group: StorageCanaryGroup,
        is_recorded: bool,
    ) {
        let gi = group.idx();
        if self.mega_storage_write_ptrs_seen[gi].insert(val_ptr) {
            self.mega_storage_write_ptrs[gi].push(val_ptr);
            if self.mega_storage_tainted[gi] {
                self.register_deferred(val_ptr, Handler::TaintEscape);
            } else if self.demand_base_ctx && self.mega_storage_activated[gi] {
                self.register_deferred(val_ptr, Handler::ActivateEscaped);
            }
        }
        if self.mega_storage_write_handlers_seen[gi].insert((val_ptr, is_recorded)) {
            self.register_deferred(
                val_ptr,
                Handler::RecordMegaStorageObj { group, is_recorded },
            );
        }
    }

    /// Record a direct `Obj` write into mega canary `group` inside `drain_fires`.
    pub(super) fn record_mega_canary_direct_obj_deferred(
        &mut self,
        o: Obj,
        group: StorageCanaryGroup,
        is_recorded: bool,
    ) {
        let gi = group.idx();
        if self.mega_storage_direct_objs_seen[gi].insert(o) {
            self.mega_storage_direct_objs[gi].push(o);
            if self.mega_storage_tainted[gi] {
                self.taint_escaped_obj_deferred(o);
            } else if self.demand_base_ctx && self.mega_storage_activated[gi] {
                self.activate_escaped_obj_deferred(o);
            }
        }
        self.fire_record_mega_canary_obj(group, is_recorded, o);
    }

    /// Handle `Handler::RecordMegaStorageObj { group, is_recorded }` inside `drain_fires`.
    pub(super) fn fire_record_mega_canary_obj(
        &mut self,
        group: StorageCanaryGroup,
        is_recorded: bool,
        o: Obj,
    ) {
        let mut target_mask: u16 = (1u16 << group.view_idx(false))
            | if is_recorded {
                1u16 << group.view_idx(true)
            } else {
                0
            };
        for _ in 0..StorageCanaryGroup::VIEW_COUNT {
            let mut next = target_mask;
            for (vi, &views) in self.mega_storage_downstream_views.iter().enumerate() {
                if (target_mask & (1u16 << vi)) != 0 {
                    next |= views;
                }
            }
            if next == target_mask {
                break;
            }
            target_mask = next;
        }

        match o {
            Obj::Unknown => {}
            Obj::GlobalThis => {
                for vi in 0..StorageCanaryGroup::VIEW_COUNT {
                    if (target_mask & (1u16 << vi)) == 0 || self.mega_storage_has_global_this[vi] {
                        continue;
                    }
                    self.mega_storage_has_global_this[vi] = true;
                    let named_snapshot: Vec<(Sym, Vec<Ptr>)> = self.mega_storage_named_loads[vi]
                        .iter()
                        .map(|(&prop, set)| (prop, set.iter().map(|&(_, r)| r).collect()))
                        .collect();
                    for (prop, results) in named_snapshot {
                        for res in results {
                            self.fire_stack
                                .push(FireStep::AddEdge(Ptr::Global(prop), res));
                            self.fire_stack
                                .push(FireStep::AddEdge(Ptr::GlobalDynamic, res));
                        }
                    }
                    let idx_results: Vec<Ptr> =
                        self.mega_storage_index_loads[vi].iter().copied().collect();
                    for res in idx_results {
                        self.fire_stack
                            .push(FireStep::AddEdge(Ptr::GlobalDynamic, res));
                    }
                }
            }
            Obj::Proto(src_loc) if self.is_mega_storage_canary_loc(src_loc) => {
                match self.mega_canary_view(src_loc) {
                    Some(Ok((src_grp, src_rec))) => {
                        if src_grp != group {
                            self.mega_storage_upstream_groups[group.idx()] |= 1u8 << src_grp.idx();
                        }
                        let src_vi = src_grp.view_idx(src_rec);
                        let added_down = target_mask
                            & !self.mega_storage_downstream_views[src_vi]
                            & !(1u16 << src_vi);
                        if added_down != 0 {
                            self.mega_storage_downstream_views[src_vi] |= added_down;
                            if self.mega_storage_has_global_this[src_vi] {
                                for vi in 0..StorageCanaryGroup::VIEW_COUNT {
                                    if (added_down & (1u16 << vi)) != 0
                                        && !self.mega_storage_has_global_this[vi]
                                    {
                                        self.mega_storage_has_global_this[vi] = true;
                                        let named_snap: Vec<(Sym, Vec<Ptr>)> = self
                                            .mega_storage_named_loads[vi]
                                            .iter()
                                            .map(|(&p, s)| (p, s.iter().map(|&(_, r)| r).collect()))
                                            .collect();
                                        for (prop, results) in named_snap {
                                            for res in results {
                                                self.fire_stack.push(FireStep::AddEdge(
                                                    Ptr::Global(prop),
                                                    res,
                                                ));
                                                self.fire_stack.push(FireStep::AddEdge(
                                                    Ptr::GlobalDynamic,
                                                    res,
                                                ));
                                            }
                                        }
                                        let idx_res: Vec<Ptr> = self.mega_storage_index_loads[vi]
                                            .iter()
                                            .copied()
                                            .collect();
                                        for res in idx_res {
                                            self.fire_stack
                                                .push(FireStep::AddEdge(Ptr::GlobalDynamic, res));
                                        }
                                    }
                                }
                            }
                            let existing: Vec<(ObjLoc, Obj)> = self.mega_storage_locs[src_vi]
                                .iter()
                                .map(|(&l, &ob)| (l, ob))
                                .collect();
                            for (m_loc, m_obj) in existing {
                                self.insert_mega_loc_into_views_deferred(m_loc, m_obj, added_down);
                            }
                        }
                        if self.mega_storage_tainted[group.idx()] {
                            self.taint_mega_canary_deferred(src_grp);
                        } else if self.demand_base_ctx && self.mega_storage_activated[group.idx()] {
                            self.activate_mega_canary_deferred(src_grp);
                        }
                    }
                    Some(Err(src_grp)) => {
                        if src_grp != group {
                            self.mega_storage_upstream_groups[group.idx()] |= 1u8 << src_grp.idx();
                        }
                        self.taint_mega_canary_deferred(src_grp);
                        self.taint_mega_canary_deferred(group);
                    }
                    None => {}
                }
            }
            other => {
                if let Some(m_loc) = other.loc() {
                    self.insert_mega_loc_into_views_deferred(m_loc, other, target_mask);
                }
            }
        }
    }

    fn insert_mega_loc_into_views_deferred(&mut self, m_loc: ObjLoc, m_obj: Obj, target_mask: u16) {
        let is_wrapper = self.wrapper_locs.contains(&m_loc);
        for vi in 0..StorageCanaryGroup::VIEW_COUNT {
            if (target_mask & (1u16 << vi)) == 0 || self.mega_storage_locs[vi].contains_key(&m_loc)
            {
                continue;
            }
            self.mega_storage_locs[vi].insert(m_loc, m_obj);
            *self.mega_loc_membership.entry(m_loc).or_insert(0) |= 1u16 << vi;
            if is_wrapper {
                self.mega_storage_wrappers[vi].insert(m_loc);
                let wget_dsts: Vec<Ptr> =
                    self.mega_storage_wrapper_gets[vi].iter().copied().collect();
                for dst in wget_dsts {
                    self.fire_stack.push(FireStep::AddEdge(
                        Ptr::Field(m_loc, Slot::ReactiveCellVal),
                        dst,
                    ));
                }
            }
            let named_loads: Vec<(Sym, u32, Ptr)> = self.mega_storage_named_loads[vi]
                .iter()
                .flat_map(|(&prop, set)| set.iter().map(move |&(lid, res)| (prop, lid, res)))
                .collect();
            for (prop, lid, res) in named_loads {
                self.project_mega_loc_named_load_deferred(lid, m_loc, m_obj, prop, res);
            }
            if !self.mega_storage_index_loads[vi].is_empty()
                && let Some(b) = self.buckets.get(&m_loc)
            {
                let has_idx = b.contains(&Slot::Index);
                let has_dyn = b.contains(&Slot::Dynamic);
                if has_idx || has_dyn {
                    let idx_dsts: Vec<Ptr> =
                        self.mega_storage_index_loads[vi].iter().copied().collect();
                    for res in idx_dsts {
                        if has_idx {
                            self.fire_stack
                                .push(FireStep::AddEdge(Ptr::Field(m_loc, Slot::Index), res));
                        }
                        if has_dyn {
                            self.fire_stack
                                .push(FireStep::AddEdge(Ptr::Field(m_loc, Slot::Dynamic), res));
                        }
                    }
                }
            }
        }
    }

    /// Project a single `Read::Named(prop)` load off `m_loc` (`m_obj`) onto `result`
    /// without allocating empty `Ptr::Field` edges for absent buckets.
    pub(super) fn project_mega_loc_named_load_deferred(
        &mut self,
        load_id: u32,
        m_loc: ObjLoc,
        m_obj: Obj,
        prop: Sym,
        result: Ptr,
    ) {
        if let Some(&(Some(gfid), _)) = self.loc_accessors.get(&(m_loc, prop)) {
            self.wire_implicit_getter_deferred(load_id, gfid, m_obj, result);
        } else if let Some(sites) = self.inst_classes.get(&m_loc).cloned() {
            let mut backing_props = Vec::new();
            let mut getters = BTreeSet::new();
            for cls_site in sites {
                match self.resolve_class_inst_prop(cls_site, prop) {
                    Some(Ok(bridge)) => {
                        if !backing_props.contains(&bridge.backing_prop) {
                            backing_props.push(bridge.backing_prop);
                        }
                    }
                    Some(Err((Some(gfid), _))) => {
                        getters.insert(gfid);
                    }
                    _ => {}
                }
            }
            for bp in backing_props {
                self.register_deferred(
                    Ptr::Field(m_loc, Slot::Named(bp)),
                    Handler::ReactiveUnwrapVal { dst: result },
                );
            }
            for gfid in getters {
                self.wire_implicit_getter_deferred(load_id, gfid, m_obj, result);
            }
        } else if self.accessor_props.contains(&prop)
            && let Some((Some(gfid), _)) = self.static_accessor_for_class_loc(m_loc, prop)
        {
            self.wire_implicit_getter_deferred(load_id, gfid, m_obj, result);
        }

        if let Some(b) = self.buckets.get(&m_loc) {
            if b.contains(&Slot::Named(prop)) {
                self.fire_stack.push(FireStep::AddEdge(
                    Ptr::Field(m_loc, Slot::Named(prop)),
                    result,
                ));
            }
            if is_numeric_prop_sym(self.module, prop) && b.contains(&Slot::Index) {
                self.fire_stack
                    .push(FireStep::AddEdge(Ptr::Field(m_loc, Slot::Index), result));
            }
            if b.contains(&Slot::Dynamic) {
                self.fire_stack
                    .push(FireStep::AddEdge(Ptr::Field(m_loc, Slot::Dynamic), result));
            }
        }
    }

    /// Execute `Handler::Load { result, read }` on a mega-canary `loc`.
    pub(super) fn fire_mega_storage_load_deferred(
        &mut self,
        load_id: u32,
        loc: ObjLoc,
        result: Ptr,
        read: Read,
    ) {
        self.add_fact(result, Obj::Unknown);
        match self.mega_canary_view(loc) {
            Some(Ok((group, is_rec))) => {
                let vi = group.view_idx(is_rec);
                match read {
                    Read::Named(prop) => {
                        if !self.mega_storage_named_loads[vi]
                            .entry(prop)
                            .or_default()
                            .insert((load_id, result))
                        {
                            return;
                        }
                        if self.mega_storage_has_global_this[vi] {
                            self.fire_stack
                                .push(FireStep::AddEdge(Ptr::Global(prop), result));
                            self.fire_stack
                                .push(FireStep::AddEdge(Ptr::GlobalDynamic, result));
                        }
                        let locs: Vec<(ObjLoc, Obj)> = self.mega_storage_locs[vi]
                            .iter()
                            .map(|(&l, &o)| (l, o))
                            .collect();
                        for (m_loc, m_obj) in locs {
                            self.project_mega_loc_named_load_deferred(
                                load_id, m_loc, m_obj, prop, result,
                            );
                        }
                    }
                    Read::Index => {
                        if !self.mega_storage_index_loads[vi].insert(result) {
                            return;
                        }
                        if self.mega_storage_has_global_this[vi] {
                            self.fire_stack
                                .push(FireStep::AddEdge(Ptr::GlobalDynamic, result));
                        }
                        for &m_loc in self.mega_storage_locs[vi].keys() {
                            if let Some(b) = self.buckets.get(&m_loc) {
                                if b.contains(&Slot::Index) {
                                    self.fire_stack.push(FireStep::AddEdge(
                                        Ptr::Field(m_loc, Slot::Index),
                                        result,
                                    ));
                                }
                                if b.contains(&Slot::Dynamic) {
                                    self.fire_stack.push(FireStep::AddEdge(
                                        Ptr::Field(m_loc, Slot::Dynamic),
                                        result,
                                    ));
                                }
                            }
                        }
                    }
                    Read::All => {
                        self.add_fact(result, Obj::Proto(group.deep_loc()));
                    }
                    Read::Private(_) => {}
                }
            }
            Some(Err(group)) => {
                self.taint_mega_canary_deferred(group);
            }
            None => {}
        }
    }

    /// Re-arm any registered mega-canary `Read::Named` / `Read::Index` projections
    /// when `loc` newly gains `slot` in `self.buckets`.
    pub(super) fn rearm_mega_storage_bucket_deferred(&mut self, loc: ObjLoc, slot: Slot) {
        let Some(&mask) = self.mega_loc_membership.get(&loc) else {
            return;
        };
        for vi in 0..StorageCanaryGroup::VIEW_COUNT {
            if (mask & (1u16 << vi)) == 0 {
                continue;
            }
            match slot {
                Slot::Named(prop) => {
                    if let Some(loads) = self.mega_storage_named_loads[vi].get(&prop) {
                        for &(_, res) in loads {
                            self.fire_stack
                                .push(FireStep::AddEdge(Ptr::Field(loc, Slot::Named(prop)), res));
                        }
                    }
                }
                Slot::Index => {
                    for &res in &self.mega_storage_index_loads[vi] {
                        self.fire_stack
                            .push(FireStep::AddEdge(Ptr::Field(loc, Slot::Index), res));
                    }
                    for (&prop, loads) in &self.mega_storage_named_loads[vi] {
                        if is_numeric_prop_sym(self.module, prop) {
                            for &(_, res) in loads {
                                self.fire_stack
                                    .push(FireStep::AddEdge(Ptr::Field(loc, Slot::Index), res));
                            }
                        }
                    }
                }
                Slot::Dynamic => {
                    for loads in self.mega_storage_named_loads[vi].values() {
                        for &(_, res) in loads {
                            self.fire_stack
                                .push(FireStep::AddEdge(Ptr::Field(loc, Slot::Dynamic), res));
                        }
                    }
                    for &res in &self.mega_storage_index_loads[vi] {
                        self.fire_stack
                            .push(FireStep::AddEdge(Ptr::Field(loc, Slot::Dynamic), res));
                    }
                }
                Slot::Private(_) | Slot::ReactiveCellVal => {}
            }
        }
    }

    /// Re-arm any registered mega-canary `Read::Named(prop)` loads when `loc`
    /// dynamically gains a getter for `prop`.
    pub(super) fn rearm_mega_storage_accessor_deferred(&mut self, loc: ObjLoc, prop: Sym) {
        let Some(&mask) = self.mega_loc_membership.get(&loc) else {
            return;
        };
        for vi in 0..StorageCanaryGroup::VIEW_COUNT {
            if (mask & (1u16 << vi)) == 0 {
                continue;
            }
            let Some(&m_obj) = self.mega_storage_locs[vi].get(&loc) else {
                continue;
            };
            let loads: Vec<(u32, Ptr)> = self.mega_storage_named_loads[vi]
                .get(&prop)
                .map(|s| s.iter().copied().collect())
                .unwrap_or_default();
            for (lid, res) in loads {
                self.project_mega_loc_named_load_deferred(lid, loc, m_obj, prop, res);
            }
        }
    }

    /// Re-arm any registered mega-canary `Read::Named` loads when `inst_loc`
    /// gains a newly resolved class in `self.inst_classes`.
    pub(super) fn rearm_mega_storage_inst_classes_deferred(&mut self, inst_loc: ObjLoc) {
        let Some(&mask) = self.mega_loc_membership.get(&inst_loc) else {
            return;
        };
        for vi in 0..StorageCanaryGroup::VIEW_COUNT {
            if (mask & (1u16 << vi)) == 0 {
                continue;
            }
            let Some(&m_obj) = self.mega_storage_locs[vi].get(&inst_loc) else {
                continue;
            };
            let named_loads: Vec<(Sym, u32, Ptr)> = self.mega_storage_named_loads[vi]
                .iter()
                .flat_map(|(&prop, set)| set.iter().map(move |&(lid, res)| (prop, lid, res)))
                .collect();
            for (prop, lid, res) in named_loads {
                self.project_mega_loc_named_load_deferred(lid, inst_loc, m_obj, prop, res);
            }
        }
    }

    /// Project `ReactiveWrapperGet` / `ReactiveUnwrapVal` when a mega-canary arrives on a wrapper read.
    pub(super) fn fire_mega_storage_wrapper_read_deferred(&mut self, loc: ObjLoc, dst: Ptr) {
        self.add_fact(dst, Obj::Unknown);
        match self.mega_canary_view(loc) {
            Some(Ok((group, is_rec))) => {
                let vi = group.view_idx(is_rec);
                if self.mega_storage_wrapper_gets[vi].insert(dst) {
                    for &w_loc in &self.mega_storage_wrappers[vi] {
                        self.fire_stack.push(FireStep::AddEdge(
                            Ptr::Field(w_loc, Slot::ReactiveCellVal),
                            dst,
                        ));
                    }
                }
            }
            Some(Err(group)) => {
                self.taint_mega_canary_deferred(group);
            }
            None => {}
        }
    }

    /// Non-recursively enqueue tainting of all writes in mega canary `group` (and
    /// any upstream canary groups) onto `taint_escaped_obj_deferred`'s `stack`.
    pub(super) fn enqueue_taint_mega_canary_into_stack(
        &mut self,
        group: StorageCanaryGroup,
        stack: &mut Vec<Obj>,
    ) {
        let mut grp_mask = 1u8 << group.idx();
        for _ in 0..StorageCanaryGroup::COUNT {
            let mut next = grp_mask;
            for (gi, &grp) in self.mega_storage_upstream_groups.iter().enumerate() {
                if (grp_mask & (1u8 << gi)) != 0 {
                    next |= grp;
                }
            }
            if next == grp_mask {
                break;
            }
            grp_mask = next;
        }
        for gi in 0..StorageCanaryGroup::COUNT {
            if (grp_mask & (1u8 << gi)) == 0 || self.mega_storage_tainted[gi] {
                continue;
            }
            self.mega_storage_tainted[gi] = true;
            let ptrs = self.mega_storage_write_ptrs[gi].clone();
            for vp in ptrs {
                self.register_deferred(vp, Handler::TaintEscape);
            }
            for &dobj in self.mega_storage_direct_objs[gi].iter().rev() {
                stack.push(dobj);
            }
        }
    }

    /// Non-recursively enqueue `PackedCtx::NONE` activation of all writes in mega
    /// canary `group` onto `activate_escaped_obj_deferred`'s `stack`.
    pub(super) fn enqueue_activate_mega_canary_into_stack(
        &mut self,
        group: StorageCanaryGroup,
        stack: &mut Vec<Obj>,
    ) {
        let mut grp_mask = 1u8 << group.idx();
        for _ in 0..StorageCanaryGroup::COUNT {
            let mut next = grp_mask;
            for (gi, &grp) in self.mega_storage_upstream_groups.iter().enumerate() {
                if (grp_mask & (1u8 << gi)) != 0 {
                    next |= grp;
                }
            }
            if next == grp_mask {
                break;
            }
            grp_mask = next;
        }
        for gi in 0..StorageCanaryGroup::COUNT {
            if (grp_mask & (1u8 << gi)) == 0 || self.mega_storage_activated[gi] {
                continue;
            }
            self.mega_storage_activated[gi] = true;
            let ptrs = self.mega_storage_write_ptrs[gi].clone();
            for vp in ptrs {
                self.register_deferred(vp, Handler::ActivateEscaped);
            }
            for &dobj in self.mega_storage_direct_objs[gi].iter().rev() {
                stack.push(dobj);
            }
        }
    }

    /// Idempotently taint all objects written into mega canary `group`.
    pub(super) fn taint_mega_canary_deferred(&mut self, group: StorageCanaryGroup) {
        let active = if group.is_dyn_only {
            self.is_mega_dyn_storage_channel(group.ch)
        } else {
            self.is_mega_storage_channel(group.ch)
        };
        if !active || self.mega_storage_tainted[group.idx()] {
            return;
        }
        self.taint_escaped_obj_deferred(Obj::Proto(group.top_loc(false)));
    }

    /// Idempotently activate all callables/classes written into mega canary `group`
    /// at `PackedCtx::NONE` without polluting `tainted_locs`.
    pub(super) fn activate_mega_canary_deferred(&mut self, group: StorageCanaryGroup) {
        let active = if group.is_dyn_only {
            self.is_mega_dyn_storage_channel(group.ch)
        } else {
            self.is_mega_storage_channel(group.ch)
        };
        if !self.demand_base_ctx || !active || self.mega_storage_activated[group.idx()] {
            return;
        }
        self.activate_escaped_obj_deferred(Obj::Proto(group.top_loc(false)));
    }
}
