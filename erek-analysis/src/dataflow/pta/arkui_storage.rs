//! Imperative and reactive `AppStorage` & `LocalStorage` channel modeling
//! (`ObjLoc::ArkUiStorageNamed` / `ArkUiStorageDyn` / `ObjLoc::ArkUiStorageAll`,
//! partitioned by [`StorageChannel`]) for Rung-2 PTA.
//!
//! Models heap-object flow across `AppStorage` and `LocalStorage` while
//! delegating high-fan-out `All(ch)` (`> 64` write sites) and `Dyn(ch)` (`> 8`
//! dynamic-key write pressure) buckets to [`super::arkui_storage_canary`].

use std::collections::BTreeSet;

use erek_ir::{FuncId, InstId, Sym, ValueId};

use crate::callgraph::arkui_state::{
    CandLocalStorageOp, StorageApiCall, StorageChannel, WrapperCallSite,
    is_definitely_pure_primitive_val,
};
use crate::dataflow::ifds::CallGraphOracle;

use super::arkui_storage_canary::StorageCanaryGroup;
use super::solver::{FireStep, Pta};
use super::{Handler, Obj, ObjLoc, PackedCtx, PackedFunc, Ptr, Slot};

impl<'m> Pta<'m> {
    /// Whether activation `(func, ctx)` represents a live recorded/entry
    /// execution (as opposed to a phantom unrecorded `PackedCtx::NONE` scan of
    /// an internal helper function).
    pub(super) fn is_storage_recorded(&self, func: FuncId, ctx: PackedCtx) -> bool {
        !ctx.is_none()
            || self.demand_base_ctx
            || crate::module_link::is_synthetic_harness_func(
                self.module,
                func,
                self.config.harness_func,
            )
            || self.module.func(func).is_some_and(|fd| {
                crate::module_link::is_singleton_init_func(self.module, fd)
                    || (!self.has_named_main_or_harness
                        && !fd.is_external
                        && !fd.blocks.is_empty()
                        && self.base.callers_of(func).is_empty())
            })
    }

    fn record_pending_storage_all_edge(
        &mut self,
        ch: StorageChannel,
        val_ptr: Ptr,
        is_recorded: bool,
    ) {
        let ci = ch.idx();
        if self.pending_storage_all_edges_seen[ci].insert((val_ptr, is_recorded)) {
            self.pending_storage_all_edges[ci].push((val_ptr, is_recorded));
        }
    }

    fn record_pending_storage_all_obj(&mut self, ch: StorageChannel, o: Obj, is_recorded: bool) {
        let ci = ch.idx();
        if self.pending_storage_all_objs_seen[ci].insert((o, is_recorded)) {
            self.pending_storage_all_objs[ci].push((o, is_recorded));
        }
    }

    /// Flip `dyn_storage_read_active[ch]` on (when a dynamic-key `CandLocalStorageCall`
    /// is confirmed on an actual `LocalStorage` object) and replay any buffered
    /// non-mega writes into `ObjLoc::ArkUiStorageAll(ch, false/true)`.
    pub(super) fn ensure_dyn_storage_read_active_deferred(&mut self, ch: StorageChannel) {
        let ci = ch.idx();
        if self.dyn_storage_read_active[ci] {
            return;
        }
        self.dyn_storage_read_active[ci] = true;
        if self.is_mega_storage_channel(ch) {
            return;
        }
        let edges = std::mem::take(&mut self.pending_storage_all_edges[ci]);
        self.pending_storage_all_edges_seen[ci].clear();
        for (val_ptr, is_rec) in edges {
            self.fire_stack.push(FireStep::AddEdge(
                val_ptr,
                Ptr::Field(ObjLoc::ArkUiStorageAll(ch, false), Slot::ArkUiWrapperVal),
            ));
            if is_rec {
                self.fire_stack.push(FireStep::AddEdge(
                    val_ptr,
                    Ptr::Field(ObjLoc::ArkUiStorageAll(ch, true), Slot::ArkUiWrapperVal),
                ));
            }
        }
        let objs = std::mem::take(&mut self.pending_storage_all_objs[ci]);
        self.pending_storage_all_objs_seen[ci].clear();
        for (o, is_rec) in objs {
            self.add_fact(
                Ptr::Field(ObjLoc::ArkUiStorageAll(ch, false), Slot::ArkUiWrapperVal),
                o,
            );
            if is_rec {
                self.add_fact(
                    Ptr::Field(ObjLoc::ArkUiStorageAll(ch, true), Slot::ArkUiWrapperVal),
                    o,
                );
            }
        }
    }

    /// Wire a value-level storage write (`setOrCreate` / `set` / wrapper default)
    /// during `scan`, skipping provably pure-primitive values.
    pub(super) fn wire_storage_value_write(
        &mut self,
        value: ValueId,
        ctx: PackedCtx,
        ch: StorageChannel,
        key: Option<Sym>,
        is_recorded: bool,
    ) {
        if is_definitely_pure_primitive_val(self.module, value) {
            return;
        }
        self.wire_storage_write(Ptr::Local(value, ctx), ch, key, is_recorded);
    }

    /// Wire a pointer-backed storage write during `scan`.
    pub(super) fn wire_storage_write(
        &mut self,
        val_ptr: Ptr,
        ch: StorageChannel,
        key: Option<Sym>,
        is_recorded: bool,
    ) {
        match key {
            Some(ksym) => {
                self.add_edge(
                    val_ptr,
                    Ptr::Field(
                        ObjLoc::ArkUiStorageNamed(ch, ksym, false),
                        Slot::ArkUiWrapperVal,
                    ),
                );
                if is_recorded {
                    self.add_edge(
                        val_ptr,
                        Ptr::Field(
                            ObjLoc::ArkUiStorageNamed(ch, ksym, true),
                            Slot::ArkUiWrapperVal,
                        ),
                    );
                }
            }
            None => {
                if self.is_mega_dyn_storage_channel(ch) {
                    self.seed_mega_dyn_canary(ch, is_recorded);
                    self.record_mega_canary_write_ptr(
                        val_ptr,
                        StorageCanaryGroup::dyn_group(ch),
                        is_recorded,
                    );
                } else {
                    self.add_edge(
                        val_ptr,
                        Ptr::Field(ObjLoc::ArkUiStorageDyn(ch, false), Slot::ArkUiWrapperVal),
                    );
                    if is_recorded {
                        self.add_edge(
                            val_ptr,
                            Ptr::Field(ObjLoc::ArkUiStorageDyn(ch, true), Slot::ArkUiWrapperVal),
                        );
                    }
                }
            }
        }
        if self.is_mega_storage_channel(ch) {
            self.record_mega_canary_write_ptr(
                val_ptr,
                StorageCanaryGroup::all_group(ch),
                is_recorded,
            );
        } else if self.dyn_storage_read_active[ch.idx()] {
            self.add_edge(
                val_ptr,
                Ptr::Field(ObjLoc::ArkUiStorageAll(ch, false), Slot::ArkUiWrapperVal),
            );
            if is_recorded {
                self.add_edge(
                    val_ptr,
                    Ptr::Field(ObjLoc::ArkUiStorageAll(ch, true), Slot::ArkUiWrapperVal),
                );
            }
        } else {
            self.record_pending_storage_all_edge(ch, val_ptr, is_recorded);
        }
    }

    /// Wire a value-level storage write inside `drain_fires` via `self.fire_stack`,
    /// skipping provably pure-primitive values.
    pub(super) fn wire_storage_value_write_deferred(
        &mut self,
        value: ValueId,
        ctx: PackedCtx,
        ch: StorageChannel,
        key: Option<Sym>,
        is_recorded: bool,
    ) {
        if is_definitely_pure_primitive_val(self.module, value) {
            return;
        }
        self.wire_storage_write_deferred(Ptr::Local(value, ctx), ch, key, is_recorded);
    }

    /// Wire a pointer-backed storage write inside `drain_fires` via `self.fire_stack` (zero recursion).
    pub(super) fn wire_storage_write_deferred(
        &mut self,
        val_ptr: Ptr,
        ch: StorageChannel,
        key: Option<Sym>,
        is_recorded: bool,
    ) {
        match key {
            Some(ksym) => {
                self.fire_stack.push(FireStep::AddEdge(
                    val_ptr,
                    Ptr::Field(
                        ObjLoc::ArkUiStorageNamed(ch, ksym, false),
                        Slot::ArkUiWrapperVal,
                    ),
                ));
                if is_recorded {
                    self.fire_stack.push(FireStep::AddEdge(
                        val_ptr,
                        Ptr::Field(
                            ObjLoc::ArkUiStorageNamed(ch, ksym, true),
                            Slot::ArkUiWrapperVal,
                        ),
                    ));
                }
            }
            None => {
                if self.is_mega_dyn_storage_channel(ch) {
                    self.seed_mega_dyn_canary(ch, is_recorded);
                    self.record_mega_canary_write_ptr_deferred(
                        val_ptr,
                        StorageCanaryGroup::dyn_group(ch),
                        is_recorded,
                    );
                } else {
                    self.fire_stack.push(FireStep::AddEdge(
                        val_ptr,
                        Ptr::Field(ObjLoc::ArkUiStorageDyn(ch, false), Slot::ArkUiWrapperVal),
                    ));
                    if is_recorded {
                        self.fire_stack.push(FireStep::AddEdge(
                            val_ptr,
                            Ptr::Field(ObjLoc::ArkUiStorageDyn(ch, true), Slot::ArkUiWrapperVal),
                        ));
                    }
                }
            }
        }
        if self.is_mega_storage_channel(ch) {
            self.record_mega_canary_write_ptr_deferred(
                val_ptr,
                StorageCanaryGroup::all_group(ch),
                is_recorded,
            );
        } else if self.dyn_storage_read_active[ch.idx()] {
            self.fire_stack.push(FireStep::AddEdge(
                val_ptr,
                Ptr::Field(ObjLoc::ArkUiStorageAll(ch, false), Slot::ArkUiWrapperVal),
            ));
            if is_recorded {
                self.fire_stack.push(FireStep::AddEdge(
                    val_ptr,
                    Ptr::Field(ObjLoc::ArkUiStorageAll(ch, true), Slot::ArkUiWrapperVal),
                ));
            }
        } else {
            self.record_pending_storage_all_edge(ch, val_ptr, is_recorded);
        }
    }

    /// Propagate a direct object `o` written into a two-way `storage_link_wrappers`
    /// cell (`w.set(o)` or `initVal = o`) inside `drain_fires`.
    pub(super) fn fire_storage_direct_obj_write_deferred(
        &mut self,
        o: Obj,
        ch: StorageChannel,
        key: Option<Sym>,
        is_recorded: bool,
    ) {
        if key.is_some()
            && let Obj::Proto(ObjLoc::ArkUiStorageDyn(src_ch, src_rec)) = o
            && self.is_mega_dyn_storage_channel(src_ch)
            && src_ch == ch
            && (!is_recorded || src_rec)
        {
            return;
        }
        match key {
            Some(ksym) => {
                self.add_fact(
                    Ptr::Field(
                        ObjLoc::ArkUiStorageNamed(ch, ksym, false),
                        Slot::ArkUiWrapperVal,
                    ),
                    o,
                );
                if is_recorded {
                    self.add_fact(
                        Ptr::Field(
                            ObjLoc::ArkUiStorageNamed(ch, ksym, true),
                            Slot::ArkUiWrapperVal,
                        ),
                        o,
                    );
                }
            }
            None => {
                if self.is_mega_dyn_storage_channel(ch) {
                    self.seed_mega_dyn_canary(ch, is_recorded);
                    self.record_mega_canary_direct_obj_deferred(
                        o,
                        StorageCanaryGroup::dyn_group(ch),
                        is_recorded,
                    );
                } else {
                    self.add_fact(
                        Ptr::Field(ObjLoc::ArkUiStorageDyn(ch, false), Slot::ArkUiWrapperVal),
                        o,
                    );
                    if is_recorded {
                        self.add_fact(
                            Ptr::Field(ObjLoc::ArkUiStorageDyn(ch, true), Slot::ArkUiWrapperVal),
                            o,
                        );
                    }
                }
            }
        }
        if self.is_mega_storage_channel(ch) {
            self.record_mega_canary_direct_obj_deferred(
                o,
                StorageCanaryGroup::all_group(ch),
                is_recorded,
            );
        } else if self.dyn_storage_read_active[ch.idx()] {
            self.add_fact(
                Ptr::Field(ObjLoc::ArkUiStorageAll(ch, false), Slot::ArkUiWrapperVal),
                o,
            );
            if is_recorded {
                self.add_fact(
                    Ptr::Field(ObjLoc::ArkUiStorageAll(ch, true), Slot::ArkUiWrapperVal),
                    o,
                );
            }
        } else {
            self.record_pending_storage_all_obj(ch, o, is_recorded);
        }
    }

    /// Wire a storage read (`get` / wrapper `.get()`) during `scan`.
    pub(super) fn wire_storage_read(
        &mut self,
        dst_ptr: Ptr,
        ch: StorageChannel,
        key: Option<Sym>,
        is_recorded: bool,
    ) {
        match key {
            Some(ksym) => {
                self.add_edge(
                    Ptr::Field(
                        ObjLoc::ArkUiStorageNamed(ch, ksym, is_recorded),
                        Slot::ArkUiWrapperVal,
                    ),
                    dst_ptr,
                );
                self.add_edge(
                    Ptr::Field(
                        ObjLoc::ArkUiStorageDyn(ch, is_recorded),
                        Slot::ArkUiWrapperVal,
                    ),
                    dst_ptr,
                );
            }
            None => {
                if self.is_mega_storage_channel(ch) {
                    self.add_fact(dst_ptr, Obj::Unknown);
                    self.add_fact(
                        dst_ptr,
                        Obj::Proto(ObjLoc::ArkUiStorageAll(ch, is_recorded)),
                    );
                } else {
                    self.add_edge(
                        Ptr::Field(
                            ObjLoc::ArkUiStorageAll(ch, is_recorded),
                            Slot::ArkUiWrapperVal,
                        ),
                        dst_ptr,
                    );
                }
            }
        }
    }

    /// Wire a storage read inside `drain_fires` via `self.fire_stack` (zero recursion).
    pub(super) fn wire_storage_read_deferred(
        &mut self,
        dst_ptr: Ptr,
        ch: StorageChannel,
        key: Option<Sym>,
        is_recorded: bool,
    ) {
        match key {
            Some(ksym) => {
                self.fire_stack.push(FireStep::AddEdge(
                    Ptr::Field(
                        ObjLoc::ArkUiStorageNamed(ch, ksym, is_recorded),
                        Slot::ArkUiWrapperVal,
                    ),
                    dst_ptr,
                ));
                self.fire_stack.push(FireStep::AddEdge(
                    Ptr::Field(
                        ObjLoc::ArkUiStorageDyn(ch, is_recorded),
                        Slot::ArkUiWrapperVal,
                    ),
                    dst_ptr,
                ));
            }
            None => {
                if self.is_mega_storage_channel(ch) {
                    self.add_fact(dst_ptr, Obj::Unknown);
                    self.add_fact(
                        dst_ptr,
                        Obj::Proto(ObjLoc::ArkUiStorageAll(ch, is_recorded)),
                    );
                } else {
                    self.fire_stack.push(FireStep::AddEdge(
                        Ptr::Field(
                            ObjLoc::ArkUiStorageAll(ch, is_recorded),
                            Slot::ArkUiWrapperVal,
                        ),
                        dst_ptr,
                    ));
                }
            }
        }
    }

    /// Activate storage writer functions on `ch` in sliced mode when a storage
    /// read is scanned, scoping to key-specific + dynamic writers when `key` is
    /// statically known.
    pub(super) fn activate_storage_writers_for_key_if_sliced(
        &mut self,
        caller_func: FuncId,
        ch: StorageChannel,
        key: Option<Sym>,
        sliced: bool,
        next_dyn_hop: u8,
    ) {
        if !sliced {
            return;
        }
        match key {
            Some(ksym) => {
                let keyed: Vec<FuncId> = self.arkui.storage_writer_funcs_for_key(ch, ksym).to_vec();
                let dyn_w: Vec<FuncId> = self.arkui.dyn_storage_writer_funcs(ch).to_vec();
                for wf in keyed.into_iter().chain(dyn_w) {
                    if wf != caller_func {
                        self.activate_sliced(caller_func, wf, PackedCtx::NONE, next_dyn_hop);
                    }
                }
            }
            None => {
                let writers: Vec<FuncId> = self.arkui.all_storage_writer_funcs(ch).to_vec();
                for wf in writers {
                    if wf != caller_func {
                        self.activate_sliced(caller_func, wf, PackedCtx::NONE, next_dyn_hop);
                    }
                }
            }
        }
    }

    /// Scan a `StorageBacked` wrapper creation call (`createStorageLink`, `AppStorage.prop`, …).
    pub(super) fn scan_storage_backed_wrapper(
        &mut self,
        w_loc: ObjLoc,
        ctx: PackedCtx,
        wc: WrapperCallSite,
        is_recorded: bool,
        sliced: bool,
        next_dyn_hop: u8,
    ) {
        let func = wc.func;
        let cell_ptr = Ptr::Field(w_loc, Slot::ArkUiWrapperVal);
        let Some(ch) = wc.storage_channel else {
            self.add_fact(cell_ptr, Obj::Unknown);
            if let Some(init_v) = wc.init_arg {
                let init_ptr = Ptr::Local(init_v, ctx);
                self.register(
                    init_ptr,
                    Handler::ArkUiInitWrapper {
                        cell_loc: w_loc,
                        two_way: false,
                    },
                );
                self.register(init_ptr, Handler::TaintEscape);
            }
            return;
        };

        self.activate_storage_writers_for_key_if_sliced(
            func,
            ch,
            wc.storage_key,
            sliced,
            next_dyn_hop,
        );
        if wc.storage_two_way {
            self.storage_link_wrappers
                .entry(w_loc)
                .or_default()
                .insert((ch, wc.storage_key, is_recorded));
        }
        if let Some(init_v) = wc.init_arg {
            self.wire_storage_value_write(init_v, ctx, ch, wc.storage_key, is_recorded);
        }
        self.wire_storage_read(cell_ptr, ch, wc.storage_key, is_recorded);
    }

    /// Try to handle a statically confirmed `AppStorage` or `LocalStorage` call
    /// (`setOrCreate`, `set`, `get`, `GetShared`, `new LocalStorage`, `keys`, `has`, …).
    pub(super) fn try_scan_storage_call(
        &mut self,
        func: FuncId,
        iid: InstId,
        ctx: PackedCtx,
        result: Option<ValueId>,
        sliced: bool,
        next_dyn_hop: u8,
    ) -> bool {
        let Some(sac) = self.arkui.storage_api_call(iid) else {
            return false;
        };
        let is_recorded = self.is_storage_recorded(func, ctx);
        let local = |v: ValueId| Ptr::Local(v, ctx);
        match sac {
            StorageApiCall::Write {
                channel,
                key,
                value,
            } => {
                self.wire_storage_value_write(value, ctx, channel, key, is_recorded);
            }
            StorageApiCall::Read { channel, key } => {
                self.activate_storage_writers_for_key_if_sliced(
                    func,
                    channel,
                    key,
                    sliced,
                    next_dyn_hop,
                );
                if let Some(r) = result {
                    self.wire_storage_read(local(r), channel, key, is_recorded);
                }
            }
            StorageApiCall::GetShared => {
                let ls_loc = ObjLoc::Site(iid, ctx);
                self.local_storage_locs.insert(ls_loc);
                if let Some(r) = result {
                    self.add_fact(
                        local(r),
                        Obj::Site {
                            site: iid,
                            ctx,
                            callable: PackedFunc::NONE,
                            keyed: true,
                        },
                    );
                }
            }
            StorageApiCall::NewLocalStorage { init_obj } => {
                let ls_loc = ObjLoc::Site(iid, ctx);
                self.local_storage_locs.insert(ls_loc);
                if let Some(r) = result {
                    self.add_fact(
                        local(r),
                        Obj::Site {
                            site: iid,
                            ctx,
                            callable: PackedFunc::NONE,
                            keyed: true,
                        },
                    );
                }
                if let Some(init_v) = init_obj
                    && !is_definitely_pure_primitive_val(self.module, init_v)
                {
                    self.register(local(init_v), Handler::ArkUiStorageInitObj { is_recorded });
                }
            }
            StorageApiCall::Keys => {
                if let Some(r) = result {
                    self.add_fact(
                        local(r),
                        Obj::Site {
                            site: iid,
                            ctx,
                            callable: PackedFunc::NONE,
                            keyed: true,
                        },
                    );
                }
            }
            StorageApiCall::PrimitiveNoop => {}
        }
        true
    }

    /// Register a dynamic `LocalStorage` candidate handler when `iid` may receive
    /// a `LocalStorage` instance via parameters or heap fields (activating writers
    /// lazily only when a confirmed `LocalStorage` instance actually arrives).
    pub(super) fn scan_cand_local_storage_call(
        &mut self,
        func: FuncId,
        iid: InstId,
        ctx: PackedCtx,
        next_dyn_hop: u8,
    ) {
        let Some(cand) = self.arkui.cand_local_storage_call(iid) else {
            return;
        };
        let is_recorded = self.is_storage_recorded(func, ctx);
        self.register(
            Ptr::Local(cand.recv, ctx),
            Handler::ArkUiDynamicStorageCall {
                call_site: iid,
                caller_ctx: ctx,
                is_recorded,
                next_dyn_hop,
            },
        );
    }

    pub(super) fn is_untainted_local_storage_obj(&self, o: Obj, method_sym: Sym) -> bool {
        let Some(loc) = o.loc() else {
            return false;
        };
        self.local_storage_locs.contains(&loc)
            && !self.tainted_locs.contains(&loc)
            && !self.loc_accessors.contains_key(&(loc, method_sym))
            && !self.buckets.get(&loc).is_some_and(|b: &BTreeSet<Slot>| {
                b.contains(&Slot::Named(method_sym)) || b.contains(&Slot::Dynamic)
            })
    }

    /// Execute one storage `Handler` step (`ArkUiStorageInitObj` or
    /// `ArkUiDynamicStorageCall`) inside `drain_fires` without recursion.
    pub(super) fn fire_storage_handler(&mut self, handler_id: u32, handler: Handler, o: Obj) {
        match handler {
            Handler::ArkUiStorageInitObj { is_recorded } => {
                let ch = StorageChannel::Local;
                match o.loc() {
                    Some(src_loc) => {
                        if let Some(src_grp) = self.mega_canary_group(src_loc) {
                            self.taint_mega_canary_deferred(src_grp);
                            self.taint_storage_dyn_deferred(ch, is_recorded);
                            return;
                        }
                        self.dyn_loads_by_obj
                            .entry(src_loc)
                            .or_default()
                            .insert((handler_id, o));
                        let slots: Vec<Slot> = self
                            .buckets
                            .get(&src_loc)
                            .map(|b| {
                                b.iter()
                                    .copied()
                                    .filter(|s| {
                                        !matches!(s, Slot::Private(_) | Slot::ArkUiWrapperVal)
                                    })
                                    .collect()
                            })
                            .unwrap_or_default();
                        for slot in slots {
                            let src_ptr = Ptr::Field(src_loc, slot);
                            match slot {
                                Slot::Named(ksym) => {
                                    self.wire_storage_write_deferred(
                                        src_ptr,
                                        ch,
                                        Some(ksym),
                                        is_recorded,
                                    );
                                }
                                Slot::Index | Slot::Dynamic => {
                                    self.wire_storage_write_deferred(
                                        src_ptr,
                                        ch,
                                        None,
                                        is_recorded,
                                    );
                                }
                                Slot::Private(_) | Slot::ArkUiWrapperVal => {}
                            }
                        }
                        if self.loc_accessor_funcs.contains_key(&src_loc) {
                            let mut own_getter_props: BTreeSet<Sym> = BTreeSet::new();
                            for (&(loc, prop), &(gfid, _)) in &self.loc_accessors {
                                if loc == src_loc && gfid.is_some() {
                                    own_getter_props.insert(prop);
                                }
                            }
                            let is_mega = self.is_mega_storage_channel(ch);
                            let has_dyn_read = self.dyn_storage_read_active[ch.idx()];
                            for ksym in own_getter_props {
                                let named_false = Ptr::Field(
                                    ObjLoc::ArkUiStorageNamed(ch, ksym, false),
                                    Slot::ArkUiWrapperVal,
                                );
                                self.fire_load_named_accessor(
                                    handler_id,
                                    o,
                                    src_loc,
                                    ksym,
                                    named_false,
                                );
                                if is_recorded {
                                    let named_true = Ptr::Field(
                                        ObjLoc::ArkUiStorageNamed(ch, ksym, true),
                                        Slot::ArkUiWrapperVal,
                                    );
                                    self.fire_load_named_accessor(
                                        handler_id, o, src_loc, ksym, named_true,
                                    );
                                    if is_mega {
                                        self.record_mega_canary_write_ptr_deferred(
                                            named_true,
                                            StorageCanaryGroup::all_group(ch),
                                            true,
                                        );
                                    } else if has_dyn_read {
                                        self.fire_stack.push(FireStep::AddEdge(
                                            named_true,
                                            Ptr::Field(
                                                ObjLoc::ArkUiStorageAll(ch, true),
                                                Slot::ArkUiWrapperVal,
                                            ),
                                        ));
                                    } else {
                                        self.record_pending_storage_all_edge(ch, named_true, true);
                                    }
                                }
                                if is_mega {
                                    self.record_mega_canary_write_ptr_deferred(
                                        named_false,
                                        StorageCanaryGroup::all_group(ch),
                                        false,
                                    );
                                } else if has_dyn_read {
                                    self.fire_stack.push(FireStep::AddEdge(
                                        named_false,
                                        Ptr::Field(
                                            ObjLoc::ArkUiStorageAll(ch, false),
                                            Slot::ArkUiWrapperVal,
                                        ),
                                    ));
                                } else {
                                    self.record_pending_storage_all_edge(ch, named_false, false);
                                }
                            }
                        }
                        if self.tainted_locs.contains(&src_loc) {
                            self.taint_storage_dyn_deferred(ch, is_recorded);
                        }
                    }
                    None => {
                        if matches!(o, Obj::Unknown | Obj::GlobalThis) {
                            self.taint_storage_dyn_deferred(ch, is_recorded);
                        }
                    }
                }
            }
            Handler::ArkUiDynamicStorageCall {
                call_site,
                caller_ctx,
                is_recorded,
                next_dyn_hop,
            } => {
                let Some(cand) = self.arkui.cand_local_storage_call(call_site) else {
                    return;
                };
                if !self.is_untainted_local_storage_obj(o, cand.method_sym) {
                    return;
                }
                let ch = StorageChannel::Local;
                if let CandLocalStorageOp::Read { key } | CandLocalStorageOp::Wrapper { key, .. } =
                    cand.op
                {
                    if key.is_none() {
                        self.ensure_dyn_storage_read_active_deferred(ch);
                    }
                    self.activate_storage_writers_for_key_if_sliced(
                        cand.func,
                        ch,
                        key,
                        self.slice_allow.is_some(),
                        next_dyn_hop,
                    );
                }
                let result_opt = self.module.inst(call_site).and_then(|i| i.result);
                match cand.op {
                    CandLocalStorageOp::Write { key, value } => {
                        self.wire_storage_value_write_deferred(
                            value,
                            caller_ctx,
                            ch,
                            key,
                            is_recorded,
                        );
                    }
                    CandLocalStorageOp::Read { key } => {
                        if let Some(r) = result_opt {
                            self.wire_storage_read_deferred(
                                Ptr::Local(r, caller_ctx),
                                ch,
                                key,
                                is_recorded,
                            );
                        }
                    }
                    CandLocalStorageOp::Wrapper {
                        key,
                        init_arg,
                        two_way,
                    } => {
                        let w_loc = ObjLoc::Site(call_site, caller_ctx);
                        self.wrapper_locs.insert(w_loc);
                        if two_way {
                            self.storage_link_wrappers
                                .entry(w_loc)
                                .or_default()
                                .insert((ch, key, is_recorded));
                        }
                        if let Some(r) = result_opt {
                            self.add_fact(
                                Ptr::Local(r, caller_ctx),
                                Obj::Site {
                                    site: call_site,
                                    ctx: caller_ctx,
                                    callable: PackedFunc::NONE,
                                    keyed: true,
                                },
                            );
                        }
                        if let Some(init_v) = init_arg {
                            self.wire_storage_value_write_deferred(
                                init_v,
                                caller_ctx,
                                ch,
                                key,
                                is_recorded,
                            );
                        }
                        self.wire_storage_read_deferred(
                            Ptr::Field(w_loc, Slot::ArkUiWrapperVal),
                            ch,
                            key,
                            is_recorded,
                        );
                    }
                    CandLocalStorageOp::Keys => {
                        if let Some(r) = result_opt {
                            self.add_fact(
                                Ptr::Local(r, caller_ctx),
                                Obj::Site {
                                    site: call_site,
                                    ctx: caller_ctx,
                                    callable: PackedFunc::NONE,
                                    keyed: true,
                                },
                            );
                        }
                    }
                    CandLocalStorageOp::PrimitiveNoop => {}
                }
            }
            _ => {}
        }
    }

    pub(super) fn taint_storage_dyn_deferred(&mut self, ch: StorageChannel, is_recorded: bool) {
        self.add_fact(
            Ptr::Field(ObjLoc::ArkUiStorageDyn(ch, false), Slot::ArkUiWrapperVal),
            Obj::Unknown,
        );
        if is_recorded {
            self.add_fact(
                Ptr::Field(ObjLoc::ArkUiStorageDyn(ch, true), Slot::ArkUiWrapperVal),
                Obj::Unknown,
            );
        }
        if self.is_mega_storage_channel(ch) {
            return;
        }
        if self.dyn_storage_read_active[ch.idx()] {
            self.add_fact(
                Ptr::Field(ObjLoc::ArkUiStorageAll(ch, false), Slot::ArkUiWrapperVal),
                Obj::Unknown,
            );
            if is_recorded {
                self.add_fact(
                    Ptr::Field(ObjLoc::ArkUiStorageAll(ch, true), Slot::ArkUiWrapperVal),
                    Obj::Unknown,
                );
            }
        } else {
            self.record_pending_storage_all_obj(ch, Obj::Unknown, is_recorded);
        }
    }
}
