//! ArkUI (`ViewPU` / `View` / `BaseCustomDialog`) reactive property bridge,
//! bidirectional `@Provide` / `@Consume` & `@Link`, and `AppStorage` / `LocalStorage`
//! taint transfer helpers (`#97`, `#99`).
//!
//! Complements [`abcd_analysis::callgraph::ArkUiPropertyIndex`] and Rung-2 PTA
//! reactive state resolution so scalar and heap taint stored through `@State`,
//! `@Prop`, `@Link`, `@ObjectLink`, `@Provide`, `@Consume`, `AppStorage`,
//! `LocalStorage`, and `ObservedObject.GetRawObject` propagates end-to-end
//! across `prop <-> __prop` prototype accessors and cross-component channels.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use abcd_analysis::callgraph::{ArkUiPropertyIndex, ArkUiWrapperKind};
use abcd_analysis::dataflow::StaticLexEnvIndex;
use abcd_analysis::dataflow::heap::{AllocSiteSet, FieldChain, FieldKey, peel_movs};
use abcd_analysis::dataflow::ifds::FlowSink;
use abcd_analysis::module_link::ModuleLinkTable;
use abcd_ir::{CallKind, ClassId, Const, FuncId, InstId, Module, Op, Sym, ValueDef, ValueId};

use crate::fact::{Fact, TaintBase, TaintFact};
use crate::oracle::Oracle;

pub(super) use super::arkui_ohos::{
    APP_STORAGE_ANY_SYM, LOCAL_STORAGE_ANY_SYM, PROVIDE_ANY_SYM, StorageChannel,
    is_app_storage_sym, is_local_storage_sym, is_provide_sym, is_storage_sym,
};
use super::arkui_ohos::{
    is_nullish_val, is_observed_get_raw_object, is_plausible_view_this_recv, is_sdk_storage_ident,
    is_storage_bookkeeping_method_name, matches_channel_sym, member_call_recv_and_name,
    provide_sym, storage_any_sym, storage_sym, storage_sym_or_any,
};
use super::arkui_storage::{
    StorageHandleInfo, WrapperReadPruneCtx, collect_local_storage_and_shadowing,
    propagate_storage_handle_vals, prune_pure_wrapper_channel_reads,
};
use super::arkui_view::{
    DeclareWatchInfo, ForEachUpdateInfo, LazyForEachCreateInfo, LazyForEachPopInfo,
    ParamSyncCallInfo, RenderClosureInfo,
};
use super::lex_env::is_synthetic_slot_sym;
use super::{FuncBitSet, TaintProblem};

type ScopedPropKey = (ClassId, Option<InstId>, Sym);

/// Compact pre-indexed ArkUI reactive taint transfer tables for [`TaintProblem`].
#[derive(Default)]
pub(super) struct ArkUiTaintIndex {
    /// Retained whole-module [`ArkUiPropertyIndex`] reused by [`TaintProblem::ensure_closed_dispatch`]
    /// and released by [`TaintProblem::shrink_for_path_replay`].
    prop_idx: Option<ArkUiPropertyIndex>,
    /// Bidirectional `prop <-> backing_prop` peers from `ReactiveAccessorBridge`s.
    bridged_peers: HashMap<Sym, Vec<Sym>>,
    /// Backing wrapper property symbols (`__prop`) across reactive bridges and wrapper stores.
    pub(super) backing_props: HashSet<Sym>,
    /// Enclosing `DefineClass` / `DefineSendableClass` site per `FuncId::index()`.
    func_class_sites: Vec<Option<InstId>>,
    /// Reactive wrapper creation instruction sites.
    pub(super) wrapper_sites: HashSet<InstId>,
    /// Wrapper SSA values (`New` / `initializeConsume` / `create*Storage*` results).
    pub(super) wrapper_val_sites: HashSet<ValueId>,
    /// Wrapper constructor/factory call sites (`iid -> initial/synced arg`).
    pub(super) wrapper_init_args: HashMap<InstId, ValueId>,
    /// Call sites reading a synthetic `@Provide`/`@Consume` or `AppStorage`/`LocalStorage`
    /// channel directly into `result` (`initializeConsume`, `AppStorage.get`, `createStorage*`, …).
    pub(super) channel_read_calls: HashMap<InstId, Sym>,
    /// Call sites writing an operand into a synthetic channel (`addProvidedVar`,
    /// `AppStorage.setOrCreate`, `AppStorage.set`, `setAndLink`, `createStorage*` default, …).
    pub(super) channel_write_calls: HashMap<InstId, Vec<(Sym, ValueId)>>,
    /// Confirmed unshadowed `setOrCreate` / `SetOrCreate` / `set` / `Set` calls (`iid -> ch`).
    pub(super) confirmed_storage_writes: HashMap<InstId, StorageChannel>,
    /// Confirmed unshadowed `get` / `Get` calls (`iid -> ch`).
    pub(super) confirmed_storage_reads: HashMap<InstId, StorageChannel>,
    /// Post-read field-store load sites that induced a dynamic storage write (`(load_iid, sym)`).
    pub(super) post_read_dyn_loads: Vec<(InstId, Sym)>,
    /// Call sites to thin `AppStorage` / `LocalStorage` forwarding wrappers specialized to constant keys.
    pub(super) specialized_thin_storage_calls: HashSet<InstId>,
    /// Internal `inner_call`s of fully-specialized thin storage wrappers pruned from `ANY_SYM` tables.
    pub(super) pruned_thin_storage_inner_calls: HashSet<InstId>,
    /// Whether any `@Provide`/`@Consume` write used a dynamic alias (`PROVIDE_ANY_SYM`).
    pub(super) has_dynamic_provider: bool,
    /// Whether any `AppStorage` write used a dynamic key (`APP_STORAGE_ANY_SYM`).
    pub(super) has_dynamic_app_storage_writer: bool,
    /// Whether any `LocalStorage` write used a dynamic key (`LOCAL_STORAGE_ANY_SYM`).
    pub(super) has_dynamic_local_storage_writer: bool,
    /// Functions reading a dynamic `@Consume`/`@Provide` (`PROVIDE_ANY_SYM`).
    dynamic_consumer_funcs: Vec<FuncId>,
    /// Functions reading a dynamic `AppStorage` key (`APP_STORAGE_ANY_SYM`).
    pub(super) dynamic_app_storage_reader_funcs: Vec<FuncId>,
    /// Functions reading a dynamic `LocalStorage` key (`LOCAL_STORAGE_ANY_SYM`).
    pub(super) dynamic_local_storage_reader_funcs: Vec<FuncId>,
    /// `(consume_call_iid, provider_call_iid, provider_val)` triples for `HeapSiteIndex::store_edges`.
    consume_provider_links: Vec<(InstId, InstId, ValueId)>,
    /// All `(channel_sym, inst_id, stored_value)` writes for seeding `raw_globals` (`escape.rs`)
    /// and post-store heap-site reads across `@Provide`/`@Consume`/`AppStorage`/`LocalStorage`.
    pub(super) channel_value_operands: Vec<(Sym, InstId, ValueId)>,
    /// Per-channel `(inst_id, stored_value)` writes for post-store heap-site matching.
    pub(super) channel_writes_by_sym: HashMap<Sym, Vec<(InstId, ValueId)>>,
    /// `(ClassId, Option<DefineClass InstId>, prop_or_backing) -> synthetic syms` readable at `LoadProp`.
    pub(super) readable_channel_props: HashMap<ScopedPropKey, Vec<Sym>>,
    /// `(ClassId, Option<DefineClass InstId>, prop_or_backing) -> synthetic syms` writable at `StoreProp`/`.set()`.
    pub(super) writable_channel_props: HashMap<ScopedPropKey, Vec<Sym>>,
    /// Wrapper SSA values directly bound to readable synthetic channels (`w.get()`).
    pub(super) readable_wrapper_vals: HashMap<ValueId, Vec<Sym>>,
    /// Wrapper SSA values directly bound to writable synthetic channels (`w.set(v)`).
    pub(super) writable_wrapper_vals: HashMap<ValueId, Vec<Sym>>,
    /// `(synthetic_sym, reader_func)` entries to seed into `GlobalReaderIndex::by_sym`.
    pub(super) provide_global_readers: Vec<(Sym, FuncId)>,
    /// `w.get()` / `w.getUnmonitored()` calls on reactive wrappers (`iid -> wrapper_recv`).
    pub(super) wrapper_get_calls: HashMap<InstId, ValueId>,
    /// `w.set(val)` / `w.reset(val)` calls on reactive wrappers (`iid -> (wrapper_recv, val)`).
    pub(super) wrapper_set_calls: HashMap<InstId, (ValueId, ValueId)>,
    /// `ObservedObject.GetRawObject(arg)` calls (`iid -> arg`).
    pub(super) get_raw_object_calls: HashMap<InstId, ValueId>,
    /// `@Link` (`SynchedTwoWay`) wrapper creation sites `(child_wrapper_site, init_arg)`.
    synched_two_way_inits: Vec<(InstId, ValueId)>,
    /// Fast map `child_wrapper_site -> init_arg` for `.set(v)` reverse sync.
    synched_two_way_by_site: HashMap<InstId, ValueId>,
    /// `@Link`-backed component properties `(ClassId, Option<DefineClass>, prop) -> [(child_w_site, init_arg)]`.
    synched_two_way_props: HashMap<ScopedPropKey, Vec<(InstId, ValueId)>>,
    /// Where each wrapper allocation site `w_site` is stored on an owner object:
    /// `w_site -> [(store_iid, owner_obj, prop_or_bridged_peer)]`.
    wrapper_owner_props: HashMap<InstId, Vec<(InstId, ValueId, Sym)>>,
    /// Modeled `LazyForEach.create` sites (`create_iid -> info`).
    pub(super) lazy_creates: HashMap<InstId, LazyForEachCreateInfo>,
    /// Modeled `LazyForEach.pop` sites (`pop_iid -> info`).
    pub(super) lazy_pops: HashMap<InstId, LazyForEachPopInfo>,
    /// Implicit liveness uses (`pop_iid -> [create_result]`) for `LocalLiveness`.
    pub(super) lazy_pop_uses: HashMap<InstId, Vec<ValueId>>,
    /// Synthetic `LAZY_BRIDGE_VAL_TAG` value -> paired `pop_iid` lifetime end.
    pub(super) synthetic_lazy_bridge_end: HashMap<ValueId, InstId>,
    /// Unshadowed 1-arg `ViewPU.create` / `ViewV2.create` / `View.create` / `BaseCustomDialog.create` calls.
    pub(super) view_create_calls: HashSet<InstId>,
    /// Unshadowed `Context.animateTo` / `Context.animateToImmediately` calls (`iid -> [cb, onFinish]`).
    pub(super) animate_to_calls: HashMap<InstId, Vec<FuncId>>,
    /// Modeled `this.declareWatch(propName, watchCb)` sites (`iid -> info`).
    pub(super) declare_watch_calls: HashMap<InstId, DeclareWatchInfo>,
    /// Modeled `this.observeComponentCreation*` / `this.ifElseBranchUpdateFunction` sites.
    pub(super) render_closure_calls: HashMap<InstId, RenderClosureInfo>,
    /// Modeled `this.forEachUpdateFunction` sites.
    pub(super) foreach_update_calls: HashMap<InstId, ForEachUpdateInfo>,
    /// Modeled `this.initParam` / `this.updateParam` (`ViewV2`) sites.
    pub(super) param_sync_calls: HashMap<InstId, ParamSyncCallInfo>,
    /// Imperative `AppStorage` / `LocalStorage` reactive handle allocation sites.
    pub(super) storage_handles: HashMap<InstId, StorageHandleInfo>,
    /// `h.get()` / `h.getUnmonitored()` calls resolved to storage handle sites.
    pub(super) handle_get_calls: HashMap<InstId, Vec<InstId>>,
    /// `h.set(val)` / `h.reset(val)` calls resolved to `(handle_sites, val)`.
    pub(super) handle_set_calls: HashMap<InstId, (Vec<InstId>, ValueId)>,
    /// `(store_iid, owner_obj, handle_sites)` for `HeapSiteIndex::store_edges`.
    handle_prop_stores: Vec<(InstId, ValueId, Vec<InstId>)>,
    /// Unshadowed `new LocalStorage(...)` constructor calls.
    local_storage_new_calls: HashSet<InstId>,
    /// Unshadowed `new LocalStorage(initObj)` calls (`iid -> initObj`).
    pub(super) local_storage_new_inits: HashMap<InstId, ValueId>,
    /// Modeled direct-SDK `super(...)` constructor calls (`iid -> own_this`).
    pub(super) sdk_super_ctor_calls: HashMap<InstId, Option<ValueId>>,
    /// Pure void/primitive `ViewPU`, OHOS SDK `super`, wrapper, and storage bookkeeping calls.
    pub(super) bookkeeping_noop_calls: HashSet<InstId>,
    /// Packed `InstId::index() -> bool` bitset of all modeled ArkUI call sites (`#99`).
    pub(super) modeled_call_bits: FuncBitSet,
    /// Packed `InstId::index() -> bool` bitset of ArkUI call sites with CTR transfers (`#99`).
    pub(super) ctr_call_bits: FuncBitSet,
}

impl ArkUiTaintIndex {
    pub(super) fn shrink_for_path_replay(&mut self) {
        self.prop_idx = None;
        self.backing_props = HashSet::new();
        self.wrapper_sites = HashSet::new();
        self.confirmed_storage_writes = HashMap::new();
        self.confirmed_storage_reads = HashMap::new();
        self.post_read_dyn_loads = Vec::new();
        self.pruned_thin_storage_inner_calls = HashSet::new();
        self.dynamic_consumer_funcs = Vec::new();
        self.dynamic_app_storage_reader_funcs = Vec::new();
        self.dynamic_local_storage_reader_funcs = Vec::new();
        self.consume_provider_links = Vec::new();
        self.channel_value_operands = Vec::new();
        self.provide_global_readers = Vec::new();
        self.synched_two_way_inits = Vec::new();
        self.handle_prop_stores = Vec::new();
        self.local_storage_new_calls = HashSet::new();
        self.lazy_pop_uses = HashMap::new();
        self.synthetic_lazy_bridge_end = HashMap::new();
    }

    pub(super) fn build(
        module: &Module,
        links: &ModuleLinkTable,
        static_lex_env: &StaticLexEnvIndex,
        oracle: &Oracle<'_>,
        global_stores: &HashMap<Sym, Vec<ValueId>>,
    ) -> Self {
        let prop_idx = ArkUiPropertyIndex::build_with_lex_env(module, links, static_lex_env);

        let mut bridged_map: BTreeMap<Sym, BTreeSet<Sym>> = BTreeMap::new();
        let mut backing_props: HashSet<Sym> = HashSet::new();
        let mut func_class_sites: Vec<Option<InstId>> = vec![None; module.functions.len()];
        let mut closure_work: VecDeque<FuncId> = VecDeque::new();

        for (raw_idx, inst) in module.insts.iter().enumerate() {
            if let Op::DefineClass(cls) | Op::DefineSendableClass(cls) = &inst.op {
                let def_iid = InstId::new(raw_idx as u32);
                if cls.ctor.index() < func_class_sites.len() {
                    func_class_sites[cls.ctor.index()] = Some(def_iid);
                    closure_work.push_back(cls.ctor);
                }
                let mut member_cids = vec![cls.members];
                let mut seen_cids: Vec<abcd_ir::ConstId> = Vec::new();
                while let Some(mcid) = member_cids.pop() {
                    if seen_cids.contains(&mcid) || seen_cids.len() >= 16 {
                        continue;
                    }
                    seen_cids.push(mcid);
                    match module.consts.get(mcid) {
                        Some(Const::LiteralBufferRef(inner)) => member_cids.push(*inner),
                        Some(Const::ArrayLiteral(items)) => {
                            let mut idx = 0usize;
                            while idx + 1 < items.len() {
                                if let (
                                    Some(Const::String(_)),
                                    Some(Const::MethodRef { func: mfid, .. }),
                                ) = (
                                    module.consts.get(items[idx]),
                                    module.consts.get(items[idx + 1]),
                                ) {
                                    if mfid.index() < func_class_sites.len() {
                                        func_class_sites[mfid.index()] = Some(def_iid);
                                        closure_work.push_back(*mfid);
                                    }
                                    idx += 2;
                                } else {
                                    idx += 1;
                                }
                            }
                        }
                        _ => {}
                    }
                }
                if let Some(csite) = prop_idx.class_site_of_ctor(cls.ctor) {
                    for bridge in prop_idx.bridges_of_class(csite) {
                        if bridge.getter.index() < func_class_sites.len() {
                            func_class_sites[bridge.getter.index()] = Some(csite);
                            closure_work.push_back(bridge.getter);
                        }
                        if let Some(sfid) = bridge.setter
                            && sfid.index() < func_class_sites.len()
                        {
                            func_class_sites[sfid.index()] = Some(csite);
                            closure_work.push_back(sfid);
                        }
                        if bridge.prop != bridge.backing_prop {
                            bridged_map
                                .entry(bridge.prop)
                                .or_default()
                                .insert(bridge.backing_prop);
                            bridged_map
                                .entry(bridge.backing_prop)
                                .or_default()
                                .insert(bridge.prop);
                        }
                        backing_props.insert(bridge.backing_prop);
                    }
                }
            }
        }
        while let Some(enc_fid) = closure_work.pop_front() {
            let Some(csite) = func_class_sites.get(enc_fid.index()).copied().flatten() else {
                continue;
            };
            let Some(fd) = module.func(enc_fid) else {
                continue;
            };
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    if let Some(Op::DefineFunc { body, .. }) = module.inst(iid).map(|i| &i.op)
                        && body.index() < func_class_sites.len()
                        && func_class_sites[body.index()].is_none()
                    {
                        func_class_sites[body.index()] = Some(csite);
                        closure_work.push_back(*body);
                    }
                }
            }
        }

        let bridged_peers: HashMap<Sym, Vec<Sym>> = bridged_map
            .into_iter()
            .map(|(k, set)| (k, set.into_iter().collect()))
            .collect();

        let mut pre_scan = collect_local_storage_and_shadowing(
            module,
            links,
            static_lex_env,
            &prop_idx,
            &func_class_sites,
            global_stores,
        );

        let mut wrapper_sites: HashSet<InstId> = HashSet::new();
        let mut wrapper_init_args: HashMap<InstId, ValueId> = HashMap::new();
        let mut consume_calls: HashMap<InstId, Sym> = HashMap::new();
        let mut provide_calls: HashMap<InstId, (Sym, ValueId)> = HashMap::new();
        let mut channel_read_calls: HashMap<InstId, Sym> = HashMap::new();
        let mut channel_write_calls: HashMap<InstId, Vec<(Sym, ValueId)>> = HashMap::new();
        let mut confirmed_storage_writes: HashMap<InstId, StorageChannel> = HashMap::new();
        let mut confirmed_storage_reads: HashMap<InstId, StorageChannel> = HashMap::new();
        let mut channel_value_operands: Vec<(Sym, InstId, ValueId)> = Vec::new();
        let mut providers_by_psym: BTreeMap<Sym, Vec<(InstId, ValueId)>> = BTreeMap::new();
        let mut all_providers: Vec<(InstId, ValueId)> = Vec::new();
        let mut get_raw_object_calls: HashMap<InstId, ValueId> = HashMap::new();
        let mut readable_wrapper_vals: HashMap<ValueId, Vec<Sym>> = HashMap::new();
        let mut writable_wrapper_vals: HashMap<ValueId, Vec<Sym>> = HashMap::new();
        let mut wrapper_val_sites: HashSet<ValueId> = HashSet::new();
        let mut synched_two_way_inits: Vec<(InstId, ValueId)> = Vec::new();
        let mut synched_two_way_by_site: HashMap<InstId, ValueId> = HashMap::new();
        let mut synched_two_way_val_map: HashMap<ValueId, (InstId, ValueId)> = HashMap::new();
        let mut storage_handles: HashMap<InstId, StorageHandleInfo> = HashMap::new();
        let mut bookkeeping_noop_calls: HashSet<InstId> = HashSet::new();
        let local_storage_new_calls = if pre_scan.local_storage_shadowed {
            HashSet::new()
        } else {
            std::mem::take(&mut pre_scan.local_storage_new_calls)
        };
        let local_storage_new_inits = if pre_scan.local_storage_shadowed {
            HashMap::new()
        } else {
            std::mem::take(&mut pre_scan.local_storage_new_inits)
        };
        for &new_iid in &local_storage_new_calls {
            if !local_storage_new_inits.contains_key(&new_iid) {
                bookkeeping_noop_calls.insert(new_iid);
            }
        }
        if !local_storage_new_inits.is_empty() {
            let mut sorted_inits: Vec<(InstId, ValueId)> = local_storage_new_inits
                .iter()
                .map(|(&i, &v)| (i, v))
                .collect();
            sorted_inits.sort_by_key(|&(i, _)| i);
            for (new_iid, init_v) in sorted_inits {
                let p_init = peel_movs(module, init_v);
                if let Some(ValueDef::Inst(alloc_iid)) = module.value(p_init).map(|v| v.def)
                    && matches!(
                        module.inst(alloc_iid).map(|i| &i.op),
                        Some(Op::AllocObject { .. })
                    )
                    && let Some(owner_f) = links.inst_func(module, alloc_iid)
                    && let Some(ofd) = module.func(owner_f)
                {
                    for &ob in &ofd.blocks {
                        let Some(obb) = module.block(ob) else {
                            continue;
                        };
                        for &oi in &obb.insts {
                            match module.inst(oi).map(|i| &i.op) {
                                Some(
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
                                    },
                                ) if peel_movs(module, *object) == p_init => {
                                    channel_value_operands.push((
                                        storage_sym(StorageChannel::Local, *name),
                                        new_iid,
                                        *value,
                                    ));
                                }
                                Some(
                                    Op::StorePropDyn { object, key, value }
                                    | Op::StoreOwnPropDyn {
                                        object, key, value, ..
                                    },
                                ) if peel_movs(module, *object) == p_init => {
                                    let ssym = storage_sym_or_any(
                                        StorageChannel::Local,
                                        prop_idx.resolve_const_string_sym(module, *key),
                                    );
                                    channel_value_operands.push((ssym, new_iid, *value));
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
        }

        let push_sym_uniq = |map: &mut HashMap<ValueId, Vec<Sym>>, v: ValueId, s: Sym| {
            let list = map.entry(v).or_default();
            if !list.contains(&s) {
                list.push(s);
            }
        };

        // Pass 1: Harvest wrapper constructors, `@Provide` / `@Consume`, `AppStorage` /
        // `LocalStorage`, `@Link` (`SynchedTwoWay`), and `ObservedObject.GetRawObject`.
        let mut wrapper_channel_read_cands: Vec<(FuncId, InstId, Option<ValueId>)> = Vec::new();
        for (fi, fd) in module.functions.iter().enumerate() {
            if fd.blocks.is_empty() {
                continue;
            }
            let fid = FuncId::new(fi as u32);
            let f_cid = links.func_class(fid).unwrap_or(fd.class_id);
            let is_view_fn = prop_idx.is_view_related_func(fid);

            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::Call {
                            callee,
                            this,
                            args,
                            kind,
                        } => {
                            if let Some(wkind) = prop_idx.wrapper_kind(iid) {
                                wrapper_sites.insert(iid);
                                if let Some(res) = inst.result {
                                    wrapper_val_sites.insert(res);
                                }
                                match wkind {
                                    ArkUiWrapperKind::ObservedLocal
                                    | ArkUiWrapperKind::SynchedOneWay
                                    | ArkUiWrapperKind::SynchedObjectLink => {
                                        if let Some(&init_v) = args.first() {
                                            wrapper_init_args.insert(iid, init_v);
                                        }
                                    }
                                    ArkUiWrapperKind::SynchedTwoWay => {
                                        if let Some(&init_v) = args.first() {
                                            wrapper_init_args.insert(iid, init_v);
                                            synched_two_way_inits.push((iid, init_v));
                                            synched_two_way_by_site.insert(iid, init_v);
                                            if let Some(res) = inst.result {
                                                synched_two_way_val_map.insert(res, (iid, init_v));
                                            }
                                        }
                                    }
                                    ArkUiWrapperKind::Consume { alias } => {
                                        let psym = provide_sym(alias);
                                        consume_calls.insert(iid, psym);
                                        channel_read_calls.insert(iid, psym);
                                        wrapper_channel_read_cands.push((fid, iid, inst.result));
                                        if let Some(res) = inst.result {
                                            push_sym_uniq(&mut readable_wrapper_vals, res, psym);
                                            push_sym_uniq(&mut writable_wrapper_vals, res, psym);
                                        }
                                    }
                                    ArkUiWrapperKind::StorageBacked => {
                                        let r_and_n =
                                            member_call_recv_and_name(module, *callee, *this);
                                        if is_view_fn
                                            && let Some((recv_obj, "initializeConsume")) = r_and_n
                                            && is_plausible_view_this_recv(module, recv_obj)
                                        {
                                            let alias_opt = args.first().and_then(|&a0| {
                                                if is_nullish_val(module, a0) {
                                                    args.get(1).and_then(|&a1| {
                                                        prop_idx
                                                            .resolve_const_string_sym(module, a1)
                                                    })
                                                } else {
                                                    prop_idx.resolve_const_string_sym(module, a0)
                                                }
                                            });
                                            let psym =
                                                alias_opt.map_or(PROVIDE_ANY_SYM, provide_sym);
                                            consume_calls.insert(iid, psym);
                                            channel_read_calls.insert(iid, psym);
                                            wrapper_channel_read_cands.push((
                                                fid,
                                                iid,
                                                inst.result,
                                            ));
                                            if let Some(res) = inst.result {
                                                push_sym_uniq(
                                                    &mut readable_wrapper_vals,
                                                    res,
                                                    psym,
                                                );
                                                push_sym_uniq(
                                                    &mut writable_wrapper_vals,
                                                    res,
                                                    psym,
                                                );
                                            }
                                        } else {
                                            let mname = r_and_n.map(|(_, n)| n);
                                            let ch = match r_and_n {
                                                Some((
                                                    _,
                                                    "createLocalStorageLink"
                                                    | "createLocalStorageProp",
                                                )) => StorageChannel::Local,
                                                Some((
                                                    _,
                                                    "createStorageLink" | "createStorageProp",
                                                )) => StorageChannel::App,
                                                Some((recv_obj, _))
                                                    if is_sdk_storage_ident(
                                                        module,
                                                        links,
                                                        global_stores,
                                                        f_cid,
                                                        recv_obj,
                                                    ) == Some("LocalStorage")
                                                        || pre_scan
                                                            .is_local_storage_instance_at(
                                                                oracle, recv_obj, iid,
                                                            ) =>
                                                {
                                                    StorageChannel::Local
                                                }
                                                _ => StorageChannel::App,
                                            };
                                            let is_two_way_link = matches!(
                                                mname,
                                                Some(
                                                    "createStorageLink"
                                                        | "createLocalStorageLink"
                                                        | "link"
                                                        | "Link"
                                                        | "ref"
                                                        | "Ref"
                                                        | "setAndLink"
                                                        | "SetAndLink"
                                                )
                                            );
                                            let has_default_arg = !matches!(
                                                mname,
                                                Some(
                                                    "link"
                                                        | "Link"
                                                        | "ref"
                                                        | "Ref"
                                                        | "prop"
                                                        | "Prop"
                                                )
                                            );
                                            let ssym = storage_sym_or_any(
                                                ch,
                                                args.first().and_then(|&kv| {
                                                    prop_idx.resolve_const_string_sym(module, kv)
                                                }),
                                            );
                                            storage_handles.insert(
                                                iid,
                                                StorageHandleInfo {
                                                    channel_sym: ssym,
                                                    is_two_way: is_two_way_link,
                                                },
                                            );
                                            channel_read_calls.insert(iid, ssym);
                                            wrapper_channel_read_cands.push((
                                                fid,
                                                iid,
                                                inst.result,
                                            ));
                                            if has_default_arg && let Some(&init_v) = args.get(1) {
                                                wrapper_init_args.insert(iid, init_v);
                                                channel_write_calls
                                                    .entry(iid)
                                                    .or_default()
                                                    .push((ssym, init_v));
                                                channel_value_operands.push((ssym, iid, init_v));
                                            }
                                            if let Some(res) = inst.result {
                                                push_sym_uniq(
                                                    &mut readable_wrapper_vals,
                                                    res,
                                                    ssym,
                                                );
                                                if is_two_way_link {
                                                    push_sym_uniq(
                                                        &mut writable_wrapper_vals,
                                                        res,
                                                        ssym,
                                                    );
                                                }
                                            }
                                        }
                                    }
                                }
                                continue;
                            }

                            if matches!(kind, CallKind::Direct | CallKind::Dynamic) {
                                if is_view_fn
                                    && args.len() >= 2
                                    && let Some((recv_obj, "addProvidedVar")) =
                                        member_call_recv_and_name(module, *callee, *this)
                                    && is_plausible_view_this_recv(module, recv_obj)
                                {
                                    let psym = prop_idx
                                        .resolve_const_string_sym(module, args[0])
                                        .map_or(PROVIDE_ANY_SYM, provide_sym);
                                    provide_calls.insert(iid, (psym, args[1]));
                                    let p_arg = peel_movs(module, args[1]);
                                    if wrapper_val_sites.contains(&p_arg) {
                                        if let Some(ValueDef::Inst(wiid)) =
                                            module.value(p_arg).map(|v| v.def)
                                            && let Some(&init_v) = wrapper_init_args.get(&wiid)
                                        {
                                            channel_write_calls
                                                .entry(iid)
                                                .or_default()
                                                .push((psym, init_v));
                                            channel_value_operands.push((psym, wiid, init_v));
                                        }
                                        channel_write_calls
                                            .entry(iid)
                                            .or_default()
                                            .push((psym, args[1]));
                                    } else {
                                        channel_write_calls
                                            .entry(iid)
                                            .or_default()
                                            .push((psym, args[1]));
                                        let is_backing_load = matches!(
                                            module.value(p_arg).and_then(|v| match v.def {
                                                ValueDef::Inst(li) => module.inst(li).map(|i| &i.op),
                                                _ => None,
                                            }),
                                            Some(Op::LoadProp { name, .. })
                                                if backing_props.contains(name)
                                        );
                                        if !is_backing_load {
                                            channel_value_operands.push((psym, iid, args[1]));
                                        }
                                    }
                                    providers_by_psym
                                        .entry(psym)
                                        .or_default()
                                        .push((iid, args[1]));
                                    all_providers.push((iid, args[1]));
                                    continue;
                                }

                                if args.len() == 1
                                    && is_observed_get_raw_object(
                                        module,
                                        links,
                                        global_stores,
                                        f_cid,
                                        *callee,
                                    )
                                {
                                    get_raw_object_calls.insert(iid, args[0]);
                                    continue;
                                }

                                if let Some((recv_obj, mname)) =
                                    member_call_recv_and_name(module, *callee, *this)
                                {
                                    let recv_channel = match is_sdk_storage_ident(
                                        module,
                                        links,
                                        global_stores,
                                        f_cid,
                                        recv_obj,
                                    ) {
                                        Some("AppStorage") if !pre_scan.app_storage_shadowed => {
                                            Some(StorageChannel::App)
                                        }
                                        Some("LocalStorage")
                                            if !pre_scan.local_storage_shadowed =>
                                        {
                                            Some(StorageChannel::Local)
                                        }
                                        _ if pre_scan.is_local_storage_instance_at(
                                            oracle, recv_obj, iid,
                                        ) =>
                                        {
                                            Some(StorageChannel::Local)
                                        }
                                        _ => None,
                                    };
                                    if let Some(ch) = recv_channel {
                                        if is_storage_bookkeeping_method_name(mname) {
                                            bookkeeping_noop_calls.insert(iid);
                                        } else {
                                            match mname {
                                                "setOrCreate" | "SetOrCreate" | "set" | "Set" => {
                                                    if args.len() >= 2 {
                                                        let ssym = storage_sym_or_any(
                                                            ch,
                                                            prop_idx.resolve_const_string_sym(
                                                                module, args[0],
                                                            ),
                                                        );
                                                        confirmed_storage_writes.insert(iid, ch);
                                                        channel_write_calls
                                                            .entry(iid)
                                                            .or_default()
                                                            .push((ssym, args[1]));
                                                        channel_value_operands
                                                            .push((ssym, iid, args[1]));
                                                    } else {
                                                        bookkeeping_noop_calls.insert(iid);
                                                    }
                                                }
                                                "get" | "Get" => {
                                                    if !args.is_empty() {
                                                        let ssym = storage_sym_or_any(
                                                            ch,
                                                            prop_idx.resolve_const_string_sym(
                                                                module, args[0],
                                                            ),
                                                        );
                                                        confirmed_storage_reads.insert(iid, ch);
                                                        channel_read_calls.insert(iid, ssym);
                                                    } else {
                                                        bookkeeping_noop_calls.insert(iid);
                                                    }
                                                }
                                                "link" | "Link" | "ref" | "Ref" | "prop"
                                                | "Prop" | "setAndLink" | "SetAndLink"
                                                | "setAndProp" | "SetAndProp" => {
                                                    if !args.is_empty() {
                                                        let is_two_way = matches!(
                                                            mname,
                                                            "link"
                                                                | "Link"
                                                                | "ref"
                                                                | "Ref"
                                                                | "setAndLink"
                                                                | "SetAndLink"
                                                        );
                                                        let ssym = storage_sym_or_any(
                                                            ch,
                                                            prop_idx.resolve_const_string_sym(
                                                                module, args[0],
                                                            ),
                                                        );
                                                        wrapper_sites.insert(iid);
                                                        storage_handles.insert(
                                                            iid,
                                                            StorageHandleInfo {
                                                                channel_sym: ssym,
                                                                is_two_way,
                                                            },
                                                        );
                                                        channel_read_calls.insert(iid, ssym);
                                                        wrapper_channel_read_cands.push((
                                                            fid,
                                                            iid,
                                                            inst.result,
                                                        ));
                                                        if matches!(
                                                            mname,
                                                            "setAndLink"
                                                                | "SetAndLink"
                                                                | "setAndProp"
                                                                | "SetAndProp"
                                                        ) && let Some(&init_v) = args.get(1)
                                                        {
                                                            wrapper_init_args.insert(iid, init_v);
                                                            channel_write_calls
                                                                .entry(iid)
                                                                .or_default()
                                                                .push((ssym, init_v));
                                                            channel_value_operands
                                                                .push((ssym, iid, init_v));
                                                        }
                                                        if let Some(res) = inst.result {
                                                            wrapper_val_sites.insert(res);
                                                            push_sym_uniq(
                                                                &mut readable_wrapper_vals,
                                                                res,
                                                                ssym,
                                                            );
                                                            if is_two_way {
                                                                push_sym_uniq(
                                                                    &mut writable_wrapper_vals,
                                                                    res,
                                                                    ssym,
                                                                );
                                                            }
                                                        }
                                                    } else {
                                                        bookkeeping_noop_calls.insert(iid);
                                                    }
                                                }
                                                _ => {}
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        Op::StoreProp { name, value, .. }
                        | Op::StoreOwnPropName { name, value, .. } => {
                            let pv = peel_movs(module, *value);
                            if wrapper_val_sites.contains(&pv) {
                                backing_props.insert(*name);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        // Fast exit for plain non-ArkUI modules.
        if bridged_peers.is_empty()
            && wrapper_sites.is_empty()
            && provide_calls.is_empty()
            && channel_read_calls.is_empty()
            && channel_write_calls.is_empty()
            && get_raw_object_calls.is_empty()
            && storage_handles.is_empty()
            && local_storage_new_calls.is_empty()
            && bookkeeping_noop_calls.is_empty()
        {
            return Self {
                prop_idx: Some(prop_idx),
                backing_props,
                wrapper_sites,
                wrapper_val_sites,
                ..Self::default()
            };
        }

        let mut consume_provider_links: Vec<(InstId, InstId, ValueId)> = Vec::new();
        let dyn_providers = providers_by_psym
            .get(&PROVIDE_ANY_SYM)
            .map_or(&[][..], Vec::as_slice);
        for (&cons_iid, &psym) in &consume_calls {
            if psym == PROVIDE_ANY_SYM {
                for &(prov_iid, prov_val) in &all_providers {
                    consume_provider_links.push((cons_iid, prov_iid, prov_val));
                }
            } else {
                if let Some(provs) = providers_by_psym.get(&psym) {
                    for &(prov_iid, prov_val) in provs {
                        consume_provider_links.push((cons_iid, prov_iid, prov_val));
                    }
                }
                for &(prov_iid, prov_val) in dyn_providers {
                    consume_provider_links.push((cons_iid, prov_iid, prov_val));
                }
            }
        }
        consume_provider_links.sort_by_key(|&(c, p, v)| (c, p, v));
        consume_provider_links.dedup();

        let (val_handles, handle_prop_stores) = propagate_storage_handle_vals(
            module,
            links,
            static_lex_env,
            &func_class_sites,
            &bridged_peers,
            &storage_handles,
        );

        // Pass 2: Associate `@Provide` / `@Consume` / `@Storage*` / `@Link` with
        // `(ClassId, Option<DefineClass>, prop)` and collect `w.get()` / `w.set(v)` calls.
        let mut readable_map: BTreeMap<ScopedPropKey, BTreeSet<Sym>> = BTreeMap::new();
        let mut writable_map: BTreeMap<ScopedPropKey, BTreeSet<Sym>> = BTreeMap::new();
        let mut synched_two_way_props_map: BTreeMap<ScopedPropKey, Vec<(InstId, ValueId)>> =
            BTreeMap::new();
        let mut wrapper_owner_props: HashMap<InstId, Vec<(InstId, ValueId, Sym)>> = HashMap::new();
        let mut wrapper_get_calls: HashMap<InstId, ValueId> = HashMap::new();
        let mut wrapper_set_calls: HashMap<InstId, (ValueId, ValueId)> = HashMap::new();
        let mut handle_get_calls: HashMap<InstId, Vec<InstId>> = HashMap::new();
        let mut handle_set_calls: HashMap<InstId, (Vec<InstId>, ValueId)> = HashMap::new();

        let insert_with_peers = |map: &mut BTreeMap<ScopedPropKey, BTreeSet<Sym>>,
                                 cid: ClassId,
                                 csite: Option<InstId>,
                                 prop: Sym,
                                 sym: Sym| {
            map.entry((cid, csite, prop)).or_default().insert(sym);
            if let Some(peers) = bridged_peers.get(&prop) {
                for &peer in peers {
                    map.entry((cid, csite, peer)).or_default().insert(sym);
                }
            }
        };

        for (fi, fd) in module.functions.iter().enumerate() {
            if fd.blocks.is_empty() {
                continue;
            }
            let fid = FuncId::new(fi as u32);
            let f_cid = links.func_class(fid).unwrap_or(fd.class_id);
            let cls_site = func_class_sites.get(fi).copied().flatten();
            let mut local_wrapper_prop: HashMap<ValueId, Sym> = HashMap::new();
            let mut local_prop_wrapper: HashMap<Sym, InstId> = HashMap::new();

            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    if let Op::StoreProp {
                        object,
                        name,
                        value,
                    }
                    | Op::StoreOwnPropName {
                        object,
                        name,
                        value,
                        ..
                    } = &inst.op
                    {
                        let pv = peel_movs(module, *value);
                        if wrapper_val_sites.contains(&pv) {
                            local_wrapper_prop.insert(pv, *name);
                            if let Some(ValueDef::Inst(wiid)) = module.value(pv).map(|v| v.def) {
                                local_prop_wrapper.insert(*name, wiid);
                                let entry = wrapper_owner_props.entry(wiid).or_default();
                                entry.push((iid, *object, *name));
                                if let Some(peers) = bridged_peers.get(name) {
                                    for &peer in peers {
                                        entry.push((iid, *object, peer));
                                    }
                                }
                            }
                        }
                        if let Some(rsyms) = readable_wrapper_vals.get(&pv) {
                            for &sym in rsyms {
                                insert_with_peers(&mut readable_map, f_cid, cls_site, *name, sym);
                            }
                        }
                        if let Some(wsyms) = writable_wrapper_vals.get(&pv) {
                            for &sym in wsyms {
                                insert_with_peers(&mut writable_map, f_cid, cls_site, *name, sym);
                            }
                        }
                        if let Some(&pair) = synched_two_way_val_map.get(&pv) {
                            let push_pair = |k: ScopedPropKey,
                                             m: &mut BTreeMap<
                                ScopedPropKey,
                                Vec<(InstId, ValueId)>,
                            >| {
                                let list = m.entry(k).or_default();
                                if !list.contains(&pair) {
                                    list.push(pair);
                                }
                            };
                            push_pair((f_cid, cls_site, *name), &mut synched_two_way_props_map);
                            if let Some(peers) = bridged_peers.get(name) {
                                for &peer in peers {
                                    push_pair(
                                        (f_cid, cls_site, peer),
                                        &mut synched_two_way_props_map,
                                    );
                                }
                            }
                        }
                    }
                }
            }

            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    if let Some(&(psym, val_arg)) = provide_calls.get(&iid) {
                        let pv = peel_movs(module, val_arg);
                        let bound_prop = local_wrapper_prop.get(&pv).copied().or_else(|| {
                            let ValueDef::Inst(liid) = module.value(pv)?.def else {
                                return None;
                            };
                            match &module.inst(liid)?.op {
                                Op::LoadProp { name, .. } => Some(*name),
                                _ => None,
                            }
                        });
                        if let Some(bp) = bound_prop {
                            // `@Provide` <-> `@Consume` is bidirectional (`Gemini S10.5` & `S5.3`).
                            insert_with_peers(&mut readable_map, f_cid, cls_site, bp, psym);
                            insert_with_peers(&mut writable_map, f_cid, cls_site, bp, psym);
                            if let Some(&wiid) = local_prop_wrapper.get(&bp)
                                && let Some(&init_v) = wrapper_init_args.get(&wiid)
                            {
                                channel_value_operands.push((psym, wiid, init_v));
                            }
                        }
                    }

                    if let Op::Call {
                        callee,
                        this,
                        args,
                        kind: CallKind::Direct | CallKind::Dynamic,
                    } = &inst.op
                    {
                        let pcal = peel_movs(module, *callee);
                        let Some(ValueDef::Inst(load_iid)) = module.value(pcal).map(|v| v.def)
                        else {
                            continue;
                        };
                        let Some(Op::LoadProp { object, name }) =
                            module.inst(load_iid).map(|i| &i.op)
                        else {
                            continue;
                        };
                        if !this.is_none_or(|t| peel_movs(module, t) == peel_movs(module, *object))
                        {
                            continue;
                        }
                        let recv = peel_movs(module, *object);
                        if let Some(hs_list) =
                            val_handles.get(object).or_else(|| val_handles.get(&recv))
                            && hs_list.iter().all(|&hs| {
                                storage_handles.get(&hs).is_some_and(|info| {
                                    if is_app_storage_sym(info.channel_sym) {
                                        !pre_scan.app_storage_shadowed
                                    } else {
                                        !pre_scan.local_storage_shadowed
                                    }
                                })
                            })
                        {
                            match (module.sym.resolve(*name), args.as_slice()) {
                                (Some("get" | "getUnmonitored"), []) => {
                                    wrapper_get_calls.insert(iid, recv);
                                    handle_get_calls.insert(iid, hs_list.clone());
                                }
                                (Some("set" | "reset"), [val_v, ..]) => {
                                    wrapper_set_calls.insert(iid, (recv, *val_v));
                                    handle_set_calls.insert(iid, (hs_list.clone(), *val_v));
                                }
                                (
                                    Some(
                                        "aboutToBeDeleted"
                                        | "purgeDependencyOnElmtId"
                                        | "info"
                                        | "propName",
                                    ),
                                    _,
                                ) => {
                                    bookkeeping_noop_calls.insert(iid);
                                }
                                _ => {}
                            }
                            continue;
                        }
                        let is_wrapper_recv = match module.value(recv).map(|v| v.def) {
                            Some(ValueDef::Inst(riid)) => {
                                wrapper_sites.contains(&riid)
                                    || matches!(
                                        module.inst(riid).map(|i| &i.op),
                                        Some(Op::LoadProp { name: rprop, .. })
                                            if backing_props.contains(rprop)
                                    )
                            }
                            _ => false,
                        };
                        if !is_wrapper_recv {
                            continue;
                        }
                        match (module.sym.resolve(*name), args.as_slice()) {
                            (Some("get" | "getUnmonitored"), []) => {
                                wrapper_get_calls.insert(iid, recv);
                            }
                            (Some("set" | "reset"), [val_v, ..]) => {
                                wrapper_set_calls.insert(iid, (recv, *val_v));
                            }
                            _ => {}
                        }
                    }
                }
            }
        }

        let readable_channel_props: HashMap<ScopedPropKey, Vec<Sym>> = readable_map
            .into_iter()
            .map(|(k, set)| (k, set.into_iter().collect()))
            .collect();
        let writable_channel_props: HashMap<ScopedPropKey, Vec<Sym>> = writable_map
            .into_iter()
            .map(|(k, set)| (k, set.into_iter().collect()))
            .collect();
        let synched_two_way_props: HashMap<ScopedPropKey, Vec<(InstId, ValueId)>> =
            synched_two_way_props_map.into_iter().collect();

        if !wrapper_channel_read_cands.is_empty() {
            prune_pure_wrapper_channel_reads(
                &WrapperReadPruneCtx {
                    module,
                    links,
                    func_class_sites: &func_class_sites,
                    readable_channel_props: &readable_channel_props,
                    wrapper_get_calls: &wrapper_get_calls,
                    wrapper_set_calls: &wrapper_set_calls,
                    handle_get_calls: &handle_get_calls,
                    handle_set_calls: &handle_set_calls,
                    bookkeeping_noop_calls: &bookkeeping_noop_calls,
                    provide_calls: &provide_calls,
                    storage_handles: &storage_handles,
                    channel_write_calls: &channel_write_calls,
                },
                &wrapper_channel_read_cands,
                &mut channel_read_calls,
                &mut wrapper_init_args,
            );
        }

        // Pass 3: Collect global reader/writer functions and post-init channel value writes.
        let mut reader_set: BTreeSet<(Sym, FuncId)> = BTreeSet::new();
        let mut post_read_dyn_loads: Vec<(InstId, Sym)> = Vec::new();
        let mut has_dynamic_provider = providers_by_psym.contains_key(&PROVIDE_ANY_SYM);
        let mut has_dynamic_app_storage_writer = false;
        let mut has_dynamic_local_storage_writer = !local_storage_new_inits.is_empty();

        let mark_dyn_writer =
            |csym: Sym, dyn_prov: &mut bool, dyn_app: &mut bool, dyn_local: &mut bool| {
                if csym == PROVIDE_ANY_SYM {
                    *dyn_prov = true;
                } else if csym == APP_STORAGE_ANY_SYM {
                    *dyn_app = true;
                } else if csym == LOCAL_STORAGE_ANY_SYM {
                    *dyn_local = true;
                }
            };

        for &(csym, _, _) in &channel_value_operands {
            mark_dyn_writer(
                csym,
                &mut has_dynamic_provider,
                &mut has_dynamic_app_storage_writer,
                &mut has_dynamic_local_storage_writer,
            );
        }

        for (fi, fd) in module.functions.iter().enumerate() {
            if fd.blocks.is_empty() {
                continue;
            }
            let fid = FuncId::new(fi as u32);
            let f_cid = links.func_class(fid).unwrap_or(fd.class_id);
            let cls_site = func_class_sites.get(fi).copied().flatten();
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    if let Some(&rsym) = channel_read_calls.get(&iid) {
                        reader_set.insert((rsym, fid));
                    }
                    if let Some(hs_list) = handle_get_calls.get(&iid) {
                        for &hs in hs_list {
                            if let Some(info) = storage_handles.get(&hs) {
                                reader_set.insert((info.channel_sym, fid));
                            }
                        }
                    }
                    if let Some((hs_list, val_v)) = handle_set_calls.get(&iid) {
                        for &hs in hs_list {
                            if let Some(info) = storage_handles.get(&hs)
                                && info.is_two_way
                            {
                                mark_dyn_writer(
                                    info.channel_sym,
                                    &mut has_dynamic_provider,
                                    &mut has_dynamic_app_storage_writer,
                                    &mut has_dynamic_local_storage_writer,
                                );
                                channel_value_operands.push((info.channel_sym, iid, *val_v));
                            }
                        }
                    }
                    match &inst.op {
                        Op::LoadProp { name, .. } => {
                            if let Some(syms) =
                                readable_channel_props.get(&(f_cid, cls_site, *name))
                            {
                                for &sym in syms {
                                    reader_set.insert((sym, fid));
                                }
                            }
                        }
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
                            if !wrapper_val_sites.contains(&peel_movs(module, *value))
                                && let Some(syms) =
                                    writable_channel_props.get(&(f_cid, cls_site, *name))
                            {
                                for &sym in syms {
                                    mark_dyn_writer(
                                        sym,
                                        &mut has_dynamic_provider,
                                        &mut has_dynamic_app_storage_writer,
                                        &mut has_dynamic_local_storage_writer,
                                    );
                                    channel_value_operands.push((sym, iid, *value));
                                }
                            }
                            if let Some(ValueDef::Inst(load_iid)) =
                                module.value(peel_movs(module, *object)).map(|v| v.def)
                            {
                                if let Some(&csym) = channel_read_calls
                                    .get(&load_iid)
                                    .filter(|_| !storage_handles.contains_key(&load_iid))
                                {
                                    if matches!(csym, APP_STORAGE_ANY_SYM | LOCAL_STORAGE_ANY_SYM) {
                                        post_read_dyn_loads.push((load_iid, csym));
                                    }
                                    mark_dyn_writer(
                                        csym,
                                        &mut has_dynamic_provider,
                                        &mut has_dynamic_app_storage_writer,
                                        &mut has_dynamic_local_storage_writer,
                                    );
                                }
                                if let Some(hs_list) = handle_get_calls.get(&load_iid) {
                                    for &hs in hs_list {
                                        if let Some(info) = storage_handles.get(&hs)
                                            && info.is_two_way
                                        {
                                            if matches!(
                                                info.channel_sym,
                                                APP_STORAGE_ANY_SYM | LOCAL_STORAGE_ANY_SYM
                                            ) {
                                                post_read_dyn_loads
                                                    .push((load_iid, info.channel_sym));
                                            }
                                            mark_dyn_writer(
                                                info.channel_sym,
                                                &mut has_dynamic_provider,
                                                &mut has_dynamic_app_storage_writer,
                                                &mut has_dynamic_local_storage_writer,
                                            );
                                        }
                                    }
                                }
                            }
                        }
                        Op::StorePropDyn { object, .. }
                        | Op::StoreOwnPropDyn { object, .. }
                        | Op::StorePropIdx { object, .. }
                        | Op::StoreOwnPropIdx { object, .. } => {
                            if let Some(ValueDef::Inst(load_iid)) =
                                module.value(peel_movs(module, *object)).map(|v| v.def)
                            {
                                if let Some(&csym) = channel_read_calls
                                    .get(&load_iid)
                                    .filter(|_| !storage_handles.contains_key(&load_iid))
                                {
                                    if matches!(csym, APP_STORAGE_ANY_SYM | LOCAL_STORAGE_ANY_SYM) {
                                        post_read_dyn_loads.push((load_iid, csym));
                                    }
                                    mark_dyn_writer(
                                        csym,
                                        &mut has_dynamic_provider,
                                        &mut has_dynamic_app_storage_writer,
                                        &mut has_dynamic_local_storage_writer,
                                    );
                                }
                                if let Some(hs_list) = handle_get_calls.get(&load_iid) {
                                    for &hs in hs_list {
                                        if let Some(info) = storage_handles.get(&hs)
                                            && info.is_two_way
                                        {
                                            if matches!(
                                                info.channel_sym,
                                                APP_STORAGE_ANY_SYM | LOCAL_STORAGE_ANY_SYM
                                            ) {
                                                post_read_dyn_loads
                                                    .push((load_iid, info.channel_sym));
                                            }
                                            mark_dyn_writer(
                                                info.channel_sym,
                                                &mut has_dynamic_provider,
                                                &mut has_dynamic_app_storage_writer,
                                                &mut has_dynamic_local_storage_writer,
                                            );
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                    if let Some(&recv) = wrapper_get_calls.get(&iid) {
                        if let Some(syms) = readable_wrapper_vals.get(&recv) {
                            for &sym in syms {
                                reader_set.insert((sym, fid));
                            }
                        }
                        if let Some(ValueDef::Inst(liid)) = module.value(recv).map(|v| v.def)
                            && let Some(Op::LoadProp { name, .. }) =
                                module.inst(liid).map(|i| &i.op)
                            && let Some(syms) =
                                readable_channel_props.get(&(f_cid, cls_site, *name))
                        {
                            for &sym in syms {
                                reader_set.insert((sym, fid));
                            }
                        }
                    }
                    if let Some(&(recv, val_v)) = wrapper_set_calls.get(&iid) {
                        if let Some(syms) = writable_wrapper_vals.get(&recv) {
                            for &sym in syms {
                                mark_dyn_writer(
                                    sym,
                                    &mut has_dynamic_provider,
                                    &mut has_dynamic_app_storage_writer,
                                    &mut has_dynamic_local_storage_writer,
                                );
                                channel_value_operands.push((sym, iid, val_v));
                            }
                        }
                        if let Some(ValueDef::Inst(liid)) = module.value(recv).map(|v| v.def)
                            && let Some(Op::LoadProp { name, .. }) =
                                module.inst(liid).map(|i| &i.op)
                            && let Some(syms) =
                                writable_channel_props.get(&(f_cid, cls_site, *name))
                        {
                            for &sym in syms {
                                mark_dyn_writer(
                                    sym,
                                    &mut has_dynamic_provider,
                                    &mut has_dynamic_app_storage_writer,
                                    &mut has_dynamic_local_storage_writer,
                                );
                                channel_value_operands.push((sym, iid, val_v));
                            }
                        }
                    }
                }
            }
        }

        post_read_dyn_loads.sort_unstable();
        post_read_dyn_loads.dedup();
        channel_value_operands.sort_by_key(|&(s, i, v)| (s, i, v));
        channel_value_operands.dedup();
        let mut channel_writes_by_sym: HashMap<Sym, Vec<(InstId, ValueId)>> = HashMap::new();
        for &(sym, iid, val) in &channel_value_operands {
            channel_writes_by_sym
                .entry(sym)
                .or_default()
                .push((iid, val));
        }

        let dynamic_consumer_funcs: Vec<FuncId> = reader_set
            .iter()
            .filter_map(|&(sym, fid)| (sym == PROVIDE_ANY_SYM).then_some(fid))
            .collect();
        let dynamic_app_storage_reader_funcs: Vec<FuncId> = reader_set
            .iter()
            .filter_map(|&(sym, fid)| (sym == APP_STORAGE_ANY_SYM).then_some(fid))
            .collect();
        let dynamic_local_storage_reader_funcs: Vec<FuncId> = reader_set
            .iter()
            .filter_map(|&(sym, fid)| (sym == LOCAL_STORAGE_ANY_SYM).then_some(fid))
            .collect();

        Self {
            prop_idx: Some(prop_idx),
            bridged_peers,
            backing_props,
            func_class_sites,
            wrapper_sites,
            wrapper_val_sites,
            wrapper_init_args,
            channel_read_calls,
            channel_write_calls,
            confirmed_storage_writes,
            confirmed_storage_reads,
            post_read_dyn_loads,
            specialized_thin_storage_calls: HashSet::new(),
            pruned_thin_storage_inner_calls: HashSet::new(),
            has_dynamic_provider,
            has_dynamic_app_storage_writer,
            has_dynamic_local_storage_writer,
            dynamic_consumer_funcs,
            dynamic_app_storage_reader_funcs,
            dynamic_local_storage_reader_funcs,
            consume_provider_links,
            channel_value_operands,
            channel_writes_by_sym,
            readable_channel_props,
            writable_channel_props,
            readable_wrapper_vals,
            writable_wrapper_vals,
            provide_global_readers: reader_set.into_iter().collect(),
            wrapper_get_calls,
            wrapper_set_calls,
            get_raw_object_calls,
            synched_two_way_inits,
            synched_two_way_by_site,
            synched_two_way_props,
            wrapper_owner_props,
            lazy_creates: HashMap::new(),
            lazy_pops: HashMap::new(),
            lazy_pop_uses: HashMap::new(),
            synthetic_lazy_bridge_end: HashMap::new(),
            view_create_calls: HashSet::new(),
            animate_to_calls: HashMap::new(),
            declare_watch_calls: HashMap::new(),
            render_closure_calls: HashMap::new(),
            foreach_update_calls: HashMap::new(),
            param_sync_calls: HashMap::new(),
            storage_handles,
            handle_get_calls,
            handle_set_calls,
            handle_prop_stores,
            local_storage_new_calls,
            local_storage_new_inits,
            sdk_super_ctor_calls: HashMap::new(),
            bookkeeping_noop_calls,
            modeled_call_bits: FuncBitSet::default(),
            ctr_call_bits: FuncBitSet::default(),
        }
    }

    #[inline]
    pub(super) fn prop_index(&self) -> Option<&ArkUiPropertyIndex> {
        self.prop_idx.as_ref()
    }

    #[inline]
    pub(super) fn func_class_site(&self, fid: FuncId) -> Option<InstId> {
        self.func_class_sites.get(fid.index()).copied().flatten()
    }

    #[inline]
    pub(super) fn dynamic_consumer_funcs(&self) -> &[FuncId] {
        &self.dynamic_consumer_funcs
    }

    #[inline]
    pub(super) fn dynamic_app_storage_reader_funcs(&self) -> &[FuncId] {
        &self.dynamic_app_storage_reader_funcs
    }

    #[inline]
    pub(super) fn dynamic_local_storage_reader_funcs(&self) -> &[FuncId] {
        &self.dynamic_local_storage_reader_funcs
    }

    #[inline]
    pub(super) fn bridged_peers_of(&self, prop: Sym) -> &[Sym] {
        self.bridged_peers.get(&prop).map_or(&[], Vec::as_slice)
    }

    #[inline]
    pub(super) fn wrapper_init_arg(&self, call: InstId) -> Option<ValueId> {
        self.wrapper_init_args.get(&call).copied()
    }

    #[inline]
    pub(super) fn wrapper_set_call(&self, call: InstId) -> Option<(ValueId, ValueId)> {
        self.wrapper_set_calls.get(&call).copied()
    }

    #[inline]
    pub(super) fn consume_provider_links(&self) -> &[(InstId, InstId, ValueId)] {
        &self.consume_provider_links
    }

    #[inline]
    pub(super) fn synched_two_way_inits(&self) -> &[(InstId, ValueId)] {
        &self.synched_two_way_inits
    }

    #[inline]
    pub(super) fn channel_value_operands(&self) -> &[(Sym, InstId, ValueId)] {
        &self.channel_value_operands
    }

    #[inline]
    pub(super) fn provide_global_readers(&self) -> &[(Sym, FuncId)] {
        &self.provide_global_readers
    }

    #[inline]
    pub(super) fn is_wrapper_val(&self, module: &Module, value: ValueId) -> bool {
        self.wrapper_val_sites.contains(&peel_movs(module, value))
    }

    #[inline]
    pub(super) fn writable_channel_props_of(&self, fid: FuncId, cid: ClassId, prop: Sym) -> &[Sym] {
        self.writable_channel_props
            .get(&(cid, self.func_class_site(fid), prop))
            .map_or(&[], Vec::as_slice)
    }

    #[inline]
    pub(super) fn synched_two_way_props_of(
        &self,
        fid: FuncId,
        cid: ClassId,
        prop: Sym,
    ) -> &[(InstId, ValueId)] {
        self.synched_two_way_props
            .get(&(cid, self.func_class_site(fid), prop))
            .map_or(&[], Vec::as_slice)
    }

    #[inline]
    pub(super) fn channel_write_calls_at(&self, call: InstId) -> &[(Sym, ValueId)] {
        self.channel_write_calls
            .get(&call)
            .map_or(&[], Vec::as_slice)
    }

    #[inline]
    pub(super) fn writable_wrapper_vals_of(&self, recv_w: ValueId) -> &[Sym] {
        self.writable_wrapper_vals
            .get(&recv_w)
            .map_or(&[], Vec::as_slice)
    }

    #[inline]
    pub(super) fn synched_two_way_init_of(&self, w_site: InstId) -> Option<ValueId> {
        self.synched_two_way_by_site.get(&w_site).copied()
    }

    #[inline]
    pub(super) fn wrapper_owner_props_of(
        &self,
        w_site: InstId,
    ) -> Option<&[(InstId, ValueId, Sym)]> {
        self.wrapper_owner_props.get(&w_site).map(Vec::as_slice)
    }

    #[inline]
    pub(super) fn lazy_create_at(&self, call: InstId) -> Option<&LazyForEachCreateInfo> {
        self.lazy_creates.get(&call)
    }

    #[inline]
    pub(super) fn lazy_pop_at(&self, call: InstId) -> Option<&LazyForEachPopInfo> {
        self.lazy_pops.get(&call)
    }

    #[inline]
    pub(super) fn is_animate_to_call(&self, call: InstId) -> bool {
        self.animate_to_calls.contains_key(&call)
    }

    #[inline]
    pub(super) fn animate_to_callbacks(&self, call: InstId) -> Option<&[FuncId]> {
        self.animate_to_calls.get(&call).map(Vec::as_slice)
    }

    #[inline]
    pub(super) fn is_view_create_call(&self, call: InstId) -> bool {
        self.view_create_calls.contains(&call)
    }

    #[inline]
    pub(super) fn lazy_pop_uses(&self) -> &HashMap<InstId, Vec<ValueId>> {
        &self.lazy_pop_uses
    }

    #[inline]
    pub(super) fn synthetic_bridge_pop(&self, v: ValueId) -> Option<InstId> {
        self.synthetic_lazy_bridge_end.get(&v).copied()
    }

    #[inline]
    pub(super) fn handle_get_sites_at(&self, call: InstId) -> Option<&[InstId]> {
        self.handle_get_calls.get(&call).map(Vec::as_slice)
    }

    #[inline]
    pub(super) fn handle_set_call(&self, call: InstId) -> Option<(&[InstId], ValueId)> {
        self.handle_set_calls
            .get(&call)
            .map(|(hs, v)| (hs.as_slice(), *v))
    }

    #[inline]
    pub(super) fn storage_handle_info(&self, hs: InstId) -> Option<StorageHandleInfo> {
        self.storage_handles.get(&hs).copied()
    }

    #[inline]
    pub(super) fn is_storage_handle_site(&self, iid: InstId) -> bool {
        self.storage_handles.contains_key(&iid)
    }

    #[inline]
    pub(super) fn handle_prop_stores(&self) -> &[(InstId, ValueId, Vec<InstId>)] {
        &self.handle_prop_stores
    }

    #[inline]
    pub(super) fn is_local_storage_new_call(&self, call: InstId) -> bool {
        self.local_storage_new_calls.contains(&call)
    }

    #[inline]
    pub(super) fn local_storage_new_init_at(&self, call: InstId) -> Option<ValueId> {
        self.local_storage_new_inits.get(&call).copied()
    }

    #[inline]
    pub(super) fn sdk_super_ctor_this(&self, call: InstId) -> Option<ValueId> {
        self.sdk_super_ctor_calls.get(&call).copied().flatten()
    }

    #[inline]
    pub(super) fn channel_read_sym_at(&self, call: InstId) -> Option<Sym> {
        self.channel_read_calls
            .get(&call)
            .copied()
            .filter(|_| !self.storage_handles.contains_key(&call))
    }

    pub(super) fn readers_of_channel(&self, csym: Sym) -> Vec<FuncId> {
        let mut out: BTreeSet<FuncId> = BTreeSet::new();
        if csym == APP_STORAGE_ANY_SYM {
            for &(sym, fid) in &self.provide_global_readers {
                if is_app_storage_sym(sym) {
                    out.insert(fid);
                }
            }
            for &fid in &self.dynamic_app_storage_reader_funcs {
                out.insert(fid);
            }
        } else if is_app_storage_sym(csym) {
            for &(sym, fid) in &self.provide_global_readers {
                if sym == csym {
                    out.insert(fid);
                }
            }
            for &fid in &self.dynamic_app_storage_reader_funcs {
                out.insert(fid);
            }
        } else if csym == LOCAL_STORAGE_ANY_SYM {
            for &(sym, fid) in &self.provide_global_readers {
                if is_local_storage_sym(sym) {
                    out.insert(fid);
                }
            }
            for &fid in &self.dynamic_local_storage_reader_funcs {
                out.insert(fid);
            }
        } else if is_local_storage_sym(csym) {
            for &(sym, fid) in &self.provide_global_readers {
                if sym == csym {
                    out.insert(fid);
                }
            }
            for &fid in &self.dynamic_local_storage_reader_funcs {
                out.insert(fid);
            }
        } else if csym == PROVIDE_ANY_SYM {
            for &(sym, fid) in &self.provide_global_readers {
                if is_provide_sym(sym) {
                    out.insert(fid);
                }
            }
            for &fid in &self.dynamic_consumer_funcs {
                out.insert(fid);
            }
        } else if is_provide_sym(csym) {
            for &(sym, fid) in &self.provide_global_readers {
                if sym == csym {
                    out.insert(fid);
                }
            }
            for &fid in &self.dynamic_consumer_funcs {
                out.insert(fid);
            }
        }
        out.into_iter().collect()
    }

    pub(super) fn replay_operand_pairs(&self) -> Vec<(InstId, ValueId)> {
        let mut out: Vec<(InstId, ValueId)> = Vec::new();
        for &(_, iid, val) in &self.channel_value_operands {
            out.push((iid, val));
        }
        for (&iid, list) in &self.channel_write_calls {
            for &(_, val) in list {
                out.push((iid, val));
            }
        }
        for (&iid, &val) in &self.wrapper_init_args {
            out.push((iid, val));
        }
        for (&iid, &(recv_w, val_v)) in &self.wrapper_set_calls {
            out.push((iid, recv_w));
            out.push((iid, val_v));
        }
        for (&iid, &recv_w) in &self.wrapper_get_calls {
            out.push((iid, recv_w));
        }
        for (&iid, &arg) in &self.get_raw_object_calls {
            out.push((iid, arg));
        }
        for (&iid, &(_, val_v)) in &self.handle_set_calls {
            out.push((iid, val_v));
        }
        for (&iid, &init_v) in &self.local_storage_new_inits {
            out.push((iid, init_v));
        }
        for (&iid, &own_this) in &self.sdk_super_ctor_calls {
            if let Some(tv) = own_this {
                out.push((iid, tv));
            }
        }
        for (&w_site, &init_v) in &self.synched_two_way_by_site {
            out.push((w_site, init_v));
        }
        for owners in self.wrapper_owner_props.values() {
            for &(store_iid, parent_obj, _) in owners {
                out.push((store_iid, parent_obj));
            }
        }
        for (&iid, ps) in &self.param_sync_calls {
            out.push((iid, ps.recv_this));
            out.push((iid, ps.val));
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    #[inline]
    pub(super) fn is_specialized_thin_storage_call(&self, call: InstId) -> bool {
        self.specialized_thin_storage_calls.contains(&call)
    }

    #[cfg(debug_assertions)]
    pub(super) fn is_modeled_arkui_call_slow(&self, call: InstId) -> bool {
        self.channel_write_calls.contains_key(&call)
            || self.channel_read_calls.contains_key(&call)
            || self.specialized_thin_storage_calls.contains(&call)
            || self.wrapper_set_calls.contains_key(&call)
            || self.wrapper_get_calls.contains_key(&call)
            || self.handle_get_calls.contains_key(&call)
            || self.handle_set_calls.contains_key(&call)
            || self.local_storage_new_inits.contains_key(&call)
            || self.sdk_super_ctor_calls.contains_key(&call)
            || self.wrapper_init_args.contains_key(&call)
            || self.get_raw_object_calls.contains_key(&call)
            || self.has_custom_call_flow(call)
            || self.view_create_calls.contains(&call)
            || self.param_sync_calls.contains_key(&call)
    }

    #[inline]
    pub(super) fn is_modeled_arkui_call(&self, call: InstId) -> bool {
        let ans = self.modeled_call_bits.get(call.index());
        #[cfg(debug_assertions)]
        {
            debug_assert_eq!(ans, self.is_modeled_arkui_call_slow(call));
        }
        ans
    }

    #[cfg(debug_assertions)]
    pub(super) fn is_modeled_arkui_ctr_call_slow(&self, call: InstId) -> bool {
        self.sdk_super_ctor_calls
            .get(&call)
            .is_some_and(Option::is_some)
            || self.local_storage_new_inits.contains_key(&call)
            || self.handle_get_calls.contains_key(&call)
            || self.handle_set_calls.contains_key(&call)
            || self.wrapper_init_args.contains_key(&call)
            || self.get_raw_object_calls.contains_key(&call)
            || self.wrapper_get_calls.contains_key(&call)
            || self.channel_read_calls.contains_key(&call)
            || self.channel_write_calls.contains_key(&call)
            || self.wrapper_set_calls.contains_key(&call)
            || self.param_sync_calls.contains_key(&call)
    }

    #[inline]
    pub(super) fn is_modeled_arkui_ctr_call(&self, call: InstId) -> bool {
        let ans = self.ctr_call_bits.get(call.index());
        #[cfg(debug_assertions)]
        {
            debug_assert_eq!(ans, self.is_modeled_arkui_ctr_call_slow(call));
        }
        ans
    }
}

impl<'m> TaintProblem<'m> {
    pub(super) fn prune_body_resolved_arkui_storage_calls(&mut self) {
        let mut to_drop: Vec<InstId> = Vec::new();
        for &iid in self
            .arkui
            .local_storage_new_calls
            .iter()
            .chain(self.arkui.handle_get_calls.keys())
            .chain(self.arkui.handle_set_calls.keys())
        {
            if self.call_has_body_callee(iid) {
                to_drop.push(iid);
            }
        }
        for &iid in self.arkui.channel_read_calls.keys() {
            if self
                .arkui
                .prop_idx
                .as_ref()
                .is_none_or(|pi| pi.wrapper_kind(iid).is_none())
                && self.call_has_body_callee(iid)
            {
                to_drop.push(iid);
            }
        }
        for &iid in self.arkui.channel_write_calls.keys() {
            if self
                .arkui
                .prop_idx
                .as_ref()
                .is_none_or(|pi| pi.wrapper_kind(iid).is_none())
                && self.call_has_body_callee(iid)
            {
                to_drop.push(iid);
            }
        }
        for iid in to_drop {
            self.arkui.local_storage_new_calls.remove(&iid);
            self.arkui.local_storage_new_inits.remove(&iid);
            if self.arkui.handle_get_calls.remove(&iid).is_some() {
                self.arkui.wrapper_get_calls.remove(&iid);
            }
            if self.arkui.handle_set_calls.remove(&iid).is_some() {
                self.arkui.wrapper_set_calls.remove(&iid);
            }
            self.arkui.storage_handles.remove(&iid);
            self.arkui.channel_read_calls.remove(&iid);
            self.arkui.channel_write_calls.remove(&iid);
            self.arkui.confirmed_storage_writes.remove(&iid);
            self.arkui.confirmed_storage_reads.remove(&iid);
            self.arkui.wrapper_init_args.remove(&iid);
        }
    }

    pub(super) fn channel_fact_matches(&self, want: Sym, fact: &TaintFact) -> bool {
        match &fact.base {
            TaintBase::Global(gsym) => matches_channel_sym(want, *gsym),
            TaintBase::Heap(sites) if !sites.is_empty() => {
                if !self.in_path_replay {
                    return self.channel_write_heap_sites_match(want, *sites);
                }
                let check_sym = |csym: Sym| -> bool {
                    self.arkui
                        .channel_writes_by_sym
                        .get(&csym)
                        .is_some_and(|writes| {
                            writes
                                .iter()
                                .any(|&(wiid, wval)| self.operand_matches_fact(wval, fact, wiid))
                        })
                };
                if want == PROVIDE_ANY_SYM {
                    self.arkui
                        .channel_writes_by_sym
                        .keys()
                        .copied()
                        .filter(|&s| is_provide_sym(s))
                        .any(check_sym)
                } else if want == APP_STORAGE_ANY_SYM {
                    self.arkui
                        .channel_writes_by_sym
                        .keys()
                        .copied()
                        .filter(|&s| is_app_storage_sym(s))
                        .any(check_sym)
                } else if want == LOCAL_STORAGE_ANY_SYM {
                    self.arkui
                        .channel_writes_by_sym
                        .keys()
                        .copied()
                        .filter(|&s| is_local_storage_sym(s))
                        .any(check_sym)
                } else {
                    check_sym(want)
                        || (is_provide_sym(want)
                            && self.arkui.has_dynamic_provider
                            && check_sym(PROVIDE_ANY_SYM))
                        || (is_app_storage_sym(want)
                            && self.arkui.has_dynamic_app_storage_writer
                            && check_sym(APP_STORAGE_ANY_SYM))
                        || (is_local_storage_sym(want)
                            && self.arkui.has_dynamic_local_storage_writer
                            && check_sym(LOCAL_STORAGE_ANY_SYM))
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
            let Some(owners) = self.arkui.wrapper_owner_props.get(&pw) else {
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

    /// Apply ArkUI `prop <-> backing_prop` reactive bridge cuts and `@Provide` /
    /// `@Consume` / `AppStorage` / `LocalStorage` channel reads at `Op::LoadProp`.
    pub(super) fn apply_arkui_load_prop(
        &self,
        fact: &TaintFact,
        object: ValueId,
        name: Sym,
        curr: InstId,
        succ: Option<InstId>,
        out: &mut FlowSink<Fact>,
    ) {
        for &peer in self.arkui.bridged_peers_of(name) {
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
            && let Some(syms) =
                self.arkui
                    .readable_channel_props
                    .get(&(cid, self.arkui.func_class_site(fid), name))
            && syms.iter().any(|&sym| self.channel_fact_matches(sym, fact))
        {
            out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
        }
    }

    /// Apply `@Provide` / `@Consume` / `@StorageLink` synthetic global emissions and
    /// `@Link` reverse sync at `Op::StoreProp` / `Op::StoreOwnPropName`.
    pub(super) fn apply_arkui_store_prop(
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
        if self.arkui.is_wrapper_val(self.module, value)
            || !self.operand_matches_fact(value, fact, curr)
        {
            return;
        }
        let key = (cid, self.arkui.func_class_site(fid), name);
        if let Some(syms) = self.arkui.writable_channel_props.get(&key) {
            for &sym in syms {
                out.emit(Fact::of(fact.rebased(TaintBase::Global(sym))));
            }
        }
        if let Some(links) = self.arkui.synched_two_way_props.get(&key) {
            for &(child_w_site, init_v) in links {
                self.propagate_synched_two_way_write(child_w_site, init_v, fact, out);
            }
        }
    }

    /// Propagate post-read field mutations (`const p = AppStorage.get("k"); p.f = v`
    /// and `const p = handle.get(); p.f = v`) back into the storage channel / handle.
    #[expect(
        clippy::too_many_arguments,
        reason = "mirrors IFDS StoreProp* context parameters"
    )]
    pub(super) fn apply_arkui_store_obj_field(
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
        if let Some(csym) = self.arkui.channel_read_sym_at(load_iid) {
            out.emit(Fact::of(TaintFact {
                base: TaintBase::Global(csym),
                fields: build_chain(),
            }));
        }
        if let Some(h_sites) = self.arkui.handle_get_sites_at(load_iid) {
            let chain = build_chain();
            let mut hs_set = AllocSiteSet::new();
            for &hs in h_sites {
                hs_set.insert(hs);
                if let Some(info) = self.arkui.storage_handle_info(hs)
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

    /// Apply ArkUI reactive wrapper constructor, `ObservedObject.GetRawObject`,
    /// `w.get()` / `w.set(v)`, `@Provide` / `@Consume`, and `AppStorage` /
    /// `LocalStorage` taint transfers on normal call-to-return edges.
    pub(super) fn apply_arkui_call_to_return(
        &self,
        call: InstId,
        result: Option<ValueId>,
        fact: &TaintFact,
        out: &mut FlowSink<Fact>,
    ) {
        if !self.arkui.is_modeled_arkui_ctr_call(call) {
            return;
        }
        if let Some(&Some(own_this)) = self.arkui.sdk_super_ctor_calls.get(&call)
            && let Some(res) = result
            && self.operand_matches_fact(own_this, fact, call)
        {
            out.emit(Fact::of(fact.rebased(TaintBase::Local(res))));
        }

        if let Some(&init_obj) = self.arkui.local_storage_new_inits.get(&call)
            && self.operand_matches_fact(init_obj, fact, call)
        {
            if fact.fields.is_empty() {
                out.emit(Fact::of(TaintFact {
                    base: TaintBase::Global(storage_any_sym(StorageChannel::Local)),
                    fields: FieldChain::new(),
                }));
            } else {
                let elems = fact.fields.elements();
                let target_sym = match elems[0] {
                    FieldKey::Named(k_sym) if !is_synthetic_slot_sym(k_sym) => {
                        Some(storage_sym(StorageChannel::Local, k_sym))
                    }
                    FieldKey::AnyDynamic | FieldKey::AnyIndex => {
                        Some(storage_any_sym(StorageChannel::Local))
                    }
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

        if let Some(h_sites) = self.arkui.handle_get_sites_at(call)
            && let Some(res) = result
        {
            let heap_hit = matches!(
                &fact.base,
                TaintBase::Heap(sites) if h_sites.iter().any(|&hs| sites.contains(hs))
            );
            let chan_hit = h_sites.iter().any(|&hs| {
                self.arkui
                    .storage_handle_info(hs)
                    .is_some_and(|info| self.channel_fact_matches(info.channel_sym, fact))
            });
            if heap_hit || chan_hit {
                out.emit(Fact::of(fact.rebased(TaintBase::Local(res))));
            }
        }

        if let Some((h_sites, val_v)) = self.arkui.handle_set_call(call)
            && self.operand_matches_fact(val_v, fact, call)
        {
            let mut hs_set = AllocSiteSet::new();
            for &hs in h_sites {
                hs_set.insert(hs);
                if let Some(info) = self.arkui.storage_handle_info(hs)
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
            .arkui
            .wrapper_init_arg(call)
            .or_else(|| self.arkui.get_raw_object_calls.get(&call).copied())
            .or_else(|| self.arkui.wrapper_get_calls.get(&call).copied())
            && let Some(res) = result
            && self.operand_matches_fact(init_v, fact, call)
        {
            out.emit(Fact::of(fact.rebased(TaintBase::Local(res))));
        }

        if let Some(&rsym) = self.arkui.channel_read_calls.get(&call)
            && let Some(res) = result
            && self.channel_fact_matches(rsym, fact)
        {
            out.emit(Fact::of(fact.rebased(TaintBase::Local(res))));
        }

        if let Some(&recv_w) = self.arkui.wrapper_get_calls.get(&call)
            && let Some(res) = result
            && matches!(fact.base, TaintBase::Global(_) | TaintBase::Heap(_))
        {
            let mut matched = self
                .arkui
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
                && let Some(syms) = self.arkui.readable_channel_props.get(&(
                    cid,
                    self.arkui.func_class_site(fid),
                    *name,
                ))
            {
                matched = syms.iter().any(|&s| self.channel_fact_matches(s, fact));
            }
            if matched {
                out.emit(Fact::of(fact.rebased(TaintBase::Local(res))));
            }
        }

        if let Some(writes) = self.arkui.channel_write_calls.get(&call) {
            for &(csym, val_v) in writes {
                if self.operand_matches_fact(val_v, fact, call) {
                    out.emit(Fact::of(fact.rebased(TaintBase::Global(csym))));
                } else if is_provide_sym(csym) {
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
                            for &peer in self.arkui.bridged_peers_of(*name) {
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

        if let Some((recv_w, val_v)) = self.arkui.wrapper_set_call(call)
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
            if let Some(syms) = self.arkui.writable_wrapper_vals.get(&recv_w) {
                for &sym in syms {
                    out.emit(Fact::of(fact.rebased(TaintBase::Global(sym))));
                }
            }
            for ws in recv_known.iter() {
                if let Some(&init_v) = self.arkui.synched_two_way_by_site.get(&ws) {
                    self.propagate_synched_two_way_write(ws, init_v, fact, out);
                }
            }
            if let Some(ValueDef::Inst(liid)) = self.module.value(recv_w).map(|v| v.def) {
                if recv_known.is_empty()
                    && let Some(&init_v) = self.arkui.synched_two_way_by_site.get(&liid)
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
                        let key = (cid, self.arkui.func_class_site(fid), *name);
                        if let Some(syms) = self.arkui.writable_channel_props.get(&key) {
                            for &sym in syms {
                                out.emit(Fact::of(fact.rebased(TaintBase::Global(sym))));
                            }
                        }
                        if recv_known.is_empty()
                            && let Some(links) = self.arkui.synched_two_way_props.get(&key)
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

        if let Some(ps) = self.arkui.param_sync_call(call) {
            let _ = self.store_rule(fact, ps.recv_this, ps.key, ps.val, call, false, false, out);
            if let FieldKey::Named(sym) = ps.key {
                self.apply_arkui_store_prop(fact, sym, ps.val, call, false, out);
                for &peer in self.arkui.bridged_peers_of(sym) {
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
}
