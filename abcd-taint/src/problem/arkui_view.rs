//! ArkUI `ViewPU` / `View` / `ViewV2` / `BaseCustomDialog` `@Watch`
//! (`this.declareWatch`), declarative render closures
//! (`observeComponentCreation*`, `ifElseBranchUpdateFunction`,
//! `forEachUpdateFunction`, `LazyForEach`, `Context.animateTo`), `ViewV2` `@Param`
//! sync (`initParam` / `updateParam`), and pure SDK bookkeeping calls (`#97`, `#99`).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use abcd_analysis::dataflow::heap::{AllocSiteSet, FieldKey, peel_movs};
use abcd_analysis::dataflow::ifds::{CallGraphOracle, FactId, FlowSink};
use abcd_analysis::dataflow::{ParamBinding, const_string_sym, param_binding};
use abcd_ir::{
    CallKind, ClassId, Const, ConstId, FuncId, FunctionKind, InstId, Module, Op, Sym, ValueDef,
    ValueId,
};

use crate::fact::{Fact, TaintBase, TaintFact};
use crate::names::{call_base_value, peel_movs_fast};

use super::arkui::ArkUiTaintIndex;
use super::arkui_hierarchy::{
    LocalViewHierarchy, is_modeled_sdk_view_method_name, is_view_bookkeeping_method_name,
};
use super::arkui_ohos::{is_ohos_lifecycle_method_name, is_sdk_storage_ident};
use super::indexes::is_global_object;
use super::{FuncBitSet, TaintProblem};

/// Synthetic `ValueId` tag (`0x7FFF_0000..=0x7FFF_FFFE`) bridging void `LazyForEach.create`
/// `getData` returns to a paired `LazyForEach.pop` when `create` lacks `inst.result`.
pub(super) const LAZY_BRIDGE_VAL_TAG: u32 = 0x7FFF_0000;

pub(super) struct LazyForEachCreateInfo {
    pub(super) data_source: ValueId,
    pub(super) get_data_funcs: Vec<FuncId>,
    pub(super) unpaired_gen_funcs: Vec<FuncId>,
    pub(super) get_data_ret_sites: AllocSiteSet,
    pub(super) paired_pop: Option<InstId>,
    pub(super) bridge_val: Option<ValueId>,
}

pub(super) struct LazyForEachPopInfo {
    pub(super) bridge_val: ValueId,
    pub(super) data_source: ValueId,
    pub(super) has_resolved_get_data: bool,
    pub(super) gen_funcs: Vec<FuncId>,
}

pub(super) struct DeclareWatchInfo {
    pub(super) recv_this: ValueId,
    pub(super) prop_arg: ValueId,
    pub(super) watch_funcs: Vec<FuncId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum RenderClosureKind {
    /// `this.observeComponentCreation(cb)` / `this.observeComponentCreation2(cb, ViewClass)`.
    ObserveComponent,
    /// `this.ifElseBranchUpdateFunction(branchId, cb)`.
    IfElseBranch,
}

pub(super) struct RenderClosureInfo {
    pub(super) kind: RenderClosureKind,
    pub(super) cb_funcs: Vec<FuncId>,
}

pub(super) struct ForEachUpdateInfo {
    pub(super) arr: ValueId,
    pub(super) gen_funcs: Vec<FuncId>,
}

#[derive(Clone, Copy)]
pub(super) struct ParamSyncCallInfo {
    pub(super) recv_this: ValueId,
    pub(super) key: FieldKey,
    pub(super) val: ValueId,
}

impl ArkUiTaintIndex {
    #[inline]
    pub(super) fn has_custom_call_flow(&self, call: InstId) -> bool {
        self.lazy_creates.contains_key(&call)
            || self.lazy_pops.contains_key(&call)
            || self.animate_to_calls.contains_key(&call)
            || self.declare_watch_calls.contains_key(&call)
            || self.render_closure_calls.contains_key(&call)
            || self.foreach_update_calls.contains_key(&call)
    }

    #[inline]
    pub(super) fn suppresses_native_identity(&self, call: InstId) -> bool {
        self.is_modeled_arkui_call(call)
            || self.bookkeeping_noop_calls.contains(&call)
            || self.pruned_thin_storage_inner_calls.contains(&call)
    }

    #[inline]
    pub(super) fn is_non_storing_view_call(&self, call: InstId) -> bool {
        self.has_custom_call_flow(call)
            || self.view_create_calls.contains(&call)
            || self.bookkeeping_noop_calls.contains(&call)
    }

    #[inline]
    pub(super) fn is_non_escaping_view_call(&self, call: InstId) -> bool {
        self.is_non_storing_view_call(call) || self.param_sync_calls.contains_key(&call)
    }

    #[inline]
    pub(super) fn is_non_host_escaping_call(&self, call: InstId) -> bool {
        self.is_non_escaping_view_call(call)
            || self.is_modeled_arkui_call(call)
            || self.is_local_storage_new_call(call)
            || self.pruned_thin_storage_inner_calls.contains(&call)
    }

    #[inline]
    pub(super) fn declare_watch_at(&self, call: InstId) -> Option<&DeclareWatchInfo> {
        self.declare_watch_calls.get(&call)
    }

    #[inline]
    pub(super) fn render_closure_at(&self, call: InstId) -> Option<&RenderClosureInfo> {
        self.render_closure_calls.get(&call)
    }

    #[inline]
    pub(super) fn foreach_update_at(&self, call: InstId) -> Option<&ForEachUpdateInfo> {
        self.foreach_update_calls.get(&call)
    }

    #[inline]
    pub(super) fn param_sync_call(&self, call: InstId) -> Option<ParamSyncCallInfo> {
        self.param_sync_calls.get(&call).copied()
    }

    #[inline]
    pub(super) fn is_bookkeeping_noop_call(&self, call: InstId) -> bool {
        self.bookkeeping_noop_calls.contains(&call)
    }

    pub(super) fn record_prop_touch_at_call(
        &self,
        iid: InstId,
        fid: FuncId,
        by_prop: &mut HashMap<Sym, Vec<FuncId>>,
        writers_by_prop: &mut HashMap<Sym, Vec<FuncId>>,
        has_dyn: &mut bool,
    ) {
        if let Some(ps) = self.param_sync_calls.get(&iid) {
            match ps.key {
                FieldKey::Named(sym) => {
                    let b = by_prop.entry(sym).or_default();
                    if b.last() != Some(&fid) {
                        b.push(fid);
                    }
                    let w = writers_by_prop.entry(sym).or_default();
                    if w.last() != Some(&fid) {
                        w.push(fid);
                    }
                }
                FieldKey::AnyDynamic | FieldKey::AnyIndex => {
                    *has_dyn = true;
                }
            }
        }
    }
}

impl<'m> TaintProblem<'m> {
    pub(super) fn is_non_storing_ui_summary_name(name: &str) -> bool {
        matches!(
            name,
            "Context.animateTo"
                | "Context.animateToImmediately"
                | "ViewPU.create"
                | "ViewV2.create"
                | "View.create"
                | "BaseCustomDialog.create"
                | "SubscriberManager.Get"
                | "ViewPU.observeComponentCreation"
                | "ViewPU.observeComponentCreation2"
                | "ViewPU.observeRecycleComponentCreation"
                | "ViewPU.ifElseBranchUpdateFunction"
                | "ViewPU.forEachUpdateFunction"
                | "ViewPU.declareWatch"
        )
    }

    pub(super) fn arkui_call_this_esc_mask(
        &self,
        iid: InstId,
        inst: &abcd_ir::Inst,
        val_mask: &HashMap<ValueId, u16>,
        func_esc_mask: &[u16],
    ) -> Option<u16> {
        let mask_of = |v: ValueId| -> u16 { val_mask.get(&v).copied().unwrap_or(0) };
        if self.arkui.is_specialized_thin_storage_call(iid) {
            let mut m = 0u16;
            for &(_, val_v) in self.arkui.channel_write_calls_at(iid) {
                m |= mask_of(val_v);
            }
            return Some(m);
        }
        if !self.arkui.is_non_escaping_view_call(iid) {
            return None;
        }
        if let Some(ps) = self.arkui.param_sync_call(iid) {
            return Some(mask_of(ps.val));
        }
        if let Some(dw) = self.arkui.declare_watch_at(iid) {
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
        if let Some(fe) = self.arkui.foreach_update_at(iid) {
            let any_esc_item = fe
                .gen_funcs
                .iter()
                .any(|&gf| (func_esc_mask.get(gf.index()).copied().unwrap_or(u16::MAX) & 2) != 0);
            return Some(if any_esc_item { mask_of(fe.arr) } else { 0 });
        }
        if let Some(lf) = self.arkui.lazy_create_at(iid) {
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

    pub(super) fn record_arkui_call_store_edges(
        &self,
        iid: InstId,
        store_edges: &mut HashMap<InstId, Vec<InstId>>,
        escaped_sites: &mut HashSet<InstId>,
        esc_queue: &mut VecDeque<InstId>,
    ) {
        if let Some(init_v) = self.arkui.wrapper_init_arg(iid) {
            let val_known = self.oracle.borrow().known_sites_at(init_v, iid);
            let list = store_edges.entry(iid).or_default();
            for vs in val_known.iter() {
                if list.last() != Some(&vs) {
                    list.push(vs);
                }
            }
        }
        if let Some((recv_w, val_v)) = self.arkui.wrapper_set_call(iid) {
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
        if let Some((h_sites, val_v)) = self.arkui.handle_set_call(iid) {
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
        if let Some(ps) = self.arkui.param_sync_call(iid) {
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

    pub(super) fn record_arkui_handle_prop_store_edges(
        &self,
        store_edges: &mut HashMap<InstId, Vec<InstId>>,
    ) {
        for &(store_iid, owner_obj, ref hs_list) in self.arkui.handle_prop_stores() {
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

    pub(super) fn populate_arkui_view_edges(&mut self, edges: &mut BTreeMap<InstId, Vec<FuncId>>) {
        self.prune_body_resolved_arkui_storage_calls();
        let module = self.module;
        let view_hier = LocalViewHierarchy::build(self);

        let mut synthetic_idx = 0u32;
        let mut lazy_creates: HashMap<InstId, LazyForEachCreateInfo> = HashMap::new();
        let mut lazy_pops: HashMap<InstId, LazyForEachPopInfo> = HashMap::new();
        let mut lazy_pop_uses: HashMap<InstId, Vec<ValueId>> = HashMap::new();
        let mut synthetic_lazy_bridge_end: HashMap<ValueId, InstId> = HashMap::new();
        let mut view_create_calls: HashSet<InstId> = HashSet::new();
        let mut animate_to_calls: HashMap<InstId, Vec<FuncId>> = HashMap::new();
        let mut declare_watch_calls: HashMap<InstId, DeclareWatchInfo> = HashMap::new();
        let mut render_closure_calls: HashMap<InstId, RenderClosureInfo> = HashMap::new();
        let mut foreach_update_calls: HashMap<InstId, ForEachUpdateInfo> = HashMap::new();
        let mut param_sync_calls: HashMap<InstId, ParamSyncCallInfo> = HashMap::new();
        let mut sdk_super_ctor_calls: HashMap<InstId, Option<ValueId>> = HashMap::new();
        let mut bookkeeping_noop_calls = std::mem::take(&mut self.arkui.bookkeeping_noop_calls);
        bookkeeping_noop_calls.retain(|&iid| !self.call_has_body_callee(iid));

        let is_fresh_user_obj = |v: ValueId| -> bool {
            let pv = peel_movs(module, v);
            matches!(
                module.value(pv).and_then(|val| match val.def {
                    ValueDef::Inst(oi) => module.inst(oi).map(|i| &i.op),
                    _ => None,
                }),
                Some(
                    Op::AllocObject { .. }
                        | Op::AllocArray { .. }
                        | Op::AllocClosure { .. }
                        | Op::CreateObjectWithExcludedKeys { .. }
                        | Op::DefineClass(_)
                        | Op::DefineSendableClass(_)
                )
            )
        };

        let mut shadowed_create = false;
        let mut shadowed_animate_to = false;
        let mut shadowed_animate_to_imm = false;
        let mut shadowed_sub_mgr = false;
        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == self.harness.fid || fd.blocks.is_empty() {
                continue;
            }
            let f_cid = self.links.func_class(fid).unwrap_or(fd.class_id);
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::StoreProp { object, name, .. }
                        | Op::StoreOwnPropName { object, name, .. }
                        | Op::DefineMethod { object, name, .. } => {
                            if !is_fresh_user_obj(*object) && !is_global_object(module, *object) {
                                match module.sym.resolve(*name) {
                                    Some("create" | "pop") => shadowed_create = true,
                                    Some("animateTo") => shadowed_animate_to = true,
                                    Some("animateToImmediately") => shadowed_animate_to_imm = true,
                                    Some("Get") => shadowed_sub_mgr = true,
                                    _ => {}
                                }
                            }
                        }
                        Op::StorePropDyn { object, .. }
                        | Op::StoreOwnPropDyn { object, .. }
                        | Op::StorePropIdx { object, .. }
                        | Op::StoreOwnPropIdx { object, .. } => {
                            match is_sdk_storage_ident(
                                module,
                                &self.links,
                                &self.global_stores,
                                f_cid,
                                *object,
                            ) {
                                Some(
                                    "LazyForEach" | "ViewPU" | "ViewV2" | "View"
                                    | "BaseCustomDialog",
                                ) => shadowed_create = true,
                                Some("Context") => {
                                    shadowed_animate_to = true;
                                    shadowed_animate_to_imm = true;
                                }
                                Some("SubscriberManager") => shadowed_sub_mgr = true,
                                _ => {}
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        let insert_gap_callees =
            |edges: &mut BTreeMap<InstId, Vec<FuncId>>, call_iid: InstId, funcs: &[FuncId]| {
                if funcs.is_empty() {
                    return;
                }
                let entry = edges.entry(call_iid).or_default();
                for &f in funcs {
                    if !entry.contains(&f) {
                        entry.push(f);
                    }
                }
                entry.sort();
            };

        let resolve_view_cb_or_method = |cls_site: InstId,
                                         recv_this: ValueId,
                                         cb_val: ValueId,
                                         call_iid: InstId|
         -> Vec<FuncId> {
            let mut cbs: BTreeSet<FuncId> = BTreeSet::new();
            {
                let oracle = self.oracle.borrow();
                for f in crate::gap::resolve_callback_funcs(module, &oracle, cb_val, call_iid) {
                    cbs.insert(f);
                }
            }
            let mut stack = vec![cb_val];
            let mut seen: Vec<ValueId> = Vec::new();
            while let Some(cur) = stack.pop() {
                let pv = peel_movs(module, cur);
                if seen.contains(&pv) || seen.len() >= 16 {
                    continue;
                }
                seen.push(pv);
                let Some(ValueDef::Inst(diid)) = module.value(pv).map(|v| v.def) else {
                    continue;
                };
                let Some(dinst) = module.inst(diid) else {
                    continue;
                };
                match &dinst.op {
                    Op::Phi { entries } => {
                        for (_, inc) in entries {
                            stack.push(*inc);
                        }
                    }
                    Op::LoadProp {
                        object: cb_recv,
                        name: msym,
                    } => {
                        if peel_movs(module, *cb_recv) == peel_movs(module, recv_this)
                            || self.local_alias_evidence(*cb_recv, recv_this, call_iid)
                        {
                            for f in view_hier.resolve_view_method_targets(cls_site, *msym) {
                                cbs.insert(f);
                            }
                        }
                    }
                    Op::LoadPropDyn {
                        object: cb_recv,
                        key,
                    } => {
                        if let Some(msym) = const_string_sym(module, *key)
                            && (peel_movs(module, *cb_recv) == peel_movs(module, recv_this)
                                || self.local_alias_evidence(*cb_recv, recv_this, call_iid))
                        {
                            for f in view_hier.resolve_view_method_targets(cls_site, msym) {
                                cbs.insert(f);
                            }
                        }
                    }
                    _ => {}
                }
            }
            for &f in self.callgraph.callees_of_call_at(call_iid) {
                if module
                    .func(f)
                    .is_some_and(|cfd| !cfd.is_external && !cfd.blocks.is_empty())
                {
                    cbs.insert(f);
                }
            }
            cbs.into_iter().collect()
        };

        for (fi, fd) in module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == self.harness.fid || fd.blocks.is_empty() {
                continue;
            }
            let f_cid = self.links.func_class(fid).unwrap_or(fd.class_id);
            let view_cls_opt = view_hier.view_func_class_site.get(&fid).copied();
            let mut open_creates: Vec<InstId> = Vec::new();
            let mut paired: HashMap<InstId, InstId> = HashMap::new();
            let mut fn_creates: Vec<InstId> = Vec::new();
            let mut sub_mgr_vals: HashSet<ValueId> = HashSet::new();

            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else { continue };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    match &inst.op {
                        Op::Mov { src } => {
                            if sub_mgr_vals.contains(src)
                                && let Some(r) = inst.result
                            {
                                sub_mgr_vals.insert(r);
                            }
                            continue;
                        }
                        Op::Phi { entries } => {
                            if !entries.is_empty()
                                && entries.iter().all(|(_, inc)| sub_mgr_vals.contains(inc))
                                && let Some(r) = inst.result
                            {
                                sub_mgr_vals.insert(r);
                            }
                            continue;
                        }
                        _ => {}
                    }
                    if let Op::Call {
                        callee,
                        this,
                        kind:
                            kind @ (CallKind::Super
                            | CallKind::SuperSpread
                            | CallKind::SuperForwardAllArgs
                            | CallKind::SuperArrow),
                        ..
                    } = &inst.op
                        && !self.call_has_body_callee(iid)
                        && let Some(ctor_fid) =
                            view_hier.is_direct_sdk_super_ctor_call(module, fid, *kind, *callee)
                    {
                        let own_this = this.or_else(|| self.ctor_this_of(ctor_fid));
                        if let Some(ot) = own_this {
                            let uses = lazy_pop_uses.entry(iid).or_default();
                            if !uses.contains(&ot) {
                                uses.push(ot);
                            }
                        }
                        bookkeeping_noop_calls.insert(iid);
                        sdk_super_ctor_calls.insert(iid, own_this);
                        continue;
                    }
                    if let Op::Call {
                        callee,
                        this,
                        args,
                        kind: CallKind::Direct | CallKind::Dynamic,
                    } = &inst.op
                        && !self.call_has_body_callee(iid)
                    {
                        let pcal = peel_movs(module, *callee);
                        if let Some(ValueDef::Inst(load_iid)) = module.value(pcal).map(|v| v.def)
                            && let Some(Op::LoadSuper {
                                key: abcd_ir::op::SuperKey::Name(method_sym),
                                this_value,
                            }) = module.inst(load_iid).map(|i| &i.op)
                            && this.is_none_or(|t| {
                                peel_movs(module, t) == peel_movs(module, *this_value)
                            })
                            && let Some(&cls_site) = view_hier.sdk_func_class_site.get(&fid)
                            && !view_hier.ambiguous_sdk_funcs.contains(&fid)
                            && (view_hier.is_view_class_site(cls_site)
                                || module
                                    .sym
                                    .resolve(*method_sym)
                                    .is_some_and(is_ohos_lifecycle_method_name))
                            && view_hier.is_sdk_this_at(self, fid, iid, *this_value)
                            && !view_hier
                                .is_method_defined_in_strict_superclasses(cls_site, *method_sym)
                            && !self.has_closure_arg_at(iid, args)
                        {
                            bookkeeping_noop_calls.insert(iid);
                            continue;
                        }
                    }
                    let Op::Call {
                        callee,
                        this,
                        args,
                        kind: CallKind::Direct | CallKind::Dynamic,
                    } = &inst.op
                    else {
                        continue;
                    };

                    let pcal = peel_movs(module, *callee);
                    let Some(ValueDef::Inst(load_iid)) = module.value(pcal).map(|v| v.def) else {
                        continue;
                    };
                    let Some(Op::LoadProp {
                        object: raw_recv,
                        name: method_sym,
                    }) = module.inst(load_iid).map(|i| &i.op)
                    else {
                        continue;
                    };
                    let recv_obj = peel_movs(module, *raw_recv);
                    if this.is_some_and(|t| peel_movs(module, t) != recv_obj) {
                        continue;
                    }
                    let Some(mname) = module.sym.resolve(*method_sym) else {
                        continue;
                    };

                    // 1) `SubscriberManager.Get()` & `SubscriberManager.Get().delete(...)`.
                    if !shadowed_sub_mgr && !self.call_has_body_callee(iid) {
                        if mname == "Get"
                            && args.is_empty()
                            && is_sdk_storage_ident(
                                module,
                                &self.links,
                                &self.global_stores,
                                f_cid,
                                recv_obj,
                            ) == Some("SubscriberManager")
                        {
                            bookkeeping_noop_calls.insert(iid);
                            if let Some(r) = inst.result {
                                sub_mgr_vals.insert(r);
                            }
                            continue;
                        }
                        if mname == "delete"
                            && (sub_mgr_vals.contains(raw_recv) || sub_mgr_vals.contains(&recv_obj))
                        {
                            bookkeeping_noop_calls.insert(iid);
                            continue;
                        }
                    }

                    // 2) Reactive wrapper `.purgeDependencyOnElmtId(...)` / `.aboutToBeDeleted()`.
                    if matches!(mname, "purgeDependencyOnElmtId" | "aboutToBeDeleted")
                        && !self.call_has_body_callee(iid)
                    {
                        let is_wrapper = self.arkui.wrapper_val_sites.contains(&recv_obj)
                            || match module.value(recv_obj).map(|v| v.def) {
                                Some(ValueDef::Inst(riid)) => {
                                    self.arkui.wrapper_sites.contains(&riid)
                                        || self
                                            .arkui
                                            .prop_index()
                                            .is_some_and(|pi| pi.wrapper_kind(riid).is_some())
                                        || matches!(
                                            module.inst(riid).map(|i| &i.op),
                                            Some(Op::LoadProp {
                                                object: w_owner,
                                                name: rprop,
                                            }) if self.arkui.backing_props.contains(rprop)
                                                || (view_cls_opt.is_some_and(|cs| {
                                                    view_hier.is_view_this_at(self, fid, iid, *w_owner)
                                                        && !view_hier
                                                            .is_method_overridden_in_hierarchy(cs, *rprop)
                                                }) && module
                                                    .sym
                                                    .resolve(*rprop)
                                                    .is_some_and(|s| s.starts_with("__") && s.len() > 2))
                                        )
                                }
                                _ => false,
                            }
                            || {
                                let ks = self.oracle.borrow().known_sites_at(recv_obj, iid);
                                !ks.is_empty()
                                    && ks.iter().all(|s| self.arkui.wrapper_sites.contains(&s))
                            };
                        if is_wrapper {
                            bookkeeping_noop_calls.insert(iid);
                            continue;
                        }
                    }

                    // 3) `ViewPU` / `ViewV2` / `View` / `BaseCustomDialog` instance calls on `this`.
                    if let Some(cls_site) = view_cls_opt
                        && is_modeled_sdk_view_method_name(mname)
                        && view_hier.is_view_this_at(self, fid, iid, recv_obj)
                        && !view_hier.is_method_overridden_in_hierarchy(cls_site, *method_sym)
                    {
                        match mname {
                            "declareWatch" if args.len() >= 2 => {
                                let mut watch_funcs =
                                    resolve_view_cb_or_method(cls_site, recv_obj, args[1], iid);
                                if watch_funcs.is_empty()
                                    && let Some(msym) = const_string_sym(module, args[1])
                                {
                                    watch_funcs =
                                        view_hier.resolve_view_method_targets(cls_site, msym);
                                }
                                insert_gap_callees(edges, iid, &watch_funcs);
                                declare_watch_calls.insert(
                                    iid,
                                    DeclareWatchInfo {
                                        recv_this: this.unwrap_or(*raw_recv),
                                        prop_arg: args[0],
                                        watch_funcs,
                                    },
                                );
                                continue;
                            }
                            "observeComponentCreation" | "observeComponentCreation2"
                                if !args.is_empty() =>
                            {
                                let cb_funcs =
                                    resolve_view_cb_or_method(cls_site, recv_obj, args[0], iid);
                                insert_gap_callees(edges, iid, &cb_funcs);
                                render_closure_calls.insert(
                                    iid,
                                    RenderClosureInfo {
                                        kind: RenderClosureKind::ObserveComponent,
                                        cb_funcs,
                                    },
                                );
                                continue;
                            }
                            "ifElseBranchUpdateFunction" if args.len() >= 2 => {
                                let cb_funcs =
                                    resolve_view_cb_or_method(cls_site, recv_obj, args[1], iid);
                                insert_gap_callees(edges, iid, &cb_funcs);
                                render_closure_calls.insert(
                                    iid,
                                    RenderClosureInfo {
                                        kind: RenderClosureKind::IfElseBranch,
                                        cb_funcs,
                                    },
                                );
                                continue;
                            }
                            "forEachUpdateFunction" if args.len() >= 3 => {
                                let mut gen_set: BTreeSet<FuncId> = BTreeSet::new();
                                for f in resolve_view_cb_or_method(cls_site, recv_obj, args[2], iid)
                                {
                                    gen_set.insert(f);
                                }
                                if let Some(&kg_v) = args.get(3) {
                                    for f in
                                        resolve_view_cb_or_method(cls_site, recv_obj, kg_v, iid)
                                    {
                                        gen_set.insert(f);
                                    }
                                }
                                let gen_funcs: Vec<FuncId> = gen_set.into_iter().collect();
                                insert_gap_callees(edges, iid, &gen_funcs);
                                foreach_update_calls.insert(
                                    iid,
                                    ForEachUpdateInfo {
                                        arr: args[1],
                                        gen_funcs,
                                    },
                                );
                                continue;
                            }
                            "initParam" | "updateParam"
                                if args.len() >= 2 && !self.call_has_body_callee(iid) =>
                            {
                                let key = match const_string_sym(module, args[0]) {
                                    Some(sym) => FieldKey::Named(sym),
                                    None => FieldKey::AnyDynamic,
                                };
                                param_sync_calls.insert(
                                    iid,
                                    ParamSyncCallInfo {
                                        recv_this: this.unwrap_or(*raw_recv),
                                        key,
                                        val: args[1],
                                    },
                                );
                                continue;
                            }
                            _ if is_view_bookkeeping_method_name(mname)
                                && !self.call_has_body_callee(iid) =>
                            {
                                bookkeeping_noop_calls.insert(iid);
                                continue;
                            }
                            _ => {}
                        }
                    }

                    // 4) Global/imported `View*.create`, `Context.animateTo*`, `LazyForEach.create/pop`.
                    let ident = is_sdk_storage_ident(
                        module,
                        &self.links,
                        &self.global_stores,
                        f_cid,
                        recv_obj,
                    );
                    match (ident, mname) {
                        (Some("ViewPU" | "ViewV2" | "View" | "BaseCustomDialog"), "create")
                            if !shadowed_create && args.len() == 1 =>
                        {
                            view_create_calls.insert(iid);
                        }
                        (Some("Context"), "animateTo" | "animateToImmediately")
                            if args.len() >= 2
                                && ((mname == "animateTo" && !shadowed_animate_to)
                                    || (mname == "animateToImmediately"
                                        && !shadowed_animate_to_imm)) =>
                        {
                            let mut cbs: BTreeSet<FuncId> = BTreeSet::new();
                            {
                                let oracle = self.oracle.borrow();
                                for f in crate::gap::resolve_callback_funcs(
                                    module, &oracle, args[1], iid,
                                ) {
                                    cbs.insert(f);
                                }
                            }
                            for f in self
                                .resolve_local_object_prop_callbacks(fid, args[0], "onFinish", iid)
                            {
                                cbs.insert(f);
                            }
                            for &f in self.callgraph.callees_of_call_at(iid) {
                                if module
                                    .func(f)
                                    .is_some_and(|cfd| !cfd.is_external && !cfd.blocks.is_empty())
                                {
                                    cbs.insert(f);
                                }
                            }
                            let cb_vec: Vec<FuncId> = cbs.into_iter().collect();
                            insert_gap_callees(edges, iid, &cb_vec);
                            animate_to_calls.insert(iid, cb_vec);
                        }
                        (Some("LazyForEach"), "create") if !shadowed_create && args.len() >= 4 => {
                            fn_creates.push(iid);
                            open_creates.push(iid);
                        }
                        (Some("LazyForEach"), "pop") if !shadowed_create && args.is_empty() => {
                            if let Some(ciid) = open_creates.pop() {
                                paired.insert(ciid, iid);
                            }
                        }
                        _ => {}
                    }
                }
            }

            for create_iid in fn_creates {
                let Some(c_inst) = module.inst(create_iid) else {
                    continue;
                };
                let Op::Call { args, .. } = &c_inst.op else {
                    continue;
                };
                let ds_val = args[2];
                let mut gen_set: BTreeSet<FuncId> = BTreeSet::new();
                {
                    let oracle = self.oracle.borrow();
                    for &gv in &args[3..] {
                        for gf in
                            crate::gap::resolve_callback_funcs(module, &oracle, gv, create_iid)
                        {
                            gen_set.insert(gf);
                        }
                    }
                }
                let get_data_funcs = self.resolve_lazy_datasource_get_data(
                    f_cid,
                    create_iid,
                    ds_val,
                    &gen_set,
                    &view_hier.ctor_to_class_site,
                );
                for &gdf in &get_data_funcs {
                    gen_set.remove(&gdf);
                }
                let gen_funcs: Vec<FuncId> = gen_set.into_iter().collect();
                let paired_pop = paired.get(&create_iid).copied();

                let mut get_data_ret_sites = AllocSiteSet::new();
                if paired_pop.is_none() {
                    let oracle = self.oracle.borrow();
                    for &gdf in &get_data_funcs {
                        if let Some(gfd) = module.func(gdf) {
                            for &gb in &gfd.blocks {
                                let Some(gbb) = module.block(gb) else {
                                    continue;
                                };
                                for &giid in &gbb.insts {
                                    if let Some(Op::Return { value: Some(rv) }) =
                                        module.inst(giid).map(|i| &i.op)
                                    {
                                        get_data_ret_sites
                                            .union_with(&oracle.site_info_at(*rv, giid).sites);
                                        get_data_ret_sites
                                            .union_with(&oracle.known_sites_at(*rv, giid));
                                    }
                                }
                            }
                        }
                    }
                }

                let bridge_val = if let Some(pop_iid) = paired_pop {
                    let bv = match c_inst.result {
                        Some(rv) => {
                            let uses = lazy_pop_uses.entry(pop_iid).or_default();
                            if !uses.contains(&rv) {
                                uses.push(rv);
                            }
                            rv
                        }
                        None => {
                            let sv = ValueId::new(LAZY_BRIDGE_VAL_TAG | (synthetic_idx & 0xFFFE));
                            synthetic_idx = synthetic_idx.saturating_add(1);
                            synthetic_lazy_bridge_end.insert(sv, pop_iid);
                            sv
                        }
                    };
                    if get_data_funcs.is_empty() {
                        let uses = lazy_pop_uses.entry(pop_iid).or_default();
                        if !uses.contains(&ds_val) {
                            uses.push(ds_val);
                        }
                    }
                    insert_gap_callees(edges, pop_iid, &gen_funcs);
                    lazy_pops.insert(
                        pop_iid,
                        LazyForEachPopInfo {
                            bridge_val: bv,
                            data_source: ds_val,
                            has_resolved_get_data: !get_data_funcs.is_empty(),
                            gen_funcs: gen_funcs.clone(),
                        },
                    );
                    Some(bv)
                } else {
                    None
                };

                let unpaired_gen_funcs = if paired_pop.is_none() {
                    gen_funcs
                } else {
                    Vec::new()
                };
                if !get_data_funcs.is_empty() || !unpaired_gen_funcs.is_empty() {
                    let c_entry = edges.entry(create_iid).or_default();
                    for &f in get_data_funcs.iter().chain(unpaired_gen_funcs.iter()) {
                        if !c_entry.contains(&f) {
                            c_entry.push(f);
                        }
                    }
                    c_entry.sort();
                }
                lazy_creates.insert(
                    create_iid,
                    LazyForEachCreateInfo {
                        data_source: ds_val,
                        get_data_funcs,
                        unpaired_gen_funcs,
                        get_data_ret_sites,
                        paired_pop,
                        bridge_val,
                    },
                );
            }
        }

        self.arkui.lazy_creates = lazy_creates;
        self.arkui.lazy_pops = lazy_pops;
        self.arkui.lazy_pop_uses = lazy_pop_uses;
        self.arkui.synthetic_lazy_bridge_end = synthetic_lazy_bridge_end;
        self.arkui.view_create_calls = view_create_calls;
        self.arkui.animate_to_calls = animate_to_calls;
        self.arkui.declare_watch_calls = declare_watch_calls;
        self.arkui.render_closure_calls = render_closure_calls;
        self.arkui.foreach_update_calls = foreach_update_calls;
        self.arkui.param_sync_calls = param_sync_calls;
        self.arkui.sdk_super_ctor_calls = sdk_super_ctor_calls;
        self.arkui.bookkeeping_noop_calls = bookkeeping_noop_calls;
    }

    pub(super) fn finalize_arkui_tables(&mut self) {
        for (&call_iid, writes) in &self.arkui.channel_write_calls {
            let uses = self.arkui.lazy_pop_uses.entry(call_iid).or_default();
            for &(csym, val_v) in writes {
                if !uses.contains(&val_v) {
                    uses.push(val_v);
                }
                if super::arkui::is_provide_sym(csym) {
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
        for uses in self.arkui.lazy_pop_uses.values_mut() {
            uses.sort_by_key(|v| v.raw());
            uses.dedup();
        }

        let n_insts = self.module.insts.len();
        let mut ctr_bits = FuncBitSet::new(n_insts);
        let mark = |bits: &mut FuncBitSet, iter: &mut dyn Iterator<Item = InstId>| {
            for iid in iter {
                if iid.index() < n_insts {
                    let _ = bits.set(iid.index());
                }
            }
        };
        mark(
            &mut ctr_bits,
            &mut self
                .arkui
                .sdk_super_ctor_calls
                .iter()
                .filter_map(|(&iid, opt)| opt.map(|_| iid)),
        );
        mark(
            &mut ctr_bits,
            &mut self.arkui.local_storage_new_inits.keys().copied(),
        );
        mark(
            &mut ctr_bits,
            &mut self.arkui.handle_get_calls.keys().copied(),
        );
        mark(
            &mut ctr_bits,
            &mut self.arkui.handle_set_calls.keys().copied(),
        );
        mark(
            &mut ctr_bits,
            &mut self.arkui.wrapper_init_args.keys().copied(),
        );
        mark(
            &mut ctr_bits,
            &mut self.arkui.get_raw_object_calls.keys().copied(),
        );
        mark(
            &mut ctr_bits,
            &mut self.arkui.wrapper_get_calls.keys().copied(),
        );
        mark(
            &mut ctr_bits,
            &mut self.arkui.channel_read_calls.keys().copied(),
        );
        mark(
            &mut ctr_bits,
            &mut self.arkui.channel_write_calls.keys().copied(),
        );
        mark(
            &mut ctr_bits,
            &mut self.arkui.wrapper_set_calls.keys().copied(),
        );
        mark(
            &mut ctr_bits,
            &mut self.arkui.param_sync_calls.keys().copied(),
        );

        let mut bits = ctr_bits.clone();
        mark(
            &mut bits,
            &mut self.arkui.specialized_thin_storage_calls.iter().copied(),
        );
        mark(
            &mut bits,
            &mut self.arkui.sdk_super_ctor_calls.keys().copied(),
        );
        mark(
            &mut bits,
            &mut self.arkui.declare_watch_calls.keys().copied(),
        );
        mark(
            &mut bits,
            &mut self.arkui.render_closure_calls.keys().copied(),
        );
        mark(
            &mut bits,
            &mut self.arkui.foreach_update_calls.keys().copied(),
        );
        mark(&mut bits, &mut self.arkui.animate_to_calls.keys().copied());
        mark(&mut bits, &mut self.arkui.lazy_creates.keys().copied());
        mark(&mut bits, &mut self.arkui.lazy_pops.keys().copied());
        mark(&mut bits, &mut self.arkui.view_create_calls.iter().copied());
        self.arkui.ctr_call_bits = ctr_bits;
        self.arkui.modeled_call_bits = bits;
    }

    pub(super) fn is_arkui_call_relevant_for_non_operand_local(
        &self,
        module: &Module,
        call: InstId,
        v: ValueId,
        pv: ValueId,
    ) -> bool {
        self.arkui
            .sdk_super_ctor_this(call)
            .is_some_and(|ot| ot == v || peel_movs_fast(module, ot) == pv)
            || self.arkui.declare_watch_at(call).is_some_and(|dw| {
                peel_movs_fast(module, dw.recv_this) == pv
                    || peel_movs_fast(module, dw.prop_arg) == pv
                    || self.local_alias_evidence(v, dw.recv_this, call)
            })
            || self.arkui.foreach_update_at(call).is_some_and(|fe| {
                peel_movs_fast(module, fe.arr) == pv || self.local_alias_evidence(v, fe.arr, call)
            })
            || self.arkui.lazy_pop_at(call).is_some_and(|lp| {
                lp.bridge_val == v
                    || (!lp.has_resolved_get_data
                        && (lp.data_source == v || peel_movs_fast(module, lp.data_source) == pv))
            })
            || self.arkui.lazy_create_at(call).is_some_and(|lc| {
                lc.data_source == v || peel_movs_fast(module, lc.data_source) == pv
            })
            || self.arkui.param_sync_call(call).is_some_and(|ps| {
                ps.val == v
                    || peel_movs_fast(module, ps.val) == pv
                    || ps.recv_this == v
                    || peel_movs_fast(module, ps.recv_this) == pv
            })
            || self
                .arkui
                .channel_write_calls
                .get(&call)
                .is_some_and(|writes| {
                    writes.iter().any(|&(csym, val_v)| {
                        let pval = peel_movs_fast(module, val_v);
                        val_v == v
                            || pval == pv
                            || (super::arkui::is_provide_sym(csym)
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

    fn has_closure_arg_at(&self, call_iid: InstId, args: &[ValueId]) -> bool {
        let mut stack = Vec::new();
        let mut seen = Vec::new();
        for &a in args {
            let known = self.oracle.borrow().known_sites_at(a, call_iid);
            for s in known.iter() {
                if matches!(
                    self.module.inst(s).map(|i| &i.op),
                    Some(Op::DefineFunc { .. } | Op::AllocClosure { .. })
                ) {
                    return true;
                }
            }
            stack.clear();
            seen.clear();
            stack.push(a);
            while let Some(raw_v) = stack.pop() {
                let v = peel_movs(self.module, raw_v);
                if seen.contains(&v) || seen.len() >= 16 {
                    continue;
                }
                seen.push(v);
                match self.module.value(v).map(|val| val.def) {
                    Some(ValueDef::Const(cid)) => {
                        if matches!(self.module.consts.get(cid), Some(Const::MethodRef { .. })) {
                            return true;
                        }
                    }
                    Some(ValueDef::Inst(diid)) => match self.module.inst(diid).map(|i| &i.op) {
                        Some(Op::DefineFunc { .. } | Op::AllocClosure { .. }) => return true,
                        Some(Op::LoadConst(cid))
                            if matches!(
                                self.module.consts.get(*cid),
                                Some(Const::MethodRef { .. })
                            ) =>
                        {
                            return true;
                        }
                        Some(Op::Phi { entries }) => {
                            for (_, inc) in entries {
                                stack.push(*inc);
                            }
                        }
                        _ => {}
                    },
                    _ => {}
                }
            }
        }
        false
    }

    fn resolve_lazy_datasource_get_data(
        &self,
        caller_cid: ClassId,
        create_iid: InstId,
        ds_val: ValueId,
        gen_set: &BTreeSet<FuncId>,
        ctor_to_class_site: &HashMap<FuncId, InstId>,
    ) -> Vec<FuncId> {
        let module = self.module;
        let mut out: BTreeSet<FuncId> = BTreeSet::new();
        let is_valid_body = |f: FuncId| -> bool {
            module
                .func(f)
                .is_some_and(|fd| !fd.is_external && !fd.blocks.is_empty())
        };
        for &f in self.callgraph.callees_of_call_at(create_iid) {
            if !gen_set.contains(&f)
                && is_valid_body(f)
                && module
                    .func(f)
                    .and_then(|fd| module.sym.resolve(fd.name))
                    .is_some_and(|n| {
                        n == "getData" || n.ends_with(".getData") || n.ends_with("#getData")
                    })
            {
                out.insert(f);
            }
        }

        let mut ds_sites = AllocSiteSet::new();
        {
            let oracle = self.oracle.borrow();
            ds_sites.union_with(&oracle.site_info_at(ds_val, create_iid).sites);
            ds_sites.union_with(&oracle.known_sites_at(ds_val, create_iid));
            ds_sites.union_with(&oracle.may_sites_at(ds_val, create_iid));
            let p_ds = peel_movs(module, ds_val);
            if let Some(ValueDef::Inst(liid)) = module.value(p_ds).map(|v| v.def)
                && let Some(Op::LoadProp { name: ds_prop, .. }) = module.inst(liid).map(|i| &i.op)
            {
                for &(_, sval) in self.prop_stores.get(caller_cid, *ds_prop) {
                    ds_sites.union_with(&oracle.site_info_at(sval, create_iid).sites);
                    ds_sites.union_with(&oracle.known_sites_at(sval, create_iid));
                    ds_sites.union_with(&oracle.may_sites_at(sval, create_iid));
                }
            }
        }

        let extract_const_get_data = |cid: ConstId, acc: &mut BTreeSet<FuncId>| {
            let mut stack = vec![cid];
            let mut seen: Vec<ConstId> = Vec::new();
            while let Some(cur) = stack.pop() {
                if seen.contains(&cur) || seen.len() >= 64 {
                    continue;
                }
                seen.push(cur);
                match module.consts.get(cur) {
                    Some(Const::ArrayLiteral(items)) => {
                        let mut prev_is_gd = false;
                        for &ic in items {
                            match module.consts.get(ic) {
                                Some(Const::String(s)) => {
                                    prev_is_gd = module.sym.resolve(*s) == Some("getData");
                                }
                                Some(Const::MethodRef { func, .. }) => {
                                    if prev_is_gd && is_valid_body(*func) {
                                        acc.insert(*func);
                                    }
                                    prev_is_gd = false;
                                }
                                Some(Const::ArrayLiteral(_) | Const::ObjectLiteral { .. }) => {
                                    prev_is_gd = false;
                                    stack.push(ic);
                                }
                                _ => {}
                            }
                        }
                    }
                    Some(Const::ObjectLiteral { keys, values }) => {
                        for (&kc, &vc) in keys.iter().zip(values.iter()) {
                            if let (Some(Const::String(s)), Some(Const::MethodRef { func, .. })) =
                                (module.consts.get(kc), module.consts.get(vc))
                                && module.sym.resolve(*s) == Some("getData")
                                && is_valid_body(*func)
                            {
                                acc.insert(*func);
                            }
                            stack.push(vc);
                        }
                    }
                    Some(Const::LiteralBufferRef(inner)) => stack.push(*inner),
                    _ => {}
                }
            }
        };

        for s in ds_sites.iter() {
            let Some(s_inst) = module.inst(s) else {
                continue;
            };
            match &s_inst.op {
                Op::Call {
                    callee: cls_v,
                    kind: CallKind::New | CallKind::NewSpread,
                    ..
                } => {
                    let mut cls_queue: VecDeque<InstId> = VecDeque::new();
                    let mut seen_cls: HashSet<InstId> = HashSet::new();
                    let p_cls = peel_movs(module, *cls_v);
                    if let Some(ValueDef::Inst(ciid)) = module.value(p_cls).map(|v| v.def)
                        && matches!(
                            module.inst(ciid).map(|i| &i.op),
                            Some(Op::DefineClass(_) | Op::DefineSendableClass(_))
                        )
                        && seen_cls.insert(ciid)
                    {
                        cls_queue.push_back(ciid);
                    }
                    for &ctor_f in self.callgraph.callees_of_call_at(s) {
                        if let Some(&ciid) = ctor_to_class_site.get(&ctor_f)
                            && seen_cls.insert(ciid)
                        {
                            cls_queue.push_back(ciid);
                        }
                    }
                    while let Some(ciid) = cls_queue.pop_front() {
                        if seen_cls.len() > 16 {
                            break;
                        }
                        let Some(Op::DefineClass(cls) | Op::DefineSendableClass(cls)) =
                            module.inst(ciid).map(|i| &i.op)
                        else {
                            continue;
                        };
                        extract_const_get_data(cls.members, &mut out);
                        if let Some(ctor_fd) = module.func(cls.ctor) {
                            let oracle = self.oracle.borrow();
                            for &cb in &ctor_fd.blocks {
                                let Some(cbb) = module.block(cb) else {
                                    continue;
                                };
                                for &ci in &cbb.insts {
                                    if let Some(
                                        Op::StoreProp { name, value, .. }
                                        | Op::StoreOwnPropName { name, value, .. }
                                        | Op::DefineMethod {
                                            name, func: value, ..
                                        },
                                    ) = module.inst(ci).map(|i| &i.op)
                                        && module.sym.resolve(*name) == Some("getData")
                                    {
                                        for f in crate::gap::resolve_callback_funcs(
                                            module, &oracle, *value, ci,
                                        ) {
                                            out.insert(f);
                                        }
                                    }
                                }
                            }
                        }
                        if let Some(her_v) = cls.heritage {
                            let ph = peel_movs(module, her_v);
                            if let Some(ValueDef::Inst(hiid)) = module.value(ph).map(|v| v.def)
                                && matches!(
                                    module.inst(hiid).map(|i| &i.op),
                                    Some(Op::DefineClass(_) | Op::DefineSendableClass(_))
                                )
                                && seen_cls.insert(hiid)
                            {
                                cls_queue.push_back(hiid);
                            }
                            let oracle = self.oracle.borrow();
                            for hs in oracle.known_sites_at(her_v, ciid).iter() {
                                if matches!(
                                    module.inst(hs).map(|i| &i.op),
                                    Some(Op::DefineClass(_) | Op::DefineSendableClass(_))
                                ) && seen_cls.insert(hs)
                                {
                                    cls_queue.push_back(hs);
                                }
                            }
                        }
                    }
                }
                Op::AllocObject { shape } => {
                    extract_const_get_data(*shape, &mut out);
                    if let Some(owner_f) = self.links.inst_func(module, s)
                        && let Some(ofd) = module.func(owner_f)
                    {
                        let oracle = self.oracle.borrow();
                        for &ob in &ofd.blocks {
                            let Some(obb) = module.block(ob) else {
                                continue;
                            };
                            for &oi in &obb.insts {
                                if let Some(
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
                                    }
                                    | Op::DefineMethod {
                                        object,
                                        name,
                                        func: value,
                                        ..
                                    },
                                ) = module.inst(oi).map(|i| &i.op)
                                    && module.sym.resolve(*name) == Some("getData")
                                    && (matches!(
                                        module.value(peel_movs(module, *object)).map(|v| v.def),
                                        Some(ValueDef::Inst(di)) if di == s
                                    ) || oracle.known_sites_at(*object, oi).contains(s))
                                {
                                    for f in crate::gap::resolve_callback_funcs(
                                        module, &oracle, *value, oi,
                                    ) {
                                        out.insert(f);
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        out.into_iter().collect()
    }

    pub(super) fn try_arkui_view_call_flow(
        &self,
        module: &Module,
        call: InstId,
        callee: FuncId,
        source_id: FactId,
        source: &Fact,
        out: &mut FlowSink<Fact>,
    ) -> bool {
        let emit_formal_zero = |fd: &abcd_ir::FunctionData,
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

        if let Some(dw) = self.arkui.declare_watch_at(call) {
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
                                // Arrow `@Watch` closure inside `ctor` reading captured `this`:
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

        if let Some(rc) = self.arkui.render_closure_at(call) {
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

        if let Some(fe) = self.arkui.foreach_update_at(call) {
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

        if let Some(anim_cbs) = self.arkui.animate_to_callbacks(call) {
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

        if let Some(lf_pop) = self.arkui.lazy_pops.get(&call) {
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

        let Some(lf_create) = self.arkui.lazy_creates.get(&call) else {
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
    pub(super) fn try_arkui_view_return_flow(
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
        if let Some(dw) = self.arkui.declare_watch_at(call) {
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
        if self.arkui.render_closure_calls.contains_key(&call)
            || self.arkui.foreach_update_calls.contains_key(&call)
            || self.arkui.is_animate_to_call(call)
            || self.arkui.lazy_pops.contains_key(&call)
        {
            return true;
        }
        let Some(lf_create) = self.arkui.lazy_creates.get(&call) else {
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
