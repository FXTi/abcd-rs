//! Module, global, lexical, property, and heap-site reader/writer cones for [`TaintProblem`].

use std::cell::RefCell;
use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::Arc;

use erek_analysis::callgraph::ClosedDispatchIndex;
use erek_analysis::dataflow::heap::{AllocSiteSet, FieldKey, is_keyed_alloc};
use erek_analysis::dataflow::ifds::CallGraphOracle;
use erek_ir::op::SuperKey;
use erek_ir::{CallKind, ClassId, Const, FuncId, InstId, Op, Sym, ValueDef, ValueId};

use crate::names::{call_base_value, resolve_namespace_classes_cached};
use crate::oracle::Oracle;
use crate::reactive::{
    CONTEXT_ANY_SYM, DOMAIN_0_ANY_SYM, DOMAIN_1_ANY_SYM, is_context_sym, is_domain_0_sym,
    is_domain_1_sym, is_storage_channel_sym,
};

use super::escape::LocalSiteEscape;
use super::indexes::{
    collect_class_static_method_sites, is_any_index_compatible_prop_str, is_global_object,
    is_plain_shallow_src, propagate_shallow_copy_store_edges,
};
use super::lex_env::DYN_GLOBAL_ANY_SYM;
use super::{FuncBitSet, ParamBinding, SiteClass, TaintProblem, param_binding};

pub(super) use super::cones_prop::PropTouchIndex;

pub(super) struct GlobalReaderIndex {
    pub(super) by_sym: HashMap<Sym, Vec<FuncId>>,
    pub(super) dyn_global_readers: Vec<FuncId>,
}

pub(super) struct HeapSiteIndex {
    pub(super) by_site: HashMap<InstId, Vec<FuncId>>,
    pub(super) sink_or_sum_by_site: HashMap<InstId, Vec<FuncId>>,
    /// Public container edges plus closure `[[Environment]]` capture edges for
    /// cross-phase lifecycle harness reachability (`HarnessHeapEscape`).
    pub(super) harness_store_edges: HashMap<InstId, Vec<InstId>>,
    pub(super) summary_elem_edges: HashMap<InstId, Box<[InstId]>>,
    pub(super) summary_elem_reach_memo: RefCell<HashMap<InstId, AllocSiteSet>>,
    pub(super) class_def_sites: HashMap<ClassId, Vec<InstId>>,
    pub(super) unknown_deref_cone: FuncBitSet,
    pub(super) unknown_index_deref_cone: FuncBitSet,
    pub(super) imprecise_lex_cone: FuncBitSet,
    pub(super) escaped_sites: HashSet<InstId>,
    pub(super) unknown_shallow_srcs: HashSet<InstId>,
    pub(super) shallow_copy_fwd: HashMap<InstId, Box<[InstId]>>,
    pub(super) is_rung2_oracle: bool,
}

impl<'m> TaintProblem<'m> {
    #[inline]
    pub(super) fn is_harness_call(&self, call: InstId) -> bool {
        self.harness.calls.contains(&call)
    }

    pub(super) fn expand_backward_callers(
        &self,
        reach: &mut FuncBitSet,
        queue: &mut VecDeque<FuncId>,
    ) {
        let n_funcs = self.module.functions.len();
        while let Some(curr) = queue.pop_front() {
            for &call_iid in self.callgraph.callers_of(curr) {
                if let Some(inst) = self.module.inst(call_iid)
                    && let Some(caller_fid) = self.links.func_of_block(inst.block)
                    && caller_fid.index() < n_funcs
                    && Some(caller_fid) != self.harness.fid
                    && reach.set(caller_fid.index())
                {
                    queue.push_back(caller_fid);
                }
            }
            if let Some(gap_callers) = self.rev_gap_callers.get(&curr) {
                for &caller_fid in gap_callers {
                    if caller_fid.index() < n_funcs
                        && Some(caller_fid) != self.harness.fid
                        && reach.set(caller_fid.index())
                    {
                        queue.push_back(caller_fid);
                    }
                }
            }
            for (&req_iid, req_cals) in &self.require_module_edges {
                if req_cals.contains(&curr)
                    && let Some(inst) = self.module.inst(req_iid)
                    && let Some(caller_fid) = self.links.func_of_block(inst.block)
                    && caller_fid.index() < n_funcs
                    && Some(caller_fid) != self.harness.fid
                    && reach.set(caller_fid.index())
                {
                    queue.push_back(caller_fid);
                }
            }
        }
    }

    pub(super) fn can_callee_read_module_var(
        &self,
        src_cid: ClassId,
        src_slot: u32,
        callee: FuncId,
    ) -> bool {
        if let Some(reach) = self.module_var_readers.borrow().get(&(src_cid, src_slot)) {
            return reach.get(callee.index());
        }
        if self.module_slot_users.borrow().is_none() {
            let mut slot_to_funcs: HashMap<(ClassId, u32), Vec<FuncId>> = HashMap::new();
            let mut push_fn = |cid: ClassId, slot: u32, fid: FuncId| {
                let list = slot_to_funcs.entry((cid, slot)).or_default();
                if list.last() != Some(&fid) {
                    list.push(fid);
                }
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
                        let Some(inst) = self.module.inst(iid) else {
                            continue;
                        };
                        match &inst.op {
                            Op::LoadModuleVar { index, kind } => {
                                if kind.is_local() {
                                    push_fn(f.class_id, *index, fid);
                                } else if let Some(t) = self.links.external_load(f.class_id, *index)
                                {
                                    for sr in &t.slots {
                                        push_fn(sr.class_id, sr.slot, fid);
                                    }
                                }
                            }
                            Op::LoadProp { object, name } => {
                                for &ns_cid in resolve_namespace_classes_cached(
                                    self.module,
                                    &self.links,
                                    Some(&self.prop_stores),
                                    fid,
                                    *object,
                                )
                                .iter()
                                {
                                    if let Some(slots) = self
                                        .links
                                        .namespace_exports(ns_cid)
                                        .and_then(|m| m.get(name))
                                    {
                                        for sr in slots {
                                            push_fn(sr.class_id, sr.slot, fid);
                                        }
                                    }
                                }
                            }
                            Op::RequireModule { .. } => {
                                if let Some(info) = self.require_module_info_at(iid) {
                                    for target_cid in info.owner_classes {
                                        if let Some(ns_map) =
                                            self.links.namespace_exports(target_cid)
                                            && !ns_map.is_empty()
                                        {
                                            for slots in ns_map.values() {
                                                for sr in slots {
                                                    push_fn(sr.class_id, sr.slot, fid);
                                                }
                                            }
                                        } else if let Some(cls) = self.module.class(target_cid) {
                                            for &mfid in &cls.methods {
                                                if let Some(mfd) = self.module.func(mfid) {
                                                    for &mb in &mfd.blocks {
                                                        if let Some(mbb) = self.module.block(mb) {
                                                            for &miid in &mbb.insts {
                                                                if let Some(Op::StoreModuleVar {
                                                                    index,
                                                                    ..
                                                                }) = self
                                                                    .module
                                                                    .inst(miid)
                                                                    .map(|i| &i.op)
                                                                {
                                                                    push_fn(
                                                                        target_cid, *index, fid,
                                                                    );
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
                            _ => {}
                        }
                    }
                }
            }
            *self.module_slot_users.borrow_mut() = Some(slot_to_funcs);
        }

        let n_funcs = self.module.functions.len();
        let mut reach = FuncBitSet::new(n_funcs);
        let mut fn_queue = VecDeque::new();
        {
            let users_borrow = self.module_slot_users.borrow();
            if let Some(funcs) = users_borrow
                .as_ref()
                .and_then(|m| m.get(&(src_cid, src_slot)))
            {
                for &fid in funcs {
                    if fid.index() < n_funcs && reach.set(fid.index()) {
                        fn_queue.push_back(fid);
                    }
                }
            }
        }
        self.expand_backward_callers(&mut reach, &mut fn_queue);
        let ans = reach.get(callee.index());
        self.module_var_readers
            .borrow_mut()
            .insert((src_cid, src_slot), reach);
        ans
    }

    pub(super) fn ensure_global_reader_index(&self) {
        if self.global_reader_index.borrow().is_some() {
            return;
        }
        let mut by_sym: HashMap<Sym, Vec<FuncId>> = HashMap::new();
        let mut dyn_global_readers: Vec<FuncId> = Vec::new();
        let push_sym_fn = |map: &mut HashMap<Sym, Vec<FuncId>>, sym: Sym, fid: FuncId| {
            let list = map.entry(sym).or_default();
            if list.last() != Some(&fid) {
                list.push(fid);
            }
        };
        for (fi, f) in self.module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == self.harness.fid || f.blocks.is_empty() || !self.active_funcs.get(fi) {
                continue;
            }
            let mut has_dyn = false;
            for &b in &f.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    match self.module.inst(iid).map(|i| &i.op) {
                        Some(Op::TryGetGlobal { name, .. }) => {
                            push_sym_fn(&mut by_sym, *name, fid);
                        }
                        Some(Op::LoadProp { object, name })
                            if is_global_object(self.module, *object) =>
                        {
                            push_sym_fn(&mut by_sym, *name, fid);
                        }
                        Some(
                            Op::LoadPropDyn { object, .. }
                            | Op::LoadPropIdx { object, .. }
                            | Op::CopyDataProps { src: object, .. }
                            | Op::CreateObjectWithExcludedKeys { obj: object, .. },
                        ) if is_global_object(self.module, *object) => {
                            has_dyn = true;
                        }
                        _ => {}
                    }
                }
            }
            if has_dyn {
                dyn_global_readers.push(fid);
            }
        }
        for &(psym, rfid) in self.reactive.channel_global_readers() {
            if Some(rfid) != self.harness.fid {
                push_sym_fn(&mut by_sym, psym, rfid);
            }
        }
        *self.global_reader_index.borrow_mut() = Some(GlobalReaderIndex {
            by_sym,
            dyn_global_readers,
        });
    }

    pub(super) fn can_callee_read_global(&self, sym: Sym, callee: FuncId) -> bool {
        if let Some(reach) = self.global_readers.borrow().get(&sym) {
            return reach.get(callee.index());
        }
        self.ensure_global_reader_index();
        let n_funcs = self.module.functions.len();
        let mut reach = FuncBitSet::new(n_funcs);
        let mut fn_queue = VecDeque::new();
        {
            let idx_borrow = self.global_reader_index.borrow();
            if let Some(idx) = idx_borrow.as_ref() {
                if sym == DYN_GLOBAL_ANY_SYM {
                    for (&ksym, funcs) in &idx.by_sym {
                        if is_context_sym(ksym) || is_storage_channel_sym(ksym) {
                            continue;
                        }
                        for &fid in funcs {
                            if fid.index() < n_funcs && reach.set(fid.index()) {
                                fn_queue.push_back(fid);
                            }
                        }
                    }
                } else if let Some(funcs) = idx.by_sym.get(&sym) {
                    for &fid in funcs {
                        if fid.index() < n_funcs && reach.set(fid.index()) {
                            fn_queue.push_back(fid);
                        }
                    }
                }
                if is_context_sym(sym) {
                    for &fid in self.reactive.dynamic_context_reader_funcs() {
                        if Some(fid) != self.harness.fid
                            && fid.index() < n_funcs
                            && reach.set(fid.index())
                        {
                            fn_queue.push_back(fid);
                        }
                    }
                    if sym == CONTEXT_ANY_SYM {
                        for &(rsym, rfid) in self.reactive.channel_global_readers() {
                            if is_context_sym(rsym)
                                && Some(rfid) != self.harness.fid
                                && rfid.index() < n_funcs
                                && reach.set(rfid.index())
                            {
                                fn_queue.push_back(rfid);
                            }
                        }
                    }
                } else if is_domain_0_sym(sym) {
                    for &fid in self.reactive.dynamic_domain_0_reader_funcs() {
                        if Some(fid) != self.harness.fid
                            && fid.index() < n_funcs
                            && reach.set(fid.index())
                        {
                            fn_queue.push_back(fid);
                        }
                    }
                    if sym == DOMAIN_0_ANY_SYM {
                        for &(rsym, rfid) in self.reactive.channel_global_readers() {
                            if is_domain_0_sym(rsym)
                                && Some(rfid) != self.harness.fid
                                && rfid.index() < n_funcs
                                && reach.set(rfid.index())
                            {
                                fn_queue.push_back(rfid);
                            }
                        }
                    }
                } else if is_domain_1_sym(sym) {
                    for &fid in self.reactive.dynamic_domain_1_reader_funcs() {
                        if Some(fid) != self.harness.fid
                            && fid.index() < n_funcs
                            && reach.set(fid.index())
                        {
                            fn_queue.push_back(fid);
                        }
                    }
                    if sym == DOMAIN_1_ANY_SYM {
                        for &(rsym, rfid) in self.reactive.channel_global_readers() {
                            if is_domain_1_sym(rsym)
                                && Some(rfid) != self.harness.fid
                                && rfid.index() < n_funcs
                                && reach.set(rfid.index())
                            {
                                fn_queue.push_back(rfid);
                            }
                        }
                    }
                } else {
                    for &fid in &idx.dyn_global_readers {
                        if fid.index() < n_funcs && reach.set(fid.index()) {
                            fn_queue.push_back(fid);
                        }
                    }
                }
            }
        }
        self.expand_backward_callers(&mut reach, &mut fn_queue);
        let ans = reach.get(callee.index());
        self.global_readers.borrow_mut().insert(sym, reach);
        ans
    }

    pub(super) fn can_callee_read_lex_var(&self, callee: FuncId) -> bool {
        if let Some(reach) = self.lex_var_readers.borrow().as_ref() {
            return reach.get(callee.index());
        }
        let n_funcs = self.module.functions.len();
        let mut reach = FuncBitSet::new(n_funcs);
        let mut fn_queue = VecDeque::new();
        for (fi, f) in self.module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == self.harness.fid || f.blocks.is_empty() || !self.active_funcs.get(fi) {
                continue;
            }
            'scan_l: for &b in &f.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    if matches!(
                        self.module.inst(iid).map(|i| &i.op),
                        Some(Op::GetLexVar { .. })
                    ) {
                        let _ = reach.set(fi);
                        fn_queue.push_back(fid);
                        break 'scan_l;
                    }
                }
            }
        }
        self.expand_backward_callers(&mut reach, &mut fn_queue);
        let ans = reach.get(callee.index());
        *self.lex_var_readers.borrow_mut() = Some(reach);
        ans
    }

    pub(crate) fn call_has_body_callee(&self, call: InstId) -> bool {
        self.callgraph
            .callees_of_call_at(call)
            .iter()
            .chain(self.require_module_edges.get(&call).into_iter().flatten())
            .any(|c| {
                self.module
                    .func(*c)
                    .is_some_and(|fd| !fd.is_external && !fd.blocks.is_empty())
            })
    }

    pub(super) fn ensure_closed_dispatch(&self) {
        if self.closed_dispatch.borrow().is_some() {
            return;
        }
        if let Some(cd) = self.oracle.borrow().closed_dispatch() {
            *self.closed_dispatch.borrow_mut() = Some(cd);
            return;
        }
        let built = {
            let oracle_ref = self.oracle.borrow();
            if let Some(reactive_idx) = self.reactive_model.as_deref() {
                ClosedDispatchIndex::build_with_reactive(
                    self.module,
                    &self.links,
                    &self.static_lex_env,
                    &self.coroutine_idx,
                    reactive_idx,
                    self.callgraph,
                    &*oracle_ref,
                    self.harness.fid,
                    self.has_dyn_global_store,
                )
            } else {
                ClosedDispatchIndex::build(
                    self.module,
                    &self.links,
                    &self.static_lex_env,
                    &self.coroutine_idx,
                    self.callgraph,
                    &*oracle_ref,
                    self.harness.fid,
                    self.has_dyn_global_store,
                )
            }
        };
        *self.closed_dispatch.borrow_mut() = Some(Arc::new(built));
    }

    pub(super) fn call_resolution_incomplete(&self, call: InstId) -> bool {
        let Some(edge) = self.callgraph.edge_at(call) else {
            if let Some(Op::RequireModule { specifier }) = self.module.inst(call).map(|i| &i.op) {
                let const_spec = super::indexes::const_string_sym(self.module, *specifier)
                    .is_some()
                    || super::indexes::const_uint_specifier(self.module, *specifier).is_some();
                return !(const_spec && self.require_module_edges.contains_key(&call));
            }
            return true;
        };
        let callees = self.callgraph.callees_of_call_at(call);
        if callees.iter().any(|&f| {
            self.module
                .func(f)
                .is_none_or(|fd| fd.is_external || fd.blocks.is_empty())
        }) {
            return true;
        }
        if edge.resolution_complete {
            return false;
        }
        if callees.is_empty() || self.in_path_replay {
            return true;
        }
        self.ensure_closed_dispatch();
        !self
            .closed_dispatch
            .borrow()
            .as_ref()
            .is_some_and(|idx| idx.is_call_closed(call))
    }

    pub(super) fn ensure_heap_site_index(&self) {
        if self.heap_site_index.borrow().is_some() {
            return;
        }
        let n_funcs = self.module.functions.len();
        let is_rung2_oracle = matches!(*self.oracle.borrow(), Oracle::Rung2(..));
        let mut by_site: HashMap<InstId, Vec<FuncId>> = HashMap::new();
        let mut sink_or_sum_by_site: HashMap<InstId, Vec<FuncId>> = HashMap::new();
        let mut raw_summary_elem_edges: HashMap<InstId, Vec<InstId>> = HashMap::new();
        let mut unknown_deref_cone = FuncBitSet::new(n_funcs);
        let mut unk_queue = VecDeque::new();
        let mut unknown_index_deref_cone = FuncBitSet::new(n_funcs);
        let mut unk_idx_queue = VecDeque::new();
        let mut imprecise_lex_cone = FuncBitSet::new(n_funcs);
        let mut lex_queue = VecDeque::new();
        let mut escaped_sites: HashSet<InstId> = HashSet::new();
        let mut esc_queue: VecDeque<InstId> = VecDeque::new();
        let mut deferred_closed_unk: Vec<(FuncId, bool, AllocSiteSet)> = Vec::new();
        let mut store_edges: HashMap<InstId, Vec<InstId>> = HashMap::new();
        let mut env_capture_edges: HashMap<InstId, Vec<InstId>> = HashMap::new();
        let mut json_stringify_roots: Vec<InstId> = Vec::new();
        let (to_json_sites, object_proto_has_to_json) = if is_rung2_oracle {
            self.ensure_to_json_hazard_sites();
            self.to_json_hazard
                .borrow()
                .as_ref()
                .cloned()
                .unwrap_or_else(|| (HashSet::new(), false))
        } else {
            (HashSet::new(), false)
        };
        let mut class_def_sites: HashMap<ClassId, Vec<InstId>> = HashMap::new();
        let mut static_method_class_sites: HashMap<FuncId, Vec<InstId>> = HashMap::new();
        let mut unk_module_slots: HashSet<(ClassId, u32)> = HashSet::new();
        let mut val_used_meaningfully: Vec<bool> = Vec::new();
        let non_plain_data_sites = if is_rung2_oracle {
            self.collect_non_plain_data_sites()
        } else {
            HashSet::new()
        };
        let mut shallow_copy_edges: Vec<(InstId, InstId)> = Vec::new();
        let mut unknown_shallow_srcs: Vec<InstId> = Vec::new();
        if is_rung2_oracle {
            for (fi, f) in self.module.functions.iter().enumerate() {
                let fid = FuncId::new(fi as u32);
                let skip_unk = Some(fid) == self.harness.fid
                    || f.blocks.is_empty()
                    || !self.active_funcs.get(fi);
                for &b in &f.blocks {
                    let Some(bb) = self.module.block(b) else {
                        continue;
                    };
                    for &iid in &bb.insts {
                        let Some(inst) = self.module.inst(iid) else {
                            continue;
                        };
                        match &inst.op {
                            Op::DefineClass(cls) | Op::DefineSendableClass(cls) => {
                                class_def_sites.entry(f.class_id).or_default().push(iid);
                                collect_class_static_method_sites(
                                    self.module,
                                    cls,
                                    iid,
                                    &mut static_method_class_sites,
                                );
                            }
                            Op::LoadModuleVar { index, kind } if !skip_unk => {
                                let is_unk = inst.result.is_none_or(|rv| {
                                    self.oracle.borrow().site_info_at(rv, iid).has_unknown
                                });
                                if is_unk {
                                    if kind.is_local() {
                                        unk_module_slots.insert((f.class_id, *index));
                                    } else if let Some(t) =
                                        self.links.external_load(f.class_id, *index)
                                    {
                                        for sr in &t.slots {
                                            unk_module_slots.insert((sr.class_id, sr.slot));
                                        }
                                    }
                                }
                            }
                            Op::GetModuleNamespace { index } if !skip_unk => {
                                self.collect_unk_namespace_slots(
                                    f,
                                    f.class_id,
                                    inst.result,
                                    *index,
                                    &mut unk_module_slots,
                                );
                            }
                            _ => {}
                        }
                    }
                }
            }
            for list in static_method_class_sites.values_mut() {
                list.sort_unstable();
                list.dedup();
            }
            let mut direct_uses = vec![false; self.module.values.len()];
            for inst in &self.module.insts {
                if !matches!(
                    inst.op,
                    Op::Await { .. } | Op::AwaitUncaught { .. } | Op::SuspendGenerator { .. }
                ) {
                    inst.op.for_each_operand(|v| {
                        if let Some(slot) = direct_uses.get_mut(v.index()) {
                            *slot = true;
                        }
                    });
                }
            }
            for (&res_iid, awaited_vals) in self.coroutine_idx.await_resume_map() {
                if self.is_truly_unused_await_resume(res_iid) {
                    continue;
                }
                if self
                    .module
                    .inst(res_iid)
                    .and_then(|i| i.result)
                    .is_some_and(|rv| direct_uses.get(rv.index()).copied().unwrap_or(false))
                {
                    for &av in awaited_vals {
                        if let Some(slot) = direct_uses.get_mut(av.index()) {
                            *slot = true;
                        }
                    }
                }
            }
            val_used_meaningfully = direct_uses;
        }

        fn push_fn(by_site: &mut HashMap<InstId, Vec<FuncId>>, s: InstId, fid: FuncId) {
            let list = by_site.entry(s).or_default();
            if list.last() != Some(&fid) {
                list.push(fid);
            }
        }
        let mark_val_escaped =
            |v: ValueId, at: InstId, esc: &mut HashSet<InstId>, q: &mut VecDeque<InstId>| {
                if !is_rung2_oracle {
                    return;
                }
                let known = self.oracle.borrow().known_sites_at(v, at);
                for s in known.iter() {
                    if esc.insert(s) {
                        q.push_back(s);
                    }
                }
            };
        let record_container_write =
            |dst: ValueId,
             val: ValueId,
             at: InstId,
             by_site: &mut HashMap<InstId, Vec<FuncId>>,
             fid: FuncId,
             f_cid: ClassId,
             f_is_main: bool,
             this_param: Option<ValueId>,
             static_cls_sites: Option<&[InstId]>,
             esc: &mut HashSet<InstId>,
             q: &mut VecDeque<InstId>,
             edges: &mut HashMap<InstId, Vec<InstId>>| {
                let (dst_info, dst_known, val_known) = {
                    let oracle = self.oracle.borrow();
                    (
                        oracle.site_info_at(dst, at),
                        oracle.known_sites_at(dst, at),
                        oracle.known_sites_at(val, at),
                    )
                };
                for s in dst_info.sites.iter() {
                    push_fn(by_site, s, fid);
                }
                for s in dst_known.iter() {
                    push_fn(by_site, s, fid);
                }
                for s in val_known.iter() {
                    push_fn(by_site, s, fid);
                }
                if is_rung2_oracle {
                    if dst_info.has_unknown {
                        for s in val_known.iter() {
                            if esc.insert(s) {
                                q.push_back(s);
                            }
                        }
                    }
                    for cs in dst_known.iter() {
                        let list = edges.entry(cs).or_default();
                        for vs in val_known.iter() {
                            if list.last() != Some(&vs) {
                                list.push(vs);
                            }
                        }
                    }
                    if dst_known.is_empty() && !val_known.is_empty() {
                        let peeled_dst = crate::names::peel_movs_fast(self.module, dst);
                        let mut static_cls_roots: Vec<InstId> = Vec::new();
                        match self.module.value(peeled_dst).map(|v| v.def) {
                            Some(ValueDef::Inst(diid)) => {
                                match self.module.inst(diid).map(|i| &i.op) {
                                    Some(Op::DefineClass(_) | Op::DefineSendableClass(_)) => {
                                        static_cls_roots.push(diid);
                                    }
                                    Some(Op::LoadModuleVar { .. } | Op::GetLexVar { .. }) => {
                                        if let Some(sc) = static_cls_sites {
                                            static_cls_roots.extend_from_slice(sc);
                                        } else if f_is_main
                                            && let Some(csites) = class_def_sites.get(&f_cid)
                                        {
                                            static_cls_roots.extend_from_slice(csites);
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            Some(ValueDef::Param(_)) if this_param == Some(peeled_dst) => {
                                if let Some(sc) = static_cls_sites {
                                    static_cls_roots.extend_from_slice(sc);
                                }
                            }
                            _ => {}
                        }
                        for cs in static_cls_roots {
                            let list = edges.entry(cs).or_default();
                            for vs in val_known.iter() {
                                if list.last() != Some(&vs) {
                                    list.push(vs);
                                }
                            }
                        }
                    }
                }
            };

        for (fi, f) in self.module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == self.harness.fid || f.blocks.is_empty() || !self.active_funcs.get(fi) {
                continue;
            }
            let f_is_main = self.func_is_main_0.get(fi);
            let this_param = match param_binding(self.module, fid) {
                ParamBinding::Precise {
                    this_slot: Some(ts),
                    ..
                } => f.params.get(ts).copied(),
                _ => None,
            };
            let static_cls_sites = static_method_class_sites.get(&fid).map(Vec::as_slice);
            let fn_ext_invocable = is_rung2_oracle
                && Some(fid) != self.harness.fid
                && self.oracle.borrow().is_func_externally_invocable(fid);
            let mut has_unknown_deref = false;
            let mut has_unknown_index_deref = false;
            let mut has_imprecise_lex = false;

            for &b in &f.blocks {
                let Some(bb) = self.module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    let Some(inst) = self.module.inst(iid) else {
                        continue;
                    };
                    if is_rung2_oracle
                        && let Some(res_v) = inst.result
                        && (is_keyed_alloc(&inst.op)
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
                        && !self.reactive.is_domain_1_handle_new_call(iid)
                        && !self.reactive.handle_new_inits.contains_key(&iid)
                        && !self.oracle.borrow().is_analyzed_alloc_site(iid, res_v)
                        && self.classify_local_site_escape(iid) != LocalSiteEscape::DirectOnly
                        && escaped_sites.insert(iid)
                    {
                        esc_queue.push_back(iid);
                    }
                    let mut record_deref =
                        |v: ValueId,
                         by_site: &mut HashMap<InstId, Vec<FuncId>>,
                         also_idx: bool,
                         unk: &mut bool| {
                            let (info, may) = {
                                let oracle = self.oracle.borrow();
                                (oracle.site_info_at(v, iid), oracle.may_sites_at(v, iid))
                            };
                            for s in info.sites.iter() {
                                push_fn(by_site, s, fid);
                            }
                            for s in may.iter() {
                                push_fn(by_site, s, fid);
                            }
                            if info.has_unknown {
                                for s in self.oracle.borrow().known_sites_at(v, iid).iter() {
                                    push_fn(by_site, s, fid);
                                }
                            }
                            if info.has_unknown && !self.cannot_be_user_heap_site(v) {
                                if let Some(fs) = self.fresh_result_site(v) {
                                    push_fn(by_site, fs, fid);
                                } else if let Some(closed) = self.closed_param_sites(v) {
                                    for cs in closed.iter() {
                                        push_fn(by_site, cs, fid);
                                    }
                                    deferred_closed_unk.push((fid, also_idx, closed));
                                } else {
                                    *unk = true;
                                }
                            }
                        };
                    let record_val_sites =
                        |v: ValueId, by_site: &mut HashMap<InstId, Vec<FuncId>>| {
                            let (info_sites, may, known) = {
                                let oracle = self.oracle.borrow();
                                (
                                    oracle.site_info_at(v, iid).sites,
                                    oracle.may_sites_at(v, iid),
                                    oracle.known_sites_at(v, iid),
                                )
                            };
                            for s in info_sites.iter() {
                                push_fn(by_site, s, fid);
                            }
                            for s in may.iter() {
                                push_fn(by_site, s, fid);
                            }
                            for s in known.iter() {
                                push_fn(by_site, s, fid);
                            }
                            if let Some(fs) = self.fresh_result_site(v) {
                                push_fn(by_site, fs, fid);
                            } else if let Some(closed) = self.closed_param_sites(v) {
                                for cs in closed.iter() {
                                    push_fn(by_site, cs, fid);
                                }
                            }
                        };

                    match &inst.op {
                        Op::LoadProp { object, name } => {
                            if !self.is_immutable_builtin_numeric_load(iid) {
                                let is_num = self
                                    .module
                                    .sym
                                    .resolve(*name)
                                    .is_none_or(is_any_index_compatible_prop_str);
                                let mut u = false;
                                record_deref(*object, &mut by_site, is_num, &mut u);
                                if u {
                                    has_unknown_deref = true;
                                    if is_num {
                                        has_unknown_index_deref = true;
                                    }
                                }
                            }
                        }
                        Op::LoadPrivate { obj: object, .. } => {
                            record_deref(*object, &mut by_site, false, &mut has_unknown_deref);
                        }
                        Op::LoadSuper {
                            key,
                            this_value: object,
                        } => {
                            let is_dyn = matches!(key, SuperKey::Dynamic(_));
                            let mut u = false;
                            record_deref(*object, &mut by_site, is_dyn, &mut u);
                            if u {
                                has_unknown_deref = true;
                                if is_dyn {
                                    has_unknown_index_deref = true;
                                }
                            }
                        }
                        Op::LoadPropDyn { object, key } => {
                            let fk = self.classify_dyn_prop_key_precise(*key);
                            let is_idx = match fk {
                                FieldKey::Named(name) => self
                                    .module
                                    .sym
                                    .resolve(name)
                                    .is_none_or(is_any_index_compatible_prop_str),
                                FieldKey::AnyIndex | FieldKey::AnyDynamic => true,
                            };
                            let mut u = false;
                            record_deref(*object, &mut by_site, is_idx, &mut u);
                            if u {
                                has_unknown_deref = true;
                                if is_idx {
                                    has_unknown_index_deref = true;
                                }
                            }
                        }
                        Op::LoadPropIdx { object, .. } | Op::GetIterator { obj: object } => {
                            let mut u = false;
                            record_deref(*object, &mut by_site, true, &mut u);
                            if u {
                                has_unknown_deref = true;
                                has_unknown_index_deref = true;
                            }
                        }
                        Op::CreateObjectWithExcludedKeys { obj: src, .. } => {
                            let mut u = false;
                            record_deref(*src, &mut by_site, true, &mut u);
                            if u {
                                has_unknown_deref = true;
                                has_unknown_index_deref = true;
                            }
                            if inst.result.is_some() {
                                push_fn(&mut by_site, iid, fid);
                                let src_known = self.oracle.borrow().known_sites_at(*src, iid);
                                for vs in src_known.iter() {
                                    push_fn(&mut by_site, vs, fid);
                                    if is_rung2_oracle {
                                        if is_plain_shallow_src(
                                            self.module,
                                            &non_plain_data_sites,
                                            vs,
                                            false,
                                        ) {
                                            shallow_copy_edges.push((iid, vs));
                                        } else {
                                            let list = store_edges.entry(iid).or_default();
                                            if list.last() != Some(&vs) {
                                                list.push(vs);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        Op::CopyDataProps { dst, src } | Op::ArraySpread { dst, src, .. } => {
                            let mut u = false;
                            record_deref(*src, &mut by_site, true, &mut u);
                            if u {
                                has_unknown_deref = true;
                                has_unknown_index_deref = true;
                            }
                            let array_only = matches!(inst.op, Op::ArraySpread { .. });
                            let (dst_info, dst_known, src_known) = {
                                let oracle = self.oracle.borrow();
                                (
                                    oracle.site_info_at(*dst, iid),
                                    oracle.known_sites_at(*dst, iid),
                                    oracle.known_sites_at(*src, iid),
                                )
                            };
                            for s in dst_info.sites.iter() {
                                push_fn(&mut by_site, s, fid);
                            }
                            for s in dst_known.iter() {
                                push_fn(&mut by_site, s, fid);
                            }
                            for s in src_known.iter() {
                                push_fn(&mut by_site, s, fid);
                            }
                            if is_rung2_oracle {
                                for vs in src_known.iter() {
                                    if is_plain_shallow_src(
                                        self.module,
                                        &non_plain_data_sites,
                                        vs,
                                        array_only,
                                    ) {
                                        for cs in dst_known.iter() {
                                            shallow_copy_edges.push((cs, vs));
                                        }
                                        if dst_info.has_unknown {
                                            unknown_shallow_srcs.push(vs);
                                        }
                                    } else {
                                        for cs in dst_known.iter() {
                                            let list = store_edges.entry(cs).or_default();
                                            if list.last() != Some(&vs) {
                                                list.push(vs);
                                            }
                                        }
                                        if dst_info.has_unknown && escaped_sites.insert(vs) {
                                            esc_queue.push_back(vs);
                                        }
                                    }
                                }
                            }
                        }
                        Op::StoreProp { object, value, .. }
                        | Op::StoreOwnPropName { object, value, .. }
                        | Op::StorePropIdx { object, value, .. }
                        | Op::StoreOwnPropIdx { object, value, .. }
                        | Op::StorePropDyn { object, value, .. }
                        | Op::StoreOwnPropDyn { object, value, .. }
                        | Op::StorePrivate {
                            obj: object, value, ..
                        }
                        | Op::DefinePrivate {
                            obj: object, value, ..
                        }
                        | Op::StoreSuper {
                            this_value: object,
                            value,
                            ..
                        }
                        | Op::SetObjectWithProto {
                            proto: value,
                            obj: object,
                        } => {
                            record_container_write(
                                *object,
                                *value,
                                iid,
                                &mut by_site,
                                fid,
                                f.class_id,
                                f_is_main,
                                this_param,
                                static_cls_sites,
                                &mut escaped_sites,
                                &mut esc_queue,
                                &mut store_edges,
                            );
                        }
                        Op::DefineMethod {
                            object,
                            func: value,
                            ..
                        } => {
                            record_container_write(
                                *object,
                                *value,
                                iid,
                                &mut by_site,
                                fid,
                                f.class_id,
                                f_is_main,
                                this_param,
                                static_cls_sites,
                                &mut escaped_sites,
                                &mut esc_queue,
                                &mut store_edges,
                            );
                            if is_rung2_oracle {
                                crate::problem::transfer::record_active_env_store_edges(
                                    self,
                                    iid,
                                    Some(*object),
                                    &mut store_edges,
                                    &mut env_capture_edges,
                                );
                            }
                        }
                        Op::AllocClosure { .. }
                        | Op::DefineFunc { .. }
                        | Op::DefineClass(_)
                        | Op::DefineSendableClass(_)
                        | Op::CreateGenerator { .. }
                        | Op::CreateAsyncGenerator { .. } => {
                            if is_rung2_oracle {
                                crate::problem::transfer::record_active_env_store_edges(
                                    self,
                                    iid,
                                    None,
                                    &mut store_edges,
                                    &mut env_capture_edges,
                                );
                            }
                        }
                        Op::Return { value: Some(rv) }
                        | Op::AsyncResolve { value: rv, .. }
                        | Op::AsyncReject { value: rv, .. }
                        | Op::AsyncGeneratorResolve { value: rv, .. }
                        | Op::AsyncGeneratorReject { value: rv, .. }
                        | Op::SuspendGenerator { value: rv, .. }
                        | Op::CreateIterResultObj { value: rv, .. } => {
                            if fn_ext_invocable {
                                record_val_sites(*rv, &mut by_site);
                                mark_val_escaped(*rv, iid, &mut escaped_sites, &mut esc_queue);
                            }
                        }
                        Op::StoreGlobal { value, .. }
                        | Op::StoreGlobalRecord { value, .. }
                        | Op::TryStoreGlobal { value, .. } => {
                            record_val_sites(*value, &mut by_site);
                            mark_val_escaped(*value, iid, &mut escaped_sites, &mut esc_queue);
                        }
                        Op::StoreModuleVar { index, value } => {
                            record_val_sites(*value, &mut by_site);
                            if !is_rung2_oracle || unk_module_slots.contains(&(f.class_id, *index))
                            {
                                mark_val_escaped(*value, iid, &mut escaped_sites, &mut esc_queue);
                            }
                        }
                        Op::Throw { value } => {
                            record_val_sites(*value, &mut by_site);
                            mark_val_escaped(*value, iid, &mut escaped_sites, &mut esc_queue);
                        }
                        Op::Call {
                            callee,
                            this,
                            args,
                            kind,
                        } => {
                            if is_rung2_oracle {
                                self.record_reactive_call_store_edges(
                                    iid,
                                    &mut store_edges,
                                    &mut escaped_sites,
                                    &mut esc_queue,
                                );
                            }
                            if let Some(h_sites) = self.reactive.handle_get_sites_at(iid) {
                                for &hs in h_sites {
                                    push_fn(&mut by_site, hs, fid);
                                    push_fn(&mut sink_or_sum_by_site, hs, fid);
                                }
                            }
                            if let Some((h_sites, _)) = self.reactive.handle_set_call(iid) {
                                for &hs in h_sites {
                                    push_fn(&mut by_site, hs, fid);
                                }
                            }
                            if matches!(
                                kind,
                                CallKind::Apply | CallKind::NewSpread | CallKind::SuperSpread
                            ) && let Some(&arr) = args.first()
                            {
                                let mut u = false;
                                record_deref(arr, &mut by_site, true, &mut u);
                                if u {
                                    has_unknown_deref = true;
                                    has_unknown_index_deref = true;
                                }
                            }
                            let (
                                is_summary,
                                is_object_assign,
                                is_json_stringify,
                                is_prim_summary,
                                is_non_storing_ui_summary,
                                summary_has_transfer,
                                summary_mutates_elems,
                            ) = match self.compute_class(iid, true).0 {
                                SiteClass::Summary {
                                    name,
                                    returns_primitive,
                                    json_stringify_like,
                                    ..
                                } => {
                                    let is_obj_assign = name.as_ref() == "Object.assign";
                                    let is_jstr = json_stringify_like;
                                    let is_prim =
                                        returns_primitive || name.as_ref() == "Object.keys";
                                    let is_ui_non_store = self
                                        .name_rules()
                                        .is_some_and(|r| r.is_non_storing_ui_callee(&name))
                                        || self.reactive.is_non_storing_view_call(iid);
                                    let leaf = name.rsplit('.').next().unwrap_or(&name);
                                    let sum_opt = self.registry.peek(&name, args.len());
                                    let has_transfer = sum_opt.is_some_and(|s| {
                                        !s.flows.is_empty() || s.callback.is_some()
                                    });
                                    let mutates = !is_obj_assign
                                        && !is_prim
                                        && !is_ui_non_store
                                        && (matches!(
                                            leaf,
                                            "push" | "unshift" | "splice" | "fill" | "set" | "add"
                                        ) || sum_opt.is_some_and(|s| {
                                            s.flows.iter().any(|fl| {
                                                fl.is_alias
                                                    || matches!(
                                                        fl.to,
                                                        crate::summary::Endpoint::Base
                                                            | crate::summary::Endpoint::Field(_)
                                                            | crate::summary::Endpoint::Param(_)
                                                    )
                                            })
                                        }));
                                    (
                                        true,
                                        is_obj_assign,
                                        is_jstr,
                                        is_prim,
                                        is_ui_non_store,
                                        has_transfer,
                                        mutates,
                                    )
                                }
                                _ => (
                                    false,
                                    false,
                                    false,
                                    false,
                                    self.reactive.is_non_storing_view_call(iid),
                                    false,
                                    false,
                                ),
                            };
                            if is_json_stringify && is_rung2_oracle {
                                let has_callable_replacer = args.get(1).is_some_and(|&rep_v| {
                                    !crate::gap::definitely_not_callable(self.module, rep_v)
                                });
                                if has_callable_replacer {
                                    if let Some(&v0) = args.first() {
                                        mark_val_escaped(
                                            v0,
                                            iid,
                                            &mut escaped_sites,
                                            &mut esc_queue,
                                        );
                                    }
                                    mark_val_escaped(
                                        args[1],
                                        iid,
                                        &mut escaped_sites,
                                        &mut esc_queue,
                                    );
                                } else if let Some(&v0) = args.first() {
                                    if object_proto_has_to_json {
                                        mark_val_escaped(
                                            v0,
                                            iid,
                                            &mut escaped_sites,
                                            &mut esc_queue,
                                        );
                                    } else if !to_json_sites.is_empty() {
                                        let known = self.oracle.borrow().known_sites_at(v0, iid);
                                        for s in known.iter() {
                                            json_stringify_roots.push(s);
                                        }
                                    }
                                }
                            }
                            let unmodeled_ext = (!self.call_has_body_callee(iid)
                                || self.call_resolution_incomplete(iid))
                                && !is_summary
                                && !self.reactive.is_non_host_escaping_call(iid);
                            let has_variadic_callee = self
                                .callgraph
                                .callees_of_call_at(iid)
                                .iter()
                                .any(|c| self.variadic_ops.contains_key(c));
                            let matches_sink_leaf = self.call_matches_sink_leaf(fid, iid, inst);
                            let ext_void = is_rung2_oracle
                                && !self.call_has_body_callee(iid)
                                && !self.gap_edges.contains_key(&iid)
                                && !self.source_cb_edges.contains_key(&iid)
                                && self.is_known_non_escaping_void_call(fid, iid, inst)
                                && inst.result.is_none_or(|rv| {
                                    !val_used_meaningfully
                                        .get(rv.index())
                                        .copied()
                                        .unwrap_or(false)
                                });
                            let is_summary_elem_store = is_summary && summary_mutates_elems;
                            let may_store_in_container =
                                is_summary_elem_store || (unmodeled_ext && !ext_void);
                            if is_object_assign {
                                if args.len() >= 2 && is_rung2_oracle {
                                    let dst_v = args[0];
                                    let (c_known, c_info, res_unk) = {
                                        let oracle = self.oracle.borrow();
                                        let r_unk = inst.result.is_some_and(|rv| {
                                            val_used_meaningfully
                                                .get(rv.index())
                                                .copied()
                                                .unwrap_or(false)
                                                && oracle.site_info_at(rv, iid).has_unknown
                                        });
                                        (
                                            oracle.known_sites_at(dst_v, iid),
                                            oracle.site_info_at(dst_v, iid),
                                            r_unk,
                                        )
                                    };
                                    let dst_unk = res_unk
                                        || (c_info.has_unknown
                                            && !self.cannot_be_user_heap_site(dst_v)
                                            && self.fresh_result_site(dst_v).is_none());
                                    let mut val_sites = Vec::new();
                                    {
                                        let oracle = self.oracle.borrow();
                                        for &av in &args[1..] {
                                            val_sites.extend(oracle.known_sites_at(av, iid).iter());
                                        }
                                    }
                                    val_sites.sort_unstable();
                                    val_sites.dedup();
                                    for vs in val_sites {
                                        if is_plain_shallow_src(
                                            self.module,
                                            &non_plain_data_sites,
                                            vs,
                                            false,
                                        ) {
                                            for cs in c_known.iter() {
                                                shallow_copy_edges.push((cs, vs));
                                            }
                                            if dst_unk {
                                                unknown_shallow_srcs.push(vs);
                                            }
                                        } else {
                                            for cs in c_known.iter() {
                                                let list = store_edges.entry(cs).or_default();
                                                if list.last() != Some(&vs) {
                                                    list.push(vs);
                                                }
                                            }
                                            if dst_unk && escaped_sites.insert(vs) {
                                                esc_queue.push_back(vs);
                                            }
                                        }
                                    }
                                }
                            } else if ((is_summary
                                && !is_prim_summary
                                && !is_non_storing_ui_summary)
                                || may_store_in_container)
                                && !args.is_empty()
                                && is_rung2_oracle
                            {
                                let mut add_summary_edges =
                                    |container_v: ValueId, val_slice: &[ValueId]| {
                                        let (c_known, c_info) = {
                                            let oracle = self.oracle.borrow();
                                            (
                                                oracle.known_sites_at(container_v, iid),
                                                oracle.site_info_at(container_v, iid),
                                            )
                                        };
                                        if !c_known.is_empty() {
                                            let mut val_sites = Vec::new();
                                            {
                                                let oracle = self.oracle.borrow();
                                                for &av in val_slice {
                                                    val_sites.extend(
                                                        oracle.known_sites_at(av, iid).iter(),
                                                    );
                                                }
                                            }
                                            val_sites.sort_unstable();
                                            val_sites.dedup();
                                            if !val_sites.is_empty() {
                                                for cs in c_known.iter() {
                                                    let list = store_edges.entry(cs).or_default();
                                                    let mut elem_list = if is_summary_elem_store {
                                                        Some(
                                                            raw_summary_elem_edges
                                                                .entry(cs)
                                                                .or_default(),
                                                        )
                                                    } else {
                                                        None
                                                    };
                                                    for &vs in &val_sites {
                                                        if list.last() != Some(&vs) {
                                                            list.push(vs);
                                                        }
                                                        if vs != cs
                                                            && let Some(el) = elem_list.as_mut()
                                                            && el.last() != Some(&vs)
                                                        {
                                                            el.push(vs);
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        if (may_store_in_container && !c_known.is_empty())
                                            || (c_info.has_unknown
                                                && !self.cannot_be_user_heap_site(container_v)
                                                && self.fresh_result_site(container_v).is_none())
                                        {
                                            for &av in val_slice {
                                                mark_val_escaped(
                                                    av,
                                                    iid,
                                                    &mut escaped_sites,
                                                    &mut esc_queue,
                                                );
                                            }
                                        }
                                    };
                                if let Some(t) = this {
                                    add_summary_edges(*t, args);
                                }
                                if let Some(bv) = call_base_value(self.module, inst)
                                    && Some(bv) != *this
                                {
                                    add_summary_edges(bv, args);
                                }
                                if args.len() >= 2 {
                                    add_summary_edges(args[0], &args[1..]);
                                }
                            }
                            if unmodeled_ext
                                || is_summary
                                || has_variadic_callee
                                || matches_sink_leaf
                                || self.gap_edges.contains_key(&iid)
                                || self.reactive.is_modeled_reactive_call(iid)
                            {
                                record_val_sites(*callee, &mut by_site);
                                if let Some(t) = this {
                                    record_val_sites(*t, &mut by_site);
                                }
                                if let Some(bv) = call_base_value(self.module, inst) {
                                    record_val_sites(bv, &mut by_site);
                                }
                                for &a in args {
                                    record_val_sites(a, &mut by_site);
                                }
                            }
                            if summary_has_transfer
                                || matches_sink_leaf
                                || has_variadic_callee
                                || self.gap_edges.contains_key(&iid)
                                || self.reactive.is_modeled_reactive_call(iid)
                            {
                                record_val_sites(*callee, &mut sink_or_sum_by_site);
                                if let Some(t) = this {
                                    record_val_sites(*t, &mut sink_or_sum_by_site);
                                }
                                if let Some(bv) = call_base_value(self.module, inst) {
                                    record_val_sites(bv, &mut sink_or_sum_by_site);
                                }
                                for &a in args {
                                    record_val_sites(a, &mut sink_or_sum_by_site);
                                }
                            }
                            if unmodeled_ext {
                                if ext_void {
                                    self.mark_closure_args_escaped(
                                        iid,
                                        args,
                                        &mut escaped_sites,
                                        &mut esc_queue,
                                    );
                                } else {
                                    mark_val_escaped(
                                        *callee,
                                        iid,
                                        &mut escaped_sites,
                                        &mut esc_queue,
                                    );
                                    if let Some(t) = this {
                                        mark_val_escaped(
                                            *t,
                                            iid,
                                            &mut escaped_sites,
                                            &mut esc_queue,
                                        );
                                    }
                                    if let Some(bv) = call_base_value(self.module, inst) {
                                        mark_val_escaped(
                                            bv,
                                            iid,
                                            &mut escaped_sites,
                                            &mut esc_queue,
                                        );
                                    }
                                    if matches!(
                                        kind,
                                        CallKind::Apply
                                            | CallKind::NewSpread
                                            | CallKind::SuperSpread
                                    ) && args.len() == 1
                                    {
                                        // `Apply`/`*Spread` unpacks `args[0]` into positional args;
                                        // the temporary `AllocArray` buffer itself is not passed.
                                        if is_rung2_oracle {
                                            let known =
                                                self.oracle.borrow().known_sites_at(args[0], iid);
                                            for s in known.iter() {
                                                if matches!(
                                                    self.module.inst(s).map(|i| &i.op),
                                                    Some(
                                                        Op::AllocArray { .. }
                                                            | Op::CopyRestArgs { .. }
                                                            | Op::GetUnmappedArgs
                                                    )
                                                ) || escaped_sites.insert(s)
                                                {
                                                    esc_queue.push_back(s);
                                                }
                                            }
                                        }
                                    } else {
                                        for &a in args {
                                            mark_val_escaped(
                                                a,
                                                iid,
                                                &mut escaped_sites,
                                                &mut esc_queue,
                                            );
                                        }
                                    }
                                }
                            }
                        }
                        Op::GetLexVar { env, level, .. } => {
                            if !self.explicit_lex_env.has_explicit_ssa() && env.as_value().is_none()
                            {
                                if let Some(env_info) = self.oracle.borrow().lex_env_at(iid, *level)
                                {
                                    for s in env_info.sites.iter() {
                                        push_fn(&mut by_site, s, fid);
                                    }
                                    if env_info.has_unknown || env_info.sites.is_empty() {
                                        let static_sites =
                                            self.static_lex_env.explicit_sites_at(iid);
                                        if !static_sites.is_empty() {
                                            for &s in static_sites {
                                                push_fn(&mut by_site, s, fid);
                                            }
                                        } else {
                                            has_imprecise_lex = true;
                                        }
                                    }
                                }
                            } else {
                                let resolved = self.resolve_lex_env_sites(iid, *env, *level);
                                for s in resolved.sites.iter() {
                                    push_fn(&mut by_site, s, fid);
                                }
                                if resolved.has_unknown && resolved.sites.is_empty() {
                                    has_imprecise_lex = true;
                                }
                            }
                        }
                        Op::PutLexVar {
                            env, level, value, ..
                        } => {
                            record_val_sites(*value, &mut by_site);
                            if !self.explicit_lex_env.has_explicit_ssa() && env.as_value().is_none()
                            {
                                if let Some(env_info) = self.oracle.borrow().lex_env_at(iid, *level)
                                {
                                    for s in env_info.sites.iter() {
                                        push_fn(&mut by_site, s, fid);
                                    }
                                    if env_info.has_unknown || env_info.sites.is_empty() {
                                        let static_sites =
                                            self.static_lex_env.explicit_sites_at(iid);
                                        if !static_sites.is_empty() {
                                            for &cs in static_sites {
                                                push_fn(&mut by_site, cs, fid);
                                            }
                                            if is_rung2_oracle {
                                                let val_known = self
                                                    .oracle
                                                    .borrow()
                                                    .known_sites_at(*value, iid);
                                                for &cs in static_sites {
                                                    let list = store_edges.entry(cs).or_default();
                                                    for vs in val_known.iter() {
                                                        if list.last() != Some(&vs) {
                                                            list.push(vs);
                                                        }
                                                    }
                                                }
                                            }
                                        } else {
                                            mark_val_escaped(
                                                *value,
                                                iid,
                                                &mut escaped_sites,
                                                &mut esc_queue,
                                            );
                                        }
                                    } else if is_rung2_oracle {
                                        let val_known =
                                            self.oracle.borrow().known_sites_at(*value, iid);
                                        for cs in env_info.sites.iter() {
                                            let list = store_edges.entry(cs).or_default();
                                            for vs in val_known.iter() {
                                                if list.last() != Some(&vs) {
                                                    list.push(vs);
                                                }
                                            }
                                        }
                                    }
                                }
                            } else {
                                let resolved = self.resolve_lex_env_sites(iid, *env, *level);
                                for s in resolved.sites.iter() {
                                    push_fn(&mut by_site, s, fid);
                                }
                                if resolved.sites.is_empty() {
                                    mark_val_escaped(
                                        *value,
                                        iid,
                                        &mut escaped_sites,
                                        &mut esc_queue,
                                    );
                                } else if is_rung2_oracle {
                                    let val_known =
                                        self.oracle.borrow().known_sites_at(*value, iid);
                                    for cs in resolved.sites.iter() {
                                        let list = store_edges.entry(cs).or_default();
                                        for vs in val_known.iter() {
                                            if list.last() != Some(&vs) {
                                                list.push(vs);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }

            if has_unknown_deref {
                let _ = unknown_deref_cone.set(fi);
                unk_queue.push_back(fid);
            }
            if has_unknown_index_deref {
                let _ = unknown_index_deref_cone.set(fi);
                unk_idx_queue.push_back(fid);
            }
            if has_imprecise_lex {
                let _ = imprecise_lex_cone.set(fi);
                lex_queue.push_back(fid);
            }
        }

        for &(csym, wiid, wval) in self.reactive.channel_value_operands() {
            let mut w_sites = {
                let oracle = self.oracle.borrow();
                let mut s = oracle.known_sites_at(wval, wiid);
                s.union_with(&oracle.site_info_at(wval, wiid).sites);
                s.union_with(&oracle.may_sites_at(wval, wiid));
                s
            };
            if let Some(fs) = self.fresh_result_site(wval) {
                w_sites.insert(fs);
            } else if let Some(closed) = self.closed_param_sites(wval) {
                w_sites.union_with(&closed);
            }
            if w_sites.is_empty() {
                continue;
            }
            let readers = self.reactive.readers_of_channel(csym);
            for rfid in readers {
                if Some(rfid) == self.harness.fid || !self.active_funcs.get(rfid.index()) {
                    continue;
                }
                for ws in w_sites.iter() {
                    push_fn(&mut by_site, ws, rfid);
                    push_fn(&mut sink_or_sum_by_site, ws, rfid);
                }
            }
        }
        if is_rung2_oracle {
            self.record_reactive_handle_prop_store_edges(&mut store_edges);
        }

        let mut summary_elem_edges: HashMap<InstId, Box<[InstId]>> = HashMap::new();
        if is_rung2_oracle {
            for &(cons_iid, prov_iid, prov_val) in self.reactive.context_provider_links() {
                let val_known = self.oracle.borrow().known_sites_at(prov_val, prov_iid);
                {
                    let clist = store_edges.entry(cons_iid).or_default();
                    if clist.last() != Some(&prov_iid) {
                        clist.push(prov_iid);
                    }
                    for vs in val_known.iter() {
                        if clist.last() != Some(&vs) {
                            clist.push(vs);
                        }
                    }
                }
                let plist = store_edges.entry(prov_iid).or_default();
                if plist.last() != Some(&cons_iid) {
                    plist.push(cons_iid);
                }
                for vs in val_known.iter() {
                    if plist.last() != Some(&vs) {
                        plist.push(vs);
                    }
                }
            }
            for &(child_w_site, init_v) in self.reactive.synched_two_way_inits() {
                let p_known = self.oracle.borrow().known_sites_at(init_v, child_w_site);
                for pw in p_known.iter() {
                    store_edges.entry(pw).or_default().push(child_w_site);
                    store_edges.entry(child_w_site).or_default().push(pw);
                }
            }
            for list in store_edges.values_mut() {
                list.sort_unstable();
                list.dedup();
            }
            propagate_shallow_copy_store_edges(
                &shallow_copy_edges,
                &unknown_shallow_srcs,
                &mut store_edges,
                &mut escaped_sites,
                &mut esc_queue,
            );
            if !raw_summary_elem_edges.is_empty() {
                summary_elem_edges.reserve(raw_summary_elem_edges.len());
                for (cs, mut list) in raw_summary_elem_edges {
                    list.sort_unstable();
                    list.dedup();
                    if !list.is_empty() {
                        summary_elem_edges.insert(cs, list.into_boxed_slice());
                    }
                }
                crate::problem::transfer::propagate_summary_elem_readers(
                    &summary_elem_edges,
                    &mut by_site,
                );
            }
        }

        if !json_stringify_roots.is_empty() && !to_json_sites.is_empty() {
            let mut visited: HashSet<InstId> = HashSet::new();
            let mut q: VecDeque<InstId> = json_stringify_roots.into_iter().collect();
            while let Some(cur) = q.pop_front() {
                if !visited.insert(cur) {
                    continue;
                }
                if to_json_sites.contains(&cur) && escaped_sites.insert(cur) {
                    esc_queue.push_back(cur);
                }
                if let Some(children) = store_edges.get(&cur) {
                    for &ch in children {
                        if !visited.contains(&ch) {
                            q.push_back(ch);
                        }
                    }
                }
            }
        }

        let unwrap_callable_site_func = |site: InstId| -> Option<FuncId> {
            let inst = self.module.inst(site)?;
            match &inst.op {
                Op::DefineFunc { body, .. } => Some(*body),
                Op::AllocClosure { func }
                | Op::DefineMethod { func, .. }
                | Op::CreateGenerator { func }
                | Op::CreateAsyncGenerator { func } => {
                    let pf = crate::names::peel_movs_fast(self.module, *func);
                    match self.module.value(pf)?.def {
                        ValueDef::Const(cid) => match self.module.consts.get(cid) {
                            Some(Const::MethodRef { func: f, .. }) => Some(*f),
                            _ => None,
                        },
                        ValueDef::Inst(fiid) => match &self.module.inst(fiid)?.op {
                            Op::DefineFunc { body, .. } => Some(*body),
                            Op::LoadConst(cid) => match self.module.consts.get(*cid) {
                                Some(Const::MethodRef { func: f, .. }) => Some(*f),
                                _ => None,
                            },
                            _ => None,
                        },
                        _ => None,
                    }
                }
                _ => None,
            }
        };

        let mut scanned_esc_funcs = FuncBitSet::new(n_funcs);
        let mut ext_fn_queue: VecDeque<(FuncId, bool)> = VecDeque::new();
        while let Some(cs) = esc_queue.pop_front() {
            if let Some(children) = store_edges.get(&cs).cloned() {
                for vs in children {
                    if escaped_sites.insert(vs) {
                        esc_queue.push_back(vs);
                    }
                }
            }
            if is_rung2_oracle
                && let Some(cb_fid) = unwrap_callable_site_func(cs)
                && cb_fid.index() < n_funcs
                && Some(cb_fid) != self.harness.fid
                && !self.active_funcs.get(cb_fid.index())
                && scanned_esc_funcs.set(cb_fid.index())
            {
                ext_fn_queue.push_back((cb_fid, true));
                while let Some((efid, ext_ret)) = ext_fn_queue.pop_front() {
                    let Some(ef) = self.module.func(efid) else {
                        continue;
                    };
                    for &eb in &ef.blocks {
                        let Some(ebb) = self.module.block(eb) else {
                            continue;
                        };
                        for &eiid in &ebb.insts {
                            let Some(einst) = self.module.inst(eiid) else {
                                continue;
                            };
                            match &einst.op {
                                Op::Return { value: Some(rv) }
                                | Op::AsyncResolve { value: rv, .. }
                                | Op::AsyncReject { value: rv, .. }
                                | Op::AsyncGeneratorResolve { value: rv, .. }
                                | Op::AsyncGeneratorReject { value: rv, .. }
                                | Op::SuspendGenerator { value: rv, .. }
                                | Op::CreateIterResultObj { value: rv, .. } => {
                                    if ext_ret {
                                        mark_val_escaped(
                                            *rv,
                                            eiid,
                                            &mut escaped_sites,
                                            &mut esc_queue,
                                        );
                                    }
                                }
                                Op::StoreGlobal { value, .. }
                                | Op::StoreGlobalRecord { value, .. }
                                | Op::TryStoreGlobal { value, .. }
                                | Op::Throw { value } => {
                                    mark_val_escaped(
                                        *value,
                                        eiid,
                                        &mut escaped_sites,
                                        &mut esc_queue,
                                    );
                                }
                                Op::StoreModuleVar { index, value } => {
                                    if unk_module_slots.contains(&(ef.class_id, *index)) {
                                        mark_val_escaped(
                                            *value,
                                            eiid,
                                            &mut escaped_sites,
                                            &mut esc_queue,
                                        );
                                    }
                                }
                                Op::StoreProp { object, value, .. }
                                | Op::StoreOwnPropName { object, value, .. }
                                | Op::StorePropIdx { object, value, .. }
                                | Op::StoreOwnPropIdx { object, value, .. }
                                | Op::StorePropDyn { object, value, .. }
                                | Op::StoreOwnPropDyn { object, value, .. }
                                | Op::StorePrivate {
                                    obj: object, value, ..
                                }
                                | Op::DefinePrivate {
                                    obj: object, value, ..
                                }
                                | Op::StoreSuper {
                                    this_value: object,
                                    value,
                                    ..
                                }
                                | Op::SetObjectWithProto {
                                    proto: value,
                                    obj: object,
                                }
                                | Op::DefineMethod {
                                    object,
                                    func: value,
                                    ..
                                } => {
                                    let (dst_unk, dst_known, val_known) = {
                                        let oracle = self.oracle.borrow();
                                        (
                                            oracle.site_info_at(*object, eiid).has_unknown,
                                            oracle.known_sites_at(*object, eiid),
                                            oracle.known_sites_at(*value, eiid),
                                        )
                                    };
                                    if dst_unk {
                                        for s in val_known.iter() {
                                            if escaped_sites.insert(s) {
                                                esc_queue.push_back(s);
                                            }
                                        }
                                    }
                                    for dcs in dst_known.iter() {
                                        let is_already_esc = escaped_sites.contains(&dcs);
                                        let list = store_edges.entry(dcs).or_default();
                                        for vs in val_known.iter() {
                                            if !list.contains(&vs) {
                                                list.push(vs);
                                            }
                                            if is_already_esc && escaped_sites.insert(vs) {
                                                esc_queue.push_back(vs);
                                            }
                                        }
                                    }
                                }
                                Op::Call {
                                    callee, this, args, ..
                                } => {
                                    for &cal in self.callgraph.callees_of_call_at(eiid) {
                                        if cal.index() < n_funcs
                                            && Some(cal) != self.harness.fid
                                            && !self.active_funcs.get(cal.index())
                                            && self.module.func(cal).is_some_and(|fd| {
                                                !fd.is_external && !fd.blocks.is_empty()
                                            })
                                            && scanned_esc_funcs.set(cal.index())
                                        {
                                            let cal_ext = self
                                                .oracle
                                                .borrow()
                                                .is_func_externally_invocable(cal);
                                            ext_fn_queue.push_back((cal, cal_ext));
                                        }
                                    }
                                    let is_sum = matches!(
                                        self.compute_class(eiid, true).0,
                                        SiteClass::Summary { .. }
                                    );
                                    let unmod_ext = (!self.call_has_body_callee(eiid)
                                        || self.call_resolution_incomplete(eiid))
                                        && !is_sum
                                        && !self.reactive.is_non_host_escaping_call(eiid);
                                    if unmod_ext {
                                        mark_val_escaped(
                                            *callee,
                                            eiid,
                                            &mut escaped_sites,
                                            &mut esc_queue,
                                        );
                                        if let Some(t) = this {
                                            mark_val_escaped(
                                                *t,
                                                eiid,
                                                &mut escaped_sites,
                                                &mut esc_queue,
                                            );
                                        }
                                        if let Some(bv) = call_base_value(self.module, einst) {
                                            mark_val_escaped(
                                                bv,
                                                eiid,
                                                &mut escaped_sites,
                                                &mut esc_queue,
                                            );
                                        }
                                        for &a in args {
                                            mark_val_escaped(
                                                a,
                                                eiid,
                                                &mut escaped_sites,
                                                &mut esc_queue,
                                            );
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
        }

        let mut harness_store_edges = store_edges;
        for (src_s, mut cap_envs) in env_capture_edges {
            if cap_envs.is_empty() {
                continue;
            }
            let list = harness_store_edges.entry(src_s).or_default();
            list.append(&mut cap_envs);
            list.sort_unstable();
            list.dedup();
        }

        let has_multi_esm = self.links.has_multi_record_esm();
        for (fid, also_idx, closed) in deferred_closed_unk {
            let any_unk = closed.iter().any(|cs| {
                self.classify_local_site_escape(cs) != LocalSiteEscape::DirectOnly
                    && (!is_rung2_oracle
                        || (!self.is_variadic_args_site(cs)
                            && (!has_multi_esm || escaped_sites.contains(&cs))))
            });
            if any_unk {
                if unknown_deref_cone.set(fid.index()) {
                    unk_queue.push_back(fid);
                }
                if also_idx && unknown_index_deref_cone.set(fid.index()) {
                    unk_idx_queue.push_back(fid);
                }
            }
        }

        self.expand_backward_callers(&mut unknown_deref_cone, &mut unk_queue);
        self.expand_backward_callers(&mut unknown_index_deref_cone, &mut unk_idx_queue);
        self.expand_backward_callers(&mut imprecise_lex_cone, &mut lex_queue);

        let mut raw_copy_fwd: HashMap<InstId, Vec<InstId>> = HashMap::new();
        for &(dst_s, src_s) in &shallow_copy_edges {
            if dst_s != src_s {
                raw_copy_fwd.entry(src_s).or_default().push(dst_s);
            }
        }
        let shallow_copy_fwd: HashMap<InstId, Box<[InstId]>> = raw_copy_fwd
            .into_iter()
            .map(|(src_s, mut dsts)| {
                dsts.sort_unstable();
                dsts.dedup();
                (src_s, dsts.into_boxed_slice())
            })
            .collect();
        let unknown_shallow_srcs_set: HashSet<InstId> = unknown_shallow_srcs.into_iter().collect();

        *self.heap_site_index.borrow_mut() = Some(HeapSiteIndex {
            by_site,
            sink_or_sum_by_site,
            harness_store_edges,
            summary_elem_edges,
            summary_elem_reach_memo: RefCell::new(HashMap::new()),
            class_def_sites,
            unknown_deref_cone,
            unknown_index_deref_cone,
            imprecise_lex_cone,
            escaped_sites,
            unknown_shallow_srcs: unknown_shallow_srcs_set,
            shallow_copy_fwd,
            is_rung2_oracle,
        });
    }

    pub(super) fn explicit_callee_uses_heap_site(&self, site: InstId, callee: FuncId) -> bool {
        self.ensure_heap_site_index();
        if let Some(reach) = self.heap_site_cone.borrow().get(&site) {
            return reach.get(callee.index());
        }

        let n_funcs = self.module.functions.len();
        let mut reach = FuncBitSet::new(n_funcs);
        let mut fn_queue = VecDeque::new();
        {
            let idx_borrow = self.heap_site_index.borrow();
            if let Some(funcs) = idx_borrow.as_ref().and_then(|idx| idx.by_site.get(&site)) {
                for &fid in funcs {
                    if fid.index() < n_funcs && reach.set(fid.index()) {
                        fn_queue.push_back(fid);
                    }
                }
            }
        }
        self.expand_backward_callers(&mut reach, &mut fn_queue);
        let ans = reach.get(callee.index());
        self.heap_site_cone.borrow_mut().insert(site, reach);
        ans
    }

    pub(super) fn callee_passes_site_to_sink_or_summary(
        &self,
        site: InstId,
        callee: FuncId,
    ) -> bool {
        self.ensure_heap_site_index();
        if let Some(reach) = self.sink_or_sum_site_cone.borrow().get(&site) {
            return reach.get(callee.index());
        }

        let n_funcs = self.module.functions.len();
        let mut reach = FuncBitSet::new(n_funcs);
        let mut fn_queue = VecDeque::new();
        {
            let idx_borrow = self.heap_site_index.borrow();
            if let Some(funcs) = idx_borrow
                .as_ref()
                .and_then(|idx| idx.sink_or_sum_by_site.get(&site))
            {
                for &fid in funcs {
                    if fid.index() < n_funcs && reach.set(fid.index()) {
                        fn_queue.push_back(fid);
                    }
                }
            }
        }
        self.expand_backward_callers(&mut reach, &mut fn_queue);
        let ans = reach.get(callee.index());
        self.sink_or_sum_site_cone.borrow_mut().insert(site, reach);
        ans
    }
}
