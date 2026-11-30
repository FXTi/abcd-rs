//! Lazy per-function sparse relevance index, partitioned CTR identity subsumption,
//! and intraprocedural `SparseDroid` (`ASE'19` Theorem 1) predicates for [`TaintProblem`] (`#99`).

use std::collections::{HashMap, VecDeque};

use abcd_analysis::control::block_succs;
use abcd_analysis::dataflow::heap::FieldKey;
use abcd_analysis::dataflow::ifds::{CallGraphOracle, FactId, IfdsProblem, IfdsResult};
use abcd_ir::op::SuperKey;
use abcd_ir::{
    BlockId, CallKind, ClassId, EdgeKind, FuncId, InstId, Module, Op, Sym, ValueDef, ValueId,
};

use crate::fact::{Fact, HeapKey, TaintBase, TaintFact, UNCAUGHT_EXCEPTION_VALUE};
use crate::gap::GapCallGraph;
use crate::names::{call_base_value, peel_movs_fast, resolve_namespace_classes_cached};

use super::arkui::{is_app_storage_sym, is_local_storage_sym, is_provide_sym};
use super::arkui_ohos::matches_channel_sym;
use super::arkui_view::LAZY_BRIDGE_VAL_TAG;
use super::indexes::is_global_object;
use super::lex_env::{LEX_ENV_WILDCARD_ID, lex_slot_sym, normalize_lex_env_id};
use super::{DetHashMap, DetHashSet, FuncBitSet, SiteClass, TaintProblem};

const CLASS_EXITS_ONLY: u64 = 1;
const TAG_GLOBAL: u64 = 0x10 << 56;
const TAG_MODVAR: u64 = 0x20 << 56;
const TAG_LEXVAR: u64 = 0x30 << 56;
const TAG_HEAP1_EMPTY: u64 = 0x40 << 56;
const TAG_HEAP1_ANY_DYN: u64 = 0x41 << 56;
const TAG_HEAP1_ANY_IDX: u64 = 0x42 << 56;
const TAG_HEAP1_NAMED_STRONG: u64 = 0x44 << 56;
const TAG_HEAP1_NAMED_WEAK: u64 = 0x48 << 56;
const TAG_HEAP_UNK_EMPTY: u64 = 0x50 << 56;
const TAG_HEAP_UNK_ANY_DYN: u64 = 0x51 << 56;
const TAG_HEAP_UNK_ANY_IDX: u64 = 0x52 << 56;
const TAG_HEAP_UNK_NAMED: u64 = 0x53 << 56;

pub(super) const CALL_SPREAD: u8 = 1 << 0;
pub(super) const CALL_ARKUI: u8 = 1 << 1;
pub(super) const CALL_SUMMARY: u8 = 1 << 2;
pub(super) const CALL_GAP: u8 = 1 << 3;
pub(super) const CALL_SINK: u8 = 1 << 4;
pub(super) const CALL_VARIADIC: u8 = 1 << 5;
pub(super) const CALL_SOURCE_CB: u8 = 1 << 6;

const INLINE_CALLEES_CAP: usize = 8;

pub(super) struct CallSparseInfo {
    pub(super) flags: u8,
    pub(super) callees: Box<[FuncId]>,
}

enum CalleeBuf {
    Inline {
        len: u8,
        buf: [FuncId; INLINE_CALLEES_CAP],
    },
    Heap(Box<[FuncId]>),
}

impl CalleeBuf {
    #[inline]
    const fn empty() -> Self {
        Self::Inline {
            len: 0,
            buf: [FuncId::new(0); INLINE_CALLEES_CAP],
        }
    }

    #[inline]
    fn from_slice(slice: &[FuncId]) -> Self {
        if slice.len() <= INLINE_CALLEES_CAP {
            let mut buf = [FuncId::new(0); INLINE_CALLEES_CAP];
            buf[..slice.len()].copy_from_slice(slice);
            Self::Inline {
                len: slice.len() as u8,
                buf,
            }
        } else {
            Self::Heap(slice.into())
        }
    }

    #[inline]
    fn as_slice(&self) -> &[FuncId] {
        match self {
            Self::Inline { len, buf } => &buf[..usize::from(*len)],
            Self::Heap(b) => b,
        }
    }
}

/// Lazy per-function index accelerating [`TaintProblem::sparse_fact_class_impl`]
/// and [`TaintProblem::is_sparse_relevant_impl`] (`#99`).
pub(super) struct FuncSparseIndex {
    pub(super) func_cid: ClassId,
    pub(super) func_csite: Option<InstId>,
    phi_feeders: DetHashMap<ValueId, Box<[InstId]>>,
    pub(super) global_by_sym: DetHashMap<Sym, Box<[InstId]>>,
    pub(super) dyn_global_insts: Box<[InstId]>,
    pub(super) arkui_channel_insts: Box<[(InstId, Sym)]>,
    has_provide_channel_inst: bool,
    has_app_storage_channel_inst: bool,
    has_local_storage_channel_inst: bool,
    pub(super) modvar_by_slot: DetHashMap<(ClassId, u32), Box<[InstId]>>,
    pub(super) lexvar_by_slot: DetHashMap<u16, Box<[InstId]>>,
    pub(super) call_info: DetHashMap<InstId, CallSparseInfo>,
    all_solver_callees: Box<[FuncId]>,
    has_heap_non_call_op: bool,
    has_heap_call_op: bool,
}

impl FuncSparseIndex {
    #[inline]
    fn contains_sorted(slice: &[InstId], inst: InstId) -> bool {
        if slice.len() <= 8 {
            slice.contains(&inst)
        } else {
            slice.binary_search(&inst).is_ok()
        }
    }

    #[inline]
    fn is_phi_feeder(&self, v: ValueId, inst: InstId) -> bool {
        self.phi_feeders
            .get(&v)
            .is_some_and(|s| Self::contains_sorted(s, inst))
    }

    #[inline]
    fn has_direct_global_reader(&self, sym: Sym) -> bool {
        if self.global_by_sym.contains_key(&sym) || !self.dyn_global_insts.is_empty() {
            return true;
        }
        let check_chan = (is_provide_sym(sym) && self.has_provide_channel_inst)
            || (is_app_storage_sym(sym) && self.has_app_storage_channel_inst)
            || (is_local_storage_sym(sym) && self.has_local_storage_channel_inst);
        check_chan
            && self
                .arkui_channel_insts
                .iter()
                .any(|&(_, want)| matches_channel_sym(want, sym))
    }

    #[inline]
    fn is_direct_global_inst(&self, inst: InstId, sym: Sym) -> bool {
        if self
            .global_by_sym
            .get(&sym)
            .is_some_and(|s| Self::contains_sorted(s, inst))
        {
            return true;
        }
        if Self::contains_sorted(&self.dyn_global_insts, inst) {
            return true;
        }
        let check_chan = (is_provide_sym(sym) && self.has_provide_channel_inst)
            || (is_app_storage_sym(sym) && self.has_app_storage_channel_inst)
            || (is_local_storage_sym(sym) && self.has_local_storage_channel_inst);
        if !check_chan {
            return false;
        }
        let Ok(mut pos) = self
            .arkui_channel_insts
            .binary_search_by_key(&inst, |&(iid, _)| iid)
        else {
            return false;
        };
        while pos > 0 && self.arkui_channel_insts[pos - 1].0 == inst {
            pos -= 1;
        }
        for &(iid, want) in &self.arkui_channel_insts[pos..] {
            if iid != inst {
                break;
            }
            if matches_channel_sym(want, sym) {
                return true;
            }
        }
        false
    }

    #[inline]
    fn is_direct_modvar_inst(&self, inst: InstId, cid: ClassId, slot: u32) -> bool {
        self.modvar_by_slot
            .get(&(cid, slot))
            .is_some_and(|s| Self::contains_sorted(s, inst))
    }

    #[inline]
    fn solver_callees_buf(&self, call: InstId) -> CalleeBuf {
        match self.call_info.get(&call) {
            Some(info) => CalleeBuf::from_slice(&info.callees),
            None => CalleeBuf::empty(),
        }
    }

    #[inline]
    fn call_flags_and_callees(&self, call: InstId) -> (u8, CalleeBuf) {
        match self.call_info.get(&call) {
            Some(info) => (info.flags, CalleeBuf::from_slice(&info.callees)),
            None => (0, CalleeBuf::empty()),
        }
    }
}

fn finalize_inst_map<K: Eq + std::hash::Hash>(
    raw: DetHashMap<K, Vec<InstId>>,
) -> DetHashMap<K, Box<[InstId]>> {
    let mut out = DetHashMap::with_capacity_and_hasher(raw.len(), Default::default());
    for (k, mut v) in raw {
        v.sort_unstable();
        v.dedup();
        out.insert(k, v.into_boxed_slice());
    }
    out
}

impl<'m> TaintProblem<'m> {
    #[inline]
    pub(super) fn sparse_enabled_impl(&self) -> bool {
        !self.in_path_replay && !self.disable_sparse_for_test
    }

    /// Whether non-`Op::Return` exits (`Op::Throw` and transitive uncaught `Op::Call`)
    /// at `call_site` are 100% subsumed by `call_to_return` for state fact `tf` (`#99`).
    #[inline]
    pub(super) fn is_non_return_exit_subsumed_at_call(
        &self,
        module: &Module,
        call_site: InstId,
        tf: &TaintFact,
    ) -> bool {
        let Some(call_inst) = module.inst(call_site) else {
            return false;
        };
        let Some(caller_fid) = self.links.func_of_block(call_inst.block) else {
            return false;
        };
        let b_idx = call_inst.block.index();
        let no_uncaught_unwind =
            !self.has_uncaught_observers_for(caller_fid) || self.catch_all_blocks.get(b_idx);
        let no_handler_throw_bind = !self.protected_blocks.get(b_idx)
            || !matches!(&tf.base, TaintBase::Heap(sites) if !sites.is_empty());
        no_uncaught_unwind && no_handler_throw_bind
    }

    #[inline]
    pub(super) fn classify_identity_ctr_subsumption_impl(
        &self,
        module: &Module,
        call_site: InstId,
        _callee: FuncId,
        _fact_id: FactId,
        fact: &Fact,
    ) -> (bool, bool) {
        match fact {
            Fact::Zero => (true, true),
            Fact::Taint(tf) => {
                if self.in_path_replay
                    || !tf.is_state_base()
                    || self.gap_call_sites.contains(&call_site)
                {
                    return (false, false);
                }
                let sub_non_ret = self.is_non_return_exit_subsumed_at_call(module, call_site, tf);
                (true, sub_non_ret)
            }
        }
    }

    fn build_func_sparse_index(&self, module: &Module, func: FuncId) -> FuncSparseIndex {
        let Some(fd) = module.func(func) else {
            return FuncSparseIndex {
                func_cid: ClassId::new(0),
                func_csite: None,
                phi_feeders: DetHashMap::default(),
                global_by_sym: DetHashMap::default(),
                dyn_global_insts: Box::new([]),
                arkui_channel_insts: Box::new([]),
                has_provide_channel_inst: false,
                has_app_storage_channel_inst: false,
                has_local_storage_channel_inst: false,
                modvar_by_slot: DetHashMap::default(),
                lexvar_by_slot: DetHashMap::default(),
                call_info: DetHashMap::default(),
                all_solver_callees: Box::new([]),
                has_heap_non_call_op: false,
                has_heap_call_op: false,
            };
        };

        let n_funcs = module.functions.len();
        let func_cid = self.links.func_class(func).unwrap_or(fd.class_id);
        let func_csite = self.arkui.func_class_site(func);

        let mut raw_phi_feeders: DetHashMap<ValueId, Vec<InstId>> = DetHashMap::default();
        let mut raw_global_by_sym: DetHashMap<Sym, Vec<InstId>> = DetHashMap::default();
        let mut dyn_global_insts: Vec<InstId> = Vec::new();
        let mut arkui_channel_insts: Vec<(InstId, Sym)> = Vec::new();
        let mut raw_modvar_by_slot: DetHashMap<(ClassId, u32), Vec<InstId>> = DetHashMap::default();
        let mut raw_lexvar_by_slot: DetHashMap<u16, Vec<InstId>> = DetHashMap::default();
        let mut call_info: DetHashMap<InstId, CallSparseInfo> = DetHashMap::default();
        let mut all_callees_vec: Vec<FuncId> = Vec::new();
        let mut has_heap_non_call_op = false;
        let mut has_heap_call_op = false;

        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else { continue };
            for &phi_iid in &bb.insts {
                let Some(phi_inst) = module.inst(phi_iid) else {
                    break;
                };
                let Op::Phi { entries } = &phi_inst.op else {
                    break;
                };
                if phi_inst.result.is_none() {
                    continue;
                }
                for (edge, val) in entries {
                    let Some(pb) = module.block(edge.from) else {
                        continue;
                    };
                    if let Some(&last_iid) = pb.insts.last() {
                        raw_phi_feeders.entry(*val).or_default().push(last_iid);
                    }
                    if edge.kind == EdgeKind::Exceptional
                        || self.protected_blocks.get(edge.from.index())
                    {
                        for &piid in &pb.insts {
                            if module
                                .inst(piid)
                                .is_some_and(|pi| pi.op.effects_in(module).may_throw)
                            {
                                raw_phi_feeders.entry(*val).or_default().push(piid);
                            }
                        }
                    }
                }
            }

            let b_has_catch_all = self.catch_all_blocks.get(b.index());
            for &iid in &bb.insts {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                let has_res = inst.result.is_some();
                match &inst.op {
                    Op::TryGetGlobal { name, .. } => {
                        if has_res {
                            raw_global_by_sym.entry(*name).or_default().push(iid);
                        }
                    }
                    Op::LoadModuleVar { index, kind } => {
                        if has_res {
                            if kind.is_local() {
                                raw_modvar_by_slot
                                    .entry((func_cid, *index))
                                    .or_default()
                                    .push(iid);
                            } else if let Some(target) = self.links.external_load(func_cid, *index)
                            {
                                for sr in &target.slots {
                                    raw_modvar_by_slot
                                        .entry((sr.class_id, sr.slot))
                                        .or_default()
                                        .push(iid);
                                }
                            }
                        }
                    }
                    Op::GetLexVar { slot, .. } => {
                        has_heap_non_call_op = true;
                        if has_res {
                            raw_lexvar_by_slot.entry(*slot).or_default().push(iid);
                        }
                    }
                    Op::LoadProp { object, name }
                        if !self.is_immutable_builtin_numeric_load(iid) =>
                    {
                        has_heap_non_call_op = true;
                        if has_res {
                            if is_global_object(module, *object) {
                                raw_global_by_sym.entry(*name).or_default().push(iid);
                            }
                            if let Some(syms) = self
                                .arkui
                                .readable_channel_props
                                .get(&(func_cid, func_csite, *name))
                            {
                                for &s in syms {
                                    arkui_channel_insts.push((iid, s));
                                }
                            }
                            let ns_classes = resolve_namespace_classes_cached(
                                module,
                                &self.links,
                                Some(&self.prop_stores),
                                func,
                                *object,
                            );
                            for &ns_cid in ns_classes.iter() {
                                if let Some(slots) = self
                                    .links
                                    .namespace_exports(ns_cid)
                                    .and_then(|m| m.get(name))
                                {
                                    for sr in slots {
                                        raw_modvar_by_slot
                                            .entry((sr.class_id, sr.slot))
                                            .or_default()
                                            .push(iid);
                                    }
                                }
                            }
                        }
                    }
                    Op::LoadPropIdx { object, .. } => {
                        has_heap_non_call_op = true;
                        if has_res && is_global_object(module, *object) {
                            dyn_global_insts.push(iid);
                        }
                    }
                    Op::LoadPropDyn { object, key } => {
                        has_heap_non_call_op = true;
                        if has_res && is_global_object(module, *object) {
                            match self.classify_dyn_prop_key_precise(*key) {
                                FieldKey::Named(k_sym) => {
                                    raw_global_by_sym.entry(k_sym).or_default().push(iid);
                                }
                                FieldKey::AnyIndex | FieldKey::AnyDynamic => {
                                    dyn_global_insts.push(iid);
                                }
                            }
                        }
                    }
                    Op::LoadPrivate { .. }
                    | Op::LoadSuper { .. }
                    | Op::StoreProp { .. }
                    | Op::StoreOwnPropName { .. }
                    | Op::StorePropIdx { .. }
                    | Op::StoreOwnPropIdx { .. }
                    | Op::StorePropDyn { .. }
                    | Op::StoreOwnPropDyn { .. }
                    | Op::StorePrivate { .. }
                    | Op::DefinePrivate { .. }
                    | Op::StoreSuper { .. }
                    | Op::StoreGlobal { .. }
                    | Op::StoreGlobalRecord { .. }
                    | Op::TryStoreGlobal { .. }
                    | Op::StoreModuleVar { .. }
                    | Op::PutLexVar { .. }
                    | Op::GetIterator { .. }
                    | Op::ArraySpread { .. }
                    | Op::CopyDataProps { .. }
                    | Op::CreateObjectWithExcludedKeys { .. }
                    | Op::GetUnmappedArgs
                    | Op::CopyRestArgs { .. } => {
                        has_heap_non_call_op = true;
                    }
                    Op::Throw { .. } if b_has_catch_all => {
                        has_heap_non_call_op = true;
                    }
                    Op::Call { kind, .. } => {
                        if has_res {
                            if let Some(&rsym) = self.arkui.channel_read_calls.get(&iid) {
                                arkui_channel_insts.push((iid, rsym));
                            }
                            if let Some(h_sites) = self.arkui.handle_get_sites_at(iid) {
                                for &hs in h_sites {
                                    if let Some(info) = self.arkui.storage_handle_info(hs) {
                                        arkui_channel_insts.push((iid, info.channel_sym));
                                    }
                                }
                            }
                            if let Some(&recv_w) = self.arkui.wrapper_get_calls.get(&iid) {
                                if let Some(syms) = self.arkui.readable_wrapper_vals.get(&recv_w) {
                                    for &s in syms {
                                        arkui_channel_insts.push((iid, s));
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
                                    for &s in syms {
                                        arkui_channel_insts.push((iid, s));
                                    }
                                }
                            }
                        }

                        let mut cals: Vec<FuncId> = Vec::new();
                        let is_spec_thin = self.arkui.is_specialized_thin_storage_call(iid);
                        let mut push_cal = |c: FuncId, is_gap: bool| {
                            if !is_gap && is_spec_thin {
                                return;
                            }
                            if c.index() >= n_funcs {
                                return;
                            }
                            if Some(c) != self.harness.fid && !self.in_sink_corridor(c) {
                                return;
                            }
                            if module
                                .func(c)
                                .is_some_and(|cfd| !cfd.is_external && !cfd.blocks.is_empty())
                                && !cals.contains(&c)
                            {
                                cals.push(c);
                                all_callees_vec.push(c);
                            }
                        };
                        for &c in self.callgraph.callees_of_call_at(iid) {
                            push_cal(c, false);
                        }
                        if let Some(g_cals) = self.gap_edges.get(&iid) {
                            for &c in g_cals {
                                push_cal(c, true);
                            }
                        }

                        let mut flags = 0u8;
                        if matches!(
                            kind,
                            CallKind::Apply | CallKind::SuperSpread | CallKind::NewSpread
                        ) {
                            flags |= CALL_SPREAD;
                        }
                        if self.arkui.is_modeled_arkui_call(iid) {
                            flags |= CALL_ARKUI;
                        }
                        let is_summary = self.site_class.borrow().get(&iid).map_or_else(
                            || matches!(self.compute_class(iid, true).0, SiteClass::Summary { .. }),
                            |c| matches!(c, SiteClass::Summary { .. }),
                        );
                        if is_summary {
                            flags |= CALL_SUMMARY;
                        }
                        if self.gap_call_sites.contains(&iid) {
                            flags |= CALL_GAP;
                        }
                        if self.is_sink_call_site(iid) {
                            flags |= CALL_SINK;
                        }
                        if cals.iter().any(|c| self.variadic_ops.contains_key(c)) {
                            flags |= CALL_VARIADIC;
                        }
                        if self.source_cb_edges.contains_key(&iid) {
                            flags |= CALL_SOURCE_CB;
                        }
                        if flags != 0 || !cals.is_empty() {
                            has_heap_call_op = true;
                            call_info.insert(
                                iid,
                                CallSparseInfo {
                                    flags,
                                    callees: cals.into_boxed_slice(),
                                },
                            );
                        }
                    }
                    _ => {}
                }
            }
        }

        dyn_global_insts.sort_unstable();
        dyn_global_insts.dedup();
        arkui_channel_insts.sort_by_key(|&(iid, sym)| (iid, sym.raw()));
        arkui_channel_insts.dedup();
        let mut has_provide_channel_inst = false;
        let mut has_app_storage_channel_inst = false;
        let mut has_local_storage_channel_inst = false;
        for &(_, s) in &arkui_channel_insts {
            if is_provide_sym(s) {
                has_provide_channel_inst = true;
            } else if is_app_storage_sym(s) {
                has_app_storage_channel_inst = true;
            } else if is_local_storage_sym(s) {
                has_local_storage_channel_inst = true;
            }
        }
        all_callees_vec.sort_unstable();
        all_callees_vec.dedup();

        FuncSparseIndex {
            func_cid,
            func_csite,
            phi_feeders: finalize_inst_map(raw_phi_feeders),
            global_by_sym: finalize_inst_map(raw_global_by_sym),
            dyn_global_insts: dyn_global_insts.into_boxed_slice(),
            arkui_channel_insts: arkui_channel_insts.into_boxed_slice(),
            has_provide_channel_inst,
            has_app_storage_channel_inst,
            has_local_storage_channel_inst,
            modvar_by_slot: finalize_inst_map(raw_modvar_by_slot),
            lexvar_by_slot: finalize_inst_map(raw_lexvar_by_slot),
            call_info,
            all_solver_callees: all_callees_vec.into_boxed_slice(),
            has_heap_non_call_op,
            has_heap_call_op,
        }
    }

    #[inline]
    pub(super) fn ensure_func_sparse_index(&self, module: &Module, func: FuncId) {
        let idx = func.index();
        let already = self
            .func_sparse_index
            .borrow()
            .get(idx)
            .is_some_and(Option::is_some);
        if !already {
            let built = self.build_func_sparse_index(module, func);
            let mut table = self.func_sparse_index.borrow_mut();
            if table.len() <= idx {
                table.resize_with(idx + 1, || None);
            }
            table[idx] = Some(Box::new(built));
        }
    }

    #[inline]
    pub(super) fn lex_var_matches_at(&self, inst: InstId, eid: u32) -> bool {
        if eid == LEX_ENV_WILDCARD_ID {
            return true;
        }
        let ids = self.static_lex_env.env_ids_at(inst);
        ids.is_empty() || ids.iter().any(|&id| normalize_lex_env_id(id) == eid)
    }

    pub(super) fn sparse_fact_class_impl(
        &self,
        module: &Module,
        func: FuncId,
        _fact_id: FactId,
        fact: &Fact,
    ) -> Option<u64> {
        if self.in_path_replay || self.disable_sparse_for_test || Some(func) == self.harness.fid {
            return None;
        }
        let Fact::Taint(tf) = fact else {
            return None;
        };
        match &tf.base {
            TaintBase::Global(sym) => {
                self.ensure_func_sparse_index(module, func);
                let has_callees = {
                    let b = self.func_sparse_index.borrow();
                    let Some(Some(fidx)) = b.get(func.index()) else {
                        return None;
                    };
                    if fidx.has_direct_global_reader(*sym) {
                        return Some(TAG_GLOBAL | u64::from(sym.raw()));
                    }
                    !fidx.all_solver_callees.is_empty()
                };
                if has_callees {
                    let _ = self.can_callee_read_global(*sym, FuncId::new(0));
                    let b = self.func_sparse_index.borrow();
                    if let Some(Some(fidx)) = b.get(func.index()) {
                        let any_callee = self.global_readers.borrow().get(sym).is_none_or(|r| {
                            fidx.all_solver_callees.iter().any(|&c| r.get(c.index()))
                        });
                        if any_callee {
                            return Some(TAG_GLOBAL | u64::from(sym.raw()));
                        }
                    }
                }
                Some(CLASS_EXITS_ONLY)
            }
            TaintBase::ModuleVar(cid, slot) => {
                self.ensure_func_sparse_index(module, func);
                let enc = (*slot <= 0x00ff_ffff)
                    .then(|| TAG_MODVAR | (u64::from(cid.raw()) << 24) | u64::from(*slot));
                let has_callees = {
                    let b = self.func_sparse_index.borrow();
                    let Some(Some(fidx)) = b.get(func.index()) else {
                        return None;
                    };
                    if fidx.modvar_by_slot.contains_key(&(*cid, *slot)) {
                        return enc;
                    }
                    !fidx.all_solver_callees.is_empty()
                };
                if has_callees {
                    let _ = self.can_callee_read_module_var(*cid, *slot, FuncId::new(0));
                    let b = self.func_sparse_index.borrow();
                    if let Some(Some(fidx)) = b.get(func.index()) {
                        let any_callee = self
                            .module_var_readers
                            .borrow()
                            .get(&(*cid, *slot))
                            .is_none_or(|r| {
                                fidx.all_solver_callees.iter().any(|&c| r.get(c.index()))
                            });
                        if any_callee {
                            return enc;
                        }
                    }
                }
                Some(CLASS_EXITS_ONLY)
            }
            TaintBase::LexVar(eid, slot) => {
                self.ensure_func_sparse_index(module, func);
                let enc =
                    Some(TAG_LEXVAR | ((u64::from(*eid) & 0x1fff_ffff) << 16) | u64::from(*slot));
                let has_callees = {
                    let b = self.func_sparse_index.borrow();
                    let Some(Some(fidx)) = b.get(func.index()) else {
                        return None;
                    };
                    if fidx.lexvar_by_slot.get(slot).is_some_and(|insts| {
                        insts.iter().any(|&iid| self.lex_var_matches_at(iid, *eid))
                    }) {
                        return enc;
                    }
                    !fidx.all_solver_callees.is_empty()
                };
                if has_callees {
                    let _ = self.can_callee_read_lex_var(FuncId::new(0));
                    let b = self.func_sparse_index.borrow();
                    if let Some(Some(fidx)) = b.get(func.index()) {
                        let any_callee = self.lex_var_readers.borrow().as_ref().is_none_or(|r| {
                            fidx.all_solver_callees.iter().any(|&c| r.get(c.index()))
                        });
                        if any_callee {
                            return enc;
                        }
                    }
                }
                Some(CLASS_EXITS_ONLY)
            }
            TaintBase::Heap(hk) => {
                self.ensure_func_sparse_index(module, func);
                let b = self.func_sparse_index.borrow();
                let Some(Some(fidx)) = b.get(func.index()) else {
                    return None;
                };
                if !fidx.has_heap_non_call_op && !fidx.has_heap_call_op {
                    return Some(CLASS_EXITS_ONLY);
                }
                match *hk {
                    HeapKey::Unknown => Some(match tf.fields.elements().first() {
                        None => TAG_HEAP_UNK_EMPTY,
                        Some(FieldKey::AnyDynamic) => TAG_HEAP_UNK_ANY_DYN,
                        Some(FieldKey::AnyIndex) => TAG_HEAP_UNK_ANY_IDX,
                        Some(FieldKey::Named(sym)) => TAG_HEAP_UNK_NAMED | u64::from(sym.raw()),
                    }),
                    HeapKey::Site { site, weak } => {
                        let s_raw = u64::from(site.raw());
                        if s_raw < (1 << 26) {
                            Some(match tf.fields.elements().first() {
                                None => TAG_HEAP1_EMPTY | s_raw,
                                Some(FieldKey::AnyDynamic) => TAG_HEAP1_ANY_DYN | s_raw,
                                Some(FieldKey::AnyIndex) => TAG_HEAP1_ANY_IDX | s_raw,
                                Some(FieldKey::Named(sym)) => {
                                    let tag = if weak {
                                        TAG_HEAP1_NAMED_WEAK
                                    } else {
                                        TAG_HEAP1_NAMED_STRONG
                                    };
                                    tag | (s_raw << 32) | u64::from(sym.raw())
                                }
                            })
                        } else {
                            None
                        }
                    }
                }
            }
            TaintBase::Local(_) => None,
        }
    }

    pub(super) fn is_sparse_relevant_impl(
        &self,
        module: &Module,
        func: FuncId,
        inst: InstId,
        fact_id: FactId,
        fact: &Fact,
    ) -> bool {
        if self.in_path_replay || self.disable_sparse_for_test || Some(func) == self.harness.fid {
            return true;
        }
        let Fact::Taint(tf) = fact else {
            return true;
        };
        let Some(curr_inst) = module.inst(inst) else {
            return true;
        };

        self.ensure_func_sparse_index(module, func);
        let is_call = matches!(curr_inst.op, Op::Call { .. });

        let rel = match &tf.base {
            TaintBase::Global(sym) => {
                let (direct_hit, callees) = {
                    let b = self.func_sparse_index.borrow();
                    let Some(Some(fidx)) = b.get(func.index()) else {
                        return true;
                    };
                    (
                        fidx.is_direct_global_inst(inst, *sym),
                        is_call.then(|| fidx.solver_callees_buf(inst)),
                    )
                };
                if direct_hit {
                    true
                } else if let Some(cals) = callees {
                    cals.as_slice()
                        .iter()
                        .any(|&c| self.allow_state_into_callee_id(inst, c, fact_id, tf))
                } else {
                    false
                }
            }
            TaintBase::ModuleVar(cid, slot) => {
                let (direct_hit, callees) = {
                    let b = self.func_sparse_index.borrow();
                    let Some(Some(fidx)) = b.get(func.index()) else {
                        return true;
                    };
                    (
                        fidx.is_direct_modvar_inst(inst, *cid, *slot),
                        is_call.then(|| fidx.solver_callees_buf(inst)),
                    )
                };
                if direct_hit {
                    true
                } else if let Some(cals) = callees {
                    cals.as_slice()
                        .iter()
                        .any(|&c| self.allow_state_into_callee_id(inst, c, fact_id, tf))
                } else {
                    false
                }
            }
            TaintBase::LexVar(eid, slot) => {
                if !is_call {
                    curr_inst.result.is_some()
                        && matches!(&curr_inst.op, Op::GetLexVar { slot: s, .. } if *s == *slot)
                        && self.lex_var_matches_at(inst, *eid)
                } else {
                    let cals = {
                        let b = self.func_sparse_index.borrow();
                        let Some(Some(fidx)) = b.get(func.index()) else {
                            return true;
                        };
                        fidx.solver_callees_buf(inst)
                    };
                    cals.as_slice()
                        .iter()
                        .any(|&c| self.allow_state_into_callee_id(inst, c, fact_id, tf))
                }
            }
            TaintBase::Heap(hk) => {
                if is_call {
                    self.is_heap_call_sparse_relevant(
                        module, func, inst, curr_inst, *hk, fact_id, tf,
                    )
                } else {
                    self.is_heap_non_call_sparse_relevant(
                        module, func, inst, curr_inst, *hk, tf, true,
                    )
                }
            }
            TaintBase::Local(v) => {
                self.is_local_sparse_relevant(module, func, inst, curr_inst, *v, tf)
            }
        };

        let _ = rel;
        rel
    }

    /// Whether `inst` in `func` directly observes or transforms monotone state fact `tf`
    /// without relying on interprocedural callee-conduit pass-through (`#99`).
    pub(super) fn is_direct_state_observer(
        &self,
        module: &Module,
        func: FuncId,
        inst: InstId,
        _fact_id: FactId,
        tf: &TaintFact,
    ) -> bool {
        let Some(curr_inst) = module.inst(inst) else {
            return false;
        };
        self.ensure_func_sparse_index(module, func);
        let is_call = matches!(curr_inst.op, Op::Call { .. });
        match &tf.base {
            TaintBase::Global(sym) => {
                let b = self.func_sparse_index.borrow();
                let Some(Some(fidx)) = b.get(func.index()) else {
                    return true;
                };
                fidx.is_direct_global_inst(inst, *sym)
            }
            TaintBase::ModuleVar(cid, slot) => {
                let b = self.func_sparse_index.borrow();
                let Some(Some(fidx)) = b.get(func.index()) else {
                    return true;
                };
                fidx.is_direct_modvar_inst(inst, *cid, *slot)
            }
            TaintBase::LexVar(eid, slot) => {
                !is_call
                    && curr_inst.result.is_some()
                    && matches!(&curr_inst.op, Op::GetLexVar { slot: s, .. } if *s == *slot)
                    && self.lex_var_matches_at(inst, *eid)
            }
            TaintBase::Heap(hk) => {
                if is_call {
                    self.is_heap_call_direct_observer(module, func, inst, curr_inst, *hk, tf)
                } else {
                    self.is_heap_non_call_sparse_relevant(
                        module, func, inst, curr_inst, *hk, tf, false,
                    )
                }
            }
            TaintBase::Local(_) => false,
        }
    }

    pub(super) fn is_indexed_wildcard_heap_observer_fast(
        &self,
        module: &Module,
        func: FuncId,
        inst: InstId,
        fact_id: FactId,
        tf: &TaintFact,
    ) -> bool {
        let Some(curr_inst) = module.inst(inst) else {
            return false;
        };
        let ans = match &curr_inst.op {
            Op::LoadProp { name, .. } => {
                tf.fields.is_empty()
                    || self.cut_first(&tf.fields, FieldKey::Named(*name)).is_some()
                    || self
                        .arkui
                        .bridged_peers_of(*name)
                        .iter()
                        .any(|&p| self.cut_first(&tf.fields, FieldKey::Named(p)).is_some())
            }
            Op::LoadPropIdx { .. } => {
                tf.fields.is_empty() || self.cut_first(&tf.fields, FieldKey::AnyIndex).is_some()
            }
            Op::LoadPropDyn { key, .. } => {
                tf.fields.is_empty()
                    || self
                        .cut_first(&tf.fields, self.classify_dyn_prop_key_precise(*key))
                        .is_some()
            }
            Op::LoadPrivate { .. } => self
                .private_fields
                .syms_at(inst)
                .iter()
                .any(|&p| self.cut_first(&tf.fields, FieldKey::Named(p)).is_some()),
            Op::LoadSuper { key, .. } => {
                let fk = match key {
                    SuperKey::Name(s) => FieldKey::Named(*s),
                    SuperKey::Dynamic(_) => FieldKey::AnyDynamic,
                };
                tf.fields.is_empty() || self.cut_first(&tf.fields, fk).is_some()
            }
            Op::GetIterator { .. }
            | Op::CreateObjectWithExcludedKeys { .. }
            | Op::ArraySpread { .. }
            | Op::CopyDataProps { .. } => true,
            Op::Call { .. } => {
                self.ensure_func_sparse_index(module, func);
                let TaintBase::Heap(hk) = tf.base else {
                    return false;
                };
                self.is_heap_call_direct_observer(module, func, inst, curr_inst, hk, tf)
            }
            _ => false,
        };
        debug_assert_eq!(
            ans,
            self.is_direct_state_observer(module, func, inst, fact_id, tf),
            "wildcard observer fast path diverged at {inst:?} in {func:?} for {tf:?}"
        );
        ans
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "distinguishes intraprocedural D5 strong-kill relevance from GlobalLane direct observers"
    )]
    fn is_heap_non_call_sparse_relevant(
        &self,
        module: &Module,
        func: FuncId,
        inst: InstId,
        curr_inst: &abcd_ir::Inst,
        sites: HeapKey,
        tf: &TaintFact,
        include_strong_kill: bool,
    ) -> bool {
        let has_res = curr_inst.result.is_some();
        match &curr_inst.op {
            Op::LoadProp { object, name } => {
                if !has_res || self.is_immutable_builtin_numeric_load(inst) {
                    return false;
                }
                let cut_matches =
                    self.cut_first(&tf.fields, FieldKey::Named(*name)).is_some()
                        || self.arkui.bridged_peers_of(*name).iter().any(|&peer| {
                            self.cut_first(&tf.fields, FieldKey::Named(peer)).is_some()
                        });
                if cut_matches && self.heap_may_reach(sites, *object, inst) {
                    return true;
                }
                if !sites.is_empty() && !self.arkui.readable_channel_props.is_empty() {
                    let (func_cid, func_csite) = {
                        let b = self.func_sparse_index.borrow();
                        match b.get(func.index()).and_then(Option::as_deref) {
                            Some(fidx) => (fidx.func_cid, fidx.func_csite),
                            None => return true,
                        }
                    };
                    if let Some(syms) = self
                        .arkui
                        .readable_channel_props
                        .get(&(func_cid, func_csite, *name))
                        && syms.iter().any(|&s| self.channel_fact_matches(s, tf))
                    {
                        return true;
                    }
                }
                false
            }
            Op::LoadPropIdx { object, .. } => {
                has_res
                    && ((self.cut_first(&tf.fields, FieldKey::AnyIndex).is_some()
                        && self.heap_may_reach(sites, *object, inst))
                        || sites.site().is_some_and(|s| {
                            self.summary_container_reaches(s, *object, inst, false)
                        }))
            }
            Op::LoadPropDyn { object, key } => {
                if !has_res {
                    return false;
                }
                let fk = self.classify_dyn_prop_key_precise(*key);
                (self.cut_first(&tf.fields, fk).is_some()
                    && self.heap_may_reach(sites, *object, inst))
                    || (matches!(fk, FieldKey::AnyIndex | FieldKey::AnyDynamic)
                        && sites.site().is_some_and(|s| {
                            self.summary_container_reaches(s, *object, inst, false)
                        }))
            }
            Op::LoadPrivate { obj, .. } => {
                has_res
                    && self
                        .private_fields
                        .syms_at(inst)
                        .iter()
                        .any(|&psym| self.cut_first(&tf.fields, FieldKey::Named(psym)).is_some())
                    && self.heap_may_reach(sites, *obj, inst)
            }
            Op::LoadSuper { key, this_value } => {
                if !has_res {
                    return false;
                }
                let fk = match key {
                    SuperKey::Name(s) => FieldKey::Named(*s),
                    SuperKey::Dynamic(_) => FieldKey::AnyDynamic,
                };
                (self.cut_first(&tf.fields, fk).is_some()
                    && self.heap_may_reach(sites, *this_value, inst))
                    || (matches!(fk, FieldKey::AnyDynamic)
                        && sites.site().is_some_and(|s| {
                            self.summary_container_reaches(s, *this_value, inst, false)
                        }))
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
                (!sites.is_empty() && self.operand_matches_fact(*value, tf, inst))
                    || (include_strong_kill
                        && matches!(sites, HeapKey::Site { site, weak: false }
                            if !tf.fields.is_empty()
                                && tf.fields.elements()[0] == FieldKey::Named(*name)
                                && self.site_is_concrete_singleton(&self.oracle.borrow().site_info_at(*object, inst)) == Some(site)))
            }
            Op::StorePropIdx { value, .. } | Op::StoreOwnPropIdx { value, .. } => {
                !sites.is_empty() && self.operand_matches_fact(*value, tf, inst)
            }
            Op::StorePropDyn { object, key, value }
            | Op::StoreOwnPropDyn {
                object, key, value, ..
            } => {
                (!sites.is_empty() && self.operand_matches_fact(*value, tf, inst))
                    || (include_strong_kill
                        && matches!(sites, HeapKey::Site { site, weak: false }
                            if !tf.fields.is_empty()
                                && matches!(
                                    self.classify_dyn_prop_key_precise(*key),
                                    FieldKey::Named(k_sym) if tf.fields.elements()[0] == FieldKey::Named(k_sym)
                                )
                                && self.site_is_concrete_singleton(&self.oracle.borrow().site_info_at(*object, inst)) == Some(site)))
            }
            Op::StorePrivate { obj, value, .. } | Op::DefinePrivate { obj, value, .. } => {
                (!sites.is_empty() && self.operand_matches_fact(*value, tf, inst))
                    || (include_strong_kill
                        && matches!(sites, HeapKey::Site { site, weak: false }
                            if !tf.fields.is_empty()
                                && matches!(
                                    self.private_fields.syms_at(inst),
                                    [only_sym] if tf.fields.elements()[0] == FieldKey::Named(*only_sym)
                                )
                                && self.site_is_concrete_singleton(&self.oracle.borrow().site_info_at(*obj, inst)) == Some(site)))
            }
            Op::StoreSuper {
                key,
                this_value,
                value,
            } => {
                (!sites.is_empty() && self.operand_matches_fact(*value, tf, inst))
                    || (include_strong_kill
                        && matches!(sites, HeapKey::Site { site, weak: false }
                            if !tf.fields.is_empty()
                                && matches!(
                                    key,
                                    SuperKey::Name(s) if tf.fields.elements()[0] == FieldKey::Named(*s)
                                )
                                && self.site_is_concrete_singleton(&self.oracle.borrow().site_info_at(*this_value, inst)) == Some(site)))
            }
            Op::StoreGlobal { value, .. }
            | Op::StoreGlobalRecord { value, .. }
            | Op::TryStoreGlobal { value, .. }
            | Op::StoreModuleVar { value, .. }
            | Op::PutLexVar { value, .. }
            | Op::Throw { value } => {
                !sites.is_empty() && self.operand_matches_fact(*value, tf, inst)
            }
            Op::GetLexVar { level, slot, .. } => {
                let Some(site) = sites.site() else {
                    return false;
                };
                if !has_res
                    || self
                        .cut_first(&tf.fields, FieldKey::Named(lex_slot_sym(*slot)))
                        .is_none()
                {
                    return false;
                }
                let Some(env) = self.oracle.borrow().lex_env_at(inst, *level) else {
                    return false;
                };
                if !env.has_unknown && !env.sites.is_empty() {
                    env.sites.contains(site)
                } else {
                    let static_sites = self.static_lex_env.explicit_sites_at(inst);
                    if !static_sites.is_empty() {
                        static_sites.contains(&site)
                    } else {
                        let curr_cid = self.links.func_class(func);
                        self.func_may_hold_env_site(func, site)
                            && (!self.links.has_multi_record_esm()
                                || self.links.inst_class(module, site) == curr_cid)
                    }
                }
            }
            Op::GetIterator { obj } | Op::CreateObjectWithExcludedKeys { obj, .. } => {
                has_res && self.heap_may_reach(sites, *obj, inst)
            }
            Op::ArraySpread { src, .. } | Op::CopyDataProps { src, .. } => {
                self.heap_may_reach(sites, *src, inst)
            }
            Op::GetUnmappedArgs | Op::CopyRestArgs { .. } => has_res && sites.contains(inst),
            _ => false,
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "borrows pre-fetched instruction and sparse index context"
    )]
    fn is_heap_call_direct_observer_with_flags(
        &self,
        module: &Module,
        func: FuncId,
        inst: InstId,
        call_inst: &abcd_ir::Inst,
        flags: u8,
        sites: HeapKey,
        tf: &TaintFact,
    ) -> bool {
        if flags == 0 {
            return false;
        }
        let Op::Call {
            callee, this, args, ..
        } = &call_inst.op
        else {
            return false;
        };

        if (flags & CALL_SPREAD) != 0
            && args
                .first()
                .is_some_and(|&arr| self.heap_may_reach(sites, arr, inst))
        {
            return true;
        }

        if (flags & CALL_ARKUI) != 0
            && self.is_arkui_call_relevant_for_heap(module, func, inst, call_inst.result, sites, tf)
        {
            return true;
        }

        if let Some(site) = sites.site()
            && (flags & (CALL_SUMMARY | CALL_GAP | CALL_SINK | CALL_VARIADIC)) != 0
        {
            if (flags & CALL_SINK) != 0 {
                let base = call_base_value(module, call_inst);
                if self.operand_matches_fact(*callee, tf, inst)
                    || this.is_some_and(|t| self.operand_matches_fact(t, tf, inst))
                    || base.is_some_and(|b| {
                        self.operand_matches_fact(b, tf, inst)
                            || self.summary_container_reaches(
                                site,
                                b,
                                inst,
                                (flags & CALL_GAP) != 0,
                            )
                    })
                    || args.iter().any(|&a| self.operand_matches_fact(a, tf, inst))
                {
                    return true;
                }
            } else if (flags & (CALL_SUMMARY | CALL_GAP)) != 0 {
                let cls = self
                    .site_class
                    .borrow()
                    .get(&inst)
                    .cloned()
                    .or_else(|| self.peek_site_class.borrow().get(&inst).cloned())
                    .unwrap_or_else(|| {
                        let c = self.compute_class(inst, true).0;
                        self.peek_site_class.borrow_mut().insert(inst, c.clone());
                        c
                    });
                if let SiteClass::Summary { name, .. } = cls
                    && let Some(sum) = self.registry.peek(&name, args.len())
                {
                    use crate::summary::Endpoint;
                    let uses_base = sum
                        .flows
                        .iter()
                        .any(|fl| matches!(fl.from, Endpoint::Base | Endpoint::Field(_)))
                        || sum
                            .clears
                            .iter()
                            .any(|ep| matches!(ep, Endpoint::Base | Endpoint::Field(_)))
                        || sum.callback.as_ref().is_some_and(|cb| {
                            cb.enter
                                .iter()
                                .any(|fl| matches!(fl.from, Endpoint::Base | Endpoint::Field(_)))
                        });
                    if uses_base {
                        let base = call_base_value(module, call_inst);
                        if this.is_some_and(|t| self.operand_matches_fact(t, tf, inst))
                            || base.is_some_and(|b| {
                                self.operand_matches_fact(b, tf, inst)
                                    || self.summary_container_reaches(
                                        site,
                                        b,
                                        inst,
                                        (flags & CALL_GAP) != 0,
                                    )
                            })
                        {
                            return true;
                        }
                    }
                    for (idx, &a) in args.iter().enumerate() {
                        let u = idx as u16;
                        let uses_arg = (flags & CALL_VARIADIC) != 0
                            || sum.flows.iter().any(|fl| {
                                matches!(fl.from, Endpoint::Param(p) if p == u)
                                    || matches!(fl.from, Endpoint::AnyParamFrom(s) if s <= u)
                            })
                            || sum.clears.iter().any(|ep| {
                                matches!(ep, Endpoint::Param(p) if *p == u)
                                    || matches!(ep, Endpoint::AnyParamFrom(s) if *s <= u)
                            })
                            || sum.callback.as_ref().is_some_and(|cb| {
                                cb.enter.iter().any(|fl| {
                                    matches!(fl.from, Endpoint::Param(p) if p == u)
                                        || matches!(fl.from, Endpoint::AnyParamFrom(s) if s <= u)
                                })
                            });
                        if uses_arg && self.operand_matches_fact(a, tf, inst) {
                            return true;
                        }
                    }
                }
            } else if args.iter().any(|&a| self.operand_matches_fact(a, tf, inst)) {
                return true;
            }
        }

        false
    }

    fn is_heap_call_direct_observer(
        &self,
        module: &Module,
        func: FuncId,
        inst: InstId,
        call_inst: &abcd_ir::Inst,
        sites: HeapKey,
        tf: &TaintFact,
    ) -> bool {
        let flags = {
            let b = self.func_sparse_index.borrow();
            let Some(Some(fidx)) = b.get(func.index()) else {
                return true;
            };
            fidx.call_info.get(&inst).map_or(0, |info| info.flags)
        };
        self.is_heap_call_direct_observer_with_flags(
            module, func, inst, call_inst, flags, sites, tf,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "borrows pre-fetched instruction and sparse index context"
    )]
    fn is_heap_call_sparse_relevant(
        &self,
        module: &Module,
        func: FuncId,
        inst: InstId,
        call_inst: &abcd_ir::Inst,
        sites: HeapKey,
        fact_id: FactId,
        tf: &TaintFact,
    ) -> bool {
        let (flags, cals_buf) = {
            let b = self.func_sparse_index.borrow();
            let Some(Some(fidx)) = b.get(func.index()) else {
                return true;
            };
            fidx.call_flags_and_callees(inst)
        };
        if flags == 0 && cals_buf.as_slice().is_empty() {
            return false;
        }
        if self.is_heap_call_direct_observer_with_flags(
            module, func, inst, call_inst, flags, sites, tf,
        ) {
            return true;
        }
        cals_buf
            .as_slice()
            .iter()
            .any(|&c| self.allow_state_into_callee_id(inst, c, fact_id, tf))
    }

    fn is_arkui_call_relevant_for_heap(
        &self,
        module: &Module,
        func: FuncId,
        call: InstId,
        result: Option<ValueId>,
        sites: HeapKey,
        tf: &TaintFact,
    ) -> bool {
        if let Some(dw) = self.arkui.declare_watch_at(call) {
            return (!tf.fields.is_empty() && self.heap_may_reach(sites, dw.recv_this, call))
                || self.operand_matches_fact(dw.prop_arg, tf, call);
        }
        if self.arkui.render_closure_at(call).is_some()
            || self.arkui.is_animate_to_call(call)
            || self.arkui.lazy_pop_at(call).is_some()
        {
            return false;
        }
        if let Some(fe) = self.arkui.foreach_update_at(call) {
            return (self.cut_first(&tf.fields, FieldKey::AnyIndex).is_some()
                && self.heap_may_reach(sites, fe.arr, call))
                || sites
                    .site()
                    .is_some_and(|s| self.summary_container_reaches(s, fe.arr, call, true));
        }
        if let Some(lf_create) = self.arkui.lazy_create_at(call) {
            return !lf_create.unpaired_gen_funcs.is_empty()
                && (sites.intersects(&lf_create.get_data_ret_sites)
                    || (lf_create.get_data_funcs.is_empty()
                        && self.operand_matches_fact(lf_create.data_source, tf, call)));
        }
        if let Some(own_this) = self.arkui.sdk_super_ctor_this(call)
            && result.is_some()
            && self.operand_matches_fact(own_this, tf, call)
        {
            return true;
        }
        if let Some(init_obj) = self.arkui.local_storage_new_init_at(call)
            && self.operand_matches_fact(init_obj, tf, call)
        {
            return true;
        }
        if let Some(h_sites) = self.arkui.handle_get_sites_at(call)
            && result.is_some()
            && h_sites.iter().any(|&hs| {
                sites.contains(hs)
                    || self
                        .arkui
                        .storage_handle_info(hs)
                        .is_some_and(|i| self.channel_fact_matches(i.channel_sym, tf))
            })
        {
            return true;
        }
        if let Some((_, val_v)) = self.arkui.handle_set_call(call)
            && self.operand_matches_fact(val_v, tf, call)
        {
            return true;
        }
        if let Some(init_v) = self
            .arkui
            .wrapper_init_arg(call)
            .or_else(|| self.arkui.get_raw_object_calls.get(&call).copied())
            .or_else(|| self.arkui.wrapper_get_calls.get(&call).copied())
            && result.is_some()
            && self.operand_matches_fact(init_v, tf, call)
        {
            return true;
        }
        if let Some(&rsym) = self.arkui.channel_read_calls.get(&call)
            && result.is_some()
            && self.channel_fact_matches(rsym, tf)
        {
            return true;
        }
        if let Some(&recv_w) = self.arkui.wrapper_get_calls.get(&call)
            && result.is_some()
        {
            if self
                .arkui
                .readable_wrapper_vals
                .get(&recv_w)
                .is_some_and(|syms| syms.iter().any(|&s| self.channel_fact_matches(s, tf)))
            {
                return true;
            }
            if let Some(ValueDef::Inst(liid)) = module.value(recv_w).map(|v| v.def)
                && let Some(Op::LoadProp { name, .. }) = module.inst(liid).map(|i| &i.op)
            {
                let (func_cid, func_csite) = {
                    let b = self.func_sparse_index.borrow();
                    match b.get(func.index()).and_then(Option::as_deref) {
                        Some(fidx) => (fidx.func_cid, fidx.func_csite),
                        None => return true,
                    }
                };
                if self
                    .arkui
                    .readable_channel_props
                    .get(&(func_cid, func_csite, *name))
                    .is_some_and(|syms| syms.iter().any(|&s| self.channel_fact_matches(s, tf)))
                {
                    return true;
                }
            }
        }
        if let Some(writes) = self.arkui.channel_write_calls.get(&call) {
            for &(csym, val_v) in writes {
                if self.operand_matches_fact(val_v, tf, call) {
                    return true;
                }
                if is_provide_sym(csym) {
                    let pv = peel_movs_fast(module, val_v);
                    if let Some(ValueDef::Inst(liid)) = module.value(pv).map(|v| v.def)
                        && let Some(Op::LoadProp { object, .. }) = module.inst(liid).map(|i| &i.op)
                        && self.heap_may_reach(sites, *object, call)
                    {
                        return true;
                    }
                }
            }
        }
        if let Some((_, val_v)) = self.arkui.wrapper_set_call(call)
            && self.operand_matches_fact(val_v, tf, call)
        {
            return true;
        }
        if let Some(ps) = self.arkui.param_sync_call(call)
            && self.operand_matches_fact(ps.val, tf, call)
        {
            return true;
        }
        false
    }

    fn is_local_sparse_relevant(
        &self,
        module: &Module,
        func: FuncId,
        inst: InstId,
        curr_inst: &abcd_ir::Inst,
        v: ValueId,
        _tf: &TaintFact,
    ) -> bool {
        if v == UNCAUGHT_EXCEPTION_VALUE || (v.raw() & 0xFFFF_0000) == LAZY_BRIDGE_VAL_TAG {
            return true;
        }
        {
            let b = self.func_sparse_index.borrow();
            let Some(Some(fidx)) = b.get(func.index()) else {
                return true;
            };
            if fidx.is_phi_feeder(v, inst) {
                return true;
            }
        }
        if curr_inst.op.has_operand(v) {
            return true;
        }
        match &curr_inst.op {
            Op::Call {
                callee,
                this,
                args,
                kind,
            } => {
                let pv = peel_movs_fast(module, v);
                if peel_movs_fast(module, *callee) == pv
                    || this.is_some_and(|t| peel_movs_fast(module, t) == pv)
                    || call_base_value(module, curr_inst)
                        .is_some_and(|b| b == v || peel_movs_fast(module, b) == pv)
                    || args.iter().any(|&a| peel_movs_fast(module, a) == pv)
                {
                    return true;
                }
                if *kind == CallKind::SuperForwardAllArgs
                    && module.func(func).is_some_and(|fd| fd.params.contains(&v))
                {
                    return true;
                }
                self.arkui.is_modeled_arkui_call(inst)
            }
            Op::LoadProp { object: obj, .. } => {
                !self.is_immutable_builtin_numeric_load(inst)
                    && self.local_alias_evidence(v, *obj, inst)
            }
            Op::LoadPropIdx { object: obj, .. }
            | Op::LoadPropDyn { object: obj, .. }
            | Op::LoadPrivate { obj, .. }
            | Op::LoadSuper {
                this_value: obj, ..
            }
            | Op::ArraySpread { src: obj, .. }
            | Op::CopyDataProps { src: obj, .. }
            | Op::CreateObjectWithExcludedKeys { obj, .. } => {
                self.local_alias_evidence(v, *obj, inst)
            }
            Op::StoreProp { value, .. }
            | Op::StoreOwnPropName { value, .. }
            | Op::StorePropIdx { value, .. }
            | Op::StoreOwnPropIdx { value, .. }
            | Op::StorePropDyn { value, .. }
            | Op::StoreOwnPropDyn { value, .. }
            | Op::StoreGlobal { value, .. }
            | Op::StoreGlobalRecord { value, .. }
            | Op::TryStoreGlobal { value, .. }
            | Op::StoreModuleVar { value, .. }
            | Op::PutLexVar { value, .. }
            | Op::Throw { value } => peel_movs_fast(module, v) == peel_movs_fast(module, *value),
            Op::GetUnmappedArgs | Op::CopyRestArgs { .. } => {
                curr_inst.result.is_some()
                    && module.func(func).is_some_and(|fd| fd.params.contains(&v))
            }
            Op::ResumeGenerator { .. } => {
                curr_inst.result.is_some()
                    && (self.coroutine_idx.awaited_values(inst).contains(&v)
                        || (self.coroutine_idx.is_pairing_incomplete(inst)
                            && self.incomplete_coro_suspend_vals(func).contains(&v)))
            }
            _ => false,
        }
    }

    /// Post-solve reconciliation of `Op::Call` sites skipped by Sparse IFDS (`#99`):
    /// keeps [`Self::is_sparse_relevant_impl`] 100% pure during `SparseJumpCache`
    /// queries while preserving exact `summaries_applied`, `summary_hits`,
    /// `summary_misses`, and fallback-ladder `stats` for calls bypassed by
    /// surviving non-zero taint facts.
    pub(crate) fn reconcile_sparse_skipped_calls(
        &self,
        module: &Module,
        result: &IfdsResult<Fact>,
    ) {
        if !self.sparse_enabled_impl() {
            return;
        }
        let zero = Fact::Zero;
        let zero_id = result.id_of_fact(&zero);
        let n_funcs = module.functions.len();
        let mut nz_funcs = FuncBitSet::new(n_funcs);

        for &(target_node, d2) in result.reached_node_facts() {
            if Some(d2) == zero_id {
                continue;
            }
            if matches!(
                result.fact_by_id(d2),
                Some(Fact::Taint(tf)) if tf.local_base() == Some(UNCAUGHT_EXCEPTION_VALUE)
            ) {
                continue;
            }
            if let Some(inst) = module.inst(target_node)
                && let Some(fid) = self.links.func_of_block(inst.block)
                && Some(fid) != self.harness.fid
            {
                let _ = nz_funcs.set(fid.index());
            }
        }
        for &(d2, origin) in result.global_origins() {
            if Some(d2) == zero_id {
                continue;
            }
            if let Some(inst) = module.inst(origin.publisher)
                && let Some(fid) = self.links.func_of_block(inst.block)
                && Some(fid) != self.harness.fid
            {
                let _ = nz_funcs.set(fid.index());
            }
        }
        if nz_funcs.is_empty() {
            return;
        }

        let gap_graph = GapCallGraph::new(self.callgraph, &self.gap_edges);
        let mut cand_funcs = FuncBitSet::new(n_funcs);
        let mut callee_funcs = FuncBitSet::new(n_funcs);
        let mut uncounted_by_func: DetHashMap<FuncId, Vec<InstId>> = DetHashMap::default();
        for fi in 0..n_funcs {
            if !nz_funcs.get(fi) {
                continue;
            }
            let fid = FuncId::new(fi as u32);
            let Some(fd) = module.func(fid) else {
                continue;
            };
            let mut ucalls: Vec<InstId> = Vec::new();
            let mut ccalls: Vec<InstId> = Vec::new();
            for &b in &fd.blocks {
                let Some(bb) = module.block(b) else {
                    continue;
                };
                for &iid in &bb.insts {
                    let Some(inst) = module.inst(iid) else {
                        continue;
                    };
                    if matches!(inst.op, Op::Call { .. }) {
                        let is_counted = self.counted.borrow().contains(&iid);
                        if is_counted {
                            ccalls.push(iid);
                        }
                        let needs_reconcile = !is_counted
                            || (self.gap_call_sites.contains(&iid)
                                && !self.applied_seen.borrow().contains(&iid));
                        if needs_reconcile && self.call_has_ret_site(module, inst) {
                            ucalls.push(iid);
                        }
                    }
                }
            }
            if !ucalls.is_empty() {
                let _ = cand_funcs.set(fi);
                uncounted_by_func.insert(fid, ucalls);
                for c in ccalls {
                    for &callee in gap_graph.callees_of_call_at(c) {
                        let _ = callee_funcs.set(callee.index());
                    }
                }
            }
        }
        if uncounted_by_func.is_empty() {
            return;
        }

        let mut facts_by_func: DetHashMap<FuncId, Vec<(InstId, u32)>> = DetHashMap::default();
        let mut d2_at_inst: DetHashMap<InstId, Vec<u32>> = DetHashMap::default();
        for &(target_node, d2) in result.reached_node_facts() {
            let Some(inst) = module.inst(target_node) else {
                continue;
            };
            let Some(fid) = self.links.func_of_block(inst.block) else {
                continue;
            };
            let in_cand = cand_funcs.get(fid.index());
            let in_callee_exit = callee_funcs.get(fid.index())
                && Some(d2) != zero_id
                && matches!(
                    inst.op,
                    Op::Return { .. } | Op::Throw { .. } | Op::Call { .. }
                );
            if in_cand || in_callee_exit {
                d2_at_inst.entry(target_node).or_default().push(d2);
            }
            if in_cand && Some(d2) != zero_id {
                facts_by_func
                    .entry(fid)
                    .or_default()
                    .push((target_node, d2));
            }
        }
        for &(d2, origin) in result.global_origins() {
            if Some(d2) == zero_id {
                continue;
            }
            let Some(inst) = module.inst(origin.publisher) else {
                continue;
            };
            let Some(fid) = self.links.func_of_block(inst.block) else {
                continue;
            };
            if cand_funcs.get(fid.index()) {
                let d_list = d2_at_inst.entry(origin.publisher).or_default();
                if !d_list.contains(&d2) {
                    d_list.push(d2);
                }
                facts_by_func
                    .entry(fid)
                    .or_default()
                    .push((origin.publisher, d2));
            }
        }

        let mut replay_buf: Vec<Fact> = Vec::new();

        for fi in 0..n_funcs {
            if !cand_funcs.get(fi) {
                continue;
            }
            let fid = FuncId::new(fi as u32);
            let Some(mut rem_calls) = uncounted_by_func.remove(&fid) else {
                continue;
            };
            let Some(f_facts) = facts_by_func.get(&fid) else {
                continue;
            };
            let Some(cfg) = self.build_local_func_bypass_cfg(module, fid) else {
                continue;
            };
            let Some(sp) = cfg.sp else {
                continue;
            };

            // Fast path: any `CLASS_EXITS_ONLY` state fact entering at `sp` traverses
            // every instruction reachable from `sp` in `cfg` without kills.
            let has_exits_only_at_sp = f_facts.iter().any(|&(node, d2)| {
                node == sp
                    && result.fact_by_id(d2).is_some_and(|f| {
                        self.sparse_fact_class_impl(module, fid, FactId(d2), f)
                            == Some(CLASS_EXITS_ONLY)
                    })
            });
            if has_exits_only_at_sp {
                let reached = cfg.forward_bfs_from(&[sp], None);
                for &c in &reached {
                    if rem_calls.contains(&c)
                        && let Some(c_inst) = module.inst(c)
                    {
                        self.record_skipped_call_classification(module, c, c_inst);
                    }
                }
                rem_calls.retain(|c| !reached.contains(c));
                if rem_calls.is_empty() {
                    continue;
                }
            }

            let mut seen_facts: DetHashSet<u32> = DetHashSet::default();
            for &(_, d_out) in f_facts {
                if rem_calls.is_empty() || !seen_facts.insert(d_out) {
                    continue;
                }
                let Some(fact_out) = result.fact_by_id(d_out) else {
                    continue;
                };
                if matches!(
                    fact_out,
                    Fact::Taint(tf) if tf.local_base() == Some(UNCAUGHT_EXCEPTION_VALUE)
                ) {
                    continue;
                }

                // Monotone `GlobalLane` state facts bypass intraprocedural CFG vertices:
                // if published in `fid`, reconcile forward from the publisher's successors;
                // if seeded at a reader in `fid` from an external publisher, reconcile from `sp`.
                if let Some(origin) = result.global_fact_origin(d_out) {
                    let pub_fid = module
                        .inst(origin.publisher)
                        .and_then(|i| self.links.func_of_block(i.block));
                    if pub_fid != Some(fid) {
                        continue;
                    }
                    let starts: Vec<InstId> = if origin.is_initial_seed {
                        vec![sp]
                    } else {
                        let succs = cfg
                            .succs
                            .get(&origin.publisher)
                            .map_or(&[][..], Vec::as_slice);
                        let pub_reach = cfg.forward_bfs_from(succs, None);
                        let has_outside_reader = f_facts.iter().any(|&(node, d2)| {
                            d2 == d_out && node != origin.publisher && !pub_reach.contains(&node)
                        });
                        if has_outside_reader {
                            vec![sp]
                        } else {
                            succs.to_vec()
                        }
                    };
                    if !starts.is_empty() {
                        let reached = cfg.forward_bfs_from(&starts, None);
                        for &c in &reached {
                            if rem_calls.contains(&c)
                                && let Some(c_inst) = module.inst(c)
                            {
                                self.record_skipped_call_classification(module, c, c_inst);
                            }
                        }
                        rem_calls.retain(|c| !reached.contains(c));
                    }
                    continue;
                }

                // 1. Collect all destinations `dst` in `fid` holding `d_out` and walk
                //    backward strictly through `!is_sparse_relevant(*, fact_out)` nodes.
                let mut dst_set: DetHashSet<InstId> = DetHashSet::default();
                let mut irrel_cone: DetHashSet<InstId> = DetHashSet::default();
                let mut back_q: VecDeque<InstId> = VecDeque::new();
                let out_local = match fact_out {
                    Fact::Taint(tf) if tf.local_base() != Some(UNCAUGHT_EXCEPTION_VALUE) => {
                        tf.local_base()
                    }
                    _ => None,
                };
                for &(node, d2) in f_facts {
                    if d2 == d_out && dst_set.insert(node) {
                        back_q.push_back(node);
                    }
                }
                while let Some(v) = back_q.pop_front() {
                    for &p in cfg.preds_of(v) {
                        if out_local.is_some() && module.inst(p).and_then(|i| i.result) == out_local
                        {
                            continue;
                        }
                        if !irrel_cone.contains(&p)
                            && !self.is_sparse_relevant_impl(
                                module,
                                fid,
                                p,
                                FactId(d_out),
                                fact_out,
                            )
                        {
                            irrel_cone.insert(p);
                            back_q.push_back(p);
                        }
                    }
                }

                // Skip immediately with zero flow-function evaluations if no uncounted
                // call lies inside `irrel_cone`.
                if !rem_calls.iter().any(|c| irrel_cone.contains(c)) {
                    continue;
                }

                // 2. Confirm actual origins feeding `irrel_cone ∪ dst_set`.
                let mut origins: Vec<InstId> = Vec::new();
                if irrel_cone.contains(&sp)
                    && d2_at_inst.get(&sp).is_some_and(|ds| ds.contains(&d_out))
                {
                    origins.push(sp);
                }
                let allow_zero_mint = self.direct_zero_sources.get(fid.index());
                let mut cand_nodes: Vec<InstId> =
                    irrel_cone.iter().chain(dst_set.iter()).copied().collect();
                cand_nodes.sort_unstable();
                cand_nodes.dedup();

                for v in cand_nodes {
                    if origins.contains(&v) {
                        continue;
                    }
                    let mut confirmed = false;
                    for &p in cfg.preds_of(v) {
                        let p_is_call =
                            matches!(module.inst(p).map(|i| &i.op), Some(Op::Call { .. }));
                        let p_d2s = d2_at_inst.get(&p).map_or(&[][..], Vec::as_slice);
                        // If `p` is an uncounted skipped call, `p`'s `call_to_return_flow` only
                        // passed facts through (handled by forward BFS inside `irrel_cone`);
                        // still check `return_flow` below in case `p` defined a local via Phase-2
                        // unbalanced return.
                        if !p_is_call || self.counted.borrow().contains(&p) {
                            for &d_in in p_d2s {
                                if Some(d_in) == zero_id && !allow_zero_mint {
                                    continue;
                                }
                                if d_in == d_out && irrel_cone.contains(&p) && p != sp {
                                    continue;
                                }
                                let Some(f_in) = result.fact_by_id(d_in) else {
                                    continue;
                                };
                                replay_buf.clear();
                                if p_is_call {
                                    self.call_to_return_flow(module, p, v, f_in, &mut replay_buf);
                                } else {
                                    self.normal_flow(module, p, v, f_in, &mut replay_buf);
                                }
                                if replay_buf.contains(fact_out) {
                                    confirmed = true;
                                    break;
                                }
                            }
                        }
                        if confirmed {
                            break;
                        }
                        if p_is_call {
                            for &callee in gap_graph.callees_of_call_at(p) {
                                let Some(cfd) = module.func(callee) else {
                                    continue;
                                };
                                for &cb in &cfd.blocks {
                                    let Some(cbb) = module.block(cb) else {
                                        continue;
                                    };
                                    for &ciid in &cbb.insts {
                                        let Some(cinst) = module.inst(ciid) else {
                                            continue;
                                        };
                                        if !matches!(
                                            cinst.op,
                                            Op::Return { .. } | Op::Throw { .. } | Op::Call { .. }
                                        ) {
                                            continue;
                                        }
                                        for &d_exit in
                                            d2_at_inst.get(&ciid).map_or(&[][..], Vec::as_slice)
                                        {
                                            if Some(d_exit) == zero_id {
                                                continue;
                                            }
                                            let mut call_has_src = false;
                                            result.for_each_anchor_at(ciid, d_exit, |e_src| {
                                                if !call_has_src
                                                    && (Some(e_src) == zero_id
                                                        || p_d2s.contains(&e_src))
                                                {
                                                    call_has_src = true;
                                                }
                                            });
                                            if !call_has_src {
                                                continue;
                                            }
                                            let Some(f_exit) = result.fact_by_id(d_exit) else {
                                                continue;
                                            };
                                            replay_buf.clear();
                                            self.return_flow(
                                                module,
                                                Some(p),
                                                callee,
                                                ciid,
                                                Some(v),
                                                f_exit,
                                                &mut replay_buf,
                                            );
                                            if replay_buf.contains(fact_out) {
                                                confirmed = true;
                                                break;
                                            }
                                        }
                                        if confirmed {
                                            break;
                                        }
                                    }
                                    if confirmed {
                                        break;
                                    }
                                }
                                if confirmed {
                                    break;
                                }
                            }
                        }
                        if confirmed {
                            break;
                        }
                    }
                    if confirmed && irrel_cone.contains(&v) {
                        origins.push(v);
                    }
                }

                if origins.is_empty() {
                    continue;
                }
                let reached = cfg.forward_bfs_from(&origins, Some(&irrel_cone));
                for &c in &reached {
                    if rem_calls.contains(&c)
                        && let Some(c_inst) = module.inst(c)
                    {
                        self.record_skipped_call_classification(module, c, c_inst);
                    }
                }
                rem_calls.retain(|c| !reached.contains(c));
            }
        }
    }

    #[inline]
    fn call_has_ret_site(&self, module: &Module, call_inst: &abcd_ir::Inst) -> bool {
        let Some(bb) = module.block(call_inst.block) else {
            return false;
        };
        let is_last = bb.insts.last().is_some_and(|&last| {
            module
                .inst(last)
                .is_some_and(|li| std::ptr::eq(li, call_inst))
        });
        !is_last
            || !block_succs(module, call_inst.block).is_empty()
            || self.protected_blocks.get(call_inst.block.index())
    }

    fn record_skipped_call_classification(
        &self,
        module: &Module,
        call: InstId,
        call_inst: &abcd_ir::Inst,
    ) {
        if !self.call_has_ret_site(module, call_inst) {
            return;
        }
        if let SiteClass::Summary { name, .. } = self.classify(call)
            && let Op::Call { args, .. } = &call_inst.op
            && self.registry.lookup(&name, args.len()).is_some()
            && self.applied_seen.borrow_mut().insert(call)
        {
            self.applied.borrow_mut().push((call, name.to_string()));
        }
    }

    fn build_local_func_bypass_cfg(
        &self,
        module: &Module,
        fid: FuncId,
    ) -> Option<LocalFuncBypassCfg> {
        let fd = module.func(fid)?;
        let sp = fd
            .blocks
            .first()
            .and_then(|&b| module.block(b))
            .and_then(|bb| bb.insts.first().copied());
        let mut handler_firsts_by_block: HashMap<BlockId, Vec<InstId>> = HashMap::new();
        for tr in &fd.try_regions {
            for ch in &tr.catches {
                let Some(h_first) = module
                    .block(ch.handler)
                    .and_then(|hb| hb.insts.first().copied())
                else {
                    continue;
                };
                for &tb in &tr.protected {
                    let list = handler_firsts_by_block.entry(tb).or_default();
                    if !list.contains(&h_first) {
                        list.push(h_first);
                    }
                }
            }
        }
        let mut succs: DetHashMap<InstId, Vec<InstId>> = DetHashMap::default();
        let mut preds: DetHashMap<InstId, Vec<InstId>> = DetHashMap::default();
        let mut add_edge = |u: InstId, v: InstId| {
            let s = succs.entry(u).or_default();
            if !s.contains(&v) {
                s.push(v);
            }
            let p = preds.entry(v).or_default();
            if !p.contains(&u) {
                p.push(u);
            }
        };

        for &b in &fd.blocks {
            let Some(bb) = module.block(b) else {
                continue;
            };
            let h_entries = handler_firsts_by_block
                .get(&b)
                .map_or(&[][..], Vec::as_slice);
            let b_catch_all = self.catch_all_blocks.get(b.index());
            for (idx, &iid) in bb.insts.iter().enumerate() {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                if matches!(inst.op, Op::Return { .. })
                    || (matches!(inst.op, Op::Throw { .. }) && !b_catch_all)
                {
                    continue;
                }
                if !matches!(inst.op, Op::Throw { .. }) {
                    if let Some(&next_iid) = bb.insts.get(idx + 1) {
                        add_edge(iid, next_iid);
                    } else {
                        for sb in block_succs(module, b) {
                            if let Some(s_first) =
                                module.block(sb).and_then(|sbb| sbb.insts.first().copied())
                            {
                                add_edge(iid, s_first);
                            }
                        }
                    }
                }
                if !h_entries.is_empty() && inst.op.effects_in(module).may_throw {
                    for &hf in h_entries {
                        add_edge(iid, hf);
                    }
                }
            }
        }

        Some(LocalFuncBypassCfg { sp, succs, preds })
    }
}

struct LocalFuncBypassCfg {
    sp: Option<InstId>,
    succs: DetHashMap<InstId, Vec<InstId>>,
    preds: DetHashMap<InstId, Vec<InstId>>,
}

impl LocalFuncBypassCfg {
    #[inline]
    fn preds_of(&self, v: InstId) -> &[InstId] {
        self.preds.get(&v).map_or(&[], Vec::as_slice)
    }

    fn forward_bfs_from(
        &self,
        starts: &[InstId],
        allowed: Option<&DetHashSet<InstId>>,
    ) -> Vec<InstId> {
        let mut visited: DetHashSet<InstId> = DetHashSet::default();
        let mut q: VecDeque<InstId> = VecDeque::new();
        let mut order: Vec<InstId> = Vec::new();
        for &s in starts {
            if allowed.is_none_or(|a| a.contains(&s)) && visited.insert(s) {
                q.push_back(s);
            }
        }
        while let Some(u) = q.pop_front() {
            order.push(u);
            if let Some(s_list) = self.succs.get(&u) {
                for &nx in s_list {
                    if allowed.is_none_or(|a| a.contains(&nx)) && visited.insert(nx) {
                        q.push_back(nx);
                    }
                }
            }
        }
        order
    }
}
