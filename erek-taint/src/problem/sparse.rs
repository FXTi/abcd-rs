//! Lazy per-function sparse relevance index, partitioned CTR identity subsumption,
//! and intraprocedural `SparseDroid` (`ASE'19` Theorem 1) predicates for [`TaintProblem`] (`#99`).

use std::collections::{HashMap, VecDeque};

use erek_analysis::control::block_succs;
use erek_analysis::dataflow::heap::FieldKey;
use erek_analysis::dataflow::ifds::{CallGraphOracle, FactId, GlobalOrigin, IfdsResult};
use erek_ir::op::SuperKey;
use erek_ir::{
    BlockId, CallKind, ClassId, EdgeKind, FuncId, InstId, Module, Op, Sym, ValueDef, ValueId,
};

use crate::fact::{Fact, HeapKey, TaintBase, TaintFact, UNCAUGHT_EXCEPTION_VALUE};
use crate::names::{call_base_value, peel_movs_fast, resolve_namespace_classes_cached};
use crate::reactive::{
    LAZY_BRIDGE_VAL_TAG, is_context_sym, is_domain_0_sym, is_domain_1_sym, matches_channel_sym,
};

use super::indexes::is_global_object;
use super::lex_env::{
    LEX_ENV_WILDCARD_ID, is_synthetic_slot_sym, lex_slot_sym, normalize_lex_env_id,
};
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
const TAG_LOCAL_KILLABLE: u64 = 0x60 << 56;
const TAG_LOCAL_PARAM_FIELD: u64 = 0x61 << 56;

pub(super) const CALL_SPREAD: u8 = 1 << 0;
pub(super) const CALL_REACTIVE: u8 = 1 << 1;
pub(super) const CALL_SUMMARY: u8 = 1 << 2;
pub(super) const CALL_GAP: u8 = 1 << 3;
pub(super) const CALL_SINK: u8 = 1 << 4;
pub(super) const CALL_VARIADIC: u8 = 1 << 5;
pub(super) const CALL_SOURCE_CB: u8 = 1 << 6;

pub(super) const REACTIVE_DECLARE_WATCH: u16 = 1 << 0;
pub(super) const REACTIVE_FOREACH_UPDATE: u16 = 1 << 1;
pub(super) const REACTIVE_LAZY_CREATE: u16 = 1 << 2;
pub(super) const REACTIVE_SDK_SUPER_CTOR: u16 = 1 << 3;
pub(super) const REACTIVE_HANDLE_NEW_INIT: u16 = 1 << 4;
pub(super) const REACTIVE_HANDLE_GET: u16 = 1 << 5;
pub(super) const REACTIVE_HANDLE_SET: u16 = 1 << 6;
pub(super) const REACTIVE_WRAPPER_INIT_OR_RAW_OR_GET: u16 = 1 << 7;
pub(super) const REACTIVE_CHANNEL_READ: u16 = 1 << 8;
pub(super) const REACTIVE_WRAPPER_GET: u16 = 1 << 9;
pub(super) const REACTIVE_CHANNEL_WRITE: u16 = 1 << 10;
pub(super) const REACTIVE_WRAPPER_SET: u16 = 1 << 11;
pub(super) const REACTIVE_PARAM_SYNC: u16 = 1 << 12;

const INLINE_CALLEES_CAP: usize = 8;

/// Precomputed direct-observer operand mask for `Op::Call` (`#99`), eliminating
/// query-time `SiteClass` / `SummaryRegistry::peek` `HashMap` lookups and pruning
/// non-summary/non-sink `CALL_GAP` calls from `SiteObserverPostings`.
#[derive(Clone, Copy)]
pub(super) struct CallDirectObsSpec {
    pub(super) param_mask: u64,
    pub(super) any_param_from: u16,
    pub(super) has_direct_call_obs: bool,
    pub(super) check_callee: bool,
    pub(super) check_base: bool,
    pub(super) check_base_container_may: bool,
}

impl CallDirectObsSpec {
    pub(super) const NONE: Self = Self {
        param_mask: 0,
        any_param_from: u16::MAX,
        has_direct_call_obs: false,
        check_callee: false,
        check_base: false,
        check_base_container_may: false,
    };

    #[inline]
    pub(super) fn uses_arg(&self, idx: usize) -> bool {
        (idx < 64 && ((self.param_mask >> idx) & 1) != 0) || idx >= usize::from(self.any_param_from)
    }

    #[inline]
    pub(super) fn uses_any_arg(&self, args_len: usize) -> bool {
        (args_len > 0 && usize::from(self.any_param_from) < args_len)
            || (self.param_mask != 0
                && (args_len >= 64 || (self.param_mask & ((1u64 << args_len) - 1)) != 0))
    }
}

pub(super) struct CallSparseInfo {
    pub(super) flags: u8,
    pub(super) reactive_mask: u16,
    pub(super) direct_obs: CallDirectObsSpec,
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
    pub(super) reactive_channel_insts: Box<[(InstId, Sym)]>,
    has_context_channel_inst: bool,
    has_domain_0_channel_inst: bool,
    has_domain_1_channel_inst: bool,
    pub(super) modvar_by_slot: DetHashMap<(ClassId, u32), Box<[InstId]>>,
    pub(super) lexvar_by_slot: DetHashMap<u16, Box<[InstId]>>,
    pub(super) call_info: DetHashMap<InstId, CallSparseInfo>,
    all_solver_callees: Box<[FuncId]>,
    has_heap_non_call_op: bool,
    has_heap_call_op: bool,
    succ_base_iid: u32,
    succ_inst_ids: Box<[u32]>,
    succ_offsets: Box<[u32]>,
    succ_targets: Box<[InstId]>,
}

impl FuncSparseIndex {
    #[inline]
    fn succs_of(&self, inst: InstId) -> &[InstId] {
        if self.succ_offsets.len() <= 1 {
            return &[];
        }
        let slot = if self.succ_inst_ids.is_empty() {
            let Some(off) = inst.raw().checked_sub(self.succ_base_iid) else {
                return &[];
            };
            let off = off as usize;
            if off + 1 >= self.succ_offsets.len() {
                return &[];
            }
            off
        } else {
            let Ok(idx) = self.succ_inst_ids.binary_search(&inst.raw()) else {
                return &[];
            };
            idx
        };
        let start = self.succ_offsets[slot] as usize;
        let end = self.succ_offsets[slot + 1] as usize;
        &self.succ_targets[start..end]
    }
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
        let check_chan = (is_context_sym(sym) && self.has_context_channel_inst)
            || (is_domain_0_sym(sym) && self.has_domain_0_channel_inst)
            || (is_domain_1_sym(sym) && self.has_domain_1_channel_inst);
        check_chan
            && self
                .reactive_channel_insts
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
        let check_chan = (is_context_sym(sym) && self.has_context_channel_inst)
            || (is_domain_0_sym(sym) && self.has_domain_0_channel_inst)
            || (is_domain_1_sym(sym) && self.has_domain_1_channel_inst);
        if !check_chan {
            return false;
        }
        let Ok(mut pos) = self
            .reactive_channel_insts
            .binary_search_by_key(&inst, |&(iid, _)| iid)
        else {
            return false;
        };
        while pos > 0 && self.reactive_channel_insts[pos - 1].0 == inst {
            pos -= 1;
        }
        for &(iid, want) in &self.reactive_channel_insts[pos..] {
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
    fn call_flags_spec_and_callees(&self, call: InstId) -> (u8, u16, CallDirectObsSpec, CalleeBuf) {
        match self.call_info.get(&call) {
            Some(info) => (
                info.flags,
                info.reactive_mask,
                info.direct_obs,
                CalleeBuf::from_slice(&info.callees),
            ),
            None => (0, 0, CallDirectObsSpec::NONE, CalleeBuf::empty()),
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
                reactive_channel_insts: Box::new([]),
                has_context_channel_inst: false,
                has_domain_0_channel_inst: false,
                has_domain_1_channel_inst: false,
                modvar_by_slot: DetHashMap::default(),
                lexvar_by_slot: DetHashMap::default(),
                call_info: DetHashMap::default(),
                all_solver_callees: Box::new([]),
                has_heap_non_call_op: false,
                has_heap_call_op: false,
                succ_base_iid: 0,
                succ_inst_ids: Box::new([]),
                succ_offsets: Box::new([]),
                succ_targets: Box::new([]),
            };
        };

        let n_funcs = module.functions.len();
        let func_cid = self.links.func_class(func).unwrap_or(fd.class_id);
        let func_csite = self.reactive.func_class_site(func);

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
        let mut raw_succ_entries: Vec<(u32, u32, u32)> = Vec::new();
        let mut all_succs: Vec<InstId> = Vec::new();
        let mut succs_buf: Vec<InstId> = Vec::new();
        let mut min_iid = u32::MAX;
        let mut max_iid = 0u32;

        let mut raw_phi_feeders: DetHashMap<ValueId, Vec<InstId>> = DetHashMap::default();
        let mut raw_global_by_sym: DetHashMap<Sym, Vec<InstId>> = DetHashMap::default();
        let mut dyn_global_insts: Vec<InstId> = Vec::new();
        let mut reactive_channel_insts: Vec<(InstId, Sym)> = Vec::new();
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
            let h_entries = handler_firsts_by_block
                .get(&b)
                .map_or(&[][..], Vec::as_slice);
            for (pos, &iid) in bb.insts.iter().enumerate() {
                let Some(inst) = module.inst(iid) else {
                    continue;
                };
                succs_buf.clear();
                if !matches!(inst.op, Op::Return { .. })
                    && (!matches!(inst.op, Op::Throw { .. }) || b_has_catch_all)
                {
                    if !matches!(inst.op, Op::Throw { .. }) {
                        if let Some(&next_iid) = bb.insts.get(pos + 1) {
                            succs_buf.push(next_iid);
                        } else {
                            for sb in block_succs(module, b) {
                                if let Some(s_first) =
                                    module.block(sb).and_then(|sbb| sbb.insts.first().copied())
                                    && !succs_buf.contains(&s_first)
                                {
                                    succs_buf.push(s_first);
                                }
                            }
                        }
                    }
                    if !h_entries.is_empty() && inst.op.effects_in(module).may_throw {
                        for &hf in h_entries {
                            if !succs_buf.contains(&hf) {
                                succs_buf.push(hf);
                            }
                        }
                    }
                }
                let s_start = all_succs.len() as u32;
                all_succs.extend_from_slice(&succs_buf);
                let s_end = all_succs.len() as u32;
                let raw = iid.raw();
                min_iid = min_iid.min(raw);
                max_iid = max_iid.max(raw);
                raw_succ_entries.push((raw, s_start, s_end));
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
                                .reactive
                                .readable_channel_props
                                .get(&(func_cid, func_csite, *name))
                            {
                                for &s in syms {
                                    reactive_channel_insts.push((iid, s));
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
                    Op::Call { args, kind, .. } => {
                        if has_res {
                            if let Some(&rsym) = self.reactive.channel_read_calls.get(&iid) {
                                reactive_channel_insts.push((iid, rsym));
                            }
                            if let Some(h_sites) = self.reactive.handle_get_sites_at(iid) {
                                for &hs in h_sites {
                                    if let Some(info) = self.reactive.channel_handle_info(hs) {
                                        reactive_channel_insts.push((iid, info.channel_sym));
                                    }
                                }
                            }
                            if let Some(&recv_w) = self.reactive.wrapper_get_calls.get(&iid) {
                                if let Some(syms) = self.reactive.readable_wrapper_vals.get(&recv_w)
                                {
                                    for &s in syms {
                                        reactive_channel_insts.push((iid, s));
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
                                    for &s in syms {
                                        reactive_channel_insts.push((iid, s));
                                    }
                                }
                            }
                        }

                        let mut cals: Vec<FuncId> = Vec::new();
                        let is_spec_thin = self.reactive.is_specialized_thin_channel_call(iid);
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
                        if self.reactive.is_modeled_reactive_call(iid) {
                            flags |= CALL_REACTIVE;
                        }
                        let cls = self
                            .site_class
                            .borrow()
                            .get(&iid)
                            .cloned()
                            .or_else(|| self.peek_site_class.borrow().get(&iid).cloned())
                            .unwrap_or_else(|| {
                                let c = self.compute_class(iid, true).0;
                                self.peek_site_class.borrow_mut().insert(iid, c.clone());
                                c
                            });
                        if matches!(cls, SiteClass::Summary { .. }) {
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
                            let direct_obs = if (flags & CALL_SINK) != 0 {
                                CallDirectObsSpec {
                                    param_mask: u64::MAX,
                                    any_param_from: 0,
                                    has_direct_call_obs: true,
                                    check_callee: true,
                                    check_base: true,
                                    check_base_container_may: (flags & CALL_GAP) != 0,
                                }
                            } else if (flags & (CALL_SUMMARY | CALL_GAP)) != 0 {
                                if let SiteClass::Summary { name, .. } = &cls
                                    && let Some(sum) = self.registry.peek(name, args.len())
                                {
                                    use crate::summary::Endpoint;
                                    let mut check_base = false;
                                    let mut param_mask = 0u64;
                                    let mut any_param_from = if (flags & CALL_VARIADIC) != 0 {
                                        0u16
                                    } else {
                                        u16::MAX
                                    };
                                    let mut note_ep = |ep: &Endpoint| match *ep {
                                        Endpoint::Base | Endpoint::Field(_) => check_base = true,
                                        Endpoint::Param(p) => {
                                            if p < 64 {
                                                param_mask |= 1u64 << p;
                                            } else {
                                                any_param_from = any_param_from.min(p);
                                            }
                                        }
                                        Endpoint::AnyParamFrom(s) => {
                                            any_param_from = any_param_from.min(s);
                                        }
                                        Endpoint::Return | Endpoint::ReturnField(_) => {}
                                    };
                                    for fl in &sum.flows {
                                        note_ep(&fl.from);
                                    }
                                    for ep in &sum.clears {
                                        note_ep(ep);
                                    }
                                    if let Some(cb) = &sum.callback {
                                        for fl in &cb.enter {
                                            note_ep(&fl.from);
                                        }
                                    }
                                    CallDirectObsSpec {
                                        param_mask,
                                        any_param_from,
                                        has_direct_call_obs: check_base
                                            || param_mask != 0
                                            || any_param_from != u16::MAX,
                                        check_callee: false,
                                        check_base,
                                        check_base_container_may: (flags & CALL_GAP) != 0,
                                    }
                                } else {
                                    CallDirectObsSpec::NONE
                                }
                            } else if (flags & CALL_VARIADIC) != 0 {
                                CallDirectObsSpec {
                                    param_mask: u64::MAX,
                                    any_param_from: 0,
                                    has_direct_call_obs: true,
                                    check_callee: false,
                                    check_base: false,
                                    check_base_container_may: false,
                                }
                            } else {
                                CallDirectObsSpec::NONE
                            };
                            let reactive_mask = if (flags & CALL_REACTIVE) != 0 {
                                self.compute_reactive_call_mask(iid)
                            } else {
                                0
                            };
                            call_info.insert(
                                iid,
                                CallSparseInfo {
                                    flags,
                                    reactive_mask,
                                    direct_obs,
                                    callees: cals.into_boxed_slice(),
                                },
                            );
                        }
                    }
                    Op::RequireModule { .. } => {
                        has_heap_non_call_op = true;
                        if has_res {
                            if let Some(info) = self.require_module_info_at(iid) {
                                for target_cid in &info.owner_classes {
                                    if let Some(ns_map) = self.links.namespace_exports(*target_cid)
                                        && !ns_map.is_empty()
                                    {
                                        for slots in ns_map.values() {
                                            for sr in slots {
                                                raw_modvar_by_slot
                                                    .entry((sr.class_id, sr.slot))
                                                    .or_default()
                                                    .push(iid);
                                            }
                                        }
                                    } else {
                                        let mut mod_slots: Vec<u32> = Vec::new();
                                        if let Some(cls) = module.class(*target_cid) {
                                            for &mfid in &cls.methods {
                                                if let Some(mfd) = module.func(mfid) {
                                                    for &mb in &mfd.blocks {
                                                        if let Some(mbb) = module.block(mb) {
                                                            for &miid in &mbb.insts {
                                                                if let Some(Op::StoreModuleVar {
                                                                    index,
                                                                    ..
                                                                }) =
                                                                    module.inst(miid).map(|i| &i.op)
                                                                    && !mod_slots.contains(index)
                                                                {
                                                                    mod_slots.push(*index);
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        for sl in mod_slots {
                                            raw_modvar_by_slot
                                                .entry((*target_cid, sl))
                                                .or_default()
                                                .push(iid);
                                        }
                                    }
                                }
                            }
                            if let Some(efs) = self.require_module_edges.get(&iid) {
                                for &ef in efs {
                                    if let Some(efd) = module.func(ef) {
                                        for &eb in &efd.blocks {
                                            if let Some(ebb) = module.block(eb) {
                                                for &eiid in &ebb.insts {
                                                    if let Some(Op::Return { value: Some(rv) }) =
                                                        module.inst(eiid).map(|i| &i.op)
                                                    {
                                                        let pv = peel_movs_fast(module, *rv);
                                                        if let Some(ValueDef::Inst(di)) =
                                                            module.value(pv).map(|v| v.def)
                                                            && let Some(Op::TryGetGlobal {
                                                                name,
                                                                ..
                                                            }) = module.inst(di).map(|i| &i.op)
                                                        {
                                                            raw_global_by_sym
                                                                .entry(*name)
                                                                .or_default()
                                                                .push(iid);
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }

                        let mut cals: Vec<FuncId> = Vec::new();
                        let mut push_cal = |c: FuncId| {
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
                            push_cal(c);
                        }
                        if let Some(r_cals) = self.require_module_edges.get(&iid) {
                            for &c in r_cals {
                                push_cal(c);
                            }
                        }
                        let mut flags = 0u8;
                        let cls = self
                            .site_class
                            .borrow()
                            .get(&iid)
                            .cloned()
                            .or_else(|| self.peek_site_class.borrow().get(&iid).cloned())
                            .unwrap_or_else(|| {
                                let c = self.compute_class(iid, true).0;
                                self.peek_site_class.borrow_mut().insert(iid, c.clone());
                                c
                            });
                        if matches!(cls, SiteClass::Summary { .. }) {
                            flags |= CALL_SUMMARY;
                        }
                        if self.is_sink_call_site(iid) {
                            flags |= CALL_SINK;
                        }
                        if flags != 0 || !cals.is_empty() || self.config.native_identity {
                            has_heap_call_op = true;
                            let direct_obs = CallDirectObsSpec {
                                param_mask: 1,
                                any_param_from: u16::MAX,
                                has_direct_call_obs: true,
                                check_callee: false,
                                check_base: false,
                                check_base_container_may: false,
                            };
                            call_info.insert(
                                iid,
                                CallSparseInfo {
                                    flags: flags | CALL_SUMMARY,
                                    reactive_mask: 0,
                                    direct_obs,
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
        reactive_channel_insts.sort_by_key(|&(iid, sym)| (iid, sym.raw()));
        reactive_channel_insts.dedup();
        let mut has_context_channel_inst = false;
        let mut has_domain_0_channel_inst = false;
        let mut has_domain_1_channel_inst = false;
        for &(_, s) in &reactive_channel_insts {
            if is_context_sym(s) {
                has_context_channel_inst = true;
            } else if is_domain_0_sym(s) {
                has_domain_0_channel_inst = true;
            } else if is_domain_1_sym(s) {
                has_domain_1_channel_inst = true;
            }
        }
        all_callees_vec.sort_unstable();
        all_callees_vec.dedup();

        type PackedSuccCsr = (u32, Box<[u32]>, Box<[u32]>, Box<[InstId]>);
        let (succ_base_iid, succ_inst_ids, succ_offsets, succ_targets): PackedSuccCsr =
            if raw_succ_entries.is_empty() {
                (0, Box::new([]), Box::new([]), Box::new([]))
            } else {
                raw_succ_entries.sort_unstable_by_key(|e| e.0);
                raw_succ_entries.dedup_by_key(|e| e.0);
                let n_insts = raw_succ_entries.len();
                let span = (max_iid - min_iid) as usize + 1;
                if span <= n_insts.saturating_mul(4).saturating_add(16) {
                    let mut offsets = Vec::with_capacity(span + 1);
                    let mut targets = Vec::with_capacity(all_succs.len());
                    let mut cur = 0usize;
                    for off in 0..span {
                        offsets.push(targets.len() as u32);
                        let want = min_iid + off as u32;
                        if let Some(&(raw, s_start, s_end)) = raw_succ_entries.get(cur)
                            && raw == want
                        {
                            targets.extend_from_slice(&all_succs[s_start as usize..s_end as usize]);
                            cur += 1;
                        }
                    }
                    offsets.push(targets.len() as u32);
                    (
                        min_iid,
                        Box::new([]),
                        offsets.into_boxed_slice(),
                        targets.into_boxed_slice(),
                    )
                } else {
                    let mut ids = Vec::with_capacity(n_insts);
                    let mut offsets = Vec::with_capacity(n_insts + 1);
                    let mut targets = Vec::with_capacity(all_succs.len());
                    for &(raw, s_start, s_end) in &raw_succ_entries {
                        ids.push(raw);
                        offsets.push(targets.len() as u32);
                        targets.extend_from_slice(&all_succs[s_start as usize..s_end as usize]);
                    }
                    offsets.push(targets.len() as u32);
                    (
                        0,
                        ids.into_boxed_slice(),
                        offsets.into_boxed_slice(),
                        targets.into_boxed_slice(),
                    )
                }
            };

        FuncSparseIndex {
            func_cid,
            func_csite,
            phi_feeders: finalize_inst_map(raw_phi_feeders),
            global_by_sym: finalize_inst_map(raw_global_by_sym),
            dyn_global_insts: dyn_global_insts.into_boxed_slice(),
            reactive_channel_insts: reactive_channel_insts.into_boxed_slice(),
            has_context_channel_inst,
            has_domain_0_channel_inst,
            has_domain_1_channel_inst,
            modvar_by_slot: finalize_inst_map(raw_modvar_by_slot),
            lexvar_by_slot: finalize_inst_map(raw_lexvar_by_slot),
            call_info,
            all_solver_callees: all_callees_vec.into_boxed_slice(),
            has_heap_non_call_op,
            has_heap_call_op,
            succ_base_iid,
            succ_inst_ids,
            succ_offsets,
            succ_targets,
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
        let ids = self.lex_env_ids_at(inst);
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
                let enc = Some(TAG_LEXVAR | (u64::from(*eid) << 16) | u64::from(*slot));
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
                        let s_key: Option<u64> = if site == super::channel::ESCAPED_SITE_WILDCARD_ID
                        {
                            Some(0x00FF_FFFF)
                        } else if let Some(owner) = super::channel::escaped_wildcard_owner(site) {
                            (owner.raw() < 0x003F_FFFF)
                                .then_some(u64::from(0x00C0_0000 | owner.raw()))
                        } else if site.raw() < 0x00C0_0000 {
                            Some(u64::from(site.raw()))
                        } else {
                            None
                        };
                        s_key.map(|sk| match tf.fields.elements().first() {
                            None => TAG_HEAP1_EMPTY | (sk << 32),
                            Some(FieldKey::AnyDynamic) => TAG_HEAP1_ANY_DYN | (sk << 32),
                            Some(FieldKey::AnyIndex) => TAG_HEAP1_ANY_IDX | (sk << 32),
                            Some(FieldKey::Named(sym)) => {
                                let tag = if weak {
                                    TAG_HEAP1_NAMED_WEAK
                                } else {
                                    TAG_HEAP1_NAMED_STRONG
                                };
                                tag | (sk << 32) | u64::from(sym.raw())
                            }
                        })
                    }
                }
            }
            TaintBase::Local(v) => {
                if v.raw() >= 0x00FF_FFFF {
                    return None;
                }
                let tag = if self.keep_param_field_to_exit(*v, tf) {
                    TAG_LOCAL_PARAM_FIELD
                } else {
                    TAG_LOCAL_KILLABLE
                };
                let first_field_code = match tf.fields.elements().first() {
                    None => Some(0xFFFF_FFFFu64),
                    Some(FieldKey::AnyDynamic) => Some(0xFFFF_FFFEu64),
                    Some(FieldKey::AnyIndex) => Some(0xFFFF_FFFDu64),
                    Some(FieldKey::Named(sym)) => {
                        (sym.raw() < 0xFFFF_FFFC).then_some(u64::from(sym.raw()))
                    }
                }?;
                Some(tag | (u64::from(v.raw()) << 32) | first_field_code)
            }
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
        let is_require = matches!(curr_inst.op, Op::RequireModule { .. });
        let is_call_like = is_call || is_require;

        let rel = match &tf.base {
            TaintBase::Global(sym) => {
                let (direct_hit, callees) = {
                    let b = self.func_sparse_index.borrow();
                    let Some(Some(fidx)) = b.get(func.index()) else {
                        return true;
                    };
                    (
                        fidx.is_direct_global_inst(inst, *sym),
                        is_call_like.then(|| fidx.solver_callees_buf(inst)),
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
                        is_call_like.then(|| fidx.solver_callees_buf(inst)),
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
                if !is_call_like {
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
                } else if is_require {
                    self.is_heap_call_sparse_relevant(
                        module, func, inst, curr_inst, *hk, fact_id, tf,
                    ) || self.is_heap_non_call_sparse_relevant(
                        module, func, inst, curr_inst, *hk, tf, true,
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
        let is_require = matches!(curr_inst.op, Op::RequireModule { .. });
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
                    && !is_require
                    && curr_inst.result.is_some()
                    && matches!(&curr_inst.op, Op::GetLexVar { slot: s, .. } if *s == *slot)
                    && self.lex_var_matches_at(inst, *eid)
            }
            TaintBase::Heap(hk) => {
                if is_call {
                    self.is_heap_call_direct_observer(module, func, inst, curr_inst, *hk, tf)
                } else if is_require {
                    self.is_heap_call_direct_observer(module, func, inst, curr_inst, *hk, tf)
                        || self.is_heap_non_call_sparse_relevant(
                            module, func, inst, curr_inst, *hk, tf, false,
                        )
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
                    || self.can_cut_first(&tf.fields, FieldKey::Named(*name))
                    || self
                        .reactive
                        .bridged_peers_of(*name)
                        .iter()
                        .any(|&p| self.can_cut_first(&tf.fields, FieldKey::Named(p)))
            }
            Op::LoadPropIdx { .. } => {
                tf.fields.is_empty() || self.can_cut_first(&tf.fields, FieldKey::AnyIndex)
            }
            Op::LoadPropDyn { key, .. } => {
                tf.fields.is_empty()
                    || self.can_cut_first(&tf.fields, self.classify_dyn_prop_key_precise(*key))
            }
            Op::LoadPrivate { .. } => self
                .private_fields
                .syms_at(inst)
                .iter()
                .any(|&p| self.can_cut_first(&tf.fields, FieldKey::Named(p))),
            Op::LoadSuper { key, .. } => {
                let fk = match key {
                    SuperKey::Name(s) => FieldKey::Named(*s),
                    SuperKey::Dynamic(_) => FieldKey::AnyDynamic,
                };
                tf.fields.is_empty() || self.can_cut_first(&tf.fields, fk)
            }
            Op::GetIterator { .. }
            | Op::CreateObjectWithExcludedKeys { .. }
            | Op::ArraySpread { .. }
            | Op::CopyDataProps { .. } => true,
            Op::Call { .. } | Op::RequireModule { .. } => {
                self.is_direct_state_observer(module, func, inst, fact_id, tf)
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
        curr_inst: &erek_ir::Inst,
        sites: HeapKey,
        tf: &TaintFact,
        include_strong_kill: bool,
    ) -> bool {
        let has_res = curr_inst.result.is_some();
        match &curr_inst.op {
            Op::LoadProp { object, name } => {
                if !has_res {
                    return false;
                }
                let cut_matches = self.can_cut_first(&tf.fields, FieldKey::Named(*name))
                    || self
                        .reactive
                        .bridged_peers_of(*name)
                        .iter()
                        .any(|&peer| self.can_cut_first(&tf.fields, FieldKey::Named(peer)));
                if cut_matches
                    && !self.is_immutable_builtin_numeric_load(inst)
                    && self.heap_may_reach(sites, *object, inst)
                {
                    return true;
                }
                if !sites.is_empty() && !self.reactive.readable_channel_props.is_empty() {
                    let (func_cid, func_csite) = {
                        let b = self.func_sparse_index.borrow();
                        match b.get(func.index()).and_then(Option::as_deref) {
                            Some(fidx) => (fidx.func_cid, fidx.func_csite),
                            None => return !self.is_immutable_builtin_numeric_load(inst),
                        }
                    };
                    if let Some(syms) = self
                        .reactive
                        .readable_channel_props
                        .get(&(func_cid, func_csite, *name))
                        && !self.is_immutable_builtin_numeric_load(inst)
                        && syms.iter().any(|&s| self.channel_fact_matches(s, tf))
                    {
                        return true;
                    }
                }
                false
            }
            Op::LoadPropIdx { object, .. } => {
                has_res
                    && ((self.can_cut_first(&tf.fields, FieldKey::AnyIndex)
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
                (self.can_cut_first(&tf.fields, fk) && self.heap_may_reach(sites, *object, inst))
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
                        .any(|&psym| self.can_cut_first(&tf.fields, FieldKey::Named(psym)))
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
                (self.can_cut_first(&tf.fields, fk)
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
            Op::GetLexVar {
                env, level, slot, ..
            } => {
                let Some(site) = sites.site() else {
                    return false;
                };
                if !has_res || !self.can_cut_first(&tf.fields, FieldKey::Named(lex_slot_sym(*slot)))
                {
                    return false;
                }
                if !self.explicit_lex_env.has_explicit_ssa() && env.as_value().is_none() {
                    let Some(env_info) = self.oracle.borrow().lex_env_at(inst, *level) else {
                        return false;
                    };
                    if !env_info.has_unknown && !env_info.sites.is_empty() {
                        env_info.sites.contains(site)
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
                } else {
                    let resolved = self.resolve_lex_env_sites(inst, *env, *level);
                    if !resolved.has_unknown && !resolved.sites.is_empty() {
                        resolved.sites.contains(site)
                    } else if !resolved.sites.is_empty() {
                        resolved.sites.contains(site)
                            || (resolved.has_unknown && {
                                let curr_cid = self.links.func_class(func);
                                self.func_may_hold_env_site(func, site)
                                    && (!self.links.has_multi_record_esm()
                                        || self.links.inst_class(module, site) == curr_cid)
                            })
                    } else {
                        let curr_cid = self.links.func_class(func);
                        self.func_may_hold_env_site(func, site)
                            && (!self.links.has_multi_record_esm()
                                || self.links.inst_class(module, site) == curr_cid)
                    }
                }
            }
            Op::RequireModule { specifier } => {
                (!sites.is_empty() && self.operand_matches_fact(*specifier, tf, inst))
                    || (has_res
                        && self.require_module_edges.get(&inst).is_some_and(|efs| {
                            efs.iter().any(|&ef| {
                                module.func(ef).is_some_and(|efd| {
                                    efd.blocks.iter().any(|&b| {
                                        module.block(b).is_some_and(|bb| {
                                            bb.insts.iter().any(|&riid| {
                                                matches!(
                                                    module.inst(riid).map(|i| &i.op),
                                                    Some(Op::Return { value: Some(rv) })
                                                        if self.heap_may_reach(sites, *rv, riid)
                                                )
                                            })
                                        })
                                    })
                                })
                            })
                        }))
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

    fn compute_reactive_call_mask(&self, call: InstId) -> u16 {
        if self.reactive.declare_watch_at(call).is_some() {
            return REACTIVE_DECLARE_WATCH;
        }
        if self.reactive.render_closure_at(call).is_some()
            || self.reactive.is_animate_to_call(call)
            || self.reactive.lazy_pop_at(call).is_some()
        {
            return 0;
        }
        if self.reactive.foreach_update_at(call).is_some() {
            return REACTIVE_FOREACH_UPDATE;
        }
        if self.reactive.lazy_create_at(call).is_some() {
            return REACTIVE_LAZY_CREATE;
        }
        let mut mask = 0u16;
        if self.reactive.sdk_super_ctor_this(call).is_some() {
            mask |= REACTIVE_SDK_SUPER_CTOR;
        }
        if self.reactive.handle_new_init_at(call).is_some() {
            mask |= REACTIVE_HANDLE_NEW_INIT;
        }
        if self.reactive.handle_get_sites_at(call).is_some() {
            mask |= REACTIVE_HANDLE_GET;
        }
        if self.reactive.handle_set_call(call).is_some() {
            mask |= REACTIVE_HANDLE_SET;
        }
        if self.reactive.wrapper_init_arg(call).is_some()
            || self.reactive.get_raw_object_calls.contains_key(&call)
            || self.reactive.wrapper_get_calls.contains_key(&call)
        {
            mask |= REACTIVE_WRAPPER_INIT_OR_RAW_OR_GET;
        }
        if self.reactive.channel_read_calls.contains_key(&call) {
            mask |= REACTIVE_CHANNEL_READ;
        }
        if self.reactive.wrapper_get_calls.contains_key(&call) {
            mask |= REACTIVE_WRAPPER_GET;
        }
        if self.reactive.channel_write_calls.contains_key(&call) {
            mask |= REACTIVE_CHANNEL_WRITE;
        }
        if self.reactive.wrapper_set_call(call).is_some() {
            mask |= REACTIVE_WRAPPER_SET;
        }
        if self.reactive.param_sync_call(call).is_some() {
            mask |= REACTIVE_PARAM_SYNC;
        }
        mask
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "borrows pre-fetched instruction and sparse index context"
    )]
    fn is_heap_call_direct_observer_with_spec(
        &self,
        module: &Module,
        func: FuncId,
        inst: InstId,
        call_inst: &erek_ir::Inst,
        flags: u8,
        reactive_mask: u16,
        spec: CallDirectObsSpec,
        sites: HeapKey,
        tf: &TaintFact,
    ) -> bool {
        if flags == 0 {
            return false;
        }
        if let Op::RequireModule { specifier } = &call_inst.op {
            return sites.site().is_some()
                && spec.has_direct_call_obs
                && spec.uses_arg(0)
                && self.operand_matches_fact(*specifier, tf, inst);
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

        if (flags & CALL_REACTIVE) != 0
            && reactive_mask != 0
            && self.is_reactive_call_relevant_for_heap(
                module,
                func,
                inst,
                reactive_mask,
                call_inst.result,
                sites,
                tf,
            )
        {
            return true;
        }

        if let Some(site) = sites.site()
            && spec.has_direct_call_obs
        {
            if spec.check_callee && self.operand_matches_fact(*callee, tf, inst) {
                return true;
            }
            if spec.check_base {
                let base = call_base_value(module, call_inst);
                if this.is_some_and(|t| self.operand_matches_fact(t, tf, inst))
                    || base.is_some_and(|b| {
                        self.operand_matches_fact(b, tf, inst)
                            || self.summary_container_reaches(
                                site,
                                b,
                                inst,
                                spec.check_base_container_may,
                            )
                    })
                {
                    return true;
                }
            }
            if spec.uses_any_arg(args.len()) {
                for (idx, &a) in args.iter().enumerate() {
                    if spec.uses_arg(idx) && self.operand_matches_fact(a, tf, inst) {
                        return true;
                    }
                }
            }
        }

        false
    }

    fn is_heap_call_direct_observer(
        &self,
        module: &Module,
        func: FuncId,
        inst: InstId,
        call_inst: &erek_ir::Inst,
        sites: HeapKey,
        tf: &TaintFact,
    ) -> bool {
        let (flags, reactive_mask, spec) = {
            let b = self.func_sparse_index.borrow();
            let Some(Some(fidx)) = b.get(func.index()) else {
                return true;
            };
            fidx.call_info
                .get(&inst)
                .map_or((0, 0, CallDirectObsSpec::NONE), |info| {
                    (info.flags, info.reactive_mask, info.direct_obs)
                })
        };
        self.is_heap_call_direct_observer_with_spec(
            module,
            func,
            inst,
            call_inst,
            flags,
            reactive_mask,
            spec,
            sites,
            tf,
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
        call_inst: &erek_ir::Inst,
        sites: HeapKey,
        fact_id: FactId,
        tf: &TaintFact,
    ) -> bool {
        let (flags, reactive_mask, spec, cals_buf) = {
            let b = self.func_sparse_index.borrow();
            let Some(Some(fidx)) = b.get(func.index()) else {
                return true;
            };
            fidx.call_flags_spec_and_callees(inst)
        };
        if flags == 0 && cals_buf.as_slice().is_empty() {
            return false;
        }
        if self.is_heap_call_direct_observer_with_spec(
            module,
            func,
            inst,
            call_inst,
            flags,
            reactive_mask,
            spec,
            sites,
            tf,
        ) {
            return true;
        }
        cals_buf
            .as_slice()
            .iter()
            .any(|&c| self.allow_state_into_callee_id(inst, c, fact_id, tf))
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "borrows pre-fetched call site and precomputed reactive_mask"
    )]
    fn is_reactive_call_relevant_for_heap(
        &self,
        module: &Module,
        func: FuncId,
        call: InstId,
        reactive_mask: u16,
        result: Option<ValueId>,
        sites: HeapKey,
        tf: &TaintFact,
    ) -> bool {
        if reactive_mask == 0 {
            return false;
        }
        if (reactive_mask & REACTIVE_DECLARE_WATCH) != 0
            && let Some(dw) = self.reactive.declare_watch_at(call)
        {
            return (!tf.fields.is_empty() && self.heap_may_reach(sites, dw.recv_this, call))
                || self.operand_matches_fact(dw.prop_arg, tf, call);
        }
        if (reactive_mask & REACTIVE_FOREACH_UPDATE) != 0
            && let Some(fe) = self.reactive.foreach_update_at(call)
        {
            return (self.can_cut_first(&tf.fields, FieldKey::AnyIndex)
                && self.heap_may_reach(sites, fe.arr, call))
                || sites
                    .site()
                    .is_some_and(|s| self.summary_container_reaches(s, fe.arr, call, true));
        }
        if (reactive_mask & REACTIVE_LAZY_CREATE) != 0
            && let Some(lf_create) = self.reactive.lazy_create_at(call)
        {
            return !lf_create.unpaired_gen_funcs.is_empty()
                && (sites.intersects(&lf_create.get_data_ret_sites)
                    || (lf_create.get_data_funcs.is_empty()
                        && self.operand_matches_fact(lf_create.data_source, tf, call)));
        }
        if (reactive_mask & REACTIVE_SDK_SUPER_CTOR) != 0
            && result.is_some()
            && let Some(own_this) = self.reactive.sdk_super_ctor_this(call)
            && self.operand_matches_fact(own_this, tf, call)
        {
            return true;
        }
        if (reactive_mask & REACTIVE_HANDLE_NEW_INIT) != 0
            && let Some((_, init_obj)) = self.reactive.handle_new_init_at(call)
            && self.operand_matches_fact(init_obj, tf, call)
        {
            return true;
        }
        if (reactive_mask & REACTIVE_HANDLE_GET) != 0
            && result.is_some()
            && let Some(h_sites) = self.reactive.handle_get_sites_at(call)
            && h_sites.iter().any(|&hs| {
                sites.contains(hs)
                    || self
                        .reactive
                        .channel_handle_info(hs)
                        .is_some_and(|i| self.channel_fact_matches(i.channel_sym, tf))
            })
        {
            return true;
        }
        if (reactive_mask & REACTIVE_HANDLE_SET) != 0
            && let Some((_, val_v)) = self.reactive.handle_set_call(call)
            && self.operand_matches_fact(val_v, tf, call)
        {
            return true;
        }
        if (reactive_mask & REACTIVE_WRAPPER_INIT_OR_RAW_OR_GET) != 0
            && result.is_some()
            && let Some(init_v) = self
                .reactive
                .wrapper_init_arg(call)
                .or_else(|| self.reactive.get_raw_object_calls.get(&call).copied())
                .or_else(|| self.reactive.wrapper_get_calls.get(&call).copied())
            && self.operand_matches_fact(init_v, tf, call)
        {
            return true;
        }
        if (reactive_mask & REACTIVE_CHANNEL_READ) != 0
            && result.is_some()
            && let Some(&rsym) = self.reactive.channel_read_calls.get(&call)
            && self.channel_fact_matches(rsym, tf)
        {
            return true;
        }
        if (reactive_mask & REACTIVE_WRAPPER_GET) != 0
            && result.is_some()
            && let Some(&recv_w) = self.reactive.wrapper_get_calls.get(&call)
        {
            if self
                .reactive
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
                    .reactive
                    .readable_channel_props
                    .get(&(func_cid, func_csite, *name))
                    .is_some_and(|syms| syms.iter().any(|&s| self.channel_fact_matches(s, tf)))
                {
                    return true;
                }
            }
        }
        if (reactive_mask & REACTIVE_CHANNEL_WRITE) != 0
            && let Some(writes) = self.reactive.channel_write_calls.get(&call)
        {
            for &(csym, val_v) in writes {
                if self.operand_matches_fact(val_v, tf, call) {
                    return true;
                }
                if is_context_sym(csym) {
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
        if (reactive_mask & REACTIVE_WRAPPER_SET) != 0
            && let Some((_, val_v)) = self.reactive.wrapper_set_call(call)
            && self.operand_matches_fact(val_v, tf, call)
        {
            return true;
        }
        if (reactive_mask & REACTIVE_PARAM_SYNC) != 0
            && let Some(ps) = self.reactive.param_sync_call(call)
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
        curr_inst: &erek_ir::Inst,
        v: ValueId,
        tf: &TaintFact,
    ) -> bool {
        if v == UNCAUGHT_EXCEPTION_VALUE
            || (v.raw() & 0xFFFF_0000) == LAZY_BRIDGE_VAL_TAG
            || curr_inst.result == Some(v)
        {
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
        let non_synth_first_prop = match tf.fields.elements().first() {
            Some(&FieldKey::Named(prop)) if !is_synthetic_slot_sym(prop) => Some(prop),
            _ => None,
        };
        let pv = peel_movs_fast(module, v);
        let mut bypassed_use = false;
        if curr_inst.op.has_operand(v) {
            let can_skip = if let Some(prop) = non_synth_first_prop {
                match &curr_inst.op {
                    Op::LoadProp { name, .. } => {
                        *name != prop
                            && !is_synthetic_slot_sym(*name)
                            && !self.reactive.bridged_peers_of(*name).contains(&prop)
                    }
                    Op::StoreProp { name, value, .. }
                    | Op::StoreOwnPropName { name, value, .. } => {
                        *name != prop
                            && !is_synthetic_slot_sym(*name)
                            && *value != v
                            && peel_movs_fast(module, *value) != pv
                    }
                    _ => false,
                }
            } else {
                false
            };
            if !can_skip {
                return true;
            }
            bypassed_use = true;
        } else {
            curr_inst.op.for_each_operand(|op_v| {
                if !bypassed_use && op_v != v && peel_movs_fast(module, op_v) == pv {
                    bypassed_use = true;
                }
            });
            let op_rel = match &curr_inst.op {
                Op::Call {
                    callee,
                    this,
                    args,
                    kind,
                } => {
                    if peel_movs_fast(module, *callee) == pv
                        || this.is_some_and(|t| peel_movs_fast(module, t) == pv)
                        || call_base_value(module, curr_inst)
                            .is_some_and(|b| b == v || peel_movs_fast(module, b) == pv)
                        || args.iter().any(|&a| peel_movs_fast(module, a) == pv)
                        || (*kind == CallKind::SuperForwardAllArgs
                            && module.func(func).is_some_and(|fd| fd.params.contains(&v)))
                    {
                        true
                    } else {
                        self.reactive.is_modeled_reactive_call(inst)
                            && self.is_reactive_call_relevant_for_non_operand_local(
                                module, inst, v, pv,
                            )
                    }
                }
                Op::LoadProp { object: obj, name } => {
                    if self.is_immutable_builtin_numeric_load(inst) {
                        false
                    } else if let Some(prop) = non_synth_first_prop
                        && *name != prop
                        && !is_synthetic_slot_sym(*name)
                        && !self.reactive.bridged_peers_of(*name).contains(&prop)
                    {
                        if self.local_alias_evidence(v, *obj, inst) {
                            bypassed_use = true;
                        }
                        false
                    } else {
                        self.local_alias_evidence(v, *obj, inst)
                    }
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
                | Op::RequireModule { specifier: value }
                | Op::Throw { value } => peel_movs_fast(module, *value) == pv,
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
            };
            if op_rel {
                return true;
            }
        }

        if !self.keep_param_field_to_exit(v, tf) {
            let mut small_succs = [InstId::new(0); 8];
            let mut heap_succs: Vec<InstId> = Vec::new();
            let succs_len = {
                let b = self.func_sparse_index.borrow();
                let Some(Some(fidx)) = b.get(func.index()) else {
                    return true;
                };
                let s = fidx.succs_of(inst);
                if s.len() >= 2 || (bypassed_use && !s.is_empty()) {
                    if s.len() <= small_succs.len() {
                        small_succs[..s.len()].copy_from_slice(s);
                    } else {
                        heap_succs.extend_from_slice(s);
                    }
                    s.len()
                } else {
                    0
                }
            };
            if succs_len > 0 {
                let slice = if succs_len <= small_succs.len() {
                    &small_succs[..succs_len]
                } else {
                    heap_succs.as_slice()
                };
                if slice
                    .iter()
                    .any(|&succ| !self.should_retain_local_at(v, succ))
                {
                    return true;
                }
            }
        }
        false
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
        let mut marked_words = vec![0u64; module.insts.len().div_ceil(64)];
        let mut any_marked = false;
        let needs_reconcile = |call: InstId, call_inst: &erek_ir::Inst| -> bool {
            let Some(call_func) = self.links.func_of_block(call_inst.block) else {
                return false;
            };
            Some(call_func) != self.harness.fid
                && (!self.counted.borrow().contains(&call)
                    || (self.gap_call_sites.contains(&call)
                        && !self.applied_seen.borrow().contains(&call)))
                && self.call_has_ret_site(module, call_inst)
        };
        fn mark_call_bit(marked_words: &mut [u64], any_marked: &mut bool, call: InstId) {
            let idx = call.index();
            if let Some(w) = marked_words.get_mut(idx >> 6) {
                *w |= 1u64 << (idx & 63);
                *any_marked = true;
            }
        }

        // Step 1: O(insts/64 + bypassed) direct scan of solver-tracked bypassed calls.
        result.for_each_sparse_bypassed_call(|call| {
            if let Some(inst) = module.inst(call)
                && matches!(inst.op, Op::Call { .. } | Op::RequireModule { .. })
                && needs_reconcile(call, inst)
            {
                mark_call_bit(&mut marked_words, &mut any_marked, call);
            }
        });

        // Step 2: Reconcile monotone `GlobalLane` publisher functions.
        let zero_id = result.id_of_fact(&Fact::Zero);
        let global_origins = result.global_origins();
        if !global_origins.is_empty() {
            let mut origins_by_func: DetHashMap<FuncId, Vec<(u32, GlobalOrigin)>> =
                DetHashMap::default();
            let mut pub_func_order: Vec<FuncId> = Vec::new();
            for &(d2, origin) in global_origins {
                if Some(d2) == zero_id {
                    continue;
                }
                if let Some(inst) = module.inst(origin.publisher)
                    && let Some(fid) = self.links.func_of_block(inst.block)
                    && Some(fid) != self.harness.fid
                {
                    let list = origins_by_func.entry(fid).or_insert_with(|| {
                        pub_func_order.push(fid);
                        Vec::new()
                    });
                    list.push((d2, origin));
                }
            }
            if !pub_func_order.is_empty() {
                pub_func_order.sort_unstable();
                let mut pending_outside_funcs = FuncBitSet::new(module.functions.len());
                for &fid in &pub_func_order {
                    let _ = pending_outside_funcs.set(fid.index());
                }
                let mut reader_scan_cache: Option<DetHashMap<(FuncId, u32), Vec<InstId>>> = None;

                for fid in pub_func_order {
                    let Some(fd) = module.func(fid) else {
                        continue;
                    };
                    let mut rem_calls: Vec<InstId> = Vec::new();
                    for &b in &fd.blocks {
                        let Some(bb) = module.block(b) else {
                            continue;
                        };
                        for &iid in &bb.insts {
                            let idx = iid.index();
                            let already = marked_words
                                .get(idx >> 6)
                                .is_some_and(|&w| ((w >> (idx & 63)) & 1) != 0);
                            if !already
                                && let Some(inst) = module.inst(iid)
                                && matches!(inst.op, Op::Call { .. } | Op::RequireModule { .. })
                                && needs_reconcile(iid, inst)
                            {
                                rem_calls.push(iid);
                            }
                        }
                    }
                    if rem_calls.is_empty() {
                        continue;
                    }
                    let Some(cfg) = self.build_local_func_bypass_cfg(module, fid) else {
                        continue;
                    };
                    let Some(sp) = cfg.sp else {
                        continue;
                    };
                    let Some(f_origins) = origins_by_func.get(&fid) else {
                        continue;
                    };
                    if f_origins.iter().any(|&(_, orig)| orig.is_initial_seed) {
                        for c in cfg.forward_bfs_from(&[sp]) {
                            if rem_calls.contains(&c) {
                                mark_call_bit(&mut marked_words, &mut any_marked, c);
                            }
                        }
                        continue;
                    }
                    let mut all_succs: Vec<InstId> = Vec::new();
                    for &(_, orig) in f_origins {
                        if let Some(s_list) = cfg.succs.get(&orig.publisher) {
                            for &s in s_list {
                                if !all_succs.contains(&s) {
                                    all_succs.push(s);
                                }
                            }
                        }
                    }
                    if !all_succs.is_empty() {
                        let union_reach = cfg.forward_bfs_from(&all_succs);
                        for &c in &union_reach {
                            if rem_calls.contains(&c) {
                                mark_call_bit(&mut marked_words, &mut any_marked, c);
                            }
                        }
                        rem_calls.retain(|c| !union_reach.contains(c));
                    }
                    if rem_calls.is_empty() {
                        continue;
                    }
                    let readers_map = reader_scan_cache.get_or_insert_with(|| {
                        let mut map: DetHashMap<(FuncId, u32), Vec<InstId>> = DetHashMap::default();
                        for &(target_node, d2) in result.reached_node_facts() {
                            if Some(d2) == zero_id || result.global_fact_origin(d2).is_none() {
                                continue;
                            }
                            if let Some(inst) = module.inst(target_node)
                                && let Some(rf) = self.links.func_of_block(inst.block)
                                && pending_outside_funcs.get(rf.index())
                            {
                                map.entry((rf, d2)).or_default().push(target_node);
                            }
                        }
                        map
                    });
                    let mut any_outside = false;
                    for &(d_out, orig) in f_origins {
                        let Some(r_nodes) = readers_map.get(&(fid, d_out)) else {
                            continue;
                        };
                        let succs = cfg
                            .succs
                            .get(&orig.publisher)
                            .map_or(&[][..], Vec::as_slice);
                        let pub_reach = cfg.forward_bfs_from(succs);
                        if r_nodes
                            .iter()
                            .any(|&n| n != orig.publisher && !pub_reach.contains(&n))
                        {
                            any_outside = true;
                            break;
                        }
                    }
                    if any_outside {
                        for c in cfg.forward_bfs_from(&[sp]) {
                            if rem_calls.contains(&c) {
                                mark_call_bit(&mut marked_words, &mut any_marked, c);
                            }
                        }
                    }
                }
            }
        }

        if !any_marked {
            return;
        }
        // Step 3: Commit in strictly ascending `InstId` order (`N20`).
        for (wi, &word) in marked_words.iter().enumerate() {
            let mut m = word;
            if m == 0 {
                continue;
            }
            let base = (wi as u32) << 6;
            while m != 0 {
                let tz = m.trailing_zeros();
                m &= m - 1;
                let call = InstId::new(base | tz);
                if let Some(call_inst) = module.inst(call) {
                    self.record_skipped_call_classification(module, call, call_inst);
                }
            }
        }
    }

    #[inline]
    fn call_has_ret_site(&self, module: &Module, call_inst: &erek_ir::Inst) -> bool {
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
        call_inst: &erek_ir::Inst,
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
        let mut add_edge = |u: InstId, v: InstId| {
            let s = succs.entry(u).or_default();
            if !s.contains(&v) {
                s.push(v);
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

        Some(LocalFuncBypassCfg { sp, succs })
    }
}

struct LocalFuncBypassCfg {
    sp: Option<InstId>,
    succs: DetHashMap<InstId, Vec<InstId>>,
}

impl LocalFuncBypassCfg {
    fn forward_bfs_from(&self, starts: &[InstId]) -> Vec<InstId> {
        let mut visited: DetHashSet<InstId> = DetHashSet::default();
        let mut q: VecDeque<InstId> = VecDeque::new();
        let mut order: Vec<InstId> = Vec::new();
        for &s in starts {
            if visited.insert(s) {
                q.push_back(s);
            }
        }
        while let Some(u) = q.pop_front() {
            order.push(u);
            if let Some(s_list) = self.succs.get(&u) {
                for &nx in s_list {
                    if visited.insert(nx) {
                        q.push_back(nx);
                    }
                }
            }
        }
        order
    }
}
