//! Alias/site matching, property load/store rules, and summary/GAP endpoint transfer
//! helpers for [`TaintProblem`].

use std::collections::{HashMap, HashSet, VecDeque};

use erek_analysis::dataflow::heap::{AllocSiteSet, FieldChain, FieldKey};
use erek_analysis::dataflow::ifds::{CallGraphOracle, FlowSink};
use erek_ir::{CallKind, ClassId, Const, ConstId, FuncId, InstId, Op, ValueDef, ValueId};

use crate::fact::{Fact, HeapKey, TaintBase, TaintFact};
use crate::oracle::Oracle;
use crate::summary::{CallbackGap, Endpoint};

use super::indexes::{ctor_this_of_module, is_any_index_compatible_prop_str, is_global_object};
use super::lex_env::is_synthetic_slot_sym;
use super::{DetHashMap, ParamBinding, SiteClass, TaintProblem, param_binding};

impl<'m> TaintProblem<'m> {
    /// Whether `site` executes at most once in a concrete program run (`D5`).
    #[inline]
    pub(super) fn is_singleton_site(&self, site: InstId) -> bool {
        match &self.singletons {
            Some(cls) => cls.is_concrete_singleton_site(site),
            None => self.oracle.borrow().is_concrete_singleton_site(site),
        }
    }

    /// Canonical [`HeapKey`] for a single concrete allocation `site` (`weak == true`
    /// whenever `force_weak` holds or `site` is not a `D5` concrete singleton).
    #[inline]
    pub(super) fn heap_key_for_single_site(&self, site: InstId, force_weak: bool) -> HeapKey {
        let weak = force_weak || !self.is_singleton_site(site);
        HeapKey::Site { site, weak }
    }

    /// Emit canonical atomic [`HeapKey`] taint facts for `sites` + `fields` (`N20`).
    pub(super) fn emit_heap_sites(
        &self,
        sites: &AllocSiteSet,
        force_weak: bool,
        fields: &FieldChain,
        out: &mut FlowSink<Fact>,
    ) {
        if sites.is_empty() {
            out.emit(Fact::of(TaintFact {
                base: TaintBase::Heap(HeapKey::Unknown),
                fields: fields.clone(),
            }));
        } else if sites.len() == 1
            && let Some(s) = sites.iter().next()
        {
            out.emit(Fact::of(TaintFact {
                base: TaintBase::Heap(self.heap_key_for_single_site(s, force_weak)),
                fields: fields.clone(),
            }));
        } else {
            for s in sites.iter() {
                out.emit(Fact::of(TaintFact {
                    base: TaintBase::Heap(HeapKey::weak(s)),
                    fields: fields.clone(),
                }));
            }
        }
    }

    /// Whether a load through `object` may pick up a heap fact keyed by
    /// `hk` (positive site match, or unknown-provenance wildcard
    /// modulo [`Self::fresh_result_site`]).
    pub(super) fn heap_may_reach(&self, hk: HeapKey, object: ValueId, at: InstId) -> bool {
        let Some(site) = hk.site() else {
            if self.suppress_empty_heap_wildcard() {
                return false;
            }
            if matches!(*self.oracle.borrow(), Oracle::Rung0(_)) {
                return true;
            }
            let obj = self.oracle.borrow().site_info_at(object, at);
            return obj.has_unknown
                && !self.cannot_be_user_heap_site(object)
                && self.fresh_result_site(object).is_none()
                && !self.has_closed_non_unknown_param_sites(object);
        };
        if super::channel::is_escaped_wildcard_site(site) {
            let obj = self.oracle.borrow().site_info_at(object, at);
            return obj.has_unknown
                && !self.cannot_be_user_heap_site(object)
                && self.fresh_result_site(object).is_none()
                && self.closed_param_sites(object).is_none();
        }
        if self.is_env_alloc_site(site) {
            return false;
        }
        let obj = self.oracle.borrow().site_info_at(object, at);
        if obj.sites.contains(site) {
            return true;
        }
        if !self.in_path_replay
            && matches!(*self.oracle.borrow(), Oracle::Rung2(..))
            && self.is_variadic_args_site(site)
        {
            if let Some(fs) = self.fresh_result_site(object) {
                return site == fs;
            }
            if let Some(closed) = self.closed_param_sites(object) {
                return closed.contains(site);
            }
            return false;
        }
        if obj.has_unknown {
            if self.oracle.borrow().known_sites_contain(object, at, site) {
                true
            } else if self.cannot_be_user_heap_site(object) {
                false
            } else if let Some(fs) = self.fresh_result_site(object) {
                site == fs
            } else if let Some(closed) = self.closed_param_sites(object) {
                closed.contains(site)
            } else {
                self.site_may_reach_unknown(site)
            }
        } else {
            false
        }
    }

    #[inline]
    pub(crate) fn cannot_be_user_heap_site(&self, value: ValueId) -> bool {
        let idx = value.index();
        let word = idx / 64;
        let mask = 1u64 << (idx % 64);
        {
            let memo = self.non_heap_val_memo.borrow();
            if let Some(&checked) = memo.0.get(word)
                && (checked & mask) != 0
            {
                return (memo.1[word] & mask) != 0;
            }
        }
        let ans = self.cannot_be_user_heap_site_uncached(value);
        {
            let mut memo = self.non_heap_val_memo.borrow_mut();
            if word < memo.0.len() {
                memo.0[word] |= mask;
                if ans {
                    memo.1[word] |= mask;
                }
            }
        }
        ans
    }

    /// Whether `inst_id` is an ECMA-262 `{ writable: false, configurable: false }`
    /// numeric constant read (`Number.NaN`, `Number.MAX_SAFE_INTEGER`, `Math.PI`, …)
    /// on an unshadowed `Number` / `Math` global binding.
    pub(super) fn is_immutable_builtin_numeric_load(&self, inst_id: InstId) -> bool {
        if self.in_path_replay {
            return false;
        }
        let Some(Op::LoadProp { object, name }) = self.module.inst(inst_id).map(|i| &i.op) else {
            return false;
        };
        let pobj = crate::names::peel_movs_fast(self.module, *object);
        let Some(ValueDef::Inst(obj_iid)) = self.module.value(pobj).map(|v| v.def) else {
            return false;
        };
        let g = match self.module.inst(obj_iid).map(|i| &i.op) {
            Some(Op::TryGetGlobal {
                name: g,
                default: None,
            }) => *g,
            Some(Op::TryGetGlobal {
                name: g,
                default: Some(def_v),
            }) => {
                let pdef = crate::names::peel_movs_fast(self.module, *def_v);
                let is_undef = match self.module.value(pdef).map(|v| v.def) {
                    Some(ValueDef::Const(cid)) => {
                        matches!(self.module.consts.get(cid), Some(Const::Undefined))
                    }
                    Some(ValueDef::Inst(diid)) => matches!(
                        self.module.inst(diid).map(|i| &i.op),
                        Some(Op::LoadConst(cid))
                            if matches!(self.module.consts.get(*cid), Some(Const::Undefined))
                    ),
                    _ => false,
                };
                if !is_undef {
                    return false;
                }
                *g
            }
            Some(Op::LoadProp {
                object: gobj,
                name: g,
            }) if is_global_object(self.module, *gobj) => *g,
            _ => return false,
        };
        if self.global_stores.contains_key(&g) || self.global_sources.contains_key(&g) {
            return false;
        }
        matches!(
            (self.module.sym.resolve(g), self.module.sym.resolve(*name)),
            (
                Some("Number"),
                Some(
                    "NaN"
                        | "POSITIVE_INFINITY"
                        | "NEGATIVE_INFINITY"
                        | "MAX_SAFE_INTEGER"
                        | "MIN_SAFE_INTEGER"
                        | "MAX_VALUE"
                        | "MIN_VALUE"
                        | "EPSILON"
                )
            ) | (
                Some("Math"),
                Some("PI" | "E" | "LN2" | "LN10" | "LOG2E" | "LOG10E" | "SQRT1_2" | "SQRT2")
            )
        )
    }

    pub(super) fn is_provably_primitive_value(&self, value: ValueId) -> bool {
        if !self.cannot_be_user_heap_site(value) {
            return false;
        }
        let pv = crate::names::peel_movs_fast(self.module, value);
        match self.module.value(pv).map(|v| v.def) {
            Some(ValueDef::Const(cid)) => !matches!(
                self.module.consts.get(cid),
                Some(Const::MethodRef { .. }) | None
            ),
            Some(ValueDef::Inst(diid)) => match self.module.inst(diid).map(|i| &i.op) {
                Some(Op::LoadConst(cid)) => !matches!(
                    self.module.consts.get(*cid),
                    Some(Const::MethodRef { .. }) | None
                ),
                Some(
                    Op::TryGetGlobal { .. }
                    | Op::LoadModuleVar { .. }
                    | Op::LoadGlobalObject
                    | Op::GetModuleNamespace { .. },
                ) => false,
                _ => true,
            },
            Some(ValueDef::Param(_)) => true,
            _ => false,
        }
    }

    fn is_bounded_primitive_expr(&self, root: ValueId) -> bool {
        let is_prim_const = |cid: ConstId| -> bool {
            matches!(
                self.module.consts.get(cid),
                Some(
                    Const::Undefined
                        | Const::Hole
                        | Const::Null
                        | Const::LitNull(_)
                        | Const::Bool(_)
                        | Const::Int8(_)
                        | Const::Int32(_)
                        | Const::Int64(_)
                        | Const::UInt64(_)
                        | Const::Float32(_)
                        | Const::Number(_)
                        | Const::String(_)
                        | Const::BigInt(_)
                )
            )
        };
        let mut stack: Vec<(ValueId, u8)> = vec![(root, 0)];
        let mut visited: super::DetHashSet<ValueId> = super::DetHashSet::default();
        while let Some((raw_v, depth)) = stack.pop() {
            let pv = crate::names::peel_movs_fast(self.module, raw_v);
            if !visited.insert(pv) {
                continue;
            }
            if visited.len() > 32 {
                return false;
            }
            match self.module.value(pv).map(|v| v.def) {
                Some(ValueDef::Const(cid)) => {
                    if !is_prim_const(cid) {
                        return false;
                    }
                }
                Some(ValueDef::Param(_)) => {
                    if depth >= 3 || self.in_path_replay {
                        return false;
                    }
                    self.ensure_param_owner();
                    let owner_opt = self
                        .param_owner
                        .borrow()
                        .as_ref()
                        .and_then(|m| m.get(&pv).copied());
                    let Some((fid, slot)) = owner_opt else {
                        return false;
                    };
                    if self.oracle.borrow().is_func_externally_invocable(fid)
                        || Some(fid) == self.harness.fid
                        || self.rev_gap_callers.contains_key(&fid)
                        || self.param_seeds.iter().any(|(sf, _)| *sf == fid)
                    {
                        return false;
                    }
                    let ParamBinding::Precise {
                        this_slot,
                        formal_base,
                    } = param_binding(self.module, fid)
                    else {
                        return false;
                    };
                    if this_slot == Some(slot) || slot < formal_base {
                        return false;
                    }
                    let ai = slot - formal_base;
                    let callers = self.callgraph.callers_of(fid);
                    if callers.is_empty() || callers.len() > 64 {
                        return false;
                    }
                    for &call_iid in callers {
                        let Some(Op::Call {
                            args,
                            kind:
                                CallKind::Direct
                                | CallKind::Dynamic
                                | CallKind::New
                                | CallKind::Super
                                | CallKind::SuperArrow
                                | CallKind::ClassInit,
                            ..
                        }) = self.module.inst(call_iid).map(|i| &i.op)
                        else {
                            return false;
                        };
                        if let Some(&av) = args.get(ai) {
                            stack.push((av, depth + 1));
                        }
                    }
                }
                Some(ValueDef::Inst(diid)) => match self.module.inst(diid).map(|i| &i.op) {
                    Some(Op::LoadConst(cid)) => {
                        if !is_prim_const(*cid) {
                            return false;
                        }
                    }
                    Some(
                        Op::BinaryOp { .. }
                        | Op::UnaryOp { .. }
                        | Op::Compare { .. }
                        | Op::GetResumeMode { .. },
                    ) => {}
                    Some(Op::Phi { entries }) => {
                        if entries.is_empty() {
                            return false;
                        }
                        for (_, inc) in entries {
                            stack.push((*inc, depth));
                        }
                    }
                    Some(Op::LoadProp { object, name }) => {
                        let is_arr_len = !self.in_path_replay
                            && self.module.sym.resolve(*name) == Some("length")
                            && {
                                let info = self.oracle.borrow().site_info_at(*object, diid);
                                !info.has_unknown
                                    && !info.sites.is_empty()
                                    && info.sites.iter().all(|s| {
                                        matches!(
                                            self.module.inst(s).map(|i| &i.op),
                                            Some(Op::AllocArray { .. })
                                        )
                                    })
                            };
                        if !is_arr_len && !self.is_immutable_builtin_numeric_load(diid) {
                            return false;
                        }
                    }
                    Some(Op::Call { callee, kind, .. }) => {
                        let mut prim_call = false;
                        if self.reactive.is_non_host_escaping_call(diid)
                            && let Oracle::Rung2(o, _) = &*self.oracle.borrow()
                        {
                            let ans = o.query(pv, diid);
                            if !ans.has_unknown
                                && !ans.capped
                                && !ans.unbalanced
                                && ans.sites.is_empty()
                            {
                                prim_call = true;
                            }
                        }
                        if !prim_call
                            && !matches!(kind, CallKind::New | CallKind::NewSpread)
                            && !self.call_has_body_callee(diid)
                        {
                            if !self.in_path_replay {
                                let pc = crate::names::peel_movs_fast(self.module, *callee);
                                if let Some(ValueDef::Inst(ciid)) =
                                    self.module.value(pc).map(|v| v.def)
                                    && let Some(Op::TryGetGlobal { name, .. }) =
                                        self.module.inst(ciid).map(|i| &i.op)
                                    && !self.has_dyn_global_store
                                    && !self.global_stores.contains_key(name)
                                    && self.module.sym.resolve(*name).is_some_and(|s| {
                                        matches!(
                                            s,
                                            "Boolean"
                                                | "Number"
                                                | "String"
                                                | "BigInt"
                                                | "Symbol"
                                                | "parseInt"
                                                | "parseFloat"
                                                | "isNaN"
                                                | "isFinite"
                                                | "encodeURI"
                                                | "encodeURIComponent"
                                                | "decodeURI"
                                                | "decodeURIComponent"
                                        )
                                    })
                                {
                                    prim_call = true;
                                }
                            }
                            if !prim_call {
                                prim_call =
                                    if let Some(cached_cls) = self.site_class.borrow().get(&diid) {
                                        matches!(
                                            cached_cls,
                                            SiteClass::Summary {
                                                returns_primitive: true,
                                                ..
                                            }
                                        )
                                    } else {
                                        matches!(
                                            self.compute_class(diid, true).0,
                                            SiteClass::Summary {
                                                returns_primitive: true,
                                                ..
                                            }
                                        )
                                    };
                            }
                        }
                        if !prim_call
                            && depth < 3
                            && !self.in_path_replay
                            && !matches!(kind, CallKind::New | CallKind::NewSpread)
                        {
                            let callees = self.callgraph.callees_of_call_at(diid);
                            if !callees.is_empty()
                                && !self.reactive.has_custom_call_flow(diid)
                                && !self.reactive.is_modeled_reactive_ctr_call(diid)
                                && !self.gap_call_sites.contains(&diid)
                                && !self.call_return_sources.contains(&diid)
                                && callees.iter().all(|&cf| {
                                    !self.func_has_super_forward_args.get(cf.index())
                                        && self.module.func(cf).is_some_and(|cfd| {
                                            matches!(
                                                cfd.kind,
                                                erek_ir::FunctionKind::Function
                                                    | erek_ir::FunctionKind::Getter
                                                    | erek_ir::FunctionKind::Setter
                                                    | erek_ir::FunctionKind::Arrow
                                            )
                                        })
                                })
                                && !self.call_resolution_incomplete(diid)
                                && (self.config.extra_summaries.is_empty()
                                    || matches!(
                                        self.compute_class(diid, true).0,
                                        SiteClass::BodyStep
                                    ))
                            {
                                for &cf in callees {
                                    if let Some(cfd) = self.module.func(cf) {
                                        for &b in &cfd.blocks {
                                            if let Some(bb) = self.module.block(b) {
                                                for &ri in &bb.insts {
                                                    if let Some(Op::Return { value: Some(rv) }) =
                                                        self.module.inst(ri).map(|i| &i.op)
                                                    {
                                                        stack.push((*rv, depth + 1));
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                                prim_call = true;
                            }
                        }
                        if !prim_call {
                            return false;
                        }
                    }
                    _ => return false,
                },
                _ => return false,
            }
        }
        true
    }

    pub(super) fn cannot_be_user_heap_site_uncached(&self, value: ValueId) -> bool {
        let pv = crate::names::peel_movs_fast(self.module, value);
        let is_non_container_const = |cid: ConstId| -> bool {
            matches!(
                self.module.consts.get(cid),
                Some(
                    Const::Undefined
                        | Const::Hole
                        | Const::Null
                        | Const::LitNull(_)
                        | Const::Bool(_)
                        | Const::Int8(_)
                        | Const::Int32(_)
                        | Const::Int64(_)
                        | Const::UInt64(_)
                        | Const::Float32(_)
                        | Const::Number(_)
                        | Const::String(_)
                        | Const::BigInt(_)
                        | Const::MethodRef { .. }
                )
            )
        };
        match self.module.value(pv).map(|v| v.def) {
            Some(ValueDef::Const(cid)) => is_non_container_const(cid),
            Some(ValueDef::Param(_)) => self.is_bounded_primitive_expr(pv),
            Some(ValueDef::Inst(diid)) => match self.module.inst(diid).map(|i| &i.op) {
                Some(Op::LoadConst(cid)) => is_non_container_const(*cid),
                Some(
                    Op::BinaryOp { .. }
                    | Op::UnaryOp { .. }
                    | Op::Compare { .. }
                    | Op::GetResumeMode { .. }
                    | Op::LoadGlobalObject
                    | Op::GetModuleNamespace { .. },
                ) => true,
                Some(Op::Phi { .. } | Op::LoadProp { .. }) => self.is_bounded_primitive_expr(pv),
                Some(Op::TryGetGlobal { name, .. }) => {
                    !self.has_dyn_global_store && !self.global_stores.contains_key(name)
                }
                Some(Op::LoadModuleVar { index, kind }) if !kind.is_local() => self
                    .links
                    .inst_class(self.module, diid)
                    .and_then(|cid| self.links.external_load(cid, *index))
                    .is_some_and(|t| t.slots.is_empty()),
                Some(Op::Call { callee, kind, .. }) => {
                    if self.is_bounded_primitive_expr(pv) {
                        return true;
                    }
                    if !matches!(kind, CallKind::New | CallKind::NewSpread)
                        && !self.call_has_body_callee(diid)
                    {
                        if !self.in_path_replay {
                            let pc = crate::names::peel_movs_fast(self.module, *callee);
                            if let Some(ValueDef::Inst(ciid)) = self.module.value(pc).map(|v| v.def)
                                && let Some(Op::TryGetGlobal { name, .. }) =
                                    self.module.inst(ciid).map(|i| &i.op)
                                && !self.global_stores.contains_key(name)
                                && self.module.sym.resolve(*name).is_some_and(|s| {
                                    matches!(
                                        s,
                                        "Boolean"
                                            | "Number"
                                            | "String"
                                            | "BigInt"
                                            | "Symbol"
                                            | "parseInt"
                                            | "parseFloat"
                                            | "isNaN"
                                            | "isFinite"
                                            | "encodeURI"
                                            | "encodeURIComponent"
                                            | "decodeURI"
                                            | "decodeURIComponent"
                                    )
                                })
                            {
                                return true;
                            }
                        }
                        if let Some(cached_cls) = self.site_class.borrow().get(&diid) {
                            return matches!(
                                cached_cls,
                                SiteClass::Summary {
                                    returns_primitive: true,
                                    ..
                                }
                            );
                        }
                        return matches!(
                            self.compute_class(diid, true).0,
                            SiteClass::Summary {
                                returns_primitive: true,
                                ..
                            }
                        );
                    }
                    false
                }
                _ => false,
            },
            _ => false,
        }
    }

    pub(super) fn ensure_param_owner(&self) {
        if self.param_owner.borrow().is_some() {
            return;
        }
        let mut map = DetHashMap::default();
        for (fi, f) in self.module.functions.iter().enumerate() {
            let fid = FuncId::new(fi as u32);
            if Some(fid) == self.harness.fid || f.blocks.is_empty() {
                continue;
            }
            for (idx, &pv) in f.params.iter().enumerate() {
                map.insert(pv, (fid, idx));
            }
        }
        *self.param_owner.borrow_mut() = Some(map);
    }

    /// Resolve a closed union of allocation/fresh sites for a formal parameter
    /// when every recorded caller passes a fresh variadic container (`CopyRestArgs`)
    /// or complete `!has_unknown` site set (`#78`, `#84`).
    pub(super) fn closed_param_sites(&self, value: ValueId) -> Option<AllocSiteSet> {
        if self.in_path_replay || matches!(*self.oracle.borrow(), Oracle::Rung0(_)) {
            return None;
        }
        let pv = crate::names::peel_movs_fast(self.module, value);
        if !matches!(
            self.module.value(pv).map(|v| v.def),
            Some(ValueDef::Param(_))
        ) {
            return None;
        }
        if let Some(hit) = self.closed_param_memo.borrow().get(&pv) {
            return hit.clone();
        }
        let computed = self.closed_param_sites_uncached(pv);
        self.closed_param_memo
            .borrow_mut()
            .insert(pv, computed.clone());
        computed
    }

    #[inline]
    pub(super) fn has_closed_non_unknown_param_sites(&self, value: ValueId) -> bool {
        self.closed_param_sites(value)
            .is_some_and(|cs| cs.iter().all(|s| !self.site_may_reach_unknown(s)))
    }

    pub(super) fn closed_param_sites_uncached(&self, pv: ValueId) -> Option<AllocSiteSet> {
        const MAX_DEPTH: u8 = 3;
        const MAX_CALLERS: usize = 256;
        self.ensure_param_owner();
        let owner_borrow = self.param_owner.borrow();
        let owner_map = owner_borrow.as_ref()?;
        let mut out = AllocSiteSet::new();
        let mut queue = VecDeque::new();
        let mut visited_params = HashSet::new();
        visited_params.insert(pv);
        queue.push_back((pv, 0u8));

        while let Some((cur_p, depth)) = queue.pop_front() {
            let &(fid, slot) = owner_map.get(&cur_p)?;
            if Some(fid) == self.harness.fid
                || self.rev_gap_callers.contains_key(&fid)
                || self.param_seeds.iter().any(|(sf, _)| *sf == fid)
            {
                return None;
            }
            let ParamBinding::Precise {
                this_slot,
                formal_base,
            } = param_binding(self.module, fid)
            else {
                return None;
            };
            let is_this = this_slot == Some(slot);
            let arg_idx = if is_this {
                None
            } else if slot >= formal_base {
                Some(slot - formal_base)
            } else {
                return None;
            };
            let callers = self.callgraph.callers_of(fid);
            if callers.is_empty() || callers.len() > MAX_CALLERS {
                return None;
            }
            for &call_iid in callers {
                let cinst = self.module.inst(call_iid)?;
                let Op::Call {
                    this, args, kind, ..
                } = &cinst.op
                else {
                    return None;
                };
                let arg_opt = if is_this {
                    match kind {
                        CallKind::New | CallKind::NewSpread => {
                            out.insert(call_iid);
                            continue;
                        }
                        CallKind::Direct
                        | CallKind::Dynamic
                        | CallKind::Super
                        | CallKind::SuperArrow => *this,
                        _ => return None,
                    }
                } else {
                    let ai = arg_idx?;
                    match kind {
                        CallKind::Direct
                        | CallKind::Dynamic
                        | CallKind::New
                        | CallKind::Super
                        | CallKind::SuperArrow
                        | CallKind::ClassInit => args.get(ai).copied(),
                        _ => return None,
                    }
                };
                let Some(av) = arg_opt else {
                    continue;
                };
                let pa = crate::names::peel_movs_fast(self.module, av);
                if let Some(fs) = self.fresh_result_site(pa) {
                    out.insert(fs);
                    continue;
                }
                let info = self.oracle.borrow().site_info_at(pa, call_iid);
                if !info.has_unknown {
                    out.union_with(&info.sites);
                    continue;
                }
                let res = self.oracle.borrow().resolve(pa);
                if !res.has_unknown {
                    out.union_with(&res.sites);
                    continue;
                }
                if depth < MAX_DEPTH
                    && matches!(
                        self.module.value(pa).map(|v| v.def),
                        Some(ValueDef::Param(_))
                    )
                {
                    if visited_params.insert(pa) {
                        queue.push_back((pa, depth + 1));
                    }
                    continue;
                }
                return None;
            }
        }
        Some(out)
    }

    /// Fresh container keying: instructions that unconditionally allocate a
    /// fresh container (`CreateObjectWithExcludedKeys`, `CopyRestArgs`,
    /// `GetUnmappedArgs`) across all rungs (`0`/`1`/`2`), plus summary call
    /// results with no static `Return*` inflow at rung 2 (probe e13).
    pub(super) fn fresh_result_site(&self, value: ValueId) -> Option<InstId> {
        if let Some(hit) = self.fresh_memo.borrow().get(&value) {
            return *hit;
        }
        let site = self.fresh_result_site_uncached(value);
        self.fresh_memo.borrow_mut().insert(value, site);
        site
    }

    /// The uncached worker of [`TaintProblem::fresh_result_site`].
    pub(super) fn fresh_result_site_uncached(&self, value: ValueId) -> Option<InstId> {
        let erek_ir::ValueDef::Inst(iid) = self.module.value(value)?.def else {
            return None;
        };
        let inst = self.module.inst(iid)?;
        if inst.result != Some(value) {
            return None;
        }
        if matches!(
            inst.op,
            Op::CreateObjectWithExcludedKeys { .. }
                | Op::CopyRestArgs { .. }
                | Op::GetUnmappedArgs
                | Op::GetIterator { .. }
                | Op::GetAsyncIterator { .. }
        ) {
            return Some(iid);
        }
        if self.config.alias_rung < 2 {
            return None;
        }
        let Op::Call { args, .. } = &inst.op else {
            return None;
        };
        let SiteClass::Summary { name, .. } = self.compute_class(iid, true).0 else {
            return None;
        };
        let summary = self.registry.peek(&name, args.len())?;
        let result_inflow = summary
            .flows
            .iter()
            .any(|f| matches!(f.to, Endpoint::Return | Endpoint::ReturnField(_)));
        if result_inflow { None } else { Some(iid) }
    }

    /// Whether local fact base `v` has positive-alias evidence with
    /// `object` (same value, or non-empty intersecting site sets).
    /// Unknown-on-either-side is deliberately NOT evidence for locals:
    /// params/globals would alias every load (documented rung-0 choice,
    /// kept under rung 1 — the engine only sharpens the site sets).
    pub(crate) fn local_alias_evidence(&self, v: ValueId, object: ValueId, at: InstId) -> bool {
        if v == object
            || crate::names::peel_movs_fast(self.module, v)
                == crate::names::peel_movs_fast(self.module, object)
        {
            return true;
        }
        let oracle = self.oracle.borrow();
        let a = oracle.site_info_at(v, at);
        let b = oracle.site_info_at(object, at);
        !a.sites.is_empty() && a.sites.intersects(&b.sites)
    }

    /// Whether call operand `v` at instruction `at` carries `fact` (either
    /// directly as `TaintBase::Local(v)` or via a tainted heap allocation site
    /// reachable from `v`).
    pub(crate) fn operand_matches_fact(&self, v: ValueId, fact: &TaintFact, at: InstId) -> bool {
        match fact.base {
            TaintBase::Local(lv) => {
                lv == v
                    || crate::names::peel_movs_fast(self.module, lv)
                        == crate::names::peel_movs_fast(self.module, v)
            }
            TaintBase::Heap(hk) => {
                let Some(site) = hk.site() else {
                    return false;
                };
                if self.cannot_be_user_heap_site(v) {
                    return false;
                }
                if let Some(cached) = self.throw_replay_sites.get(&(at, v)) {
                    return cached.contains(site);
                }
                self.oracle.borrow().known_sites_contain(v, at, site)
                    || self.fresh_result_site(v) == Some(site)
                    || self
                        .closed_param_sites(v)
                        .is_some_and(|cs| cs.contains(site))
            }
            _ => false,
        }
    }

    /// Whether reading `key` matches the leading field of `fields` (`fields.is_empty()`
    /// or `fields[0]` compatible with `key`), without allocating a leftover [`FieldChain`].
    #[inline]
    pub(super) fn can_cut_first(&self, fields: &FieldChain, key: FieldKey) -> bool {
        let Some(&first) = fields.elements().first() else {
            return true;
        };
        match (first, key) {
            (FieldKey::Named(a), FieldKey::Named(b)) => a == b,
            (FieldKey::Named(a), _) | (_, FieldKey::Named(a)) if is_synthetic_slot_sym(a) => false,
            (FieldKey::AnyIndex, FieldKey::Named(prop))
            | (FieldKey::Named(prop), FieldKey::AnyIndex) => self
                .module
                .sym
                .resolve(prop)
                .is_none_or(is_any_index_compatible_prop_str),
            // AnyIndex/AnyDynamic are wildcards on public properties (heap.rs discipline).
            _ => true,
        }
    }

    /// Access-path leading-field cut: what remains of `fields` after reading `key`.
    ///
    /// - Whole-object taint (`fields.is_empty()`): any property read produces
    ///   whole-value taint (`Some(FieldChain::new())`), so chained reads like
    ///   `source().a.b` remain tainted at every step.
    /// - Non-empty `fields`: when `fields[0]` matches `key`, returns `fields[1..]`
    ///   (`FieldChain::new()` when `fields.len() == 1`). Synthetic private/lexical
    ///   symbols never wildcard-match `AnyIndex` or `AnyDynamic`.
    pub(super) fn cut_first(&self, fields: &FieldChain, key: FieldKey) -> Option<FieldChain> {
        if !self.can_cut_first(fields, key) {
            return None;
        }
        let mut rest = FieldChain::new();
        if let Some(tail) = fields.elements().get(1..) {
            for &k in tail {
                rest = rest.pushed(k, self.cap());
            }
        }
        Some(rest)
    }

    /// Access-path load rule: `result = object.key` at instruction `at`.
    pub(super) fn load_rule(
        &self,
        fact: &TaintFact,
        object: ValueId,
        key: FieldKey,
        at: InstId,
        succ: Option<InstId>,
        out: &mut FlowSink<Fact>,
    ) {
        let Some(result) = self.module.inst(at).and_then(|i| i.result) else {
            return;
        };
        if !self.can_emit_any_local_at(result, succ) {
            return;
        }
        let try_cut = |fields: &FieldChain| self.cut_first(fields, key);
        match &fact.base {
            TaintBase::Local(v) if self.local_alias_evidence(*v, object, at) => {
                if let Some(rest) = try_cut(&fact.fields)
                    && self.can_emit_local_fields(result, &rest)
                {
                    out.emit(Fact::of(
                        fact.with_fields(rest).rebased(TaintBase::Local(result)),
                    ));
                }
            }
            TaintBase::Heap(hk) => {
                if self.heap_may_reach(*hk, object, at)
                    && let Some(rest) = try_cut(&fact.fields)
                    && self.can_emit_local_fields(result, &rest)
                {
                    out.emit(Fact::of(
                        fact.with_fields(rest).rebased(TaintBase::Local(result)),
                    ));
                }
                if let Some(elem_site) = hk.site()
                    && matches!(key, FieldKey::AnyIndex | FieldKey::AnyDynamic)
                    && self.can_emit_local_fields(result, &fact.fields)
                    && self.summary_container_reaches(elem_site, object, at, false)
                {
                    out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
                }
            }
            _ => {}
        }
    }

    pub(super) fn summary_container_reaches(
        &self,
        elem_site: InstId,
        container: ValueId,
        at: InstId,
        may: bool,
    ) -> bool {
        if self.in_path_replay || !matches!(*self.oracle.borrow(), Oracle::Rung2(..)) {
            return false;
        }
        self.ensure_heap_site_index();
        let idx_borrow = self.heap_site_index.borrow();
        let Some(idx) = idx_borrow.as_ref() else {
            return false;
        };
        if idx.summary_elem_edges.is_empty() {
            return false;
        }
        let pts = if may {
            self.oracle.borrow().may_sites_at(container, at)
        } else {
            self.oracle.borrow().known_sites_at(container, at)
        };
        if pts.is_empty() {
            return false;
        }
        for cs in pts.iter() {
            if !idx.summary_elem_edges.contains_key(&cs) {
                continue;
            }
            let cached_hit = idx
                .summary_elem_reach_memo
                .borrow()
                .get(&cs)
                .map(|cached| cached.contains(elem_site));
            if let Some(hit) = cached_hit {
                if hit {
                    return true;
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
            let hit = reach.contains(elem_site);
            idx.summary_elem_reach_memo.borrow_mut().insert(cs, reach);
            if hit {
                return true;
            }
        }
        false
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "borrows precomputed store_rule context without allocating a struct"
    )]
    fn emit_store_heap_site(
        &self,
        w: InstId,
        force_weak: bool,
        heap_u: Option<InstId>,
        local_val_sites: Option<&AllocSiteSet>,
        can_subsume_heap: bool,
        object: ValueId,
        key: FieldKey,
        value: ValueId,
        at: InstId,
        incoming_fields: &FieldChain,
        full_chain: &FieldChain,
        out: &mut FlowSink<Fact>,
    ) {
        let no_synth = !matches!(key, FieldKey::Named(s) if is_synthetic_slot_sym(s))
            && !incoming_fields
                .elements()
                .iter()
                .any(|k| matches!(k, FieldKey::Named(s) if is_synthetic_slot_sym(*s)));
        if can_subsume_heap
            && let Some(u) = heap_u
            && {
                let is_ctor_this = self.new_ctor_this_param(object, at).is_some();
                let oracle = self.oracle.borrow();
                if is_ctor_this {
                    oracle.rung2_ctor_store_subsumed(self.module, u, w, key, value, at)
                } else {
                    oracle.rung2_store_site_subsumed(u, w, object, key, value, at)
                }
            }
        {
            if w == u {
                return;
            }
            if incoming_fields.len() >= 2 && no_synth {
                let sub_chain = if self.is_cyclic_store_from(at, u, w) {
                    FieldChain::new()
                        .pushed(key, self.cap())
                        .pushed(FieldKey::AnyDynamic, self.cap())
                } else {
                    FieldChain::new()
                        .pushed(key, self.cap())
                        .pushed(incoming_fields.elements()[0], self.cap())
                        .pushed(FieldKey::AnyDynamic, self.cap())
                };
                out.emit(Fact::of(TaintFact {
                    base: TaintBase::Heap(HeapKey::weak(w)),
                    fields: sub_chain,
                }));
                return;
            }
        } else if let Some(lvs) = local_val_sites
            && incoming_fields.len() >= 2
            && no_synth
            && lvs.iter().all(|u| self.is_cyclic_store_from(at, u, w))
        {
            let cyc_chain = FieldChain::new()
                .pushed(key, self.cap())
                .pushed(FieldKey::AnyDynamic, self.cap());
            out.emit(Fact::of(TaintFact {
                base: TaintBase::Heap(HeapKey::weak(w)),
                fields: cyc_chain,
            }));
            return;
        } else if incoming_fields.len() >= 2
            && no_synth
            && local_val_sites.is_none()
            && heap_u.is_none()
            && self.site_may_reach_unknown(w)
            && {
                let vi = self.oracle.borrow().site_info_at(value, at);
                vi.has_unknown
                    && !self.cannot_be_user_heap_site(value)
                    && self.fresh_result_site(value).is_none()
                    && self.closed_param_sites(value).is_none()
            }
        {
            let cyc_chain = FieldChain::new()
                .pushed(key, self.cap())
                .pushed(FieldKey::AnyDynamic, self.cap());
            out.emit(Fact::of(TaintFact {
                base: TaintBase::Heap(HeapKey::weak(w)),
                fields: cyc_chain,
            }));
            return;
        }
        out.emit(Fact::of(TaintFact {
            base: TaintBase::Heap(self.heap_key_for_single_site(w, force_weak)),
            fields: full_chain.clone(),
        }));
    }

    /// Access-path store rule: `object.key = value` at instruction `at`.
    ///
    /// - **Exceptional-edge ban (`T1`)**: when `is_exceptional` is `true`, the store
    ///   threw before completing its write — never strong-kill existing taint.
    /// - **Normal-edge strong-kill (`D5`)**: overwriting an exact `FieldKey::Named`
    ///   kills `TaintBase::Local(v)` when `v == object`, and kills
    ///   `TaintBase::Heap(HeapKey::Site { site, weak: false })` strictly when
    ///   `self.site_is_concrete_singleton(&obj_info) == Some(site)`.
    /// - **Partly-unknown receiver (`R3`)**: when `has_unknown && !sites.is_empty()`,
    ///   emits taint on **both** `TaintBase::Heap(HeapKey)` (`weak: true`) and
    ///   `TaintBase::Local(object)`.
    #[expect(
        clippy::too_many_arguments,
        reason = "each parameter is a distinct store transfer facet"
    )]
    pub(super) fn store_rule(
        &self,
        fact: &TaintFact,
        object: ValueId,
        key: FieldKey,
        value: ValueId,
        at: InstId,
        is_exceptional: bool,
        allow_strong_kill: bool,
        out: &mut FlowSink<Fact>,
    ) -> bool {
        let mut survive = true;
        let obj_info = self.oracle.borrow().site_info_at(object, at);
        if !is_exceptional
            && allow_strong_kill
            && !fact.fields.is_empty()
            && matches!(
                (fact.fields.elements()[0], key),
                (FieldKey::Named(a), FieldKey::Named(b)) if a == b
            )
        {
            let at_location = match &fact.base {
                TaintBase::Local(v) => *v == object,
                TaintBase::Heap(HeapKey::Site { site, weak: false }) => {
                    self.site_is_concrete_singleton(&obj_info) == Some(*site)
                }
                TaintBase::Heap(_) => false,
                _ => false,
            };
            if at_location {
                survive = false;
            }
        }

        let is_local_value = fact.base == TaintBase::Local(value);
        let heap_u = if !is_local_value {
            match fact.base {
                TaintBase::Heap(HeapKey::Site { site: u, .. })
                    if self.operand_matches_fact(value, fact, at) =>
                {
                    Some(u)
                }
                _ => None,
            }
        } else {
            None
        };
        let value_matches = is_local_value || heap_u.is_some();
        let is_r2_nonfresh = survive
            && !fact.fields.is_empty()
            && { matches!(*self.oracle.borrow(), Oracle::Rung2(..)) }
            && self.fresh_result_site(value).is_none();
        let can_subsume_heap = is_r2_nonfresh
            && !is_local_value
            && heap_u.is_none_or(|u| {
                self.closed_param_sites(value).is_none_or(|cs| {
                    self.oracle
                        .borrow()
                        .rung2_scanned_contains_site(value, &cs, u)
                })
            });
        let local_val_sites = if is_r2_nonfresh && is_local_value && fact.fields.len() >= 2 {
            let cs = self.closed_param_sites(value);
            self.oracle
                .borrow()
                .rung2_local_store_sites(value, key, at, cs.as_ref())
        } else {
            None
        };
        let self_subsumed = can_subsume_heap
            && heap_u.is_some_and(|u| {
                self.oracle
                    .borrow()
                    .rung2_store_self_subsumed(u, object, key, value, at)
            });
        if !is_exceptional && value_matches && !self_subsumed {
            let val_prim = !self.in_path_replay
                && !fact.fields.is_empty()
                && self.is_provably_primitive_value(value)
                && self.fresh_result_site(value).is_none();
            let empty_fields = FieldChain::new();
            let eff_in_fields = if val_prim {
                &empty_fields
            } else {
                &fact.fields
            };
            let no_synth = eff_in_fields.len() >= 2
                && !matches!(key, FieldKey::Named(s) if is_synthetic_slot_sym(s))
                && !eff_in_fields
                    .elements()
                    .iter()
                    .any(|k| matches!(k, FieldKey::Named(s) if is_synthetic_slot_sym(*s)));
            let val_open = no_synth && {
                let vi = self.oracle.borrow().site_info_at(value, at);
                vi.has_unknown
                    && !self.cannot_be_user_heap_site(value)
                    && self.fresh_result_site(value).is_none()
                    && self.closed_param_sites(value).is_none()
            };
            let mut chain = FieldChain::new().pushed(key, self.cap());
            for &k in eff_in_fields.elements() {
                chain = chain.pushed(k, self.cap());
            }
            if let Some(this_param) = self.new_ctor_this_param(object, at) {
                let mut emitted_ctor_heap = false;
                let mut all_ctor_subsumed = false;
                if can_subsume_heap
                    && let Some(u) = heap_u
                    && let Some(fid) = self.links.inst_func(self.module, at)
                {
                    let callers = self.callgraph.callers_of(fid);
                    let ctor_sites = AllocSiteSet::from_iter(callers.iter().copied());
                    if !ctor_sites.is_empty()
                        && ctor_sites.iter().all(|w| {
                            self.oracle.borrow().rung2_ctor_store_subsumed(
                                self.module,
                                u,
                                w,
                                key,
                                value,
                                at,
                            )
                        })
                    {
                        all_ctor_subsumed = true;
                        if ctor_sites.len() == 1 && ctor_sites.contains(u) {
                            emitted_ctor_heap = true;
                        } else if ctor_sites
                            .iter()
                            .any(|w| self.is_cyclic_store_from(at, u, w))
                        {
                            let force_weak = ctor_sites.len() > 1;
                            for w in ctor_sites.iter() {
                                self.emit_store_heap_site(
                                    w,
                                    force_weak,
                                    heap_u,
                                    local_val_sites.as_ref(),
                                    can_subsume_heap,
                                    object,
                                    key,
                                    value,
                                    at,
                                    eff_in_fields,
                                    &chain,
                                    out,
                                );
                            }
                            emitted_ctor_heap = true;
                        }
                    }
                }
                if !emitted_ctor_heap {
                    let ctor_fields = if val_open {
                        FieldChain::new()
                            .pushed(key, self.cap())
                            .pushed(FieldKey::AnyDynamic, self.cap())
                    } else if all_ctor_subsumed && no_synth {
                        FieldChain::new()
                            .pushed(key, self.cap())
                            .pushed(eff_in_fields.elements()[0], self.cap())
                            .pushed(FieldKey::AnyDynamic, self.cap())
                    } else {
                        chain
                    };
                    out.emit(Fact::of(TaintFact {
                        base: TaintBase::Local(this_param),
                        fields: ctor_fields,
                    }));
                }
            } else {
                let injected = {
                    let oracle = self.oracle.borrow();
                    if val_prim {
                        let flat_fact = TaintFact {
                            base: fact.base,
                            fields: FieldChain::new(),
                        };
                        oracle.aliases_of_store(&flat_fact, object, key, at, self.cap())
                    } else {
                        oracle.aliases_of_store(fact, object, key, at, self.cap())
                    }
                };
                if !injected.is_empty() {
                    for tf in injected {
                        if let TaintBase::Heap(HeapKey::Site { site: w, weak }) = tf.base {
                            self.emit_store_heap_site(
                                w,
                                weak,
                                heap_u,
                                local_val_sites.as_ref(),
                                can_subsume_heap,
                                object,
                                key,
                                value,
                                at,
                                eff_in_fields,
                                &tf.fields,
                                out,
                            );
                        } else {
                            out.emit(Fact::of(tf));
                        }
                    }
                } else {
                    let (resolved, all_sites) = {
                        let oracle = self.oracle.borrow();
                        (oracle.resolve(object), oracle.known_sites_at(object, at))
                    };
                    let has_unk = resolved.has_unknown || obj_info.has_unknown;
                    if all_sites.is_empty() || has_unk {
                        let cut_local_cyc = no_synth
                            && (all_sites.is_empty()
                                || (has_unk && val_open)
                                || (can_subsume_heap
                                    && heap_u.is_some_and(|u| {
                                        all_sites.iter().all(|w| {
                                            self.is_cyclic_store_from(at, u, w)
                                                && self.oracle.borrow().rung2_store_site_subsumed(
                                                    u, w, object, key, value, at,
                                                )
                                        })
                                    }))
                                || local_val_sites.as_ref().is_some_and(|lvs| {
                                    all_sites.iter().all(|w| {
                                        lvs.iter().all(|u| self.is_cyclic_store_from(at, u, w))
                                    })
                                }));
                        let local_fields = if cut_local_cyc {
                            FieldChain::new()
                                .pushed(key, self.cap())
                                .pushed(FieldKey::AnyDynamic, self.cap())
                        } else {
                            chain.clone()
                        };
                        out.emit(Fact::of(TaintFact {
                            base: TaintBase::Local(object),
                            fields: local_fields,
                        }));
                    }
                    if all_sites.is_empty() {
                        if !self.suppress_empty_heap_wildcard() {
                            let unk_fields = if no_synth {
                                FieldChain::new()
                                    .pushed(key, self.cap())
                                    .pushed(FieldKey::AnyDynamic, self.cap())
                            } else {
                                chain.clone()
                            };
                            out.emit(Fact::of(TaintFact {
                                base: TaintBase::Heap(HeapKey::Unknown),
                                fields: unk_fields,
                            }));
                        }
                    } else if !(can_subsume_heap
                        && !has_unk
                        && all_sites.len() == 1
                        && heap_u.is_some_and(|u| {
                            all_sites.contains(u)
                                && self
                                    .oracle
                                    .borrow()
                                    .rung2_store_site_subsumed(u, u, object, key, value, at)
                        }))
                    {
                        let force_weak = has_unk || all_sites.len() > 1;
                        for w in all_sites.iter() {
                            self.emit_store_heap_site(
                                w,
                                force_weak,
                                heap_u,
                                local_val_sites.as_ref(),
                                can_subsume_heap,
                                object,
                                key,
                                value,
                                at,
                                eff_in_fields,
                                &chain,
                                out,
                            );
                        }
                    }
                    // Propagate in-place nested stores (`let t0 = x.a; t0.b = s; let t = x.a; sink(t.b)`)
                    // onto `parent` (`x`) when `object` (`t0`) came from `LoadProp(x, a)`, and onto
                    // `Global` / `ModuleVar` containers when `object` came from `TryGetGlobal` / `LoadModuleVar`.
                    if resolved.sites.is_empty() || resolved.has_unknown {
                        let peeled_obj = crate::names::peel_movs_fast(self.module, object);
                        if let Some(ValueDef::Inst(load_iid)) =
                            self.module.value(peeled_obj).map(|v| v.def)
                        {
                            match self.module.inst(load_iid).map(|i| &i.op) {
                                Some(Op::TryGetGlobal { name, .. }) => {
                                    out.emit(Fact::of(TaintFact {
                                        base: TaintBase::Global(*name),
                                        fields: chain,
                                    }));
                                }
                                Some(Op::LoadModuleVar { index, kind }) => {
                                    let cid = self
                                        .links
                                        .inst_class(self.module, load_iid)
                                        .unwrap_or(ClassId::new(0));
                                    if kind.is_local() {
                                        out.emit(Fact::of(TaintFact {
                                            base: TaintBase::ModuleVar(cid, *index),
                                            fields: chain,
                                        }));
                                    } else if let Some(target) =
                                        self.links.external_load(cid, *index)
                                    {
                                        for sr in &target.slots {
                                            out.emit(Fact::of(TaintFact {
                                                base: TaintBase::ModuleVar(sr.class_id, sr.slot),
                                                fields: chain.clone(),
                                            }));
                                        }
                                    }
                                }
                                Some(Op::LoadProp {
                                    object: parent,
                                    name: parent_prop,
                                }) => {
                                    let mut parent_chain = FieldChain::new()
                                        .pushed(FieldKey::Named(*parent_prop), self.cap());
                                    for &k in chain.elements() {
                                        parent_chain = parent_chain.pushed(k, self.cap());
                                    }
                                    if is_global_object(self.module, *parent) {
                                        out.emit(Fact::of(TaintFact {
                                            base: TaintBase::Global(*parent_prop),
                                            fields: chain,
                                        }));
                                    } else {
                                        let (p_res, p_sites) = {
                                            let oracle = self.oracle.borrow();
                                            (
                                                oracle.resolve(*parent),
                                                oracle.known_sites_at(*parent, at),
                                            )
                                        };
                                        if p_sites.is_empty() || p_res.has_unknown {
                                            let p_local_fields = if val_open
                                                && !is_synthetic_slot_sym(*parent_prop)
                                            {
                                                FieldChain::new()
                                                    .pushed(
                                                        FieldKey::Named(*parent_prop),
                                                        self.cap(),
                                                    )
                                                    .pushed(FieldKey::AnyDynamic, self.cap())
                                            } else {
                                                parent_chain.clone()
                                            };
                                            out.emit(Fact::of(TaintFact {
                                                base: TaintBase::Local(*parent),
                                                fields: p_local_fields,
                                            }));
                                        }
                                        if !p_sites.is_empty() {
                                            self.emit_heap_sites(
                                                &p_sites,
                                                p_res.has_unknown,
                                                &parent_chain,
                                                out,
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
        survive
    }

    /// When `at` is inside a `FunctionKind::Constructor` whose recorded callers
    /// are all `CallKind::New`, return its `this` parameter `ValueId` if
    /// `object` is that `this` parameter.
    pub(super) fn new_ctor_this_param(&self, object: ValueId, at: InstId) -> Option<ValueId> {
        let fid = self.links.inst_func(self.module, at)?;
        let this_param = self.ctor_this_of(fid)?;
        if object != this_param {
            return None;
        }
        let callers = self.callgraph.callers_of(fid);
        if callers.is_empty() {
            return None;
        }
        let all_new = callers.iter().all(|&c| {
            matches!(
                self.module.inst(c).map(|i| &i.op),
                Some(Op::Call {
                    kind: CallKind::New | CallKind::NewSpread,
                    ..
                })
            )
        });
        all_new.then_some(this_param)
    }

    pub(crate) fn ctor_this_of(&self, fid: FuncId) -> Option<ValueId> {
        ctor_this_of_module(self.module, fid)
    }

    pub(super) fn emit_excess_variadic_arg(
        &self,
        callee: FuncId,
        arg_idx: usize,
        fields: &FieldChain,
        out: &mut FlowSink<Fact>,
    ) {
        let Some(entries) = self.variadic_ops.get(&callee) else {
            return;
        };
        for &(var_iid, min_start) in entries.iter() {
            if min_start.is_none_or(|s| arg_idx >= s as usize) {
                let mut chain = FieldChain::new().pushed(FieldKey::AnyIndex, self.cap());
                for &k in fields.elements() {
                    chain = chain.pushed(k, self.cap());
                }
                out.emit(Fact::of(TaintFact {
                    base: TaintBase::Heap(self.heap_key_for_single_site(var_iid, false)),
                    fields: chain,
                }));
            }
        }
    }

    pub(super) fn emit_spread_variadic_arg(
        &self,
        callee: FuncId,
        elem_fields: &FieldChain,
        out: &mut FlowSink<Fact>,
    ) {
        let Some(entries) = self.variadic_ops.get(&callee) else {
            return;
        };
        for &(var_iid, _) in entries.iter() {
            let mut chain = FieldChain::new().pushed(FieldKey::AnyIndex, self.cap());
            for &k in elem_fields.elements() {
                chain = chain.pushed(k, self.cap());
            }
            out.emit(Fact::of(TaintFact {
                base: TaintBase::Heap(self.heap_key_for_single_site(var_iid, false)),
                fields: chain,
            }));
        }
    }

    /// The generic operand→result rule (Mov/binop/unop/compare/
    /// coercion/iterator families — everything with a result that is not
    /// in an explicitly handled family).
    pub(super) fn generic_propagate(
        &self,
        inst: &erek_ir::Inst,
        fact: &TaintFact,
        out: &mut FlowSink<Fact>,
    ) {
        let Some(result) = inst.result else { return };
        let Some(v) = fact.local_base() else { return };
        if !inst.op.has_operand(v) {
            return;
        }
        match &inst.op {
            Op::Compare { .. } => {
                if fact.fields.is_empty() {
                    out.emit(Fact::of(TaintFact::local(result)));
                }
            }
            Op::UnaryOp { op, .. } => {
                if matches!(op, erek_ir::UnOp::ToPropertyKey) || fact.fields.is_empty() {
                    out.emit(Fact::of(TaintFact::local(result)));
                }
            }
            Op::BinaryOp { .. } => {
                out.emit(Fact::of(TaintFact::local(result)));
            }
            _ => {
                out.emit(Fact::of(fact.rebased(TaintBase::Local(result))));
            }
        }
    }

    /// Match an incoming fact against a summary endpoint at a call site.
    /// Returns the leftover field chain below the endpoint path.
    pub(super) fn match_endpoint(
        &self,
        endpoint: &Endpoint,
        fact: &TaintFact,
        args: &[ValueId],
        base: Option<ValueId>,
    ) -> Option<FieldChain> {
        let local = fact.local_base()?;
        let same_val = |a: ValueId, b: ValueId| {
            a == b
                || crate::names::peel_movs_fast(self.module, a)
                    == crate::names::peel_movs_fast(self.module, b)
        };
        let path = match endpoint {
            Endpoint::Param(i) => {
                if !same_val(*args.get(*i as usize)?, local) {
                    return None;
                }
                None
            }
            Endpoint::AnyParamFrom(start) => {
                if !args
                    .get(*start as usize..)?
                    .iter()
                    .any(|&a| same_val(a, local))
                {
                    return None;
                }
                None
            }
            Endpoint::Base => {
                if !same_val(base?, local) {
                    return None;
                }
                None
            }
            Endpoint::Return | Endpoint::ReturnField(_) => return None,
            Endpoint::Field(path) => {
                if !same_val(base?, local) {
                    return None;
                }
                Some(path)
            }
        };
        match path {
            None => Some(fact.fields.clone()),
            Some(path) => self.match_field_prefix(fact.fields.elements(), path.elements(), false),
        }
    }

    fn match_field_prefix(
        &self,
        elems: &[FieldKey],
        want: &[FieldKey],
        allow_sticky_short: bool,
    ) -> Option<FieldChain> {
        if elems.len() < want.len() {
            if !allow_sticky_short || elems.last() != Some(&FieldKey::AnyDynamic) {
                return None;
            }
            if want[elems.len()..]
                .iter()
                .any(|k| matches!(k, FieldKey::Named(x) if is_synthetic_slot_sym(*x)))
            {
                return None;
            }
        }
        for (a, b) in elems.iter().zip(want.iter()) {
            match (a, b) {
                (FieldKey::Named(x), FieldKey::Named(y)) => {
                    if x != y {
                        return None;
                    }
                }
                (FieldKey::Named(x), _) | (_, FieldKey::Named(x)) if is_synthetic_slot_sym(*x) => {
                    return None;
                }
                (FieldKey::Named(x), FieldKey::AnyIndex)
                | (FieldKey::AnyIndex, FieldKey::Named(x))
                    if self
                        .module
                        .sym
                        .resolve(*x)
                        .is_some_and(|s| !is_any_index_compatible_prop_str(s)) =>
                {
                    return None;
                }
                _ => {}
            }
        }
        let mut rest = FieldChain::new();
        if elems.len() >= want.len() {
            for &k in &elems[want.len()..] {
                rest = rest.pushed(k, usize::MAX);
            }
        }
        Some(rest)
    }

    /// Match a summary FLOW's source endpoint against an incoming fact
    /// at call site `at`: the static local match first; otherwise the
    /// rung-1 heap-fact match — a fact `Heap(sites).chain` where `sites`
    /// positively intersects the points-to set of the endpoint's value
    /// (the e5 case: a field-tainted literal passed to `Object.assign`).
    /// Positive intersection is required on both sides (an unknown side
    /// is not evidence — the same discipline as
    /// [`TaintProblem::local_alias_evidence`]), so this adds flows over
    /// rung 0 without re-keying any existing match. `Field(path)`
    /// endpoints additionally require the fact's chain to start with
    /// `path` (the leftover below the path flows on — e.g.
    /// an `[AnyIndex]`-tagged array element read by
    /// `Array.prototype.pop` / `Iterator.prototype.next`). Returns the
    /// leftover chain and whether the match was heap-sourced (the
    /// substitute then re-keys to `Heap`, keeping the fact
    /// function-global instead of dying on a local). `may = true` (the
    /// gap enter) reads the endpoint value's sites through the
    /// MAY-direction query ([`Oracle::may_sites_at`] — the engine's
    /// resolution-complete caller fan-out is accepted, the
    /// `refine_with_points_to` discipline); `may = false` keeps the
    /// keying-precise `site_info_at` answer.
    pub(super) fn match_flow_endpoint(
        &self,
        endpoint: &Endpoint,
        fact: &TaintFact,
        args: &[ValueId],
        base: Option<ValueId>,
        at: InstId,
        may: bool,
    ) -> Option<(FieldChain, bool)> {
        if let Some(leftover) = self.match_endpoint(endpoint, fact, args, base) {
            return Some((leftover, false));
        }
        if let TaintBase::Local(local) = fact.base {
            if let Endpoint::Field(path) = endpoint
                && base.is_some_and(|b| {
                    b == local
                        || crate::names::peel_movs_fast(self.module, b)
                            == crate::names::peel_movs_fast(self.module, local)
                })
                && let Some(leftover) =
                    self.match_field_prefix(fact.fields.elements(), path.elements(), true)
            {
                return Some((leftover, false));
            }
            return None;
        }
        let TaintBase::Heap(hk) = fact.base else {
            return None;
        };
        let site = hk.site()?;
        let known_intersects =
            |value: ValueId| -> bool { self.oracle.borrow().known_sites_contain(value, at, site) };
        let path = match endpoint {
            Endpoint::Param(i) => {
                let value = *args.get(*i as usize)?;
                if !known_intersects(value) {
                    return None;
                }
                None
            }
            Endpoint::AnyParamFrom(start) => {
                let slice = args.get(*start as usize..)?;
                if !slice.iter().copied().any(known_intersects) {
                    return None;
                }
                None
            }
            Endpoint::Base => {
                let value = base?;
                if !known_intersects(value) {
                    return None;
                }
                None
            }
            Endpoint::Field(path) => {
                let value = base?;
                if !known_intersects(value) {
                    if path.elements().len() == 1
                        && matches!(
                            path.elements().first(),
                            Some(FieldKey::AnyIndex | FieldKey::AnyDynamic)
                        )
                        && self.summary_container_reaches(site, value, at, may)
                    {
                        return Some((fact.fields.clone(), true));
                    }
                    return None;
                }
                Some(path)
            }
            Endpoint::Return | Endpoint::ReturnField(_) => return None,
        };
        let leftover = match path {
            None => fact.fields.clone(),
            Some(p) => self.match_field_prefix(fact.fields.elements(), p.elements(), true)?,
        };
        Some((leftover, true))
    }

    /// Substitute a sink endpoint at the call site.
    #[expect(
        clippy::too_many_arguments,
        reason = "each parameter is a distinct call-site substitution facet"
    )]
    pub(super) fn substitute(
        &self,
        endpoint: &Endpoint,
        leftover: &FieldChain,
        args: &[ValueId],
        base: Option<ValueId>,
        raw_this: Option<ValueId>,
        result: Option<ValueId>,
        is_handler_site: bool,
        from_heap: bool,
        prim_return: bool,
        at: InstId,
        out: &mut FlowSink<Fact>,
    ) {
        let append = |path: &FieldChain| {
            let mut chain = path.clone();
            for &k in leftover.elements() {
                chain = chain.pushed(k, self.cap());
            }
            chain
        };
        let emit_value = |v: ValueId, out: &mut FlowSink<Fact>| {
            if from_heap {
                let info = self.oracle.borrow().site_info_at(v, at);
                if !info.sites.is_empty() {
                    self.emit_heap_sites(&info.sites, info.has_unknown, leftover, out);
                    return;
                }
            }
            out.emit(Fact::of(TaintFact {
                base: TaintBase::Local(v),
                fields: leftover.clone(),
            }));
        };
        match endpoint {
            Endpoint::Param(i) => {
                if let Some(&v) = args.get(*i as usize) {
                    emit_value(v, out);
                }
            }
            Endpoint::AnyParamFrom(start) => {
                if let Some(slice) = args.get(*start as usize..) {
                    for &v in slice {
                        emit_value(v, out);
                    }
                }
            }
            Endpoint::Base => {
                if let Some(b) = base {
                    emit_value(b, out);
                    if let Some(rt) = raw_this
                        && rt != b
                    {
                        emit_value(rt, out);
                    }
                }
            }
            Endpoint::Return => {
                if !is_handler_site && let Some(r) = result {
                    let fields = if prim_return {
                        FieldChain::new()
                    } else {
                        leftover.clone()
                    };
                    out.emit(Fact::of(TaintFact {
                        base: TaintBase::Local(r),
                        fields,
                    }));
                }
            }
            Endpoint::ReturnField(path) => {
                if !is_handler_site && let Some(r) = result {
                    out.emit(Fact::of(TaintFact {
                        base: TaintBase::Local(r),
                        fields: append(path),
                    }));
                }
            }
            Endpoint::Field(path) => {
                if let Some(b) = base {
                    let info = self.oracle.borrow().site_info_at(b, at);
                    let chain = append(path);
                    if info.sites.is_empty() || info.has_unknown {
                        out.emit(Fact::of(TaintFact {
                            base: TaintBase::Local(b),
                            fields: chain.clone(),
                        }));
                        if let Some(rt) = raw_this
                            && rt != b
                        {
                            out.emit(Fact::of(TaintFact {
                                base: TaintBase::Local(rt),
                                fields: chain.clone(),
                            }));
                        }
                    }
                    if !info.sites.is_empty() {
                        self.emit_heap_sites(&info.sites, info.has_unknown, &chain, out);
                    }
                }
            }
        }
    }

    /// Callback-gap enter mapping ([`crate::gap`]): at a gap edge
    /// `(call → cb_func)`, each of the gap's `enter` rules whose source
    /// endpoint matches the incoming fact seeds the callback's formal.
    #[expect(
        clippy::too_many_arguments,
        reason = "each parameter is a distinct gap-edge context facet"
    )]
    pub(super) fn gap_enter(
        &self,
        call: InstId,
        cb_func: FuncId,
        gap: &CallbackGap,
        fact: &TaintFact,
        args: &[ValueId],
        base: Option<ValueId>,
        out: &mut FlowSink<Fact>,
    ) {
        let Some(fd) = self.module.func(cb_func) else {
            return;
        };
        let binding = param_binding(self.module, cb_func);
        for enter in &gap.enter {
            let Some((leftover, _from_heap)) =
                self.match_flow_endpoint(&enter.from, fact, args, base, call, true)
            else {
                continue;
            };
            match binding {
                ParamBinding::OverApproxAll => {
                    for &p in &fd.params {
                        out.emit(Fact::of(TaintFact {
                            base: TaintBase::Local(p),
                            fields: leftover.clone(),
                        }));
                    }
                }
                ParamBinding::Precise { formal_base, .. } => {
                    if let Some(&p) = fd.params.get(formal_base + enter.formal as usize) {
                        out.emit(Fact::of(TaintFact {
                            base: TaintBase::Local(p),
                            fields: leftover.clone(),
                        }));
                    }
                }
            }
        }
    }

    /// Whether caller local `v` at `call` is bound to a formal/receiver slot of
    /// `callee` that `return_flow` maps back on a normal `Op::Return`.
    pub(super) fn is_return_mapped_body_arg(
        &self,
        call: InstId,
        call_inst: &erek_ir::Inst,
        callee: FuncId,
        v: ValueId,
    ) -> bool {
        if !self.func_has_return.get(callee.index()) {
            return false;
        }
        let Op::Call {
            this, args, kind, ..
        } = &call_inst.op
        else {
            return false;
        };
        let Some(fd) = self.module.func(callee) else {
            return false;
        };
        match param_binding(self.module, callee) {
            ParamBinding::OverApproxAll => {
                (!matches!(kind, CallKind::New | CallKind::NewSpread) && *this == Some(v))
                    || args.contains(&v)
            }
            ParamBinding::Precise {
                this_slot,
                formal_base,
            } => {
                if !matches!(kind, CallKind::New | CallKind::NewSpread)
                    && this_slot.is_some_and(|s| s < fd.params.len())
                {
                    if *this == Some(v) {
                        return true;
                    }
                    if *kind == CallKind::SuperForwardAllArgs && args.first() == Some(&v) {
                        return true;
                    }
                }
                match kind {
                    CallKind::Direct
                    | CallKind::Dynamic
                    | CallKind::New
                    | CallKind::Super
                    | CallKind::SuperArrow
                    | CallKind::ClassInit => {
                        for (i, &a) in args.iter().enumerate() {
                            if a == v && formal_base + i < fd.params.len() {
                                return true;
                            }
                        }
                        false
                    }
                    CallKind::SuperForwardAllArgs => {
                        if let Some(cf) = self.links.inst_func(self.module, call)
                            && let Some(cfd) = self.module.func(cf)
                            && let ParamBinding::Precise {
                                formal_base: cfb, ..
                            } = param_binding(self.module, cf)
                        {
                            for (i, &cp) in cfd.params.iter().skip(cfb).enumerate() {
                                if cp == v && formal_base + i < fd.params.len() {
                                    return true;
                                }
                            }
                        }
                        false
                    }
                    CallKind::Apply | CallKind::SuperSpread | CallKind::NewSpread => false,
                }
            }
        }
    }
}

pub(super) fn record_active_env_store_edges(
    problem: &TaintProblem<'_>,
    iid: InstId,
    method_obj: Option<ValueId>,
    public_store_edges: &mut HashMap<InstId, Vec<InstId>>,
    env_capture_edges: &mut HashMap<InstId, Vec<InstId>>,
) {
    let env_opt = problem.oracle.borrow().lex_env_at(iid, 0);
    let static_sites = problem.static_lex_env.explicit_sites_at(iid);
    if env_opt.is_some() || !static_sites.is_empty() {
        let list = env_capture_edges.entry(iid).or_default();
        if let Some(env) = env_opt {
            for es in env.sites.iter() {
                if list.last() != Some(&es) {
                    list.push(es);
                }
            }
        }
        for &es in static_sites {
            if list.last() != Some(&es) {
                list.push(es);
            }
        }
    }
    if let Some(obj) = method_obj {
        let obj_known = problem.oracle.borrow().known_sites_at(obj, iid);
        for cs in obj_known.iter() {
            let clist = public_store_edges.entry(cs).or_default();
            if clist.last() != Some(&iid) {
                clist.push(iid);
            }
        }
    }
}

fn merge_sorted_func_ids(dst: &mut Vec<FuncId>, src: &[FuncId]) {
    if src.is_empty() {
        return;
    }
    if dst.is_empty() {
        dst.extend_from_slice(src);
        return;
    }
    let mut di = 0usize;
    let mut si = 0usize;
    while di < dst.len() && si < src.len() {
        match dst[di].cmp(&src[si]) {
            std::cmp::Ordering::Less => di += 1,
            std::cmp::Ordering::Equal => {
                di += 1;
                si += 1;
            }
            std::cmp::Ordering::Greater => break,
        }
    }
    if si == src.len() {
        return;
    }
    let mut merged = Vec::with_capacity(dst.len() + (src.len() - si));
    merged.extend_from_slice(&dst[..di]);
    while di < dst.len() && si < src.len() {
        match dst[di].cmp(&src[si]) {
            std::cmp::Ordering::Less => {
                merged.push(dst[di]);
                di += 1;
            }
            std::cmp::Ordering::Equal => {
                merged.push(dst[di]);
                di += 1;
                si += 1;
            }
            std::cmp::Ordering::Greater => {
                merged.push(src[si]);
                si += 1;
            }
        }
    }
    if di < dst.len() {
        merged.extend_from_slice(&dst[di..]);
    }
    if si < src.len() {
        merged.extend_from_slice(&src[si..]);
    }
    *dst = merged;
}

/// Propagate container reader functions (`by_site[container]`) forward across
/// `summary_elem_edges` (`container -> element`) in linear condensed-DAG order
/// via iterative Tarjan's SCC (zero recursion, `N20` deterministic).
pub(super) fn propagate_summary_elem_readers(
    summary_elem_edges: &HashMap<InstId, Box<[InstId]>>,
    by_site: &mut HashMap<InstId, Vec<FuncId>>,
) {
    if summary_elem_edges.is_empty() {
        return;
    }
    let mut nodes: Vec<InstId> = Vec::with_capacity(summary_elem_edges.len() * 2);
    for (&u, targets) in summary_elem_edges {
        nodes.push(u);
        nodes.extend_from_slice(targets);
    }
    nodes.sort_unstable();
    nodes.dedup();
    let n = nodes.len();
    if n == 0 {
        return;
    }

    let mut adj: Vec<Box<[u32]>> = vec![Box::new([]); n];
    for (ui, &u) in nodes.iter().enumerate() {
        if let Some(targets) = summary_elem_edges.get(&u) {
            let mut mapped = Vec::with_capacity(targets.len());
            for &v in targets.iter() {
                if let Ok(vi) = nodes.binary_search(&v) {
                    mapped.push(vi as u32);
                }
            }
            adj[ui] = mapped.into_boxed_slice();
        }
    }

    // Iterative Tarjan's SCC (`sccs` emitted in reverse topological order: `0` = sink).
    let mut index = vec![u32::MAX; n];
    let mut lowlink = vec![u32::MAX; n];
    let mut on_stack = vec![false; n];
    let mut scc_of = vec![u32::MAX; n];
    let mut tarjan_stack: Vec<u32> = Vec::with_capacity(n);
    let mut call_stack: Vec<(u32, usize)> = Vec::new();
    let mut sccs: Vec<Vec<u32>> = Vec::new();
    let mut next_index = 0u32;

    for start in 0..n {
        if index[start] != u32::MAX {
            continue;
        }
        index[start] = next_index;
        lowlink[start] = next_index;
        next_index += 1;
        on_stack[start] = true;
        tarjan_stack.push(start as u32);
        call_stack.push((start as u32, 0));

        while let Some((u_u32, edge_idx)) = call_stack.last_mut() {
            let u = *u_u32 as usize;
            let ei = *edge_idx;
            if ei < adj[u].len() {
                *edge_idx += 1;
                let w = adj[u][ei] as usize;
                if index[w] == u32::MAX {
                    index[w] = next_index;
                    lowlink[w] = next_index;
                    next_index += 1;
                    on_stack[w] = true;
                    tarjan_stack.push(w as u32);
                    call_stack.push((w as u32, 0));
                } else if on_stack[w] {
                    lowlink[u] = lowlink[u].min(index[w]);
                }
            } else {
                call_stack.pop();
                if let Some(&(parent_u32, _)) = call_stack.last() {
                    let p = parent_u32 as usize;
                    lowlink[p] = lowlink[p].min(lowlink[u]);
                }
                if lowlink[u] == index[u] {
                    let cid = sccs.len() as u32;
                    let mut comp = Vec::new();
                    while let Some(w_u32) = tarjan_stack.pop() {
                        let w = w_u32 as usize;
                        on_stack[w] = false;
                        scc_of[w] = cid;
                        comp.push(w_u32);
                        if w == u {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
            }
        }
    }

    let num_sccs = sccs.len();
    let mut scc_readers: Vec<Vec<FuncId>> = Vec::with_capacity(num_sccs);
    for comp in &sccs {
        let mut r = Vec::new();
        for &u_u32 in comp {
            if let Some(existing) = by_site.get(&nodes[u_u32 as usize]) {
                r.extend_from_slice(existing);
            }
        }
        r.sort_unstable();
        r.dedup();
        scc_readers.push(r);
    }

    let mut out_sccs: Vec<u32> = Vec::new();
    for c in (0..num_sccs).rev() {
        if scc_readers[c].is_empty() {
            continue;
        }
        out_sccs.clear();
        for &u_u32 in &sccs[c] {
            for &w_u32 in adj[u_u32 as usize].iter() {
                let wc = scc_of[w_u32 as usize];
                if wc != c as u32 {
                    debug_assert!((wc as usize) < c);
                    out_sccs.push(wc);
                }
            }
        }
        out_sccs.sort_unstable();
        out_sccs.dedup();
        let (lower, upper) = scc_readers.split_at_mut(c);
        let src = &upper[0];
        for &wc in &out_sccs {
            merge_sorted_func_ids(&mut lower[wc as usize], src);
        }
    }

    for (comp, readers) in sccs.into_iter().zip(scc_readers) {
        if readers.is_empty() {
            continue;
        }
        if let Some((&last_u, prefix)) = comp.split_last() {
            for &u_u32 in prefix {
                let dst = by_site.entry(nodes[u_u32 as usize]).or_default();
                dst.extend_from_slice(&readers);
                dst.sort_unstable();
                dst.dedup();
            }
            let dst = by_site.entry(nodes[last_u as usize]).or_default();
            if dst.is_empty() {
                *dst = readers;
            } else {
                dst.extend_from_slice(&readers);
                dst.sort_unstable();
                dst.dedup();
            }
        }
    }
}
